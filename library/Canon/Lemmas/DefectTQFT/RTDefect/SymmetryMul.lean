/-
The symmetries of a decorated sphere are a group.
-/
import Canon.DefectTQFT.RTDefect.Data.Invariance
import Canon.Lemmas.DefectTQFT.RTDefect.TwoPunctures
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Planar.ArtinImage

/-!
# Products and inverses of symmetries

The braids of two symmetries of a decorated sphere can be put on top of each other.  Then the turns
at a puncture are added.  The way of a strand on the sphere is made up of its ways in both braids.

## Main results

* `DefectTQFT.RTDefect.isSymmetry_one`: nothing moves.
* `DefectTQFT.RTDefect.IsSymmetry.mul`: the product of two symmetries.
* `DefectTQFT.RTDefect.IsSymmetry.inv`: the inverse of a symmetry.
-/

open Braid Published3.closedBraidLongitude

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

section Loops

variable {n : ℕ}

/-- Braids carry loops that can be contracted on the sphere to such loops. -/
theorem artinRepresentation_mem_normalClosure (β : BraidGroup n) {x : FreeGroup (Fin n)}
    (hx : x ∈ Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    artinRepresentation n β x ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} := by
  have h := FloerTheory.AbsoluteGrading.artinRepresentation_prod β
  rw [List.ofFn_eq_map] at h
  refine Subgroup.normalClosure_le_normal (N := (Subgroup.normalClosure
    {((List.finRange n).map FreeGroup.of).prod}).comap (artinRepresentation n β).toMonoidHom)
    (Set.singleton_subset_iff.2 ?_) hx
  exact Subgroup.mem_comap.2 (h.symm.subst (motive := (· ∈ Subgroup.normalClosure _))
    (Subgroup.subset_normalClosure rfl))

/-- The way of a strand in a product of two braids. -/
theorem strand_mul (β γ : BraidGroup n) (j : Fin n) :
    strand (β * γ) j =
      artinRepresentation n β (strand γ j) * strand β (BraidGroup.toPerm n γ j) :=
  have hs (β : BraidGroup n) (j : Fin n) : IsStrandLongitude β j (strand β j) :=
    (existsUnique_isStrandLongitude β j).choose_spec.1
  strand_eq ((hs γ j).mul (exists_isStrandLongitude β) (hs β _))

/-- Ways between two strands in a product of two braids. -/
theorem mem_normalClosure_mul {β γ : BraidGroup n} {j j' : Fin n} {x y z : FreeGroup (Fin n)}
    (hγ : (artinRepresentation n γ x)⁻¹ * (strand γ j * y * (strand γ j')⁻¹) ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod})
    (hβ : (artinRepresentation n β y)⁻¹ * (strand β (BraidGroup.toPerm n γ j) * z *
      (strand β (BraidGroup.toPerm n γ j'))⁻¹) ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    (artinRepresentation n (β * γ) x)⁻¹ * (strand (β * γ) j * z * (strand (β * γ) j')⁻¹) ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} := by
  convert mul_mem (artinRepresentation_mem_normalClosure β hγ)
    (Subgroup.normalClosure_normal.conj_mem _ hβ (artinRepresentation n β (strand γ j'))) using 1
  simp only [map_mul, MulAut.mul_apply, map_inv (artinRepresentation n β), strand_mul]
  group

/-- Ways between two strands in the inverse of a braid. -/
theorem mem_normalClosure_inv {β : BraidGroup n} {j j' : Fin n} {x y : FreeGroup (Fin n)}
    (h : (artinRepresentation n β x)⁻¹ * (strand β j * y * (strand β j')⁻¹) ∈
      Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod}) :
    (artinRepresentation n β⁻¹ y)⁻¹ * (strand β⁻¹ (BraidGroup.toPerm n β j) * x *
      (strand β⁻¹ (BraidGroup.toPerm n β j'))⁻¹) ∈
        Subgroup.normalClosure {((List.finRange n).map FreeGroup.of).prod} := by
  have hs (j : Fin n) : strand β⁻¹ (BraidGroup.toPerm n β j) =
      (artinRepresentation n β⁻¹ (strand β j))⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← strand_mul, inv_mul_cancel, strand_one]
  have hx : artinRepresentation n β⁻¹ (artinRepresentation n β x) = x := by
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  convert Subgroup.normalClosure_normal.conj_mem _
    (inv_mem (artinRepresentation_mem_normalClosure β⁻¹ h))
    (artinRepresentation n β⁻¹ (strand β j'))⁻¹ using 1
  simp only [map_mul, map_inv (artinRepresentation n β⁻¹), hs, hx]
  group

end Loops

variable {marks : Bool → List ℕ} {around : ∀ b, Fin (marks b).length → List ℕ}
  {back : ∀ b, Fin (marks b).length → ℕ} {L : Fin 4 → Type u} {S : StratifiedComplex L 1}
  {X Y : Type v} {strand : ∀ b, Fin (marks b).length → X ⊕ Y}

/-- Nothing moves. -/
theorem isSymmetry_one : IsSymmetry around back S strand 1 1 0 := by
  refine ⟨fun q => ⟨rfl, rfl, by simp⟩, fun q q' m m' h => ?_⟩
  simp only [Equiv.Perm.one_apply, Pi.zero_apply, add_zero]
  refine ⟨h, ?_⟩
  rw [map_one, strand_one, strand_one, MulAut.one_apply]
  simp [mul_assoc]

/-- The **product of two symmetries** is a symmetry. -/
theorem IsSymmetry.mul {β β' : BraidGroup (size marks)} {π π' : Equiv.Perm (Puncture marks)}
    {r r' : Puncture marks → ℤ} (h : IsSymmetry around back S strand β π r)
    (h' : IsSymmetry around back S strand β' π' r') :
    IsSymmetry around back S strand (β * β') (π * π') fun q => r' q + r (π' q) := by
  refine ⟨fun q => ?_, fun q q' m m' hj => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.1 (π' q)
    obtain ⟨h₁', h₂', h₃'⟩ := h'.1 q
    refine ⟨h₁.trans h₁', h₂.trans h₂', ?_⟩
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h₃, h₃']
  · obtain ⟨hj', e'⟩ := h'.2 q q' m m' hj
    obtain ⟨hj'', e⟩ := h.2 _ _ _ _ hj'
    rw [(h'.1 q).2.2, (h'.1 q').2.2, mul_assoc (Published3.closedBraidLongitude.strand _ _)] at e
    rw [mul_assoc (Published3.closedBraidLongitude.strand _ _)] at e'
    simp only [Equiv.Perm.mul_apply, ← add_assoc]
    rw [mul_assoc (Published3.closedBraidLongitude.strand _ _)]
    exact ⟨hj'', mem_normalClosure_mul e' e⟩

/-- If the punctures are permuted and turned so that every piece of a wall is carried to one, then
every piece comes from one: up to full turns there are finitely many. -/
theorem isJoined_inv {π : Equiv.Perm (Puncture marks)} {r : Puncture marks → ℤ}
    (h : ∀ q q' m m', IsJoined around S q q' m m' →
      IsJoined around S (π q) (π q') (m + r q) (m' + r q')) {q q' : Puncture marks} {m m' : ℤ}
    (hj : IsJoined around S q q' m m') :
    IsJoined around S (π⁻¹ q) (π⁻¹ q') (m - r (π⁻¹ q)) (m' - r (π⁻¹ q')) := by
  let K : ℕ :=
    ∏ q : {q : Puncture marks // (around q.1 q.2).length ≠ 0}, (around q.1.1 q.1.2).length
  have : NeZero K := ⟨Finset.prod_ne_zero_iff.2 fun q _ => q.2⟩
  have hK (q : Puncture marks) (m : ℤ) :
      (around q.1 q.2)[(m % K % (around q.1 q.2).length).toNat]? =
        (around q.1 q.2)[(m % (around q.1 q.2).length).toNat]? := by
    by_cases h : (around q.1 q.2).length = 0
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    · rw [Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem
        (fun q : {q : Puncture marks // (around q.1 q.2).length ≠ 0} => (around q.1.1 q.1.2).length)
        (Finset.mem_univ ⟨q, h⟩)))]
  have hJ (q q' : Puncture marks) (m m' : ℤ) :
      IsJoined around S q q' ((m : ZMod K).cast) ((m' : ZMod K).cast) ↔
        IsJoined around S q q' m m' := by
    simp only [IsJoined, ZMod.coe_intCast, hK]
  let g : Equiv.Perm (Puncture marks × ZMod K) :=
    π.prodShear fun q => Equiv.addRight (r q : ZMod K)
  let s : Set ((Puncture marks × ZMod K) × (Puncture marks × ZMod K)) :=
    {x | IsJoined around S x.1.1 x.2.1 x.1.2.cast x.2.2.cast}
  have hs : Set.MapsTo (Equiv.prodCongr g g) s s := fun x hx => by
    have := h _ _ _ _ hx
    rw [← hJ] at this
    simpa [s, g] using this
  have := Equiv.Perm.perm_symm_mapsTo_of_mapsTo (Equiv.prodCongr g g) hs
    (show ((q, (m : ZMod K)), (q', (m' : ZMod K))) ∈ s from (hJ _ _ _ _).2 hj)
  rw [← hJ]
  simpa [s, g, sub_eq_add_neg] using this

/-- The **inverse of a symmetry** is a symmetry. -/
theorem IsSymmetry.inv {β : BraidGroup (size marks)} {π : Equiv.Perm (Puncture marks)}
    {r : Puncture marks → ℤ} (h : IsSymmetry around back S strand β π r) :
    IsSymmetry around back S strand β⁻¹ π⁻¹ fun q => -r (π⁻¹ q) := by
  have hπ (q : Puncture marks) : π (π⁻¹ q) = q := π.apply_symm_apply q
  have hp (q : Puncture marks) : BraidGroup.toPerm _ β (place (π⁻¹ q)) = place q := by
    rw [← (h.1 _).2.2, hπ]
  refine ⟨fun q => ?_, fun q q' m m' hj => ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := h.1 (π⁻¹ q)
    rw [hπ] at h₁ h₂
    refine ⟨h₁.symm, h₂.symm, ?_⟩
    rw [← hp q, map_inv]
    exact ((BraidGroup.toPerm _ β).symm_apply_apply _).symm
  · have hj' := isJoined_inv (fun q q' m m' hj => (h.2 q q' m m' hj).1) hj
    have e := (h.2 _ _ _ _ hj').2
    rw [hπ, hπ, sub_add_cancel, sub_add_cancel,
      mul_assoc (Published3.closedBraidLongitude.strand _ _)] at e
    have e' := mem_normalClosure_inv e
    rw [hp, hp, ← mul_assoc (Published3.closedBraidLongitude.strand _ _)] at e'
    exact ⟨hj', e'⟩

end DefectTQFT.RTDefect
