/-
Linear maps from additive functions on deep pure braids.
-/
import Canon.Lemmas.Braid.Magnus.LowerCentralGraded

/-!
# Additive functions on deep pure braids as linear maps of Drinfeld–Kohno elements

A function into a vector space on the term `a` of the lower central series of a pure braid group
that is additive and vanishes on the next term factors through the class in degree `a + 1` of the
Drinfeld–Kohno Lie algebra. So an identity of Lie elements gives the identity of the values of
such a function, and no identity of braids has to be checked.

## Main results

* `DeepBraid.exists_linearMap_infinitesimalClass`: the factorisation.
* `DeepBraid.sum_smul_eq_zero`: a linear relation between classes holds between the values.
-/

open scoped TensorProduct DirectSum commutatorElement

noncomputable section

namespace FiniteTypeFoundations.DeepBraid

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra Group Group.LowerCentralGraded Braid

attribute [local instance] Group.LowerCentralGraded.commGroupQuot

variable {F : Type*} [Field F] [CharZero F] {n : ℕ} {V : Type*} [AddCommGroup V] [Module F V]

omit [CharZero F] in
/-- The class in the graded Lie algebra of the lower central series of a product. -/
theorem gradedOf_mul {a : ℕ} {g h : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a)
    (hh : h ∈ pureLCS n a) : gradedOf F a (g * h) = gradedOf F a g + gradedOf F a h := by
  rw [gradedOf_of_mem hg, gradedOf_of_mem hh, gradedOf_of_mem (mul_mem hg hh), ← cls_mul]
  rfl

omit [CharZero F] in
/-- The class in the graded Lie algebra of the lower central series of a commutator with any
braid. -/
theorem gradedOf_commutator {a : ℕ} {g : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a)
    (h : ↥(PureBraidGroup n)) :
    gradedOf F (a + 1) ⁅g, h⁆ = ⁅gradedOf F a g, gradedOf F 0 h⁆ := by
  have hh : h ∈ pureLCS n 0 := Subgroup.mem_top h
  have hgh : ⁅g, h⁆ ∈ pureLCS n (a + 1) :=
    commutator_mem hg hh (by omega)
  rw [gradedOf_of_mem hgh, gradedOf_of_mem hg, gradedOf_of_mem hh]
  refine (cls_congr F (k := (a + 1).succPNat) (k' := a.succPNat + (0 : ℕ).succPNat)
    (g := ⟨⁅g, h⁆, hgh⟩) (g' := ⟨⁅g, h⁆, commutator_mem hg hh (natPred_add _ _).le⟩)
    (PNat.eq rfl) rfl).trans (bracketHom_cls F a.succPNat (0 : ℕ).succPNat ⟨g, hg⟩ ⟨h, hh⟩).symm

/-- A function on a term that is additive there sends inverses to negatives. -/
theorem apply_inv_eq_neg {a : ℕ} {W : Type*} [AddCommGroup W] (f : ↥(PureBraidGroup n) → W)
    (hmul : ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n a, f (g * h) = f g + f h)
    {g : ↥(PureBraidGroup n)} (hg : g ∈ pureLCS n a) : f g⁻¹ = -f g := by
  have h1 : f 1 = 0 := by
    simpa using hmul 1 (one_mem _) 1 (one_mem _)
  have h := hmul g⁻¹ (inv_mem hg) g hg
  rw [inv_mul_cancel, h1] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- The equivalence with the graded Lie algebra of the lower central series sends the class of a
braid in the Drinfeld–Kohno Lie algebra to its class in that algebra. -/
theorem exists_lieEquiv_gradedOf :
    ∃ e : DrinfeldKohnoLieAlgebra F n ≃ₗ⁅F⁆ LowerCentralGraded F ↥(PureBraidGroup n),
      ∀ a, ∀ g ∈ pureLCS n a, e (infinitesimalClass F a g) = gradedOf F a g := by
  obtain ⟨e, -, he⟩ := exists_lieEquiv_lowerCentralGradedAux F n
  -- the difference is additive on each term and vanishes on the generators and on commutators
  let d : ℕ → ↥(PureBraidGroup n) → LowerCentralGraded F ↥(PureBraidGroup n) :=
    fun a g => e (infinitesimalClass F a g) - gradedOf F a g
  have hd : ∀ a, ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n a, d a (g * h) = d a g + d a h := by
    intro a g hg h hh
    simp only [d]
    rw [infinitesimalClass_mul hg hh, map_add, gradedOf_mul hg hh]
    abel
  have hd1 : ∀ a, d a 1 = 0 := fun a => by
    simpa using hd a 1 (one_mem _) 1 (one_mem _)
  have hzero : ∀ g, d 0 g = 0 := fun g => by
    have hg : g ∈ Subgroup.closure {x | ∃ s t : Fin n, s < t ∧ x = pureA s t} := by
      rw [closure_pureA]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨s, t, hst, rfl⟩ := hx
      simp only [d]
      rw [infinitesimalClass_pureA hst.ne, he s t hst.ne, gradedOf_of_mem (Subgroup.mem_top _)]
      exact sub_self _
    | one => exact hd1 0
    | mul x y _ _ hx hy =>
      rw [hd 0 x (Subgroup.mem_top x) y (Subgroup.mem_top y), hx, hy, add_zero]
    | inv x _ hx => rw [apply_inv_eq_neg (d 0) (hd 0) (Subgroup.mem_top x), hx, neg_zero]
  have hkey : ∀ a, ∀ g ∈ pureLCS n a, d a g = 0 := by
    intro a
    induction a with
    | zero => exact fun g _ => hzero g
    | succ a ih =>
      intro g hg
      let P : Subgroup ↥(PureBraidGroup n) :=
        { carrier := {g | g ∈ pureLCS n (a + 1) ∧ d (a + 1) g = 0}
          one_mem' := ⟨one_mem _, hd1 _⟩
          mul_mem' := fun {x y} hx hy =>
            ⟨mul_mem hx.1 hy.1, by rw [hd _ x hx.1 y hy.1, hx.2, hy.2, add_zero]⟩
          inv_mem' := fun {x} hx =>
            ⟨inv_mem hx.1, by rw [apply_inv_eq_neg (d _) (hd _) hx.1, hx.2, neg_zero]⟩ }
      suffices h : pureLCS n (a + 1) ≤ P from (h hg).2
      rw [pureLCS, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
      intro x hx y _
      have hxy : ⁅x, y⁆ ∈ pureLCS n (a + 1) :=
        Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
      have h0 : d 0 y = 0 := hzero y
      refine ⟨hxy, ?_⟩
      simp only [d, sub_eq_zero] at ih h0 ⊢
      rw [infinitesimalClass_commutator (b := 0) hx (Subgroup.mem_top y) hxy, LieEquiv.map_lie,
        ih x hx, h0, gradedOf_commutator hx]
  exact ⟨e, fun a g hg => sub_eq_zero.mp (hkey a g hg)⟩

/-- An additive function on the term `a` that vanishes on the next term factors through the class
in the Drinfeld–Kohno Lie algebra. -/
theorem exists_linearMap_infinitesimalClass {a : ℕ} (f : ↥(PureBraidGroup n) → V)
    (hmul : ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n a, f (g * h) = f g + f h)
    (hnext : ∀ g ∈ pureLCS n (a + 1), f g = 0) :
    ∃ φ : DrinfeldKohnoLieAlgebra F n →ₗ[F] V,
      ∀ g ∈ pureLCS n a, φ (infinitesimalClass F a g) = f g := by
  classical
  let hom : Quot ↥(PureBraidGroup n) a.succPNat →* Multiplicative V :=
    QuotientGroup.lift (nextTerm ↥(PureBraidGroup n) a.succPNat)
      (MonoidHom.mk' (fun g : term ↥(PureBraidGroup n) a.succPNat =>
          Multiplicative.ofAdd (f (g : ↥(PureBraidGroup n))))
        fun g h => congrArg Multiplicative.ofAdd (hmul _ g.2 _ h.2))
      fun g hg => congrArg Multiplicative.ofAdd
        (hnext _ (by simpa [Subgroup.mem_subgroupOf] using hg))
  let piece : Piece ↥(PureBraidGroup n) a.succPNat →ₗ[ℤ] V :=
    (MonoidHom.toAdditiveLeft hom).toIntLinearMap
  let θ : LowerCentralGraded F ↥(PureBraidGroup n) →ₗ[F] V :=
    DirectSum.toModule F ℕ+ _ fun k =>
      if hk : k = a.succPNat then hk ▸ LinearMap.liftBaseChange F piece else 0
  obtain ⟨e, he⟩ := exists_lieEquiv_gradedOf (F := F) (n := n)
  refine ⟨θ.comp e.toLieHom.toLinearMap, fun g hg => ?_⟩
  change θ (e (infinitesimalClass F a g)) = f g
  rw [he a g hg, gradedOf_of_mem hg, cls, incl]
  erw [DirectSum.toModule_lof]
  rw [dif_pos rfl]
  change LinearMap.liftBaseChange F piece _ = f g
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  rfl

/-- A linear relation between classes of braids of the term `a` holds between the values of an
additive function that vanishes on the next term. -/
theorem sum_smul_eq_zero {a : ℕ} (f : ↥(PureBraidGroup n) → V)
    (hmul : ∀ g ∈ pureLCS n a, ∀ h ∈ pureLCS n a, f (g * h) = f g + f h)
    (hnext : ∀ g ∈ pureLCS n (a + 1), f g = 0) {ι : Type*} (s : Finset ι) (r : ι → F)
    (g : ι → ↥(PureBraidGroup n)) (hg : ∀ i ∈ s, g i ∈ pureLCS n a)
    (h : ∑ i ∈ s, r i • infinitesimalClass F a (g i) = 0) :
    ∑ i ∈ s, r i • f (g i) = 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearMap_infinitesimalClass (F := F) f hmul hnext
  calc ∑ i ∈ s, r i • f (g i) = φ (∑ i ∈ s, r i • infinitesimalClass F a (g i)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i hi => by rw [map_smul, hφ _ (hg i hi)]
    _ = 0 := by rw [h, map_zero]

end FiniteTypeFoundations.DeepBraid
