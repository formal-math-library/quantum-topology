/-
Families of disks form a basis of the morphisms of Wehrli's category.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.DiscBasisValues
import Canon.Lemmas.Checks.DoubleDots

/-!
# A basis of the morphisms of Wehrli's category

The morphisms from `O` to `O'` in `KhovanovB.Wehrli.CobEll k` have a basis over the field with two
elements: the families of disks, one for each circle of the closed curve made of `O`, `O'` and the
vertical lines, each disk with at most one dot, beside some spheres with three dots.

## Main definitions and results

* `ComparisonTheorems.WehrliEmbedded.diskMor`: these morphisms.
* `ComparisonTheorems.WehrliEmbedded.linearIndependent_diskMor`: they are linearly independent.
* `ComparisonTheorems.WehrliEmbedded.span_diskMor`: they span the morphisms.
* `ComparisonTheorems.WehrliEmbedded.diskBasis`: the basis.
-/

open CategoryTheory BarNatan KhovanovB.Wehrli Finset Polynomial

namespace ComparisonTheorems.WehrliEmbedded

variable {k : ℕ} {O O' : Smoothing k}

/-- The class of a family of disks with at most one dot each, beside `n` spheres with three dots. -/
noncomputable def diskMor (p : {C : DottedCobordism O O' // C.IsDisks} × ℕ) :
    CobEll.of O ⟶ CobEll.of O' :=
  CobEll.homMk (p.1.1.withClosed (Multiset.replicate p.2 (0, 3)))

/-- **Families of disks are linearly independent**, also beside spheres with three dots. -/
theorem linearIndependent_diskMor :
    LinearIndependent (ZMod 2) (diskMor (O := O) (O' := O')) := by
  choose φ hφ using fun C : DottedCobordism O O' =>
    (isLocal_capValue (O := O) (O' := O') (X : (ZMod 2)[X]) (markers C)).exists_linearMap
  refine linearIndependent_iff'.2 fun s g h p hp => ?_
  have key : ∀ q, (φ p.1.1 (diskMor q)).coeff p.2 = if q = p then 1 else 0 := fun q => by
    rw [diskMor, hφ, capValue_disks X q.1.2 p.1.2]
    by_cases h1 : q.1.1 = p.1.1
    · rw [if_pos h1, coeff_X_pow]
      exact if_congr ⟨fun h2 => Prod.ext (Subtype.ext h1) h2.symm, fun h2 => h2 ▸ rfl⟩ rfl rfl
    · rw [if_neg h1, coeff_zero, if_neg fun h2 => h1 (congrArg (fun r => r.1.1) h2)]
  have h1 := congrArg (fun x => (φ p.1.1 x).coeff p.2) h
  simpa only [map_sum, map_smul, map_zero, finsetSum_coeff, coeff_smul, coeff_zero, key,
    smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos hp] using h1

/-! ### Spanning -/

/-- A sphere with three dots may be added to all morphisms. -/
theorem exists_addThree (O O' : Smoothing k) :
    ∃ τ : (CobEll.of O ⟶ CobEll.of O') →ₗ[ZMod 2] (CobEll.of O ⟶ CobEll.of O'),
      ∀ C, τ (CobEll.homMk C) = CobEll.homMk (C.addClosed 0 3) :=
  IsLocal.exists_linearMap
    { sphere := fun C hC => CobEll.homMk_eq_zero_of_sphere _ (Multiset.mem_cons_of_mem hC)
      dot := fun C => by
        rw [Checks.DoubleDots.addClosed_comm, CobEll.homMk_addClosed_zero_one]
      neck := fun D => by
        rw [← DottedCobordism.neck_comp, ← DottedCobordism.caps_comp, ← DottedCobordism.caps_comp,
          ← comp_addClosed, ← comp_addClosed, ← comp_addClosed, DottedCobordism.neck_comp,
          DottedCobordism.caps_comp, DottedCobordism.caps_comp, CobEll.homMk_neckOff] }

/-- The double dot relation on a component without boundary. -/
theorem homMk_addClosed_add_two (C : DottedCobordism O O') (g d : ℕ) :
    CobEll.homMk (C.addClosed g (d + 2)) = CobEll.homMk ((C.addClosed g d).addClosed 0 3) := by
  have hE : (DottedCobordism.caps O ![1, 0]).comp (C.withNeck 0 0) = C.addClosed 0 1 := by
    rw [DottedCobordism.caps_comp, DottedCobordism.capOff_withNeck]
    rfl
  have h := congrArg (CobEll.homMk (DottedCobordism.caps O ![1, 0]) ≫ ·)
    (Checks.DoubleDots.homMk_addClosed_add_two (C.withNeck 0 0) d g (Cobordism.newPort O O' 0))
  simp only [CobEll.homMk_comp, comp_addClosed, hE] at h
  rwa [Checks.DoubleDots.addClosed_comm C 1 0 g (d + 2), Checks.DoubleDots.addClosed_comm C 1 0 g d,
    Checks.DoubleDots.addClosed_comm (C.addClosed g d) 1 0 0 3, CobEll.homMk_addClosed_zero_one,
    CobEll.homMk_addClosed_zero_one] at h

/-- **Families of disks with at most one dot each, beside spheres with three dots, span the
morphisms.** -/
theorem span_diskMor : Submodule.span (ZMod 2) (Set.range (diskMor (O := O) (O' := O'))) = ⊤ := by
  obtain ⟨τ, hτ⟩ := exists_addThree O O'
  set V := Submodule.span (ZMod 2) (Set.range (diskMor (O := O) (O' := O')))
  have hV : ∀ f ∈ V, τ f ∈ V := fun f hf => by
    refine (Submodule.map_le_iff_le_comap.1 ?_ : V ≤ V.comap τ) hf
    rw [Submodule.map_span_le]
    rintro _ ⟨p, rfl⟩
    exact Submodule.subset_span ⟨(p.1, p.2 + 1),
      (hτ (p.1.1.withClosed (Multiset.replicate p.2 (0, 3)))).symm⟩
  have hclosed : ∀ (C : DottedCobordism O O') (g d : ℕ), CobEll.homMk C ∈ V →
      CobEll.homMk (C.addClosed g d) ∈ V := fun C g d hC => by
    rcases g with - | g
    · induction d using Nat.twoStepInduction with
      | zero =>
        rw [CobEll.homMk_eq_zero_of_sphere _ (Multiset.mem_cons_self _ _)]
        exact zero_mem _
      | one => rwa [CobEll.homMk_addClosed_zero_one]
      | more d ih _ =>
        rw [homMk_addClosed_add_two, ← hτ]
        exact hV _ ih
    · rw [CobEll.homMk_addClosed_succ]
      exact zero_mem _
  have hdisks : ∀ (n : ℕ) (C : DottedCobordism O O'), (∀ y, C.IsDiskAt y) → C.closed = 0 →
      ∑ y, C.dots y = n → CobEll.homMk C ∈ V := fun n => by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro C hC hcl hn
      by_cases h1 : ∀ y, C.dots y ≤ 1
      · exact Submodule.subset_span ⟨(⟨C, hcl, fun y => ⟨hC y, h1 y⟩⟩, 0), congrArg CobEll.homMk
          (DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun _ => rfl) hcl.symm)⟩
      · obtain ⟨x, hx⟩ := not_forall.1 h1
        let C' : DottedCobordism O O' :=
          { C with
            dots := fun y => C.dots y - if C.rel.r x y then 2 else 0
            dots_congr := fun y z h => by
              have hiff : C.rel.r x y ↔ C.rel.r x z :=
                ⟨fun h' => C.rel.trans h' h, fun h' => C.rel.trans h' (C.rel.symm h)⟩
              rw [C.dots_congr y z h, if_congr hiff rfl rfl] }
        have hCC' : C = Checks.DoubleDots.addDots C' x 2 :=
          DottedCobordism.ext' (fun _ _ => Iff.rfl) (fun _ => rfl) (fun y => by
            change C.dots y =
              C.dots y - (if C.rel.r x y then 2 else 0) + if C.rel.r x y then 2 else 0
            split_ifs with h
            · have := C.dots_congr x y h
              omega
            · rfl) rfl
        rw [hCC', Checks.DoubleDots.homMk_addDots_two, ← hτ]
        refine hV _ (ih _ (hn ▸ sum_lt_sum (fun y _ => Nat.sub_le _ _) ⟨x, mem_univ x, ?_⟩) C' hC
          hcl rfl)
        change C.dots x - (if C.rel.r x x then 2 else 0) < C.dots x
        rw [if_pos (C.rel.refl x)]
        omega
  refine top_unique fun f _ => Submodule.span_le.2 ?_ (CobEll.mem_span_disks f)
  rintro _ ⟨C, hC, rfl⟩
  have h : ∀ s : Multiset (ℕ × ℕ), CobEll.homMk (C.withClosed s) ∈ V := fun s => by
    induction s using Multiset.induction with
    | empty => exact hdisks _ (C.withClosed 0) hC rfl rfl
    | cons c s ih => exact hclosed _ c.1 c.2 ih
  exact h C.closed

/-- **The basis of the morphisms of Wehrli's category**: the families of disks with at most one dot
each, beside spheres with three dots. -/
noncomputable def diskBasis (O O' : Smoothing k) :
    Module.Basis ({C : DottedCobordism O O' // C.IsDisks} × ℕ) (ZMod 2)
      (CobEll.of O ⟶ CobEll.of O') :=
  Module.Basis.mk linearIndependent_diskMor span_diskMor.ge

/-- The members of the basis. -/
theorem diskBasis_apply (p : {C : DottedCobordism O O' // C.IsDisks} × ℕ) :
    diskBasis O O' p = diskMor p :=
  Module.Basis.mk_apply _ _ p

end ComparisonTheorems.WehrliEmbedded
