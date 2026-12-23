import Canon.Lemmas.DerivedGeometry.DGModule.ShiftClasses

/-!
# The cone of multiplication by an element of degree zero

On the cone of a multiplication by an element of degree zero, the same multiplication is null
homotopic: the homotopy sends a generator of the target to that of the source.

## Main results

* `DerivedGeometry.SemifreeModule.homClass_cone_scalar_eq_zero`.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SemifreeModule

open DGModule (homClass homCycleOfHom homCycles homD_one_mem_homCycles)

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {M : SemifreeModule A}

/-- A map multiplying the generators of the cone of a multiplication by the same element is null
homotopic. -/
theorem homClass_cone_scalar_eq_zero {a : A.carrier} (ha : a ∈ A.deg 0)
    {f : M.toDGModule ⟶ M.toDGModule} (hf : ∀ i, genValue f i = Finsupp.single i a)
    (g : (cone f).toDGModule ⟶ (cone f).toDGModule)
    (hg : ∀ p, g.toLinearMap ((cone f).gen p).val = a • ((cone f).gen p).val) :
    homClass (homCycleOfHom g) = 0 := by
  let K := cone f
  let v : M.basis ⊕ M.basis → K.toDGModule.carrier :=
    Sum.elim (fun j => (K.gen (Sum.inr j : M.basis ⊕ M.basis)).val) fun _ => 0
  have hH := gradedExtend_mem (M := K) (N := K.toDGModule) (n := (1 : ℤ)) (v := v) (by
    rintro (j | j)
    exacts [K.gen_mem (Sum.inr j : M.basis ⊕ M.basis), zero_mem _])
  refine (DGModule.homClass_eq_zero_iff _).2 ⟨_, hH, AddMonoidHom.ext fun x =>
    apply_eq_of_support (homD_one_mem_homCycles hH).1 (homCycleOfHom _).2.1 x fun b _ => ?_⟩
  let H := fun y : M.basis ⊕ M.basis →₀ A.carrier =>
    Finsupp.linearCombination A.carrier v (y.mapRange (Twist.twistPow A 1) (map_zero _))
  have htw : ∀ y : M.basis →₀ A.carrier, y.mapRange (Twist.twistPow A 1) (map_zero _) =
      y.mapRange (Twist.twist A) (map_zero _) := fun y =>
    Finsupp.ext fun j => (Twist.twist_eq_twistPow (y j)).symm
  have hl : ∀ y : M.basis →₀ A.carrier,
      H (Finsupp.mapDomain Sum.inl y) = coneShift (N := M) y := fun y => by
    show Finsupp.linearCombination A.carrier v _ = _
    rw [← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _),
      Finsupp.linearCombination_mapDomain, htw]
    exact extend_gen_comp (M := M) (M' := K) Sum.inr _
  have hr : ∀ y : M.basis →₀ A.carrier, H (coneShift (N := M) y) = 0 := fun y => by
    show Finsupp.linearCombination A.carrier v
      (Finsupp.mapRange _ (map_zero _) (Finsupp.mapDomain Sum.inr _)) = 0
    rw [← Finsupp.mapDomain_mapRange _ _ _ (map_zero _) (map_add _),
      Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun _ _ => smul_zero _
  show K.toDGModule.d (K.gradedExtend K.toDGModule 1 v (K.gen b).val) -
    (((1 : ℤ).negOnePow : ℤˣ) : ℤ) •
      K.gradedExtend K.toDGModule 1 v (K.toDGModule.d (K.gen b).val) = g.toLinearMap (K.gen b).val
  rw [show K.gradedExtend K.toDGModule 1 v (K.gen b).val = v b from gradedExtend_gen (M := K) v b,
    K.d_gen, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_smul, one_smul, sub_neg_eq_add,
    hg]
  rcases b with j | j
  · show K.toDGModule.d (K.gen (Sum.inr j : M.basis ⊕ M.basis)).val +
      H (Finsupp.mapDomain Sum.inl (M.differential j)) = _
    rw [show K.toDGModule.d (K.gen (Sum.inr j : M.basis ⊕ M.basis)).val = _ from
      K.d_gen (Sum.inr j : M.basis ⊕ M.basis), hl]
    refine (sub_add_cancel _ _).trans ?_
    rw [hf]
    exact Finsupp.mapDomain_single.trans (Finsupp.smul_single_one (Sum.inl j : M.basis ⊕ M.basis) a).symm
  · show K.toDGModule.d 0 + H (Finsupp.mapDomain Sum.inl (genValue f j) -
      coneShift (M.differential j)) = _
    have hsub : ∀ y z, H (y - z) = H y - H z := map_sub
      ((Finsupp.linearCombination A.carrier v).toAddMonoidHom.comp
        (Finsupp.mapRange.addMonoidHom (Twist.twistPow A 1)))
    rw [map_zero, zero_add, hsub, hl, hr]
    refine (sub_zero (coneShift (N := M) (genValue f j))).trans ?_
    rw [hf, coneShift_single, Twist.twist_eq_twistPow, Twist.twistPow_apply 1 ha, mul_zero,
      Int.negOnePow_zero, Units.val_one, one_smul]
    exact (Finsupp.smul_single_one (Sum.inr j : M.basis ⊕ M.basis) a).symm

end DerivedGeometry.SemifreeModule

end
