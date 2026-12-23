import Canon.RepresentationTheory.Lie.RegularFunctions

/-!
# Finite groups as affine groups

All functions on a finite group are regular, and its Lie algebra is zero.
-/

noncomputable section

open HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

/-- The finite group `K` as an affine group: all functions are regular. -/
def ofFinite (k K : Type*) [Field k] [Group K] [Finite K] : RegularFunctions k K where
  toSubalgebra := ⊤
  exists_mul f _ := by
    classical
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin K
    refine ⟨n, fun i ↦ ⟨Pi.single (e.symm i) 1, Algebra.mem_top⟩,
      fun i ↦ ⟨fun y ↦ f (e.symm i * y), Algebra.mem_top⟩, fun x y ↦ ?_⟩
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro i _ hi
      have hx : x ≠ e.symm i := fun h ↦ hi (by rw [h, e.apply_symm_apply])
      simp [hx]
    · simp
  inv_mem _ _ := Algebra.mem_top
  separates x y h := by
    classical
    by_contra hxy
    have := h (Pi.single x 1) Algebra.mem_top
    simp [hxy] at this

variable {k K : Type*} [Field k] [Group K] [Finite K] (S : RegularFunctions k K)

/-- On a finite group all functions are regular, because the regular functions separate the
elements. -/
theorem toSubalgebra_eq_top : S.toSubalgebra = ⊤ := by
  classical
  have := Fintype.ofFinite K
  have hsingle (x : K) : Pi.single x 1 ∈ S.toSubalgebra := by
    have h (y : K) (hy : y ≠ x) : ∃ f ∈ S.toSubalgebra, f x = 1 ∧ f y = 0 := by
      by_contra! hf
      refine hy (S.separates y x fun f hfS ↦ ?_)
      by_contra hxy
      have hne : f x - f y ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      refine hf ((f x - f y)⁻¹ • (f - algebraMap k (K → k) (f y)))
        (S.toSubalgebra.smul_mem (sub_mem hfS (S.toSubalgebra.algebraMap_mem _)) _) ?_ ?_
      · simp [hne]
      · simp
    choose! f hfS hfx hfy using h
    have hprod : Pi.single x 1 = ∏ y ∈ Finset.univ.erase x, f y := funext fun y ↦ by
      rw [Finset.prod_apply]
      obtain rfl | hy := eq_or_ne y x
      · rw [Pi.single_eq_same, Finset.prod_eq_one fun z hz ↦ hfx z (Finset.ne_of_mem_erase hz)]
      · rw [Pi.single_eq_of_ne hy]
        exact (Finset.prod_eq_zero (f := fun z ↦ f z y)
          (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩) (hfy y hy)).symm
    rw [hprod]
    exact prod_mem fun y hy ↦ hfS y (Finset.ne_of_mem_erase hy)
  refine eq_top_iff.2 fun f _ ↦ ?_
  rw [show f = ∑ x, f x • Pi.single x 1 from funext fun y ↦ by
    simp [Finset.sum_apply, Pi.single_apply]]
  exact sum_mem fun x _ ↦ S.toSubalgebra.smul_mem (hsingle x) _

/-- Every function on a finite group is regular. -/
theorem exists_eval_eq (f : K → k) : ∃ g : S.Ring, ∀ x, S.eval x g = f x :=
  ⟨⟨f, S.toSubalgebra_eq_top ▸ Algebra.mem_top⟩, fun _ ↦ rfl⟩

/-- The Lie algebra of a finite group is zero. -/
instance : Subsingleton (PointDerivation k S.Ring) := by
  classical
  refine subsingleton_of_forall_eq 0 fun ξ ↦ PointDerivation.ext fun f ↦ ?_
  obtain ⟨e, he⟩ := S.exists_eval_eq (Pi.single (1 : K) 1)
  have he1 : Coalgebra.counit (R := k) e = 1 := (he 1).trans (Pi.single_eq_same _ _)
  have hee : e * e = e := Ring.ext fun x ↦ by
    obtain rfl | hx := eq_or_ne x 1
    · simp [he]
    · simp [he, hx]
  have hfe : f * e = Coalgebra.counit (R := k) f • e := Ring.ext fun x ↦ by
    obtain rfl | hx := eq_or_ne x 1
    · simp [he, counit_eq]
    · simp [he, hx]
  have h0 := PointDerivation.toForm_mul ξ e e
  rw [hee, he1, one_mul, mul_one, left_eq_add] at h0
  have h1 := PointDerivation.toForm_mul ξ f e
  rw [hfe, map_smul, h0, smul_zero, mul_zero, he1, mul_one, zero_add] at h1
  rw [← h1, map_zero, LinearMap.zero_apply]

end ComplementaryLemmas.RegularFunctions
