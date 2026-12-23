import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Cochains

/-!
# The cohomology of a pair vanishes in positive degrees

If a weak Hopf algebra has a normalized Haar functional, then integration over the last factor is a
homotopy that contracts the co-Hochschild complex of every pair in positive degrees.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {R A : Type*} [CommRing R] [Ring A] [WeakHopfAlgebra R A] {B : Subalgebra R A}
  {φ : A →ₗ[R] R}

/-- Integration over the last factor of a cochain gives a cochain. -/
theorem IsHaar.integrate_mem (hφ : IsHaar φ) (hB : IsCoclosed B) {n : ℕ}
    {f : tensorPow R A (n + 1)} (hf : f ∈ coHochschildCochains R A B (n + 2)) :
    (integrate (tensorPow R A n) φ f : tensorPow R A n) ∈ coHochschildCochains R A B (n + 1) := by
  have h := (mem_coHochschildCochains_succ hB).mp hf
  exact (mem_coHochschildCochains_succ hB).mpr
    ⟨integrate_mul_one (iteratedComul_mul n) h.1,
      fun b hb => hφ.integrate_comm (iteratedComul_mul n) hB h.1 h.2 hb⟩

theorem IsHaar.integrate_coface (hφ : IsHaar φ) {n j : ℕ} (hj : j ≤ n + 2)
    {f : tensorPow R A (n + 1)} (hf : f * iteratedComul R A (n + 1) 1 = f) :
    (integrate (tensorPow R A (n + 1)) φ
      (coface R A (n + 1) j f * iteratedComul R A (n + 2) 1) : tensorPow R A (n + 1)) =
      coface R A n j (integrate (tensorPow R A n) φ f) * iteratedComul R A (n + 1) 1 := by
  obtain hj | rfl := Nat.le_or_eq_of_le_succ hj
  · rw [coface_succ_of_le hj]
    exact integrate_rTensor_mul (coface_mul n j) (iteratedComul_mul (n + 1))
      (fun y hy => coface_iteratedComul_mul hj hy) hf
  · have h1 : coface R A (n + 1) (n + 2) f * iteratedComul R A (n + 2) 1 =
        coface R A (n + 1) (n + 2) f := by
      rw [← coface_iteratedComul (by omega) le_rfl, ← coface_mul, hf]
    rw [h1, coface_last, coface_succ_last]
    exact hφ.integrate_comulLast (iteratedComul_mul n) hf

/-- The homotopy: integration over the last factor commutes with the differential up to the
identity. -/
theorem IsHaar.integrate_differential (hφ : IsHaar φ) (hB : IsCoclosed B) {n : ℕ}
    {f : tensorPow R A (n + 1)} (hf : f ∈ coHochschildCochains R A B (n + 2)) :
    (integrate (tensorPow R A (n + 1)) φ (coHochschildDifferential R A (n + 2) f) :
      tensorPow R A (n + 1)) = coHochschildDifferential R A (n + 1)
        (integrate (tensorPow R A n) φ f) + (-1 : R) ^ (n + 3) • f := by
  have h := (mem_coHochschildCochains_succ hB).mp hf
  have h' := (mem_coHochschildCochains_succ hB).mp (hφ.integrate_mem hB hf)
  have h1 : (integrate (tensorPow R A (n + 1)) φ (coface R A (n + 1) (n + 3) f *
      iteratedComul R A (n + 2) 1) : tensorPow R A (n + 1)) = f := by
    rw [coface_last]
    exact (hφ.integrate_tmul_one _ f).trans h.1
  rw [coHochschildDifferential_succ hB h.2, coHochschildDifferential_succ hB h'.2,
    Finset.sum_range_succ, map_add, map_smul, map_sum]
  refine congrArg₂ _ (Finset.sum_congr rfl fun j hj => ?_) (congrArg _ h1)
  rw [map_smul]
  exact congrArg _ (hφ.integrate_coface (by simpa [Nat.lt_succ_iff] using hj) h.1)

/-- A cocycle of degree two or more is a coboundary. -/
theorem IsHaar.coHochschildCocycles_le_succ (hφ : IsHaar φ) (hB : IsCoclosed B) (n : ℕ) :
    coHochschildCocycles R B (n + 2) ≤ coHochschildCoboundaries R B (n + 2) := by
  rintro f ⟨hf, hd⟩
  have h := hφ.integrate_differential hB hf
  have hd' : coHochschildDifferential R A (n + 2) f = 0 := hd
  have h0 : (integrate (tensorPow R A (n + 1)) φ (coHochschildDifferential R A (n + 2) f) :
      tensorPow R A (n + 1)) = 0 := by
    rw [hd']
    exact map_zero _
  rw [h0] at h
  refine ⟨⟨(-1 : R) ^ n • integrate (tensorPow R A n) φ f,
    Submodule.smul_mem _ _ (hφ.integrate_mem hB hf)⟩, ?_⟩
  have h1 := congrArg (fun x => (-1 : R) ^ n • x) h
  simp only [smul_zero, smul_add, smul_smul] at h1
  have h2 : (-1 : R) ^ n * (-1) ^ (n + 3) = -1 := by
    rw [← pow_add, show n + (n + 3) = 2 * (n + 1) + 1 by ring, pow_succ, pow_mul]
    simp
  rw [h2, neg_one_smul, ← sub_eq_add_neg] at h1
  refine Eq.trans ?_ (sub_eq_zero.mp h1.symm)
  exact map_smul (coHochschildDifferential R A (n + 1)) _ _

/-- A cocycle of degree one is `z - S(z)` for an element `z` of the target base that commutes with
the pair. -/
theorem IsHaar.coHochschildCocycles_le_one (hφ : IsHaar φ) (hB : IsCoclosed B) :
    coHochschildCocycles R B 1 ≤ coHochschildCoboundaries R B 1 := by
  rintro (f : A) ⟨hf, hd⟩
  have h := (mem_coHochschildCochains_succ (n := 0) hB).mp hf
  have hd' : coHochschildDifferential R A 1 f = 0 := hd
  have hc : ∀ b ∈ B, b * f = f * b := h.2
  let u : A := rightSlice φ (comul f)
  have hu : u ∈ LinearMap.range (targetCounitalMap R A) := hφ.mem_target f
  have hE : extend (LinearMap.id : A →ₗ[R] A) = comul := by
    rw [extend, LinearMap.rTensor_id, LinearMap.id_comp]
  have huc : ∀ b ∈ B, b * u = u * b := fun b hb => by
    refine hφ.integrate_comm (D := LinearMap.id) (f := comul f) (fun _ _ => rfl) hB ?_ ?_ hb
    · rw [hE, comul_mul_comul_one]
    · intro c hc'
      rw [hE, ← comul_mul, ← comul_mul, hc c hc']
  have hfu : f = u - antipode R u := by
    have h3 : (0 : A ⊗[R] A) = (1 ⊗ₜ[R] f) * comul 1 - comul f + (f ⊗ₜ[R] 1) * comul 1 :=
      hd'.symm.trans (coHochschildDifferential_one hB hc)
    have h4 := congrArg (rightSlice φ) h3
    have h5 : rightSlice φ ((f ⊗ₜ[R] 1) * comul (R := R) (1 : A)) = f := by
      have h6 := hφ.integrate_tmul_one (T := A) LinearMap.id f
      rw [hE] at h6
      exact h6.trans (mul_one f)
    rw [map_zero, map_add, map_sub, hφ.rightSlice_mul, h5] at h4
    rw [← sub_eq_zero, h4]
    abel
  refine ⟨⟨u, hu, fun b hb => huc b hb⟩, hfu.symm⟩

theorem IsHaar.coHochschildCocycles_le (hφ : IsHaar φ) (hB : IsCoclosed B) {n : ℕ} (hn : n ≠ 0) :
    coHochschildCocycles R B n ≤ coHochschildCoboundaries R B n := by
  match n, hn with
  | 1, _ => exact hφ.coHochschildCocycles_le_one hB
  | n + 2, _ => exact hφ.coHochschildCocycles_le_succ hB n

/-- The cohomology of a pair vanishes in every positive degree as soon as the weak Hopf algebra has
a normalized Haar functional. -/
theorem IsHaar.subsingleton_coHochschildCohomology (hφ : IsHaar φ) (hB : IsCoclosed B) {n : ℕ}
    (hn : n ≠ 0) : Subsingleton (CoHochschildCohomology R B n) := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.comap_subtype_eq_top]
  exact hφ.coHochschildCocycles_le hB hn

end ComplementaryLemmas.WeakHopf
