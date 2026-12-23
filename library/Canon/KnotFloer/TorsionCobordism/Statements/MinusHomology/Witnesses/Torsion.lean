/-
Torsion in the cokernel of a homogeneous endomorphism over a polynomial ring.
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Torsion over a polynomial ring

Let `d` be an endomorphism of a free module over `F[v]` with a finite basis, and suppose that it is
homogeneous for integral degrees of the basis, the variable `v` having degree one.  Then some power
of `v` kills the torsion of the cokernel of `d`: up to powers of `v` the matrix of `d` is constant.

## Main results

* `MixedLemmas.KnotFloer.exists_pow_smul_mem_range`
-/

open MvPolynomial

noncomputable section

namespace MixedLemmas.KnotFloer

variable {F G : Type*} [Field F]

/-- An endomorphism of a vector space has a generalised inverse. -/
theorem exists_comp_comp_eq {V : Type*} [AddCommGroup V] [Module F V] (f : V →ₗ[F] V) :
    ∃ g : V →ₗ[F] V, ∀ x, f (g (f x)) = f x := by
  obtain ⟨g, hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨g', rfl⟩ := g.exists_extend
  exact ⟨g', fun x => congrArg Subtype.val (LinearMap.congr_fun hg ⟨f x, x, rfl⟩)⟩

/-- The extension of an endomorphism of the vector space on `G` to the free module on `G` over the
polynomial ring. -/
def extend (f : (G →₀ F) →ₗ[F] (G →₀ F)) :
    (G →₀ MvPolynomial (Fin 1) F) →ₗ[MvPolynomial (Fin 1) F] (G →₀ MvPolynomial (Fin 1) F) :=
  Finsupp.linearCombination _ fun x => (f (Finsupp.single x 1)).mapRange C C_0

/-- The extension on constant vectors. -/
theorem extend_mapRange (f : (G →₀ F) →ₗ[F] (G →₀ F)) (u : G →₀ F) :
    extend f (u.mapRange C C_0) = (f u).mapRange C C_0 := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [Finsupp.mapRange_add fun _ _ => C_add, map_add, hu, hv, map_add,
      Finsupp.mapRange_add fun _ _ => C_add]
  | single x r =>
    have h : f (Finsupp.single x r) = r • f (Finsupp.single x 1) := by
      rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finsupp.mapRange_single, extend, Finsupp.linearCombination_single, h]
    ext1 y
    simp

/-- The extension on the basis. -/
theorem extend_single (f : (G →₀ F) →ₗ[F] (G →₀ F)) (x : G) :
    extend f (Finsupp.single x 1) = (f (Finsupp.single x 1)).mapRange C C_0 := by
  rw [extend, Finsupp.linearCombination_single, one_smul]

/-- The endomorphism that multiplies the basis element `x` by the power `e x` of the variable. -/
def scale (F : Type*) [Field F] (e : G → ℤ) :
    (G →₀ MvPolynomial (Fin 1) F) →ₗ[MvPolynomial (Fin 1) F] (G →₀ MvPolynomial (Fin 1) F) :=
  Finsupp.linearCombination _ fun x => Finsupp.single x (X 0 ^ (e x).toNat)

/-- The values of a scaled vector. -/
theorem scale_apply (e : G → ℤ) (c : G →₀ MvPolynomial (Fin 1) F) (y : G) :
    scale F e c y = X 0 ^ (e y).toNat * c y := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add, Finsupp.add_apply, hu, hv, Finsupp.add_apply, mul_add]
  | single x r =>
    rw [scale, Finsupp.linearCombination_single, Finsupp.smul_single, Finsupp.single_apply,
      Finsupp.single_apply]
    split_ifs with h
    · rw [h, smul_eq_mul, mul_comm]
    · rw [mul_zero]

/-- The scaled basis. -/
theorem scale_single (e : G → ℤ) (x : G) :
    scale F e (Finsupp.single x 1) = (X 0 : MvPolynomial (Fin 1) F) ^ (e x).toNat •
      Finsupp.single x 1 := by
  rw [scale, Finsupp.linearCombination_single, one_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- **Torsion is killed by a power of the variable**, in the cokernel of a homogeneous
endomorphism. -/
theorem exists_pow_smul_mem_range [Finite G] (A : G → ℤ)
    (d : (G →₀ MvPolynomial (Fin 1) F) →ₗ[MvPolynomial (Fin 1) F] (G →₀ MvPolynomial (Fin 1) F))
    (hd : ∀ x y k, coeff (Finsupp.single 0 k) (d (Finsupp.single x 1) y) ≠ 0 → A x - A y = k) :
    ∃ l : ℕ, ∀ (p : MvPolynomial (Fin 1) F) (c : G →₀ MvPolynomial (Fin 1) F), p ≠ 0 →
      p • c ∈ LinearMap.range d → (X 0 : MvPolynomial (Fin 1) F) ^ l • c ∈ LinearMap.range d := by
  have := Fintype.ofFinite G
  -- the constant matrix
  let n : G → G →₀ F := fun x => Finsupp.equivFunOnFinite.symm fun y =>
    coeff (Finsupp.single 0 (A x - A y).toNat) (d (Finsupp.single x 1) y)
  let f : (G →₀ F) →ₗ[F] (G →₀ F) := Finsupp.linearCombination F n
  obtain ⟨g, hg⟩ := exists_comp_comp_eq f
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x, (A x).natAbs ≤ N := ⟨_, fun x =>
    Finset.le_sup (f := fun x => (A x).natAbs) (Finset.mem_univ x)⟩
  have hdn : ∀ x y, d (Finsupp.single x 1) y = C (n x y) * X 0 ^ (A x - A y).toNat := fun x y => by
    ext k
    obtain ⟨k, rfl⟩ : ∃ j, k = Finsupp.single 0 j := ⟨_, Finsupp.unique_single k⟩
    rw [coeff_C_mul, coeff_X_pow]
    by_cases h : (A x - A y).toNat = k
    · rw [h, if_pos rfl, mul_one, ← h]
      rfl
    · rw [if_neg fun e => h (Finsupp.single_injective 0 e), mul_zero]
      by_contra h0
      have := hd x y k h0
      omega
  have hC : ∀ x y i j, (0 ≤ A x - A y → i = j) →
      (C (n x y) * X 0 ^ i : MvPolynomial (Fin 1) F) = C (n x y) * X 0 ^ j := fun x y i j h => by
    by_cases h0 : n x y = 0
    · rw [h0, C_0, zero_mul, zero_mul]
    · have := hd x y _ h0
      rw [h (by omega)]
  have hf : ∀ x y, extend f (Finsupp.single x 1) y = C (n x y) := fun x y => by
    rw [extend_single, Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply]
  have hS : d ∘ₗ scale F (fun x => N - A x) = scale F (fun x => N - A x) ∘ₗ extend f := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    show d (scale F _ (Finsupp.single x 1)) y = scale F _ (extend f (Finsupp.single x 1)) y
    rw [scale_single, map_smul, Finsupp.smul_apply, smul_eq_mul, hdn, scale_apply, hf,
      mul_left_comm, ← pow_add, mul_comm _ (C _)]
    exact hC x y _ _ fun h => by have := hN x; have := hN y; omega
  have hT : scale F (fun x => N + A x) ∘ₗ d = extend f ∘ₗ scale F (fun x => N + A x) := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
    show scale F _ (d (Finsupp.single x 1)) y = extend f (scale F _ (Finsupp.single x 1)) y
    rw [scale_single, map_smul, Finsupp.smul_apply, smul_eq_mul, hf, scale_apply, hdn,
      mul_left_comm, ← pow_add, mul_comm _ (C _)]
    exact hC x y _ _ fun h => by have := hN x; have := hN y; omega
  have hE : extend f ∘ₗ extend g ∘ₗ extend f = extend f :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      show extend f (extend g (extend f (Finsupp.single x 1))) = extend f (Finsupp.single x 1)
      rw [extend_single, extend_mapRange, extend_mapRange, hg]
  refine ⟨2 * N, fun p c hp ⟨b, hb⟩ =>
    ⟨scale F (fun x => N - A x) (extend g (scale F (fun x => N + A x) c)), ?_⟩⟩
  have h1 : extend f (extend g (scale F (fun x => N + A x) c)) = scale F (fun x => N + A x) c := by
    refine smul_right_injective _ hp ?_
    show p • _ = p • _
    rw [← map_smul, ← map_smul, ← map_smul, ← hb, ← LinearMap.comp_apply (scale F _), hT]
    exact LinearMap.congr_fun hE _
  rw [← LinearMap.comp_apply d, hS, LinearMap.comp_apply, h1]
  ext1 y
  rw [scale_apply, scale_apply, ← mul_assoc, ← pow_add, Finsupp.smul_apply, smul_eq_mul]
  congr 2
  have := hN y
  omega

end MixedLemmas.KnotFloer
