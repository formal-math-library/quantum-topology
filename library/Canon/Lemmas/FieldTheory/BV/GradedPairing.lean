/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheory.BV.ClassicalTheory
import Canon.Lemmas.FurtherTheory.BV.BundleFields
import Mathlib.Tactic.Abel

/-!
# Pairings of graded bundles

Every graded vector bundle with a fibrewise nondegenerate pairing of degree `-1` is a bundle of
fields with a pairing: the inverse of the pairing exists and is smooth.

## Main results

* `BVTheory.exists_pairedBundle`: the realisation of a graded bundle with a pairing.
-/

open Bundle MeasureTheory FurtherTheory
open scoped Manifold ContDiff Matrix

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A smooth pairing on the fibres of a bundle of fields that is nondegenerate on them has a smooth
inverse. -/
theorem exists_coevaluation (E : FieldBundle n M) {om : M → Matrix (Fin E.size) (Fin E.size) ℝ}
    (h : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => om x a b)
    (hE : ∀ x, E.proj x * om x * E.proj x = om x)
    (h0 : ∀ x v, E.proj x *ᵥ v = v → om x *ᵥ v = 0 → v = 0) :
    ∃ K : M → Matrix (Fin E.size) (Fin E.size) ℝ,
      (∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => K x a b) ∧
      (∀ x, E.proj x * K x * E.proj x = K x) ∧
      ∀ x a c, ∑ b, (-1 : ℝ) ^ E.degree a * K x a b * om x b c = E.proj x a c := by
  have hEE := E.proj_mul_proj
  have h1 : ∀ x, E.proj x * om x = om x := fun x => by
    rw [← hE x, ← mul_assoc, ← mul_assoc, hEE]
  have h2 : ∀ x, om x * E.proj x = om x := fun x => by
    rw [← hE x, mul_assoc, hEE]
  set A : M → Matrix (Fin E.size) (Fin E.size) ℝ := fun x => om x + (1 - E.proj x) with hA
  have hu : ∀ x, IsUnit (A x).det := fun x => by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (A x).mulVecLin).2 fun v hv => ?_
    have hv' : A x *ᵥ v = 0 := hv
    have h3 : om x *ᵥ v = 0 := by
      have := congrArg (E.proj x *ᵥ ·) hv'
      simpa [A, Matrix.mulVec_mulVec, mul_add, mul_sub, h1, hEE] using this
    have h4 : E.proj x *ᵥ v = v := by
      have := hv'
      rw [hA, Matrix.add_mulVec, h3, zero_add, Matrix.sub_mulVec, Matrix.one_mulVec,
        sub_eq_zero] at this
      exact this.symm
    exact h0 x v h4 h3
  have h5 : ∀ x, (A x)⁻¹ * (1 - E.proj x) = 1 - E.proj x := fun x => by
    have : A x * (1 - E.proj x) = 1 - E.proj x := by
      simp only [A, add_mul, mul_sub, sub_mul, mul_one, one_mul, h2, hEE]
      abel
    conv_lhs => rw [← this, ← mul_assoc, Matrix.nonsing_inv_mul _ (hu x), one_mul]
  have h6 : ∀ x, (1 - E.proj x) * (A x)⁻¹ = 1 - E.proj x := fun x => by
    have : (1 - E.proj x) * A x = 1 - E.proj x := by
      simp only [A, mul_add, mul_sub, sub_mul, mul_one, one_mul, h1, hEE]
      abel
    conv_lhs => rw [← this, mul_assoc, Matrix.mul_nonsing_inv _ (hu x), mul_one]
  set K' : M → Matrix (Fin E.size) (Fin E.size) ℝ := fun x => (A x)⁻¹ - (1 - E.proj x) with hK'
  have h7 : ∀ x, E.proj x * K' x * E.proj x = K' x := fun x => by
    have ha : E.proj x * K' x = K' x := by
      have : (1 - E.proj x) * K' x = 0 := by
        rw [hK', mul_sub, h6]
        simp only [mul_sub, sub_mul, mul_one, one_mul, hEE]
        abel
      rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at this
    have hb : K' x * (1 - E.proj x) = 0 := by
      rw [hK', sub_mul, h5]
      simp only [mul_sub, sub_mul, mul_one, one_mul, hEE]
      abel
    rw [ha]
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at hb
  have h8 : ∀ x, K' x * om x = E.proj x := fun x => by
    have : om x = A x - (1 - E.proj x) := by simp [A]
    rw [hK', sub_mul, sub_mul, one_mul, h1, sub_self, sub_zero, this, mul_sub, h5,
      Matrix.nonsing_inv_mul _ (hu x), sub_sub_cancel]
  set S : Matrix (Fin E.size) (Fin E.size) ℝ := Matrix.diagonal fun a => (-1 : ℝ) ^ E.degree a
  refine ⟨fun x => S * K' x, fun a b => ?_, fun x => ?_, fun x a c => ?_⟩
  · have hsub : ∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => (1 - E.proj x) a b := fun a b =>
      contMDiff_const.sub (E.contMDiff_proj a b)
    simp only [S, Matrix.diagonal_mul]
    exact contMDiff_const.mul ((contMDiffOn_univ.1 (contMDiffOn_matrix_inv (s := Set.univ)
      (fun i j => ((h i j).add (hsub i j)).contMDiffOn) (fun x _ => hu x) a b)).sub (hsub a b))
  · have hP : E.proj x * S = S * E.proj x := by
      ext a c
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : E.degree a = E.degree c
      · rw [h, mul_comm]
      · simp [E.proj_eq_zero x a c h]
    rw [← mul_assoc, hP, mul_assoc, mul_assoc, ← mul_assoc (E.proj x), h7]
  · have hs : (-1 : ℝ) ^ E.degree a * (-1 : ℝ) ^ E.degree a = 1 := by
      rw [← mul_zpow]; simp
    rw [← h8 x, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by
      simp only [S, Matrix.diagonal_mul, ← mul_assoc, hs, one_mul]

variable {ι : Type*} {δ : ι → ℤ} {F : ι → Type*} [∀ d, NormedAddCommGroup (F d)]
  [∀ d, NormedSpace ℝ (F d)] {V : ι → M → Type*} [∀ d, TopologicalSpace (TotalSpace (F d) (V d))]
  [∀ d x, AddCommGroup (V d x)] [∀ d x, Module ℝ (V d x)] [∀ d x, TopologicalSpace (V d x)]
  [∀ d, FiberBundle (F d) (V d)] [∀ d, VectorBundle ℝ (F d) (V d)]
  [∀ d, FiniteDimensional ℝ (F d)] [∀ d, ContMDiffVectorBundle ∞ (F d) (V d) (𝓡 n)]

/-- The components of a vector of the ambient bundle in the parts of a graded bundle. -/
theorem exists_components {E : FieldBundle n M} {Φ : ∀ d x, V d x →ₗ[ℝ] Fin E.size → ℝ}
    (h : IsRealisation δ F E Φ) (d : ι) :
    ∃ σ : ∀ x, (Fin E.size → ℝ) →ₗ[ℝ] V d x,
      (∀ x w a, Φ d x (σ x w) a = if E.degree a = δ d then (E.proj x *ᵥ w) a else 0) ∧
      ∀ w, ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F d)) ∞ fun x => TotalSpace.mk' (F d) x (σ x w) := by
  let Q : M → (Fin E.size → ℝ) →ₗ[ℝ] Fin E.size → ℝ := fun x => LinearMap.pi fun a =>
    if E.degree a = δ d then LinearMap.proj a ∘ₗ (E.proj x).mulVecLin else 0
  have hQ : ∀ x w a, Q x w a = if E.degree a = δ d then (E.proj x *ᵥ w) a else 0 := fun x w a => by
    simp only [Q, LinearMap.pi_apply]
    split_ifs <;> rfl
  have hr : ∀ x w, Q x w ∈ LinearMap.range (Φ d x) := fun x w => by
    refine (h.mem_range_iff d x _).2 ⟨funext fun a => ?_, fun a ha => by rw [hQ, if_neg ha]⟩
    have hs : ∀ b, E.proj x a b * Q x w b =
        if E.degree a = δ d then E.proj x a b * (E.proj x *ᵥ w) b else 0 := fun b => by
      by_cases hab : E.degree a = E.degree b
      · rw [hQ, ← hab, mul_ite, mul_zero]
      · simp [E.proj_eq_zero x a b hab]
    rw [hQ, Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun b _ => hs b]
    split_ifs
    · change (E.proj x *ᵥ (E.proj x *ᵥ w)) a = _
      rw [Matrix.mulVec_mulVec, E.proj_mul_proj]
    · exact Finset.sum_const_zero
  have hσ : ∀ x w, Φ d x ((LinearEquiv.ofInjective (Φ d x) (h.injective d x)).symm
      ((Q x).codRestrict _ (hr x) w)) = Q x w := fun x w =>
    congrArg Subtype.val (LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective (Φ d x)
      (h.injective d x)) ((Q x).codRestrict _ (hr x) w))
  refine ⟨fun x => (LinearEquiv.ofInjective (Φ d x) (h.injective d x)).symm.toLinearMap ∘ₗ
    (Q x).codRestrict _ (hr x), fun x w a => ?_, fun w x₀ => ?_⟩
  · rw [← hQ, ← hσ]
    rfl
  · set e := trivializationAt (F d) (V d) x₀
    set g := frameMatrix e (Φ d)
    have hx₀ := mem_baseSet_trivializationAt (F d) (V d) x₀
    have hg := fun i j => contMDiffOn_frameMatrix (e := e) (h.smooth d) i j
    have hQs : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => Q x w a := fun a => by
      simp only [hQ]
      split_ifs
      · simp only [Matrix.mulVec, dotProduct]
        exact contMDiff_finsetSum fun b _ => (E.contMDiff_proj a b).mul contMDiff_const
      · exact contMDiff_const
    have hc : ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin (Module.finrank ℝ (F d)) → ℝ) ∞
        (fun x => (((g x)ᵀ * g x)⁻¹ * (g x)ᵀ) *ᵥ Q x w) e.baseSet := by
      refine contMDiffOn_pi_space.2 fun j => ?_
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply]
      refine contMDiffOn_finsetSum fun i _ => (contMDiffOn_finsetSum fun k _ => ?_).mul
        (hQs i).contMDiffOn
      refine (contMDiffOn_matrix_inv (fun p q => ?_)
        (fun x hx => isUnit_det_gram hx (h.injective d x)) _ _).mul (hg _ _)
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact contMDiffOn_finsetSum fun k _ => (hg _ _).mul (hg _ _)
    refine (contMDiffAt_section x₀).2 (((Module.finBasis ℝ
      (F d)).equivFunL.symm.contDiff.contMDiff.contMDiffAt.comp x₀ ((hc x₀ hx₀).contMDiffAt
        (e.open_baseSet.mem_nhds hx₀))).congr_of_eventuallyEq ?_)
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with x hx
    simp only [Function.comp_apply, ← hσ]
    generalize (LinearEquiv.ofInjective (Φ d x) (h.injective d x)).symm
      ((Q x).codRestrict _ (hr x) w) = v
    obtain ⟨c, rfl⟩ : ∃ c, v = e.symm x ((Module.finBasis ℝ (F d)).equivFun.symm c) :=
      ⟨(Module.finBasis ℝ (F d)).equivFun (e.linearMapAt ℝ x v), by
        rw [LinearEquiv.symm_apply_apply, Trivialization.symm_linearMapAt (R := ℝ) e hx]⟩
    rw [← frameMatrix_mulVec hx, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_det_gram hx (h.injective d x)), Matrix.one_mulVec]
    exact congrArg Prod.snd (e.apply_mk_symm hx _)

variable [Fintype ι] [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M]

variable (F) in
/-- **A graded bundle with a pairing is a bundle of fields with a pairing.**  Let `V d` be the part
of degree `δ d` of a graded vector bundle, and `B` a pairing of degree `-1` with values in
densities, written as functions by means of a smooth positive density `μ`: it takes smooth sections
to smooth functions, is graded antisymmetric and nondegenerate on the fibres.  Then `B` is the
pairing of a `BVTheory.PairedBundle` with density `μ`. -/
theorem exists_pairedBundle (hδ : Function.Injective δ) {μ : Measure M}
    (hμ : IsSmoothPositiveDensity n μ) (B : ∀ d d' x, V d x →ₗ[ℝ] V d' x →ₗ[ℝ] ℝ)
    (smooth : ∀ d d' (s : ∀ x, V d x) (t : ∀ x, V d' x),
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F d)) ∞ (fun x => TotalSpace.mk' (F d) x (s x)) →
      ContMDiff (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, F d')) ∞ (fun x => TotalSpace.mk' (F d') x (t x)) →
      ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => B d d' x (s x) (t x))
    (eq_zero : ∀ d d' x, δ d + δ d' ≠ 1 → B d d' x = 0)
    (swap : ∀ d d' x v w, B d' d x w v = -((-1 : ℝ) ^ (δ d * δ d') * B d d' x v w))
    (nondegenerate : ∀ d x v, (∀ d' w, B d d' x v w = 0) → v = 0) :
    ∃ (P : PairedBundle n M) (Φ : ∀ d x, V d x →ₗ[ℝ] Fin P.bundle.size → ℝ),
      IsRealisation δ F P.bundle Φ ∧ P.density = μ ∧
      ∀ d d' x v w, Φ d x v ⬝ᵥ P.pairing x *ᵥ Φ d' x w = B d d' x v w := by
  classical
  obtain ⟨E, Φ, h⟩ := exists_fieldBundle (n := n) F V hδ
  choose σ hσ hs using fun d => exists_components h d
  have hΦ := fun d x v => (h.mem_range_iff d x _).1 ⟨v, rfl⟩
  have hproj : ∀ d x w, σ d x (E.proj x *ᵥ w) = σ d x w := fun d x w =>
    h.injective d x (funext fun a => by
      rw [hσ, hσ, Matrix.mulVec_mulVec, E.proj_mul_proj])
  have hself : ∀ d x v, σ d x (Φ d x v) = v := fun d x v =>
    h.injective d x (funext fun a => by
      rw [hσ, (hΦ d x v).1]
      split_ifs with ha
      exacts [rfl, ((hΦ d x v).2 a ha).symm])
  have hother : ∀ d d' x v, d' ≠ d → σ d' x (Φ d x v) = 0 := fun d d' x v hd =>
    h.injective d' x (funext fun a => by
      rw [hσ, (hΦ d x v).1, map_zero, Pi.zero_apply, ite_eq_right_iff]
      exact fun ha => (hΦ d x v).2 a fun ha' => hd (hδ (ha.symm.trans ha')))
  have hsingle : ∀ d x a, E.degree a ≠ δ d → σ d x (Pi.single a 1) = 0 := fun d x a ha =>
    h.injective d x (funext fun a' => by
      rw [hσ, map_zero, Pi.zero_apply, ite_eq_right_iff, Matrix.mulVec_single_one]
      exact fun ha' => E.proj_eq_zero x a' a fun h => ha (h.symm.trans ha'))
  let b : ∀ x, (Fin E.size → ℝ) →ₗ[ℝ] (Fin E.size → ℝ) →ₗ[ℝ] ℝ := fun x =>
    ∑ d, ∑ d', (B d d' x).compl₁₂ (σ d x) (σ d' x)
  have hb : ∀ x v w, b x v w = ∑ d, ∑ d', B d d' x (σ d x v) (σ d' x w) := fun x v w => by
    simp [b, LinearMap.sum_apply]
  let om : M → Matrix (Fin E.size) (Fin E.size) ℝ := fun x => LinearMap.toMatrix₂' ℝ (b x)
  have hom : ∀ x a a', om x a a' = b x (Pi.single a 1) (Pi.single a' 1) := fun x a a' => by
    simp [om, LinearMap.toMatrix₂'_apply]
  have hmul : ∀ x v w, v ⬝ᵥ om x *ᵥ w = b x v w := fun x v w => by
    rw [← Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_toMatrix']
  have hpart : ∀ d x v w, b x (Φ d x v) w = ∑ d', B d d' x v (σ d' x w) := fun d x v w => by
    rw [hb, Finset.sum_eq_single d (fun d' _ hd => by simp [hother d d' x v hd]) (by simp), hself]
  have hdot : ∀ x v w, v ⬝ᵥ E.proj x *ᵥ w = (E.proj x *ᵥ v) ⬝ᵥ w := fun x v w => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, E.proj_transpose]
  have hsmooth : ∀ a a', ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => om x a a' := fun a a' => by
    simp only [hom, hb]
    exact contMDiff_finsetSum fun d _ => contMDiff_finsetSum fun d' _ =>
      smooth d d' _ _ (hs d _) (hs d' _)
  have hfib : ∀ x, E.proj x * om x * E.proj x = om x := fun x =>
    (Matrix.toLinearMap₂' ℝ).injective (LinearMap.ext₂ fun v w => by
      rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hdot, hmul, hmul, hb, hb]
      simp only [hproj])
  obtain ⟨K, hK, hKE, hKom⟩ := exists_coevaluation E hsmooth hfib fun x v hv h0 => by
    have hσ0 : ∀ d, σ d x v = 0 := fun d => nondegenerate d x _ fun d' w => by
      by_cases hd : δ d + δ d' = 1
      · have h1 : b x (Φ d' x w) v = 0 := by rw [← hmul, h0, dotProduct_zero]
        rw [hpart, Finset.sum_eq_single d (fun e _ he => by
          rw [eq_zero d' e x fun h => he (hδ (by omega)), LinearMap.zero_apply,
            LinearMap.zero_apply]) (by simp)] at h1
        rw [swap d' d x w, h1, mul_zero, neg_zero]
      · rw [eq_zero d d' x hd, LinearMap.zero_apply, LinearMap.zero_apply]
    funext a
    obtain ⟨d, hd⟩ := h.exists_degree a
    have := hσ d x v a
    rwa [hσ0, map_zero, if_pos hd, hv, eq_comm] at this
  refine ⟨{
    bundle := E
    density := μ
    isSmoothPositiveDensity := hμ
    pairing := om
    coevaluation := K
    contMDiff_pairing := hsmooth
    contMDiff_coevaluation := hK
    pairing_eq := hfib
    coevaluation_eq := hKE
    pairing_eq_zero := fun x a a' ha => ?_
    pairing_swap := fun x a a' => ?_
    coevaluation_pairing := hKom }, Φ, h, rfl, fun d d' x v w => ?_⟩
  · rw [hom, hb]
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun d' _ => ?_
    by_cases hd : E.degree a = δ d
    · by_cases hd' : E.degree a' = δ d'
      · rw [eq_zero d d' x (hd ▸ hd' ▸ ha), LinearMap.zero_apply, LinearMap.zero_apply]
      · rw [hsingle d' x a' hd', map_zero]
    · rw [hsingle d x a hd, map_zero, LinearMap.zero_apply]
  · rw [hom, hom, hb, hb, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ => ?_
    by_cases hd : E.degree a = δ d
    · by_cases hd' : E.degree a' = δ d'
      · rw [swap d d', hd, hd']
      · simp [hsingle d' x a' hd']
    · simp [hsingle d x a hd]
  · exact (hmul x _ _).trans ((hpart d x v _).trans (Finset.sum_eq_single d' (fun e _ he => by
      rw [hother d' e x w he, map_zero]) (by simp) |>.trans (by rw [hself])))

end BVTheory
