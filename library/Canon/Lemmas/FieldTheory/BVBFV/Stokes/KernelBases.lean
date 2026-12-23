/-
The derivative of the propagator in the coordinates on the residual fields.
-/
import Canon.FieldTheory.BVBFV.FeynmanData
import Canon.Lemmas.FieldTheory.BVBFV.CohomologyPairing
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm

/-!
# The derivative of the propagator in given coordinates

The kernel `∑ χᵢ ⊗ χⁱ` of dual bases does not depend on the bases, so the derivative of the
propagator of a gauge fixing is expressed by the forms of every choice of coordinates.

* `BVBFV.sum_bilinear_dual_bases`: the sum over dual bases is independent of them.
* `BVBFV.exists_bilinear_crossValue`: external products are bilinear.
* `BVBFV.ResidualBases.extDeriv_propagator`: the derivative of the propagator as a sum over the
  residual coordinates.
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- For two pairs of bases which are dual for `Φ`, the sum of a bilinear map over the pairs is the
same. -/
theorem sum_bilinear_dual_bases {A B C ι κ : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C] [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (Φ : B →ₗ[ℝ] A →ₗ[ℝ] ℝ) (e : Basis ι ℝ A) (e' : Basis ι ℝ B)
    (f : Basis κ ℝ A) (f' : Basis κ ℝ B) (he : ∀ i j, Φ (e' i) (e j) = if i = j then 1 else 0)
    (hf : ∀ i j, Φ (f' i) (f j) = if i = j then 1 else 0) (T : A →ₗ[ℝ] B →ₗ[ℝ] C) :
    ∑ i, T (e i) (e' i) = ∑ k, T (f k) (f' k) := by
  have hA : ∀ (a : A) (i : ι), e.repr a i = Φ (e' i) a := fun a i => by
    conv_rhs => rw [← e.sum_repr a]
    simp only [map_sum, map_smul, he]
    simp
  have hB : ∀ (b : B) (k : κ), f'.repr b k = Φ b (f k) := fun b k => by
    conv_rhs => rw [← f'.sum_repr b]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hf]
    simp
  calc ∑ i, T (e i) (e' i) = ∑ i, ∑ k, Φ (e' i) (f k) • T (e i) (f' k) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        conv_lhs => rw [← f'.sum_repr (e' i)]
        simp only [map_sum, map_smul, hB]
    _ = ∑ k, ∑ i, Φ (e' i) (f k) • T (e i) (f' k) := Finset.sum_comm
    _ = ∑ k, T (f k) (f' k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        conv_rhs => rw [← e.sum_repr (f k)]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hA]

/-- The value of an external product is bilinear in the two forms. -/
theorem exists_bilinear_crossValue {n p q N : ℕ} (h : p + q = N)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ B : (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ) →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ) →ₗ[ℝ] ℝ,
      ∀ a b, crossValue a b w = B a b := by
  obtain ⟨W, hW⟩ := Manifold.WedgeAlgebra.exists_continuousBilinear_wedgeAt
    (E := EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) (A := ℝ) (p := p)
    (q := q)
  refine ⟨LinearMap.mk₂ ℝ (fun a b => W
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.fst ℝ _ _) a)
    (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ _ _) b)
    (w ∘ Fin.cast h)) ?_ ?_ ?_ ?_, fun a b => ?_⟩
  · intros; simp only [map_add, add_apply, ContinuousAlternatingMap.add_apply]
  · intros; simp only [map_smul, smul_apply, ContinuousAlternatingMap.smul_apply]
  · intros; simp only [map_add, ContinuousAlternatingMap.add_apply]
  · intros; simp only [map_smul, ContinuousAlternatingMap.smul_apply]
  · rw [LinearMap.mk₂_apply, hW]
    exact wedgeValue_pair _ _ h w

variable {n : ℕ} {P : PolarisedManifold n} {gf : GaugeFixing P}

/-- **The derivative of the propagator**: off the diagonal it is the sum over the residual
coordinates of `(-1) ^ (n + d p) π₁*χ ∧ π₂*χ'`, `p` the degree of `χ`. -/
theorem ResidualBases.extDeriv_propagator (c : ResidualBases gf) (x : P.M × P.M)
    (hx : x.1 ≠ x.2)
    (w : Fin (n + 1) → TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) x) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) gf.propagator x w =
      ∑ r : c.gaugeData.Res, (-1) ^ (n + (n + 1) * c.gaugeData.deg r) *
        crossValue (c.gaugeData.chi r x.1) (c.gaugeData.chiDual r x.2) w := by
  obtain ⟨r, eA, eB, hdual, hd⟩ := gf.isPropagator.2.2.2.1
  rw [hd x hx w]
  show _ = ∑ r : (Σ p : Fin (n + 2), Fin (c.rank p)), _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  obtain ⟨Φ, hΦ⟩ := P.exists_cohomologyPairing p (n + 1 - p)
  have hval : ∀ y z, Φ y z = P.wedgeIntegral (gf.repB _ y).1.1 (gf.repA _ z).1.1 := fun y z => by
    rw [← hΦ, gf.classB_repB, gf.classA_repA]
  -- the value as a bilinear function of the classes
  have hlin : ∃ T : P.cohomologyA p →ₗ[ℝ] P.cohomologyB (n + 1 - p) →ₗ[ℝ] ℝ, ∀ a b, T a b =
      (-1 : ℝ) ^ (n + (n + 1) * (p : ℕ)) *
        crossValue ((gf.repA _ a).1.1 x.1) ((gf.repB _ b).1.1 x.2) w := by
    obtain ⟨B, hB⟩ := exists_bilinear_crossValue (show (p : ℕ) + (n + 1 - p) = n + 1 by omega)
      (fun i => (w i : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))))
    let evA : P.cohomologyA p →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (p : ℕ)]→L[ℝ] ℝ :=
      { toFun := fun a => (gf.repA _ a).1.1 x.1
        map_add' := fun a a' => by rw [map_add]; rfl
        map_smul' := fun t a => by rw [map_smul]; rfl }
    let evB : P.cohomologyB (n + 1 - p) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (n + 1 - (p : ℕ))]→L[ℝ] ℝ :=
      { toFun := fun b => (gf.repB _ b).1.1 x.2
        map_add' := fun b b' => by rw [map_add]; rfl
        map_smul' := fun t b => by rw [map_smul]; rfl }
    exact ⟨(-1 : ℝ) ^ (n + (n + 1) * (p : ℕ)) • B.compl₁₂ evA evB,
      fun a b => congrArg (_ * ·) (hB _ _).symm⟩
  obtain ⟨T, hT⟩ := hlin
  have h := sum_bilinear_dual_bases Φ (eA p) (eB p) (c.basisA p) (c.basisB p)
    (fun i j => (hval _ _).trans (hdual p i j))
    (fun i j => (hval _ _).trans (c.duality p i j)) T
  simp only [hT] at h
  exact h

end BVBFV
