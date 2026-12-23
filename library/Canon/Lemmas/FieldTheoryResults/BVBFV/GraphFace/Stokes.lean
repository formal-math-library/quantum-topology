/-
Stokes' theorem for the faces in the bulk.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.GraphFaces
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphFace

/-!
# Stokes' theorem for the faces in the bulk

On a closed manifold the configuration spaces have no other faces.

* `FieldTheoryResults.BVBFV.configurationIntegral_configurationDifferential`: **Stokes' theorem.**
* `FieldTheoryResults.BVBFV.ResidualSpace.sum_faceIntegral_graphForm`: the same for the form of a graph.
-/

open scoped Manifold ContDiff
open Finset Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV _root_.BVBFV.FeynmanGraph Supplements

variable {n k m q : ℕ} {P : PolarisedManifold n}

/-- **Stokes' theorem**: on a closed manifold the integral of the differential of a product of
forms is the sum of its integrals over all faces. -/
theorem configurationIntegral_configurationDifferential [IsEmpty P.N] {G : GaugeData n P.M P.N}
    {S : List (PointFactor n k m P.M P.N)} (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ f ∈ S, f.IsRegular) {c : ℝ}
    {η : (Fin k → P.M) → (Fin m → P.N) → ConfigurationVector n k m [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ x y w, η x y w = c * wedgeValue (valueList G S x y) w)
    (hN : q + 1 = k * (n + 1) + m * n) :
    (configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (configurationDifferential η x y (w ∘ Fin.cast hN) : ℂ)) =
      ∑ s, faceIntegral (fun x y => ⟨q, η x y⟩) s := by
  obtain rfl : η = fun x y => c • factorForm G S q x y := by
    funext x y
    ext w
    exact (hη x y w).trans (congrArg (c * ·) (wedgeForm_apply _ _).symm)
  have hd : ∀ x y w, (configurationDifferential (fun x y => c • factorForm G S q x y) x y w : ℂ) =
      c * configurationDifferential (factorForm G S q) x y w := fun x y w => by
    have h : configurationReading (fun x y => c • factorForm G S q x y) x y =
        c • configurationReading (factorForm G S q) x y := rfl
    rw [configurationDifferential, h, extDeriv_smul]
    exact Complex.ofReal_mul _ _
  have hsum : ∀ x y, degreeSum (valueList G S x y) = (S.map PointFactor.degree).sum := fun x y =>
    degreeSum_map S PointFactor.degree fun f => f.value G x y
  by_cases hq : (S.map PointFactor.degree).sum = q
  · have hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n := hq ▸ hN
    choose Q hQ hQ0 hlim using fun T => exists_stratumWeight hincl heta hS hdeg T
    have hstokes := configurationIntegral_differentialProduct_eq_sum_stratumFace hincl heta hS hdeg
      (fun _ _ _ b _ _ y => isEmptyElim (y b)) hQ hQ0 hlim
      fun T => isStratumFaceIntegrable hincl heta hS T
    have hne : ∀ {x : Fin k → P.M} {y : Fin m → P.N}, Injective x → ∀ f ∈ S, ∀ p p',
        f.pointPair = some (p, p') →
          configurationPoint G.incl x y p ≠ configurationPoint G.incl x y p' := by
      intro x y hx f hf p p' h he
      rcases p with p | b
      · rcases p' with p' | b
        · exact PointFactor.ne_of_pointPair (hS f hf) h (congrArg Sum.inl (hx he))
        · exact isEmptyElim (y b)
      · exact isEmptyElim (y b)
    have hbd : ∀ T : BoundaryStratum k m, stratumFace G S (Sum.inl T) (fun _ => 1) = 0 := fun T =>
      ((configurationIntegral_congr fun x y _ _ _ _ => isEmptyElim (y 0)).2 :
        stratumFace G S (Sum.inl T) (fun _ => 1) = configurationIntegral P.orientation
          P.boundaryOrientation fun _ _ _ => 0).trans configurationIntegral_zero
    have hface : ∀ T : InteriorStratum k, c * stratumFace G S (Sum.inr T) (fun _ => 1) =
        faceIntegral (fun x y => ⟨q, c • factorForm G S q x y⟩) T.1 := fun T => by
      refine (faceIntegral_eq_stratumFace hincl heta hS (fun x y D w => ?_) T.2).symm
      by_cases hD : q = D
      · subst hD
        exact (dif_pos rfl).trans (congrArg (c * ·) (wedgeForm_apply _ _))
      · rw [formValue, dif_neg hD, wedgeValue, dif_neg fun h => hD (hq.symm.trans
          ((hsum x y).symm.trans h)), mul_zero]
    refine ((configurationIntegral_congr fun x y hx _ hxi w => (hd x y _).trans (congrArg _
      (configurationDifferential_factorForm hincl heta hS
        (fun f _ => f.hasDifferential_differential) hq hxi (hne hx) hN w))).2.trans
          (configurationIntegral_const_mul (c : ℂ) _)).trans ?_
    rw [hstokes, Fintype.sum_sum_type, Fintype.sum_eq_zero _ hbd, zero_add, Finset.mul_sum,
      Fintype.sum_congr _ _ hface]
    refine (Finset.sum_subtype {s : Finset (Fin k) | 2 ≤ s.card} (fun s => by simp) fun s =>
      faceIntegral (fun x y => ⟨q, c • factorForm G S q x y⟩) s).symm.trans ?_
    exact Finset.sum_filter_of_ne fun s _ h => by_contra fun h' => h (dif_neg h')
  · have h0 : ∀ x y, factorForm G S q x y = 0 := fun x y =>
      dif_neg fun h => hq ((hsum x y).symm.trans h)
    have hzero : ∀ s, faceIntegral (fun x y => ⟨q, c • factorForm G S q x y⟩) s = 0 := fun s => by
      by_cases hs : 2 ≤ s.card
      · refine (faceIntegral_eq_stratumFace (c := 0) hincl heta hS (fun x y D w => ?_) hs).trans ?_
        · simp only [h0, smul_zero, zero_mul]
          exact dite_eq_right_iff.2 fun _ => rfl
        · rw [Complex.ofReal_zero, zero_mul]
      · exact dif_neg hs
    rw [Fintype.sum_eq_zero _ hzero]
    refine ((configurationIntegral_congr fun x y _ _ _ w => (hd x y _).trans ?_).2).trans
      configurationIntegral_zero
    rw [configurationDifferential_eq_zero isClosed_empty (fun x y _ => h0 x y)
      (Set.notMem_empty (x, y))]
    exact mul_zero _

/-- **Stokes' theorem for a Feynman graph**: on a closed manifold its integrals over all faces add
up to the integral of the differential of its form. -/
theorem ResidualSpace.sum_faceIntegral_graphForm [IsEmpty P.N] (W : ResidualSpace P) {ι : Type}
    {V : BFLikeTheory n P.M (1 : ι → ℤ)} {l : List (W.fields ι).Point}
    {Γ : FeynmanGraph V k (boundaryWord l)} (δ : Γ.Decoration)
    {η : (Fin k → P.M) → (Fin (boundaryVertices l).length → P.N) →
      ConfigurationVector n k (boundaryVertices l).length [⋀^Fin q]→L[ℝ] ℝ}
    (hη : ∀ x y, W.graphForm Γ δ x y = ⟨q, η x y⟩)
    (hN : q + 1 = k * (n + 1) + (boundaryVertices l).length * n) :
    ∑ s, faceIntegral (W.graphForm Γ δ) s =
      configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
        (configurationDifferential η x y (w ∘ Fin.cast hN) : ℂ) := by
  have hG := QuantisationTheory.BVBFV.isStokesGaugeData W
  have hval : ∀ x y w, η x y w = formValue (W.graphForm Γ δ x y) w := fun x y w => by
    rw [hη, formValue, dif_pos rfl]
    rfl
  rw [show W.graphForm Γ δ = fun x y => ⟨q, η x y⟩ from funext fun x => funext (hη x)]
  exact (configurationIntegral_configurationDifferential hG.incl_eq hG.smooth_eta
    (isRegular_graphPointFactors hG (W.isGraph_next δ))
    (fun x y w => (hval x y w).trans (W.formValue_graphForm_eq δ x y w)) hN).symm

end FieldTheoryResults.BVBFV
