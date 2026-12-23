/-
The zero section of the resolved conifold as a curve of positive area.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.ContactCurves.SkeinScheme.Proofs.SphereDegree
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Models.RiemannSphere
import Canon.Lemmas.StatementNotions.CurveArea.AreaClass
import Canon.Lemmas.StatementNotions.CurveArea.PositiveArea

/-!
# The zero section and its reverse

A smooth map of the Riemann sphere is a closed curve, and conjugation of the sphere reverses its
class.  The sphere parametrises the zero section of the resolved conifold holomorphically, so its
area for a Kähler form is positive.

## Main results

* `StatementNotions.CurveArea.sphereCurve`, `hasClass_sphereCurve`: spheres as curves.
* `StatementNotions.CurveArea.area_zeroSection_pos`: the area of the zero section.
* `StatementNotions.CurveArea.exists_reverse_zeroSection`: the reverse of the zero section.
-/

open AlgebraicTopology ConifoldTransition Set SkeinsOnBranes
open ContactCurves.SkeinScheme ContactCurves.SkeinScheme.SphereDegree
open FurtherProofs.OoguriVafa
open scoped Manifold ContDiff Matrix

noncomputable section

namespace StatementNotions.CurveArea

attribute [local instance] SphereSurface.charts SphereSurface.surface

section Sphere

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {f : OnePoint ℂ → X}

/-- A smooth map of the Riemann sphere as a closed curve. -/
abbrev sphereCurve (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) : NodalMap E X where
  carrier := OnePoint ℂ
  orientation := SphereSurface.orientation
  orientation_eq _ := rfl
  toFun := f
  contMDiff_toFun := hf
  nodes := ∅
  isNodeSet := isNodeSet_empty _

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {HM : Type} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The class of a closed sphere. -/
theorem hasClass_sphereCurve (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ f) (B : BraneFamily σ IM M)
    (s : ℝ) : (sphereCurve hf).HasClass B s (B.absoluteClass s (JHolomorphic.sphereClass f)) := by
  let g : C(OnePoint ℂ, X × ℝ) := ⟨fun q => (f q, s), hf.continuous.prodMk continuous_const⟩
  have hg : MapsTo g ((𝓡∂ 2).boundary (OnePoint ℂ)) (track B.map) := by
    rw [SphereSurface.boundary_eq_empty]
    exact mapsTo_empty _ _
  have h : push g hg (push (ContinuousMap.id _) (mapsTo_empty _ _) fundamental) =
      B.absoluteClass s (JHolomorphic.sphereClass f) := by
    rw [push_comp, ← show push (⟨f, hf.continuous⟩ : C(OnePoint ℂ, X)) (mapsTo_empty _ ∅)
      fundamental = JHolomorphic.sphereClass f from JHolomorphic.map_sphereClass _]
    refine Eq.trans ?_ (push_comp (⟨f, hf.continuous⟩ : C(OnePoint ℂ, X))
      (⟨fun x => (x, s), continuous_id.prodMk continuous_const⟩ : C(X, X × ℝ))
      (mapsTo_empty _ ∅) (mapsTo_empty _ (track B.map)) fundamental).symm
    exact push_congr rfl _ _ _
  refine ⟨_, hg, fun φ h₀ hc hi _ hd => ?_, h⟩
  show push (ContinuousMap.id (OnePoint ℂ)) h₀ _ = _
  rw [push_comp]
  exact push_sphereClass_eq_discClass φ hc hi hd

end Sphere

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 6)) X]
  [IsManifold (𝓡 6) ∞ X] {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
  {e : X → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} {σ : SymplecticForm (𝓡 6) X}

/-- The zero section in the coordinates of the ambient space. -/
theorem comp_zeroSection (he : SkeinCount.IsResolvedConifold η e σ) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0)) :
    e ∘ P = fun z => (SkeinCount.sphereVector z, 0) :=
  OnePoint.denseRange_coe.equalizer (he.isSmoothEmbedding.isEmbedding.continuous.comp hP)
    (SkeinCount.continuous_sphereVector.prodMk continuous_const) <| funext fun z => by
      refine (hP' z).trans (Prod.ext (funext fun i => ?_) rfl)
      fin_cases i <;> simp [SkeinCount.sphereVector, SkeinCount.lineVector] <;> ring

/-- A map to the zero section which is smooth in coordinates is smooth. -/
theorem contMDiff_of_comp (he : SkeinCount.IsResolvedConifold η e σ) {f : OnePoint ℂ → X}
    {v : OnePoint ℂ → Fin 3 → ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (h : e ∘ f = fun z => (v z, 0)) : ContMDiff (𝓡∂ 2) (𝓡 6) ∞ f := fun z =>
  have hs := he.isSmoothEmbedding
  Manifold.contMDiffAt_of_immersion_comp hs.contMDiff hs.isEmbedding.isInducing
    (hs.isImmersion.injective_mfderiv (by simp) _)
    (h ▸ (hv.prodMk_space contMDiff_const) z)

/-- The zero section is smooth. -/
theorem contMDiff_zeroSection (he : SkeinCount.IsResolvedConifold η e σ) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0)) :
    ContMDiff (𝓡∂ 2) (𝓡 6) ∞ P :=
  contMDiff_of_comp he contMDiff_sphereVector (comp_zeroSection he hP hP')

/-- **The zero section has positive area.** -/
theorem area_zeroSection_pos (he : SkeinCount.IsResolvedConifold η e σ) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0)) :
    0 < (sphereCurve (contMDiff_zeroSection he hP hP')).area σ := by
  have hs := he.isSmoothEmbedding
  have hv' : ∀ z, e (P z) = (SkeinCount.sphereVector z, 0) := congrFun (comp_zeroSection he hP hP')
  have hz : ∀ z, e (P z) ∈ zeroSection := fun z => hv' z ▸ SkeinCount.sphereVector_mem z
  set u := sphereCurve (contMDiff_zeroSection he hP hP')
  have hpos : ∀ p, 0 < σ.toFun (u.toFun p) ![u.partialDeriv p 1, u.partialDeriv p 0] := by
    intro (p : OnePoint ℂ)
    have hd := mvfderiv_curveDeriv hs.contMDiff (contMDiff_zeroSection he hP hP') hz p
    rw [show (fun z => (e (P z)).1) = SkeinCount.sphereVector from funext fun z =>
      congrArg Prod.fst (hv' z)] at hd
    let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin 3 → ℝ := mvfderiv (𝓡∂ 2) SkeinCount.sphereVector p
    have ht : SkeinCount.turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by
      ext i
      fin_cases i <;> simp [SkeinCount.turn]
    have h0 : D (EuclideanSpace.single 0 1) =
        SkeinCount.sphereVector p ⨯₃ D (EuclideanSpace.single 1 1) :=
      ht ▸ mvfderiv_sphereVector_turn p _
    have hne : D (EuclideanSpace.single 1 1) ≠ 0 := fun h => by
      have := injective_mvfderiv_sphereVector p (h.trans (map_zero D).symm)
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) this
    refine lt_of_lt_of_eq ?_ ((he.form_apply (P p) _ _).trans
      (congrArg (η (e (P p))) (congrArg₂ (fun a b => ![a, b]) (hd _) (hd _)))).symm
    have hK := ((he.isKahlerForm.2 _ (hz p).1).2.2 (D (EuclideanSpace.single 1 1), 0) ?_
      fun h => hne (congrArg Prod.fst h))
    · refine hK.trans_eq (congrArg (fun b => η (e (P p)) ![_, b]) ?_)
      rw [hv' p]
      exact Prod.ext h0.symm (smul_zero Complex.I)
    · rw [hv' p]
      refine ⟨(SkeinCount.sphereVector_mem p).1, dotProduct_mvfderiv contMDiff_sphereVector
        (fun q => (SkeinCount.sphereVector_mem q).1.1) p _, ?_⟩
      show _ * (0 : Matrix (Fin 2) (Fin 2) ℂ) + _ * (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0
      rw [Matrix.mul_zero, Matrix.mul_zero, add_zero]
  exact integral_pullback_pos ((isSmoothForm_and_extDeriv_eq_zero σ).1) u (fun p => (hpos p).le)
    ⟨(OnePoint.infty : OnePoint ℂ), hpos _⟩

/-- **The reverse of the zero section**: the closed sphere with the negative class. -/
theorem exists_reverse_zeroSection (he : SkeinCount.IsResolvedConifold η e σ) {P : OnePoint ℂ → X}
    (hP : Continuous P)
    (hP' : ∀ z : ℂ, e (P z) = ((1 + ‖z‖ ^ 2)⁻¹ • ![2 * z.re, -2 * z.im, ‖z‖ ^ 2 - 1], 0)) :
    ∃ (f : OnePoint ℂ → X) (_ : ContMDiff (𝓡∂ 2) (𝓡 6) ∞ f),
      JHolomorphic.sphereClass f = -JHolomorphic.sphereClass P := by
  let R : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun i => (if i = 1 then -1 else 1 : ℝ) • ContinuousLinearMap.proj i
  have hR (z) : SkeinCount.sphereVector (conjugate z) = R (SkeinCount.sphereVector z) := by
    induction z using OnePoint.rec with
    | infty =>
      show ![0, 0, 1] = R ![0, 0, 1]
      funext i
      fin_cases i <;> simp [R]
    | coe z =>
      show SkeinCount.lineVector (starRingEnd ℂ z) = R (SkeinCount.lineVector z)
      funext i
      fin_cases i <;> simp [R, SkeinCount.lineVector, neg_div]
  refine ⟨P ∘ conjugate, contMDiff_of_comp he (R.contDiff.contMDiff.comp contMDiff_sphereVector)
    (funext fun z => ?_), ?_⟩
  · exact (congrFun (comp_zeroSection he hP hP') (conjugate z)).trans (Prod.ext (hR z) rfl)
  · have h (g : C(OnePoint ℂ, X)) : push g (mapsTo_empty _ ∅) fundamental =
      JHolomorphic.sphereClass g := JHolomorphic.map_sphereClass g
    rw [← show _ = JHolomorphic.sphereClass P from h ⟨P, hP⟩, ← map_neg, ← sphereClass_conj,
      push_comp]
    exact (h ((⟨P, hP⟩ : C(OnePoint ℂ, X)).comp conjugate)).symm

end StatementNotions.CurveArea
