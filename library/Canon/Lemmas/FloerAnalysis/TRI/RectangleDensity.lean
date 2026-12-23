/-
Near every rectangle of a piece finitely many directions make the singular parameters null.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAugmentation
import Canon.Lemmas.FloerAnalysis.TRI.RectangleClassNear
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Singular parameters of families over rectangles

At the section of a rectangle at which a family in some directions has an onto derivative, with
the height free, the small parameters with a rectangle nearby that is not regular form a null
set: near it the linearisation in the section stays Fredholm of one index, the vertices and the
class do not change, and the singular values of the projection of the zeros are null.  So in a
space of families with directions reaching the circle at all heights of the pieces, regularity
of all rectangles of compact pieces in which it persists is generic.

## Main results

* `FloerAnalysis.isRegularRectangle_of_family`: a regular zero of a family.
* `FloerAnalysis.isNullSingularAt_rectangle_of_surjective`: null singular parameters.
* `FloerAnalysis.exists_isGδ_dense_regular_rectangle`: generic regularity.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis.CloseMaps

noncomputable section

namespace FloerAnalysis

open Punctured (PuncturedSections puncturedMap puncturedDomain IsPuncturedCoeff)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)] {h δ ρ R : ℝ}
  {hC : IsSpaced ({0, h} : Finset ℝ)} {x y z v : SymmetricProductSpace S d}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ} {V₀ : Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W₀ : Set ((ℝ × ℝ) × SymmetricProductSpace S d)}

/-- A zero of a family at which the derivative in the height and the section is onto and that in
the section Fredholm of the index of the class gives a regular rectangle. -/
theorem isRegularRectangle_of_family {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {J : P → RectangleFields S d} {r : P}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hh : 1 / 5 ≤ h)
    (hs : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) (J r) x y z v (h + δ) u)
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    (hδ : |δ| < bandRadius h) {ξ : PuncturedSections d hC p}
    (hb : IsBandSection h Φ ρ δ (Punctured.rep ξ) u)
    (hd : DifferentiableAt ℝ (rectangleEquation h Φ J) ((r, δ), ξ))
    (hd' : DifferentiableAt ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J r)
      ((0, δ), ξ))
    (hzero : rectangleEquation h Φ J ((r, δ), ξ) = 0)
    (hsurj : Function.Surjective fun w : ℝ × PuncturedSections d hC p =>
      fderiv ℝ (rectangleEquation h Φ J) ((r, δ), ξ) ((0, w.1), w.2))
    (hF : ((fderiv ℝ (rectangleEquation h Φ J) ((r, δ), ξ)).comp
      (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))).IsFredholm)
    (hμ : ∀ (hh : 0 < h + δ)
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) (torus fun k => range (a k))
        (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
        x y z v) u) (μ : ℤ),
      Polygon.IsRectangleClassIndex a b c e (rectangleClassAt (tanh_heights hh) u hu) μ →
      ((fderiv ℝ (rectangleEquation h Φ J) ((r, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p))).toLinearMap.index = μ) :
    IsRegularRectangle a b c e p (J r) (h + δ, u) := by
  have hw := fderiv_rectangleEquation_slice_const (c' := (0 : EuclideanSpace ℝ (Fin 0))) hd hd'
  have hsl : (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => J r)
        ((0, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ) (PuncturedSections d hC p)) =
      (fderiv ℝ (rectangleEquation h Φ J) ((r, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (P × ℝ) (PuncturedSections d hC p)) :=
    ContinuousLinearMap.ext fun η => hw (0, η)
  refine ⟨x, y, z, v, h, δ, Φ, Ψ, V₀, W₀, ρ, R, hC, ξ, hs, hc, rfl, hh, hδ, hb, ?_, ?_, ?_, ?_⟩
  · rw [rectangleEquation_const]
    exact hzero
  · rw [surjective_iff_height_section]
    simpa only [hw] using hsurj
  · rw [hsl]
    exact hF
  · intro hh' hu μ hμ'
    rw [hsl]
    exact hμ hh' hu μ hμ'

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {σ : Fin 4 → ℝ → ℝ}
  {𝒥 : Type*} [TopologicalSpace 𝒥] {fam : 𝒥 → RectangleFields S d} {O : Set (ℝ × ℂ)}
  [T2Space (SymmetricProductSpace S d)]

omit [T2Space (SymmetricProductSpace S d)] in
/-- Near a zero at which the derivative is onto and that in the section is Fredholm, the latter
stays Fredholm of one index, and the parameters of zeros at which the derivative in the height
and the section is not onto are null. -/
theorem exists_nhds_null_rectangle_parameters (hp : 2 < p) (hp' : p ≠ ⊤) {m : ℕ}
    {J : EuclideanSpace ℝ (Fin m) → RectangleFields S d}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)}
    (hab : IsPuncturedCoeff ({0, h} : Finset ℝ) U ρ R (rectangleLead h Φ J) (rectangleZero h Φ J))
    {δ : ℝ} {ξ : PuncturedSections d hC p}
    (hz : (((0 : EuclideanSpace ℝ (Fin m)), δ), ξ) ∈ puncturedDomain (p := p) U ρ)
    (hF : ((fderiv ℝ (rectangleEquation h Φ J) ((0, δ), ξ)).comp (ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin m) × ℝ) (PuncturedSections d hC p))).IsFredholm)
    (hsurj : Function.Surjective (fderiv ℝ (rectangleEquation h Φ J) ((0, δ), ξ))) :
    ∃ U₁ ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin m)), ∃ O₁ ∈ 𝓝 (δ, ξ),
      (∀ r ∈ U₁, ∀ w ∈ O₁, ((r, w.1), w.2) ∈ puncturedDomain (p := p) U ρ ∧
        ((fderiv ℝ (rectangleEquation h Φ J) ((r, w.1), w.2)).comp (ContinuousLinearMap.inr ℝ
          (EuclideanSpace ℝ (Fin m) × ℝ) (PuncturedSections d hC p))).IsFredholm ∧
        ((fderiv ℝ (rectangleEquation h Φ J) ((r, w.1), w.2)).comp (ContinuousLinearMap.inr ℝ
          (EuclideanSpace ℝ (Fin m) × ℝ) (PuncturedSections d hC p))).toLinearMap.index =
        ((fderiv ℝ (rectangleEquation h Φ J) ((0, δ), ξ)).comp (ContinuousLinearMap.inr ℝ
          (EuclideanSpace ℝ (Fin m) × ℝ) (PuncturedSections d hC p))).toLinearMap.index) ∧
      volume {r | r ∈ U₁ ∧ ∃ w ∈ O₁, rectangleEquation h Φ J ((r, w.1), w.2) = 0 ∧
        ¬ Function.Surjective fun v : ℝ × PuncturedSections d hC p =>
          fderiv ℝ (rectangleEquation h Φ J) ((r, w.1), w.2) ((0, v.1), v.2)} = 0 := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  have hopenD := Punctured.isOpen_puncturedDomain (d := d) (hC := hC) hp hp' hab.isOpen ρ
  have hsm := contDiffOn_rectangleEquation (hC := hC) hp hp' hab
  let G : (EuclideanSpace ℝ (Fin m) × (ℝ × PuncturedSections d hC p)) ≃L[ℝ]
      ((EuclideanSpace ℝ (Fin m) × ℝ) × PuncturedSections d hC p) :=
    (ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin m)) ℝ
      (PuncturedSections d hC p)).symm
  let F := rectangleEquation (hC := hC) (p := p) h Φ J ∘ G
  have hFd : ∀ q, fderiv ℝ F q = (fderiv ℝ (rectangleEquation h Φ J) (G q)).comp
      (G : (EuclideanSpace ℝ (Fin m) × (ℝ × PuncturedSections d hC p)) →L[ℝ] _) := fun q =>
    G.comp_right_fderiv
  set z₁ : EuclideanSpace ℝ (Fin m) × (ℝ × PuncturedSections d hC p) := (0, (δ, ξ))
  have hs₁ : Function.Surjective (fderiv ℝ F z₁) := by
    rw [hFd]
    exact hsurj.comp G.surjective
  have : FiniteDimensional ℝ ((fderiv ℝ F z₁).comp (ContinuousLinearMap.inr ℝ
      (EuclideanSpace ℝ (Fin m)) (ℝ × PuncturedSections d hC p))).ker := by
    have : FiniteDimensional ℝ (((fderiv ℝ F z₁).comp (ContinuousLinearMap.inr ℝ
        (EuclideanSpace ℝ (Fin m)) (ℝ × PuncturedSections d hC p))).comp
          (ContinuousLinearMap.inr ℝ ℝ (PuncturedSections d hC p))).ker := by
      rw [hFd]
      exact hF.finite_ker
    exact finiteDimensional_ker_of_comp_inr _
  obtain ⟨O₁, hO₁, hzO, hOD, hnull⟩ := exists_nhds_null_singular_parameters volume
    (hopenD.preimage G.continuous) (hsm.comp G.contDiff.contDiffOn fun q hq => hq) hz hs₁
  have hev : ∀ᶠ q in 𝓝 z₁, q ∈ O₁ ∧ _ := (hO₁.eventually_mem hzO).and
    ((G.continuous.continuousAt (x := z₁)).eventually (eventually_isFredholm_slice hp hp' hab hz hF))
  obtain ⟨U₁, hU₁, O', hO', hsub⟩ := mem_nhds_prod_iff.1 hev
  refine ⟨U₁, hU₁, O', hO', fun r hr w hw => ?_, measure_mono_null ?_ hnull⟩
  · obtain ⟨hm, hfr⟩ := hsub (mk_mem_prod hr hw)
    exact ⟨hOD hm, hfr⟩
  · rintro r ⟨hr, w, hw, hz0, hns⟩
    refine ⟨(r, w), ⟨(hsub (mk_mem_prod hr hw)).1, hz0, fun hs => hns ?_⟩, rfl⟩
    rw [hFd] at hs
    exact hs

/-- **Null singular parameters at one rectangle.**  Where a family in given directions has an onto
derivative at the band section of a rectangle of a piece, its small parameters with a rectangle
of the piece near this one that is not regular are null. -/
theorem isNullSingularAt_rectangle_of_surjective (D : RectangleDirections V g P σ fam O)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : ((torus fun k => range (a k)) ∩ torus fun k => range (b k)).Finite)
    (hfbc : ((torus fun k => range (b k)) ∩ torus fun k => range (c k)).Finite)
    (hfcd : ((torus fun k => range (c k)) ∩ torus fun k => range (e k)).Finite)
    (hfad : ((torus fun k => range (a k)) ∩ torus fun k => range (e k)).Finite)
    {N : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)}
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    {piece : 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y z v, IsSmoothRectangle (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      (fam K) x y z v w.1 w.2)
    (hsec : HasNearbyRectangleSections a b c e p fam piece) (hh : 1 / 5 ≤ h)
    (hc : IsRectangleChart (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) h x y z v Φ Ψ V₀ W₀ ρ R)
    {J : 𝒥} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hup : (h + δ, u) ∈ piece J)
    (hu : IsSmoothRectangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) (torus fun k => range (e k)) (fam J) x y z v (h + δ) u)
    (hδ : |δ| < bandRadius h) {ξ : PuncturedSections d hC p}
    (hξ : IsBandSection h Φ ρ δ (Punctured.rep ξ) u)
    (hF : ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam J)
      ((0, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
          (PuncturedSections d hC p))).IsFredholm)
    (hμ : ∀ (hh : 0 < h + δ)
      (hu : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * (h + δ))) (torus fun k => range (a k))
        (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
        x y z v) u) (μ : ℤ),
      Polygon.IsRectangleClassIndex a b c e (rectangleClassAt (tanh_heights hh) u hu) μ →
      ((fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam J)
        ((0, δ), ξ)).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ)
          (PuncturedSections d hC p))).toLinearMap.index = μ)
    {m : ℕ} (Y : Fin m → D.Direction)
    (hsurj : Function.Surjective (fderiv ℝ (rectangleEquation h Φ fun r => fam (D.family J Y r))
      ((0, δ), ξ) : (EuclideanSpace ℝ (Fin m) × ℝ) × PuncturedSections d hC p →L[ℝ] _)) :
    TR.IsNullSingularAt piece (fun K => IsRegularRectangle a b c e p (fam K))
      (D.family J Y) (h + δ, u) := by
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := hC) hp hp'
  obtain ⟨U, hU, h0, hJt⟩ := D.smooth J Y
  set Jt : EuclideanSpace ℝ (Fin m) → RectangleFields S d := fun r => fam (D.family J Y r)
    with hJt_def
  have hJt0 : Jt 0 = fam J := congrArg fam (D.family_zero J Y)
  obtain ⟨R', hab⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc U Jt hU hJt
  have hconst : ∀ K : 𝒥, ∀ {δ' : ℝ}, |δ'| < bandRadius h → ∀ {η : PuncturedSections d hC p},
      (∃ r < ρ, ∀ q, ‖Punctured.rep η q‖ ≤ r) →
      DifferentiableAt ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam K)
        ((0, δ'), η) := fun K δ' hδ' η hη =>
    hcoef.differentiableAt hp hp' hh hc isOpen_univ
      ((D.isMovedRectangleFamily K).isSmoothRectangleFamilies 0) (mem_univ _) hδ' hη
  have hopenD := Punctured.isOpen_puncturedDomain (d := d) (hC := hC) hp hp' hab.isOpen ρ
  have hsm := contDiffOn_rectangleEquation (hC := hC) hp hp' hab
  have hz₀ : (((0 : EuclideanSpace ℝ (Fin m)), δ), ξ) ∈
      puncturedDomain (p := p) (U ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨⟨h0, abs_lt.1 hδ⟩, hξ.exists_norm_le⟩
  -- the slice at the centre
  have hd₀ := (hsm.contDiffAt (hopenD.mem_nhds hz₀)).differentiableAt (by simp)
  have hsl : (fderiv ℝ (rectangleEquation h Φ fun _ : EuclideanSpace ℝ (Fin 0) => fam J)
        ((0, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0) × ℝ) (PuncturedSections d hC p)) =
      (fderiv ℝ (rectangleEquation h Φ Jt) ((0, δ), ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m) × ℝ)
          (PuncturedSections d hC p)) := by
    rw [← hJt0]
    refine ContinuousLinearMap.ext fun η => ?_
    exact fderiv_rectangleEquation_slice_const hd₀
      (by rw [hJt0]; exact hconst J hδ hξ.exists_norm_le) (0, η)
  have hF₀ := hF
  rw [hsl] at hF hμ
  obtain ⟨U₁, hU₁, O', hO', hsub, hnull⟩ :=
    exists_nhds_null_rectangle_parameters hp hp' hab hz₀ hF hsurj
  have ht : Tendsto (fun q : EuclideanSpace ℝ (Fin m) ×
      (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) => (D.family J Y q.1, q.2))
      (𝓝 0 ×ˢ 𝓝 (h + δ, u)) (𝓝 (J, (h + δ, u))) := by
    have hc0 := (D.continuousAt_family J Y).tendsto
    rw [D.family_zero] at hc0
    exact (hc0.comp tendsto_fst).prodMk_nhds tendsto_snd
  obtain ⟨s, hs, N', hN', hsubN⟩ := mem_prod_iff.1
    (ht.eventually (hsec J x y z v h δ hC u hup hh hδ hu Φ Ψ V₀ W₀ ρ R hc ξ hξ hF₀ O' hO'))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hU₁)
  refine ⟨_, inter_mem hN' ((eventually_rectangle_vertices_eq hfab hfbc hfcd hfad hu.2.1).and
    (eventually_rectangleClassAt_near hN hopen hdiag hu.1 hu.2.1)), ε, hε,
    measure_mono_null ?_ hnull⟩
  rintro r ⟨hr, ⟨h', w⟩, ⟨hwp, hwN, hwv, hwc⟩, hnot⟩
  obtain ⟨x', y', z', v', hw⟩ := hmem _ _ hwp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hwv x' y' z' v' hw.1 hw.2.1
  obtain ⟨hrs, hrU⟩ := hball (mem_ball_zero_iff.2 hr)
  obtain ⟨η, hη, hwη, hzero⟩ := hsubN (mk_mem_prod hrs hwN) hwp hw
  obtain ⟨hzD, hzF, hzμ⟩ := hsub r hrU _ hη
  obtain ⟨δ', rfl⟩ : ∃ δ', h' = h + δ' := ⟨h' - h, by ring⟩
  simp only [add_sub_cancel_left] at hη hwη hzero hzD hzF hzμ
  obtain ⟨⟨-, hδ'⟩, hηb⟩ := hzD
  have hd := (hsm.contDiffAt (hopenD.mem_nhds (hsub r hrU _ hη).1)).differentiableAt (by simp)
  have hd' := hconst (D.family J Y r) (abs_lt.2 hδ') hηb
  refine ⟨hrU, (δ', η), hη, hzero, fun hs' => hnot ?_⟩
  refine isRegularRectangle_of_family (J := Jt) (r := r) hh hw hc (abs_lt.2 hδ') hwη hd hd' hzero
    hs' hzF fun hh' hu' μ hμ' => ?_
  rw [hwc hh' hu'] at hμ'
  exact hzμ.trans (hμ hu.1 hu.2.1 μ hμ')

/-- **Null sets of singular parameters.**  Every rectangle of a piece at whose height the
directions reach the circle has a neighbourhood and finitely many directions so that for all
families in directions containing these the singular parameters are null at every rectangle of
the piece near it. -/
theorem exists_finset_isNullSingularAt_rectangle (D : RectangleDirections V g P σ fam O)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : ((torus fun k => range (a k)) ∩ torus fun k => range (b k)).Finite)
    (hfbc : ((torus fun k => range (b k)) ∩ torus fun k => range (c k)).Finite)
    (hfcd : ((torus fun k => range (c k)) ∩ torus fun k => range (e k)).Finite)
    (hfad : ((torus fun k => range (a k)) ∩ torus fun k => range (e k)).Finite)
    {N : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)}
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N) (hO : IsOpen O)
    (hdisj : Disjoint (closure V) ((torus fun k => range (a k)) ∪ (torus fun k => range (b k)) ∪
      (torus fun k => range (c k)) ∪ (torus fun k => range (e k))))
    (htriple : (torus fun k => range (a k)) ∩ (torus fun k => range (b k)) ∩
      (torus fun k => range (c k)) = ∅)
    (hcharts : HasRectangleCharts a b c e V g P σ p)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hfred : HasRectangleFredholmIndex a b c e V g P σ p)
    {piece : 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    (hmem : ∀ K, ∀ w ∈ piece K, ∃ x y z v, IsSmoothRectangle (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      (fam K) x y z v w.1 w.2)
    (hreach : ∀ K, ∀ w ∈ piece K, 1 / 5 ≤ w.1 ∧
      ∃ q : ℂ, ‖q‖ = 1 ∧ q ∈ closure {q | q ∈ ball (0 : ℂ) 1 ∧ (w.1, q) ∈ O})
    (hsec : HasNearbyRectangleSections a b c e p fam piece) (J : 𝒥)
    {w : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} (hw : w ∈ piece J) :
    ∃ Ys : Finset D.Direction, ∃ M ∈ 𝓝 w,
      ∀ {m : ℕ} (Y : Fin m → D.Direction), ↑Ys ⊆ range Y → ∀ q ∈ piece J ∩ M,
        TR.IsNullSingularAt piece (fun K => IsRegularRectangle a b c e p (fam K))
          (D.family J Y) q := by
  obtain ⟨h, u⟩ := w
  obtain ⟨hh, hpt⟩ := hreach J _ hw
  obtain ⟨x, y, z, v, hd⟩ := hmem J _ hw
  obtain ⟨Φ, Ψ, V₀, W₀, ρ, R, hc, ξ₀, hξ₀⟩ :=
    hcharts (fam J) (D.isMovedRectangleFamily J) x y z v h hh u hd
  have := Punctured.completeSpace_puncturedSections (d := d) (hC := isSpaced_pair hh) hp hp'
  have hJF := D.isMovedRectangleFamily J
  obtain ⟨R₀, hab⟩ := hcoef x y z v h hh Φ Ψ V₀ W₀ ρ R hc univ
    (fun _ : EuclideanSpace ℝ (Fin 0) => fam J) isOpen_univ (hJF.isSmoothRectangleFamilies 0)
  have hr0 := bandRadius_pos hc.height_pos
  have hz : (((0 : EuclideanSpace ℝ (Fin 0)), (0 : ℝ)), ξ₀) ∈ puncturedDomain (p := p)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ :=
    ⟨⟨mem_univ _, by simp [hr0]⟩, (isBandSection_zero.2 hξ₀).exists_norm_le⟩
  have hsec0 := fderiv_rectangleEquation_section
    ((contDiffAt_rectangleEquation hp hp' hab hz).differentiableAt (by simp))
  obtain ⟨hF₀, hμ₀⟩ := hfred (fam J) hJF x y z v h _ u hh hd Φ Ψ V₀ W₀ ρ R hc ξ₀ hξ₀
  rw [← hsec0] at hF₀ hμ₀
  have hι : Continuous fun q : ℝ × PuncturedSections d (isSpaced_pair hh) p =>
      (((0 : EuclideanSpace ℝ (Fin 0)), q.1), q.2) := by fun_prop
  have hnf := (hι.continuousAt (x := ((0 : ℝ), ξ₀))).eventually
    (eventually_isFredholm_slice hp hp' hab hz hF₀)
  obtain ⟨Ys, hev⟩ := exists_finset_surjective_rectangle D hp hp' hO hdisj htriple hcoef hfred
    hsec hh hpt hc hw hd hξ₀ hnf
  refine ⟨Ys, _, hev.and ((eventually_rectangle_vertices_eq hfab hfbc hfcd hfad hd.2.1).and
    (eventually_rectangleClassAt_near hN hopen hdiag hd.1 hd.2.1)), fun {m} Y hY q hq => ?_⟩
  obtain ⟨hqp, hsurj, hends, hcl⟩ := hq
  obtain ⟨x', y', z', v', hdq⟩ := hmem J q hqp
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hends x' y' z' v' hdq.1 hdq.2.1
  obtain ⟨ξ, hδ, ⟨hF, hi⟩, hξ, hs⟩ := hsurj hqp hdq
  obtain ⟨h', u'⟩ := q
  obtain ⟨δ, rfl⟩ : ∃ δ, h' = h + δ := ⟨h' - h, by ring⟩
  simp only [add_sub_cancel_left] at hδ hξ hs hF hi
  exact isNullSingularAt_rectangle_of_surjective D hp hp' hfab hfbc hfcd hfad hN hopen hdiag
    hcoef hmem hsec hh hc hqp hdq hδ hξ hF
    (fun hh' hu' μ hμ => hi.trans (hμ₀ hd.1 hd.2.1 μ (hcl hh' hu' ▸ hμ))) Y (hs Y hY)

variable [CompactSpace S] [BaireSpace 𝒥] [FirstCountableTopology 𝒥]

/-- **Generic regularity of rectangles.**  In a space of families with directions reaching the
circle at the heights of countably many compact pieces in which regularity persists, the families
with all rectangles of all pieces regular contain a dense countable intersection of open sets. -/
theorem exists_isGδ_dense_regular_rectangle (D : RectangleDirections V g P σ fam O)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hfab : ((torus fun k => range (a k)) ∩ torus fun k => range (b k)).Finite)
    (hfbc : ((torus fun k => range (b k)) ∩ torus fun k => range (c k)).Finite)
    (hfcd : ((torus fun k => range (c k)) ∩ torus fun k => range (e k)).Finite)
    (hfad : ((torus fun k => range (a k)) ∩ torus fun k => range (e k)).Finite)
    {N : Set (SymmetricProductSpace S d × SymmetricProductSpace S d)}
    (hN : JoinsCloseMaps ![torus fun k => range (a k), torus fun k => range (b k),
      torus fun k => range (c k), torus fun k => range (e k)] N)
    (hopen : IsOpen N) (hdiag : ∀ q, (q, q) ∈ N) (hO : IsOpen O)
    (hdisj : Disjoint (closure V) ((torus fun k => range (a k)) ∪ (torus fun k => range (b k)) ∪
      (torus fun k => range (c k)) ∪ (torus fun k => range (e k))))
    (htriple : (torus fun k => range (a k)) ∩ (torus fun k => range (b k)) ∩
      (torus fun k => range (c k)) = ∅)
    (hcharts : HasRectangleCharts a b c e V g P σ p)
    (hcoef : HasRectangleCoefficients a b c e V g P σ)
    (hfred : HasRectangleFredholmIndex a b c e V g P σ p)
    {pieces : ℕ → 𝒥 → Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))}
    (hmem : ∀ k K, ∀ w ∈ pieces k K, ∃ x y z v, IsSmoothRectangle (torus fun k => range (a k))
      (torus fun k => range (b k)) (torus fun k => range (c k)) (torus fun k => range (e k))
      (fam K) x y z v w.1 w.2)
    (hreach : ∀ k K, ∀ w ∈ pieces k K, 1 / 5 ≤ w.1 ∧
      ∃ q : ℂ, ‖q‖ = 1 ∧ q ∈ closure {q | q ∈ ball (0 : ℂ) 1 ∧ (w.1, q) ∈ O})
    (hsec : ∀ k, HasNearbyRectangleSections a b c e p fam (pieces k))
    (hcpt : ∀ k, TR.IsSeqCompactFamily (pieces k))
    (hreg : ∀ k, TR.IsRegularityOpen (pieces k) fun K => IsRegularRectangle a b c e p (fam K)) :
    ∃ G : Set 𝒥, IsGδ G ∧ Dense G ∧
      ∀ J ∈ G, ∀ k, ∀ w ∈ pieces k J, IsRegularRectangle a b c e p (fam J) w := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace S d) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin d → ℂ) _
  exact TR.exists_isGδ_dense_regular (Reg := fun K => IsRegularRectangle a b c e p (fam K))
    (fun J {_} y => D.family J y) (fun J _ y => D.family_zero J y)
    (fun J _ y => D.continuousAt_family J y) hcpt hreg fun k J _ hw =>
      exists_finset_isNullSingularAt_rectangle D hp hp' hfab hfbc hfcd hfad hN hopen hdiag hO
        hdisj htriple hcharts hcoef hfred (hmem k) (hreach k) (hsec k) J hw

end FloerAnalysis
