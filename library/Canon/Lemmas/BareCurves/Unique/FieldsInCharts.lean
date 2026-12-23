/-
Fields along a curve and differences of near maps, in charts.
-/
import Canon.Lemmas.BareCurves.Linear.FieldMaps
import Canon.Lemmas.BareCurves.Linear.Variation
import Canon.Lemmas.BareCurves.NearMaps
import Canon.Lemmas.BareCurves.Unique.Charts
import Canon.Lemmas.BareCurves.Unique.Coordinates
import Canon.Lemmas.BareCurves.Unique.Differences

/-!
# Fields along a curve in charts

Fields along a curve, their linearised equation, complex tangent planes and coordinates near the
curve, written in charts of the surface and of the space.

## Main definitions

* `BareCurves.fieldInCharts`: a field along a curve in charts.
* `BareCurves.jetSize`: the size of a field with its first derivatives.
* `BareCurves.IsSmallForm`: forms that are small compared with fields.
* `BareCurves.difference`: the difference of two near maps as a field along the curve.

## Main results

* `BareCurves.linearisedEquation_inCharts`: the linearised equation in charts.
* `BareCurves.exists_structureInChart_eq`: complex tangent planes in charts.
-/

open Asymptotics Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The field `w` along `u` in the charts at `p₀` and `u p₀`. -/
def fieldInCharts (u : S → X) (p₀ : S) (w : S → E) (y : EuclideanSpace ℝ (Fin 2)) : E :=
  let p := (extChartAt (𝓡∂ 2) p₀).symm y
  tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p) (w p)

/-- The size of the field `w` at `p`, with its first derivatives, in the charts at `p₀`. -/
def jetSize (u : S → X) (p₀ : S) (w : S → E) (p : S) : ℝ :=
  ‖fieldInCharts u p₀ w (extChartAt (𝓡∂ 2) p₀ p)‖ +
    ‖fderivWithin ℝ (fieldInCharts u p₀ w) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) p₀ p)‖

/-- The forms `f t` are small compared with the fields `ν t` and their first derivatives, near each
point of the surface and at the end of `l`. -/
def IsSmallForm [IsManifold (𝓡∂ 2) ∞ S] {T : Type*} (u : S → X) (l : Filter T) (ν : T → S → E)
    (f : T → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) : Prop :=
  ∀ p₀, (fun q : T × S => (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u q.2) (u p₀)
    (u q.2)).comp ((f q.1 q.2).comp (tangentCoordChange (𝓡∂ 2) p₀ q.2 q.2))) =o[l ×ˢ 𝓝 p₀]
      fun q => jetSize u p₀ (ν q.1) q.2

/-- Smooth fields are smooth in charts. -/
theorem contMDiffAt_inChart_of_isSmoothAlong {u : S → X} {w : S → E} (hw : IsSmoothAlong u w)
    {p : S} {x₀ : X} (hx : u p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ (fun q => tangentCoordChange 𝓘(ℝ, E) (u q) x₀ (u q) (w q)) p := by
  rw [extChartAt_source] at hx
  exact ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).contMDiffAt_iff
    (f := fun p => (⟨u p, w p⟩ : TangentBundle 𝓘(ℝ, E) X)) (by simpa using hx)).1 (hw p) |>.2

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {i : M → X} {u : S → X} {g : X → F}
  {a : S → F →L[ℝ] E} {p p₀ : S}

/-- The difference of `w p` and `v p` in the coordinates `g`, `a`. -/
def difference (g : X → F) (a : S → F →L[ℝ] E) (v w : S → X) (p : S) : E :=
  a p (g (w p) - g (v p))

/-- The functions `g` are smooth in charts. -/
theorem IsCoordinates.contDiffAt (hg : IsCoordinates i u g a univ) {x₀ : X} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    ContDiffAt ℝ ∞ (fun z => g ((extChartAt 𝓘(ℝ, E) x₀).symm z)) z :=
  (hg.contMDiff.contMDiffAt.comp z ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
    (extChartAt_target_mem_nhds' hz))).contDiffAt

/-- The derivative of a function in a chart of `X`. -/
theorem fderiv_comp_extChartAt_symm (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g) {x x₀ : X}
    (hx : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    fderiv ℝ (fun z => g ((extChartAt 𝓘(ℝ, E) x₀).symm z)) (extChartAt 𝓘(ℝ, E) x₀ x) =
      (show E →L[ℝ] F from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) g x).comp
        (tangentCoordChange 𝓘(ℝ, E) x₀ x x) := by
  have h1 := fderivWithin_comp_symm (I := 𝓘(ℝ, E)) ((extChartAt 𝓘(ℝ, E) x₀).map_source hx)
    ((extChartAt 𝓘(ℝ, E) x₀).left_inv hx) (hg.mdifferentiableAt (by simp))
  rwa [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h1

/-- The linear maps along the curve are left inverse to the derivatives of `g`, in charts. -/
theorem IsCoordinates.apply_fderiv (hg : IsCoordinates i u g a univ) {x₀ : X}
    (hx : u p ∈ (extChartAt 𝓘(ℝ, E) x₀).source) (e : E) :
    tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p) (a p (fderiv ℝ
      (fun z => g ((extChartAt 𝓘(ℝ, E) x₀).symm z)) (extChartAt 𝓘(ℝ, E) x₀ (u p)) e)) = e := by
  have h2 := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  rw [fderiv_comp_extChartAt_symm hg.contMDiff hx]
  refine (congrArg (tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p)) (hg.apply_mfderiv p (mem_univ p)
    (tangentCoordChange 𝓘(ℝ, E) x₀ (u p) (u p) e))).trans ?_
  exact (tangentCoordChange_comp ⟨⟨hx, h2⟩, hx⟩).trans (tangentCoordChange_self hx)

/-- Differences of maps near the curve in charts. -/
theorem fieldInCharts_difference {v w : S → X} {y : EuclideanSpace ℝ (Fin 2)}
    (hv : v ((extChartAt (𝓡∂ 2) p₀).symm y) ∈ (extChartAt 𝓘(ℝ, E) (u p₀)).source)
    (hw : w ((extChartAt (𝓡∂ 2) p₀).symm y) ∈ (extChartAt 𝓘(ℝ, E) (u p₀)).source) :
    let p := (extChartAt (𝓡∂ 2) p₀).symm y
    let G (z : E) : F := g ((extChartAt 𝓘(ℝ, E) (u p₀)).symm z)
    fieldInCharts u p₀ (difference g a v w) y =
      (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p)).comp (a p)
        (G (extChartAt 𝓘(ℝ, E) (u p₀) (w p)) - G (extChartAt 𝓘(ℝ, E) (u p₀) (v p))) := by
  intro p G
  simp only [fieldInCharts, difference, G, p, (extChartAt 𝓘(ℝ, E) (u p₀)).left_inv hv,
    (extChartAt 𝓘(ℝ, E) (u p₀)).left_inv hw]
  rfl

/-- Differences of maps are smooth fields. -/
theorem IsCoordinates.isSmoothAlong [FiniteDimensional ℝ F] (hg : IsCoordinates i u g a univ)
    {v w : S → X} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) (hw : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ w) :
    IsSmoothAlong u (difference g a v w) :=
  contMDiff_field_of_apply (h := id) (fun c p => hg.contMDiffAt p (mem_univ p) c) contMDiff_id
    ((hg.contMDiff.comp hw).sub (hg.contMDiff.comp hv))

/-- The linear maps along the curve are smooth in charts. -/
theorem IsCoordinates.contDiffWithinAt [IsManifold (𝓡∂ 2) ∞ S] [FiniteDimensional ℝ F]
    (hg : IsCoordinates i u g a univ) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (extChartAt (𝓡∂ 2) p₀).target) {x₀ : X}
    (hx : u ((extChartAt (𝓡∂ 2) p₀).symm y) ∈ (extChartAt 𝓘(ℝ, E) x₀).source) :
    ContDiffWithinAt ℝ ∞ (fun y => let p := (extChartAt (𝓡∂ 2) p₀).symm y
      (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p)).comp (a p))
        (range (𝓡∂ 2)) y := by
  refine contMDiffWithinAt_iff_contDiffWithinAt.1 (ContMDiffAt.comp_contMDiffWithinAt
    (g := fun p => (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u p) x₀ (u p)).comp (a p)) y
      (contMDiffAt_clm fun c => ?_) (contMDiffWithinAt_extChartAt_symm_range p₀ hy))
  exact contMDiffAt_inChart_of_isSmoothAlong (fun q => hg.contMDiffAt q (mem_univ q) c) hx

/-- Near a curve, points with the same coordinates are equal. -/
theorem IsCoordinates.eventually_eq [FiniteDimensional ℝ F] (hg : IsCoordinates i u g a univ)
    (p : S) :
    ∀ᶠ q in 𝓝 (p, u p, u p), a q.1 (g q.2.1 - g q.2.2) = 0 → q.2.1 = q.2.2 := by
  set ψ := extChartAt 𝓘(ℝ, E) (u p)
  have hx := mem_extChartAt_source (I := 𝓘(ℝ, E)) (u p)
  let A (q : S) : F →L[ℝ] E :=
    (show E →L[ℝ] E from tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)).comp (a q)
  have hA : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, F →L[ℝ] E) ∞ A p := contMDiffAt_clm fun c =>
    contMDiffAt_inChart_of_isSmoothAlong (fun q => hg.contMDiffAt q (mem_univ q) c) hx
  have h0 (f : S × X × X → X) (hf : Continuous f) (hfp : f (p, u p, u p) = u p) :
      Tendsto (fun q => ψ (f q)) (𝓝 (p, u p, u p)) (𝓝 (ψ (u p))) := by
    have h := hf.tendsto (p, u p, u p)
    rw [hfp] at h
    exact (continuousAt_extChartAt (u p)).tendsto.comp h
  have h1 := h0 (fun q => q.2.1) (continuous_fst.comp continuous_snd) rfl
  have h2 := h0 (fun q => q.2.2) (continuous_snd.comp continuous_snd) rfl
  have h3 := isLittleO_apply_sub (G := fun z => g (ψ.symm z))
    (hA.continuousAt.tendsto.comp (continuous_fst.tendsto (p, u p, u p)))
    (hg.contDiffAt (mem_extChartAt_target (u p))) (hg.apply_fderiv hx) h2 h1
  have h4 : ∀ᶠ q in 𝓝 (p, u p, u p), q.2.1 ∈ ψ.source ∧ q.2.2 ∈ ψ.source :=
    (continuous_snd.tendsto (p, u p, u p)).eventually
      (prod_mem_nhds (extChartAt_source_mem_nhds (u p)) (extChartAt_source_mem_nhds (u p)))
  filter_upwards [isLittleO_iff.1 h3 (c := 1 / 2) (by norm_num), h4] with q hq h5 h6
  refine ψ.injOn h5.1 h5.2 (sub_eq_zero.1 (norm_eq_zero.1 ?_))
  simp only [Function.comp_apply, ψ.left_inv h5.1, ψ.left_inv h5.2, A,
    ContinuousLinearMap.comp_apply, h6, map_zero, zero_sub, norm_neg] at hq
  linarith [norm_nonneg (ψ q.2.1 - ψ q.2.2)]

end Coordinates

variable [BorderedRiemannSurface S] {J : EndoField E X} {u : S → X} {w : S → E} {p₀ p : S}

/-- The linearised equation in charts. -/
theorem linearisedEquation_inCharts (hJ : IsAlmostComplexStructure J) (hw : IsSmoothAlong u w)
    (hu : ∀ v, curveDeriv u p (turn v) = structureAt J (u p) (curveDeriv u p v))
    (hp : p ∈ (extChartAt (𝓡∂ 2) p₀).source) (hx : u p ∈ (extChartAt 𝓘(ℝ, E) (u p₀)).source) :
    let φ := extChartAt (𝓡∂ 2) p₀
    let c (y : EuclideanSpace ℝ (Fin 2)) : E := extChartAt 𝓘(ℝ, E) (u p₀) (u (φ.symm y))
    let D := fderivWithin ℝ (fieldInCharts u p₀ w) (range (𝓡∂ 2)) (φ p)
    (tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p)).comp ((linearisedEquation J u w p).comp
        (tangentCoordChange (𝓡∂ 2) p₀ p p)) =
      D + (structureInChart J (u p₀) (c (φ p))).comp (D.comp turn) +
        (fderiv ℝ (structureInChart J (u p₀)) (c (φ p)) (fieldInCharts u p₀ w (φ p))).comp
          ((fderivWithin ℝ c (range (𝓡∂ 2)) (φ p)).comp turn) := by
  intro φ c D
  ext v
  have h1 := tangentCoordChange_linearisedEquation hJ hw hu hx (tangentCoordChange (𝓡∂ 2) p₀ p p v)
  have h2 := fderivWithin_comp_symm (φ.map_source hp) (φ.left_inv hp)
    ((contMDiffAt_inChart_of_isSmoothAlong hw hx).mdifferentiableAt (by simp))
  have h3 : tangentCoordChange (𝓡∂ 2) p₀ p p (turn v) = turn (tangentCoordChange (𝓡∂ 2) p₀ p p v) :=
    tangentCoordChange_turn hp (mem_extChartAt_source p) v
  have h4 := fderivWithin_comp_symm (φ.map_source hp) (φ.left_inv hp)
    ((contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) (by rwa [extChartAt_source] at hx)).comp p
      (contMDiff_field_iff.1 hw p).1 |>.mdifferentiableAt (by simp))
  have h5 : (extChartAt (𝓡∂ 2) p₀).symm (φ p) = p := φ.left_inv hp
  have h6 : fieldInCharts u p₀ w (φ p) = tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p) (w p) := by
    simp only [fieldInCharts, h5]
  have h7 : c (φ p) = extChartAt 𝓘(ℝ, E) (u p₀) (u p) := by simp only [c, φ, h5]
  refine h1.trans ?_
  rw [← h3]
  change _ = D v + structureInChart J (u p₀) (c (φ p)) (D (turn v)) +
    fderiv ℝ (structureInChart J (u p₀)) (c (φ p)) (fieldInCharts u p₀ w (φ p))
      (fderivWithin ℝ c (range (𝓡∂ 2)) (φ p) (turn v))
  rw [show D = _ from h2, show fderivWithin ℝ c (range (𝓡∂ 2)) (φ p) = _ from h4, h6, h7]
  rfl

/-- Complex planes in charts. -/
theorem exists_structureInChart_eq {v : S → X} {x₀ : X} {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (extChartAt (𝓡∂ 2) p₀).target)
    (hv : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) v ((extChartAt (𝓡∂ 2) p₀).symm y))
    (hx : v ((extChartAt (𝓡∂ 2) p₀).symm y) ∈ (extChartAt 𝓘(ℝ, E) x₀).source)
    (h : ∀ p a, structureAt J (v p) (curveDeriv v p a) ∈ range (curveDeriv (E := E) v p))
    (a : EuclideanSpace ℝ (Fin 2)) :
    let c (y : EuclideanSpace ℝ (Fin 2)) : E :=
      extChartAt 𝓘(ℝ, E) x₀ (v ((extChartAt (𝓡∂ 2) p₀).symm y))
    let D := fderivWithin ℝ c (range (𝓡∂ 2)) y
    ∃ a', structureInChart J x₀ (c y) (D a) = D a' := by
  intro c D
  set p := (extChartAt (𝓡∂ 2) p₀).symm y with hp
  obtain ⟨b, hb⟩ := h p (tangentCoordChange (𝓡∂ 2) p₀ p p a)
  have h1 := mem_extChartAt_source (I := 𝓡∂ 2) p
  have h2 : D = _ := fderivWithin_inCharts hy rfl hv hx
  refine ⟨tangentCoordChange (𝓡∂ 2) p p₀ p b, ?_⟩
  rw [h2]
  refine (structureInChart_tangentCoordChange (mem_extChartAt_source _) hx _).trans ?_
  refine congrArg (tangentCoordChange 𝓘(ℝ, E) (v p) x₀ (v p)) ?_
  rw [structureInChart_self]
  refine hb.symm.trans (congrArg (curveDeriv (E := E) v p) ?_)
  exact ((tangentCoordChange_comp ⟨⟨h1, (extChartAt (𝓡∂ 2) p₀).map_target hy⟩, h1⟩).trans
    (tangentCoordChange_self h1)).symm

end BareCurves
