/-
Centred complex coordinates on a smooth marked surface, as topological charts.
-/
import Canon.MarkedSurface.CurveDiagram
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.CurveGraph
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PushFamily

/-!
# Complex coordinates on a smooth marked surface

The preferred chart at a point, centred there and read in `ℂ` with the inward coordinate as
imaginary part, restricts to a topological chart in the plane at an interior point and in the
closed upper half-plane at a boundary point. A local description of a subset in such coordinates
makes it planar or half planar at the point.

## Main definitions

* `Canon.MarkedSurface.complexCoords x`: the coordinates.

## Main results

* `Canon.MarkedSurface.exists_planeChart`, `Canon.MarkedSurface.exists_halfChart`;
* `Canon.MarkedSurface.planarAt_of_coords`, `Canon.MarkedSurface.halfPlanarAt_of_coords`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-- The plane read in `ℂ`, the first coordinate as imaginary part. -/
def planeToComplex : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  (((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)).trans Complex.equivRealProdCLM.symm

lemma planeToComplex_im (v : EuclideanSpace ℝ (Fin 2)) : (planeToComplex v).im = v 0 := by
  show (Complex.equivRealProdCLM.symm (v 1, v 0)).im = v 0
  rfl

/-- The model half-plane as the closed upper half of `ℂ`. -/
def halfSpaceToHalfPlane : EuclideanHalfSpace 2 ≃ₜ _root_.MarkedSurface.halfPlane where
  toFun p := ⟨planeToComplex p.val, by
    show 0 ≤ (planeToComplex p.val).im
    rw [planeToComplex_im]
    exact p.2⟩
  invFun z := ⟨planeToComplex.symm z, by
    rw [← planeToComplex_im, ContinuousLinearEquiv.apply_symm_apply]; exact z.2⟩
  left_inv p := Subtype.ext (planeToComplex.symm_apply_apply p.val)
  right_inv z := Subtype.ext (planeToComplex.apply_symm_apply z)
  continuous_toFun :=
    continuous_induced_rng.2 (planeToComplex.continuous.comp continuous_subtype_val)
  continuous_invFun :=
    continuous_induced_rng.2 (planeToComplex.symm.continuous.comp continuous_subtype_val)

variable {S : MarkedSurface}

/-- The preferred chart at `x`, centred there, read in `ℂ`. -/
def complexCoords (x y : S.carrier) : ℂ :=
  planeToComplex (PlaneCoords.chart x (ContinuousLinearEquiv.refl ℝ _) y)

lemma complexCoords_eq (x y : S.carrier) : complexCoords x y =
    planeToComplex (extChartAt (𝓡∂ 2) x y) - planeToComplex (extChartAt (𝓡∂ 2) x x) := by
  rw [complexCoords, PlaneCoords.chart_apply, ← map_sub]
  rfl

@[simp] lemma complexCoords_self (x : S.carrier) : complexCoords x x = 0 := by
  simp [complexCoords, PlaneCoords.chart_self]

lemma im_complexCoords (x y : S.carrier) :
    (complexCoords x y).im = extChartAt (𝓡∂ 2) x y 0 - extChartAt (𝓡∂ 2) x x 0 := by
  rw [complexCoords_eq, Complex.sub_im, planeToComplex_im, planeToComplex_im]

lemma extChartAt_self_zero_eq {x : S.carrier} (hx : ¬ (𝓡∂ 2).IsInteriorPoint x) :
    extChartAt (𝓡∂ 2) x x 0 = 0 :=
  le_antisymm (not_lt.1 fun h => hx ((isInteriorPoint_iff_chartCoords
    (mem_chartCoords_source x)).2 h)) (chartAt (EuclideanHalfSpace 2) x x).2

lemma im_complexCoords_nonneg {x : S.carrier} (hx : ¬ (𝓡∂ 2).IsInteriorPoint x) (y : S.carrier) :
    0 ≤ (complexCoords x y).im := by
  rw [im_complexCoords, extChartAt_self_zero_eq hx, sub_zero]
  exact (chartAt (EuclideanHalfSpace 2) x y).2

/-- At an interior point the coordinates are a topological chart in the plane. -/
lemma exists_planeChart {x : S.carrier} (hx : (𝓡∂ 2).IsInteriorPoint x) :
    ∃ e : OpenPartialHomeomorph S.carrier ℂ, x ∈ e.source ∧ e x = 0 ∧
      e.source ⊆ (chartAt (EuclideanHalfSpace 2) x).source ∧
      ∀ y ∈ e.source, e y = complexCoords x y := by
  let ι : OpenPartialHomeomorph (EuclideanHalfSpace 2) ℂ :=
    { toFun := fun p => planeToComplex p.val
      invFun := fun z => (𝓡∂ 2).symm (planeToComplex.symm z)
      source := {p | 0 < p.val 0}
      target := {z | 0 < z.im}
      map_source' := fun p (hp : 0 < p.val 0) => by
        show 0 < (planeToComplex p.val).im
        rwa [planeToComplex_im]
      map_target' := fun z (hz : 0 < z.im) => by
        have hz' : 0 < planeToComplex.symm z 0 := by
          rwa [← planeToComplex_im, ContinuousLinearEquiv.apply_symm_apply]
        show 0 < ((𝓡∂ 2) ((𝓡∂ 2).symm (planeToComplex.symm z))) 0
        rw [(𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hz'.le)]
        exact hz'
      left_inv' := fun p _ => by
        show (𝓡∂ 2).symm (planeToComplex.symm (planeToComplex ((𝓡∂ 2) p))) = p
        rw [ContinuousLinearEquiv.symm_apply_apply, (𝓡∂ 2).left_inv]
      right_inv' := fun z (hz : 0 < z.im) => by
        show planeToComplex ((𝓡∂ 2) ((𝓡∂ 2).symm (planeToComplex.symm z))) = z
        rw [(𝓡∂ 2).right_inv, ContinuousLinearEquiv.apply_symm_apply]
        rw [range_modelWithCornersEuclideanHalfSpace]
        show 0 ≤ planeToComplex.symm z 0
        rw [← planeToComplex_im, ContinuousLinearEquiv.apply_symm_apply]
        exact hz.le
      open_source := isOpen_lt continuous_const
        ((PiLp.continuous_apply 2 _ (0 : Fin 2)).comp continuous_subtype_val)
      open_target := isOpen_lt continuous_const Complex.continuous_im
      continuousOn_toFun := (planeToComplex.continuous.comp continuous_subtype_val).continuousOn
      continuousOn_invFun :=
        ((𝓡∂ 2).continuous_symm.comp planeToComplex.symm.continuous).continuousOn }
  refine ⟨((chartAt (EuclideanHalfSpace 2) x).trans ι).transHomeomorph
      (Homeomorph.addRight (-planeToComplex (extChartAt (𝓡∂ 2) x x))),
    ⟨ChartedSpace.mem_chart_source x,
      (isInteriorPoint_iff_chartCoords (mem_chartCoords_source x)).1 hx⟩, ?_,
    fun y hy => hy.1, fun y _ => ?_⟩
  · show planeToComplex (extChartAt (𝓡∂ 2) x x) + -planeToComplex (extChartAt (𝓡∂ 2) x x) = 0
    exact add_neg_cancel _
  · rw [complexCoords_eq, sub_eq_add_neg]
    rfl

/-- At a boundary point the coordinates are a topological chart in the half-plane. -/
lemma exists_halfChart {x : S.carrier} (hx : ¬ (𝓡∂ 2).IsInteriorPoint x) :
    ∃ e : OpenPartialHomeomorph S.carrier _root_.MarkedSurface.halfPlane,
      x ∈ e.source ∧ (e x : ℂ) = 0 ∧ e.source ⊆ (chartAt (EuclideanHalfSpace 2) x).source ∧
      ∀ y ∈ e.source, (e y : ℂ) = complexCoords x y := by
  set c : ℂ := planeToComplex (extChartAt (𝓡∂ 2) x x) with hc
  have hc0 : c.im = 0 := by rw [hc, planeToComplex_im, extChartAt_self_zero_eq hx]
  let sh : _root_.MarkedSurface.halfPlane ≃ₜ _root_.MarkedSurface.halfPlane :=
    { toFun := fun z => ⟨z + -c, by simpa [_root_.MarkedSurface.halfPlane, hc0] using z.2⟩
      invFun := fun z => ⟨z + c, by simpa [_root_.MarkedSurface.halfPlane, hc0] using z.2⟩
      left_inv := fun z => Subtype.ext (neg_add_cancel_right (z : ℂ) c)
      right_inv := fun z => Subtype.ext (add_neg_cancel_right (z : ℂ) c)
      continuous_toFun := continuous_induced_rng.2 (continuous_subtype_val.add continuous_const)
      continuous_invFun := continuous_induced_rng.2 (continuous_subtype_val.add continuous_const) }
  refine ⟨(chartAt (EuclideanHalfSpace 2) x).transHomeomorph (halfSpaceToHalfPlane.trans sh),
    ChartedSpace.mem_chart_source x, ?_, Subset.rfl, fun y _ => ?_⟩
  · show planeToComplex (extChartAt (𝓡∂ 2) x x) + -c = 0
    exact add_neg_cancel _
  · rw [complexCoords_eq, sub_eq_add_neg]
    rfl

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A chart followed by the inverse of coordinates in which a set becomes a model. -/
lemma exists_chart_trans_symm {e : OpenPartialHomeomorph X Y} {Ψ : OpenPartialHomeomorph Z Y}
    {x : X} {z₀ : Z} {K : Set X} {A : Set Z} (hx : x ∈ e.source) (hz : z₀ ∈ Ψ.source)
    (h0 : Ψ z₀ = e x) (hKA : ∀ᶠ y in 𝓝 x, y ∈ K → ∃ z ∈ A ∩ Ψ.source, Ψ z = e y)
    (hAK : ∀ z ∈ A ∩ Ψ.source, ∃ y ∈ K ∩ e.source, e y = Ψ z) :
    ∃ E : OpenPartialHomeomorph X Z, x ∈ E.source ∧ E x = z₀ ∧
      E '' (K ∩ E.source) = A ∩ E.target := by
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hKA
  set E := (e.trans Ψ.symm).restrOpen O hOo
  have hxs : x ∈ E.source := ⟨⟨hx, show e x ∈ Ψ.target from h0 ▸ Ψ.map_source hz⟩, hxO⟩
  refine ⟨E, hxs, ?_, ?_⟩
  · show Ψ.symm (e x) = z₀
    rw [← h0, Ψ.left_inv hz]
  · rw [_root_.MarkedSurface.image_inter_source_eq_iff]
    intro y hy
    obtain ⟨⟨hye, hyt⟩, hyO⟩ := hy
    constructor
    · intro hyK
      obtain ⟨z, hz', he⟩ := hO y hyO hyK
      show Ψ.symm (e y) ∈ A
      rw [← he, Ψ.left_inv hz'.2]
      exact hz'.1
    · intro hyA
      have hyA : Ψ.symm (e y) ∈ A := hyA
      obtain ⟨y', ⟨hy'K, hy's⟩, he⟩ := hAK _ ⟨hyA, Ψ.map_target hyt⟩
      rw [Ψ.right_inv (show e y ∈ Ψ.target from hyt)] at he
      rwa [← e.injOn hy's hye he]

/-- A subset described in the coordinates of a chart in the plane is planar at the point. -/
lemma planarAt_of_coords {e : OpenPartialHomeomorph X ℂ} {Ψ : OpenPartialHomeomorph ℂ ℂ}
    {x : X} {K : Set X} {A : Set ℂ} (hx : x ∈ e.source) (h0 : e x = 0) (hz : 0 ∈ Ψ.source)
    (hΨ0 : Ψ 0 = 0) (hKA : ∀ᶠ y in 𝓝 x, y ∈ K → ∃ z ∈ A ∩ Ψ.source, Ψ z = e y)
    (hAK : ∀ z ∈ A ∩ Ψ.source, ∃ y ∈ K ∩ e.source, e y = Ψ z) :
    _root_.MarkedSurface.PlanarAt K x A :=
  exists_chart_trans_symm hx hz (hΨ0.trans h0.symm) hKA hAK

/-- A subset described in the coordinates of a chart in the half-plane is half planar at the
point. -/
lemma halfPlanarAt_of_coords {e : OpenPartialHomeomorph X _root_.MarkedSurface.halfPlane}
    {Ψ : OpenPartialHomeomorph _root_.MarkedSurface.halfPlane _root_.MarkedSurface.halfPlane}
    {x : X} {z₀ : _root_.MarkedSurface.halfPlane} {K : Set X} {A : Set ℂ}
    (hx : x ∈ e.source) (hz₀ : (z₀ : ℂ) = 0) (hz : z₀ ∈ Ψ.source) (hΨ0 : Ψ z₀ = e x)
    (hKA : ∀ᶠ y in 𝓝 x, y ∈ K → ∃ z ∈ Subtype.val ⁻¹' A ∩ Ψ.source, Ψ z = e y)
    (hAK : ∀ z ∈ Subtype.val ⁻¹' A ∩ Ψ.source, ∃ y ∈ K ∩ e.source, e y = Ψ z) :
    _root_.MarkedSurface.HalfPlanarAt K x A := by
  obtain ⟨E, hxE, hE0, hE⟩ := exists_chart_trans_symm hx hz hΨ0 hKA hAK
  exact ⟨E, hxE, by rw [hE0, hz₀], hE⟩

end Canon.MarkedSurface
