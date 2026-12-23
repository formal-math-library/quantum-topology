/-
Residues of logarithmic forms on a complex manifold.
-/
import Canon.Lemmas.DeligneWeight.Log.Manifold
import Canon.Lemmas.DeligneWeight.Log.ResidueChange

/-!
# Residues on a complex manifold

Let `D` be a normal crossings divisor of a complex manifold `M`.  The residues of a form on `M` with
logarithmic poles along `D`, at most `m` at a time, are a form on the manifold of the points of `D`
with `m` ordered branches.

## Main definitions

* `FurtherNotions.DeligneWeight.IsResidue η α p`: near the multiple point `p` the form `α` is the
  residue of `η`.

## Main results

* `FurtherNotions.DeligneWeight.isResidue_iff`: residues in any crossing chart.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (realCoordinates complexStructure)

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m k : ℕ}

namespace MultiplePoint

/-- The chart of a sheet in complex coordinates. -/
def complexSheetChart (S : Sheet d D m) (p₀ : MultiplePoint d D m) :
    OpenPartialHomeomorph (MultiplePoint d D m) (Fin (d - m) → ℂ) :=
  (sheetChart S p₀).transHomeomorph (realCoordinates (d - m)).symm.toHomeomorph

variable {S S' : Sheet d D m} {p p₀ p₁ : MultiplePoint d D m} {u : Fin (d - m) → ℂ}

/-- The coordinates of a multiple point on a sheet. -/
theorem complexSheetChart_apply (p : MultiplePoint d D m) :
    complexSheetChart S p₀ p = restrictCoord S.column (S.chart p.point) :=
  (realCoordinates (d - m)).symm_apply_apply _

/-- The coordinates on a sheet of a multiple point are those of the point of `M`. -/
theorem extendCoord_complexSheetChart (hp : S.Contains p.point p.germ) :
    extendCoord S.column (complexSheetChart S p₀ p) = S.chart p.point := by
  rw [complexSheetChart_apply, extendCoord_restrictCoord _ hp.apply_column]

/-- The coordinates of the multiple points on a sheet. -/
theorem mem_complexSheetChart_target :
    u ∈ (complexSheetChart S p₀).target ↔ extendCoord S.column u ∈ S.chart.target := by
  show S.extend (realCoordinates (d - m) u) ∈ S.chart.target ↔ _
  rw [Sheet.extend, ContinuousLinearEquiv.symm_apply_apply]

/-- The point of `M` with given coordinates on a sheet. -/
theorem point_complexSheetChart_symm (hu : u ∈ (complexSheetChart S p₀).target) :
    ((complexSheetChart S p₀).symm u).point = S.chart.symm (extendCoord S.column u) := by
  have h : S.extend (realCoordinates (d - m) u) ∈ S.chart.target := hu
  show ((S.toPartialEquiv p₀).symm (realCoordinates (d - m) u)).point = _
  rw [Sheet.toPartialEquiv_symm_apply h]
  show S.chart.symm (S.extend _) = _
  rw [Sheet.extend, ContinuousLinearEquiv.symm_apply_apply]

/-- The changes between the charts of sheets are holomorphic. -/
theorem differentiableOn_complexSheetChart :
    DifferentiableOn ℂ (complexSheetChart S' p₁ ∘ (complexSheetChart S p₀).symm)
      ((complexSheetChart S p₀).target ∩
        (complexSheetChart S p₀).symm ⁻¹' (complexSheetChart S' p₁).source) := by
  refine (Sheet.differentiableOn_transition (S := S) (S' := S')).mono ?_ |>.congr ?_
  · rintro u ⟨hu, hu'⟩
    refine ⟨mem_complexSheetChart_target.1 hu, ?_⟩
    rw [mem_preimage, ← point_complexSheetChart_symm hu]
    exact Sheet.Contains.mem_source hu'
  · rintro u ⟨hu, -⟩
    rw [Function.comp_apply, complexSheetChart_apply, point_complexSheetChart_symm hu]
    rfl

/-- The charts of the sheets are complex charts. -/
theorem isComplexChart_complexSheetChart (S : Sheet d D m) (p₀ : MultiplePoint d D m) :
    IsComplexChart (complexSheetChart S p₀) where
  differentiableOn_symm _ := differentiableOn_complexSheetChart
  differentiableOn_coe _ := differentiableOn_complexSheetChart

end MultiplePoint

open MultiplePoint

/-- Forms in two complex charts. -/
theorem IsComplexChart.inChart_eq {e f : OpenPartialHomeomorph M (Fin d → ℂ)}
    (he : IsComplexChart e) (hf : IsComplexChart f) {z : Fin d → ℂ} (hz : z ∈ e.target)
    (hz' : e.symm z ∈ f.source) (η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ) :
    inChart e η z = (inChart f η (f (e.symm z))).compContinuousLinearMap
      (fderiv ℝ (f ∘ e.symm) z) := by
  refine Eq.trans ?_ ((isHolomorphicMap_id d).inChart_pullback he hf hz hz' η)
  congr 1
  funext x
  ext v
  rw [Manifold.pullback_apply, mfderiv_id]
  rfl

/-- Residues depend only on the values near the point and off the hyperplanes. -/
theorem IsResidueAt.congr {T : Finset (Fin d)} {J : Fin m ↪ Fin d} {u₀ : Fin (d - m) → ℂ}
    {η η' : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ}
    {a a' : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℝ] ℂ} (h : IsResidueAt T J η a u₀)
    (hη : ∀ᶠ z in 𝓝 (extendCoord J u₀), (∀ i ∈ T, z i ≠ 0) → η z = η' z)
    (ha : ∀ᶠ u in 𝓝 u₀, a u = a' u) : IsResidueAt T J η' a' u₀ := by
  obtain ⟨f, hf, hfa⟩ := h
  refine ⟨f, (hf.and hη).mono fun z hz => ⟨hz.1.1, fun h v => ?_, hz.1.2.2⟩, ?_⟩
  · rw [← hz.2 h, hz.1.2.1 h]
  · filter_upwards [hfa, ha] with u h1 h2 v
    rw [← h2, h1]

/-- Near the multiple point `p` the form `α` is the **residue** of the logarithmic form `η`. -/
def IsResidue (η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin (m + k)]→L[ℝ] ℂ)
    (α : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ)
    (p : MultiplePoint d D m) : Prop :=
  IsResidueAt p.sheet.index p.sheet.column (inChart p.sheet.chart η)
    (inChart (complexSheetChart p.sheet p) α) (complexSheetChart p.sheet p p)

variable {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin (m + k)]→L[ℝ] ℂ}
  {α : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ}
  {S S' : Sheet d D m} {p p₀ p₁ : MultiplePoint d D m}

/-- If a form has a residue in one crossing chart, it has the same residue in any other one. -/
theorem isResidueAt_of_contains (hS : S.Contains p.point p.germ) (hS' : S'.Contains p.point p.germ)
    (h : IsResidueAt S'.index S'.column (inChart S'.chart η) (inChart (complexSheetChart S' p₁) α)
      (complexSheetChart S' p₁ p)) :
    IsResidueAt S.index S.column (inChart S.chart η) (inChart (complexSheetChart S p₀) α)
      (complexSheetChart S p₀ p) := by
  let G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ) := S.chart.symm.trans S'.chart
  have he := S.isCrossingChart
  have he' := S'.isCrossingChart
  have hz : extendCoord S.column (complexSheetChart S p₀ p) = S.chart p.point :=
    extendCoord_complexSheetChart hS
  have hzG : S.chart p.point ∈ G.source :=
    ⟨S.chart.map_source hS.mem_source, by
      show S.chart.symm (S.chart p.point) ∈ S'.chart.source
      rw [S.chart.left_inv hS.mem_source]
      exact hS'.mem_source⟩
  have hc : Tendsto S.chart.symm (𝓝 (S.chart p.point)) (𝓝 p.point) := by
    have := (S.chart.continuousAt_symm (S.chart.map_source hS.mem_source)).tendsto
    rwa [S.chart.left_inv hS.mem_source] at this
  have hu : complexSheetChart S' p₁ p =
      restrictChange S.column S'.column G (complexSheetChart S p₀ p) := by
    rw [restrictChange, hz, complexSheetChart_apply]
    show _ = restrictCoord S'.column (S'.chart (S.chart.symm (S.chart p.point)))
    rw [S.chart.left_inv hS.mem_source]
  rw [hu] at h
  have key := h.pullback (J := S.column) (T := S.index) (G := G)
    (he.differentiableOn he'.toIsComplexChart) ?_ (hz ▸ hzG) S.column_mem S'.column_mem ?_ ?_
  · refine key.congr ?_ ?_
    · rw [hz]
      filter_upwards [G.open_source.mem_nhds hzG] with z hz' _
      exact (he.toIsComplexChart.inChart_eq he'.toIsComplexChart hz'.1 hz'.2 η).symm
    · let c := complexSheetChart S p₀
      let c' := complexSheetChart S' p₁
      have hev : ∀ᶠ u in 𝓝 (c p), u ∈ c.target ∧ c.symm u ∈ c'.source :=
        (c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source hS, by
          rw [mem_preimage, c.left_inv hS]
          exact hS'⟩
      have heq : ∀ u, u ∈ c.target → c' (c.symm u) = restrictChange S.column S'.column G u :=
        fun u hu => by
          rw [complexSheetChart_apply, point_complexSheetChart_symm hu]
          rfl
      filter_upwards [hev, hev.eventually_nhds] with u hu hu'
      have h1 : c' ∘ c.symm =ᶠ[𝓝 u] restrictChange S.column S'.column G :=
        hu'.mono fun w hw => heq w hw.1
      rw [(isComplexChart_complexSheetChart S p₀).inChart_eq
        (isComplexChart_complexSheetChart S' p₁) hu.1 hu.2, h1.fderiv_eq, heq u hu.1]
  · exact he'.differentiableOn he.toIsComplexChart
  · rw [hz]
    filter_upwards [G.open_source.mem_nhds hzG] with z hz' h0 i hi h1
    obtain ⟨j, hj, h2⟩ := (he.mem_iff _ (S.chart.map_target hz'.1)).1
      ((he'.mem_iff _ hz'.2).2 ⟨i, hi, h1⟩)
    rw [S.chart.right_inv hz'.1] at h2
    exact h0 j hj h2
  · rw [hz]
    have h1 : ∀ᶠ y in 𝓝 p.point, ∀ i, (y ∈ S.chart.source ∧ S.chart y (S.column i) = 0) ↔
        (y ∈ S'.chart.source ∧ S'.chart y (S'.column i) = 0) :=
      eventually_all.2 fun i => branch_eq_iff.1 ((hS.germ_eq i).symm.trans (hS'.germ_eq i))
    filter_upwards [G.open_source.mem_nhds hzG, hc.eventually h1] with z hz' h2 i
    have h3 := h2 i
    rw [S.chart.right_inv hz'.1] at h3
    exact ⟨fun h => (h3.1 ⟨S.chart.map_target hz'.1, h⟩).2, fun h => (h3.2 ⟨hz'.2, h⟩).2⟩

/-- **Residues in any crossing chart.** -/
theorem isResidue_iff (hS : S.Contains p.point p.germ) (p₀ : MultiplePoint d D m) :
    IsResidue η α p ↔ IsResidueAt S.index S.column (inChart S.chart η)
      (inChart (complexSheetChart S p₀) α) (complexSheetChart S p₀ p) :=
  ⟨isResidueAt_of_contains hS p.contains_sheet, isResidueAt_of_contains p.contains_sheet hS⟩

end FurtherNotions.DeligneWeight
