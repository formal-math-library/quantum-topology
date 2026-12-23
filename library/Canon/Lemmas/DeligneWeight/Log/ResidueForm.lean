/-
Properties of the residues of logarithmic forms on a complex manifold.
-/
import Canon.Lemmas.DeligneWeight.Crossing.Permute
import Canon.Lemmas.DeligneWeight.Dolbeault.Types
import Canon.Lemmas.DeligneWeight.Log.ResidueManifold

/-!
# Properties of residues

The residues of logarithmic forms on a complex manifold are holomorphic forms.  They depend
linearly on the logarithmic form, commute with the exterior derivative, change by the sign of a
permutation of the branches and vanish exactly for the forms with fewer poles.

## Main results

* `FurtherNotions.DeligneWeight.IsResidue.extDeriv`: the residue of the exterior derivative.
* `FurtherNotions.DeligneWeight.IsResidue.eventually_mem_holFiltration`: residues are holomorphic.
* `FurtherNotions.DeligneWeight.IsResidue.pullback_smul`: residues for another order of the branches.
* `FurtherNotions.DeligneWeight.IsResidue.eventually_eq_zero`: the residue of a form with fewer poles.
* `FurtherNotions.DeligneWeight.IsLogFormAt.sub_one`: forms without residues.
-/

open Set Filter Topology
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (complexStructure)

noncomputable section

namespace FurtherNotions.DeligneWeight

variable {d m k : ℕ}

/-- A complex alternating map has no antiholomorphic factors. -/
theorem restrictForm_mem_antiLT (g : (Fin d → ℂ) [⋀^Fin k]→L[ℂ] ℂ) :
    restrictForm d k g ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k := by
  cases k with
  | zero => exact mem_antiLT_succ_zero _
  | succ k =>
    refine mem_antiLT_one.2 fun v => ?_
    ext w
    exact DFunLike.congr_fun (map_smul g.curryLeft Complex.I v) w

section Model

variable {T : Finset (Fin d)} {J : Fin m ↪ Fin d} {u₀ : Fin (d - m) → ℂ}
  {η : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin (m + k)]→L[ℝ] ℂ}
  {a : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℝ] ℂ}

/-- A residue at a point is one at the points nearby. -/
theorem IsResidueAt.eventually (h : IsResidueAt T J η a u₀) :
    ∀ᶠ u in 𝓝 u₀, IsResidueAt T J η a u := by
  obtain ⟨f, hf, h⟩ := h
  filter_upwards [(extendCoord J).continuous.continuousAt.eventually hf.eventually_nhds,
    h.eventually_nhds] with u hu hu'
  exact ⟨f, hu, hu'⟩

/-- The residue of a form with fewer poles is zero. -/
theorem IsLogAt.isResidueAt_zero (hJ : ∀ i, J i ∈ T) (h : IsLogAt T (m - 1) η (extendCoord J u₀)) :
    IsResidueAt T J η 0 u₀ := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, IsLogCoeffAt.mono (l := m - 1) (by omega) hf, ?_⟩
  filter_upwards [(extendCoord J).continuous.continuousAt.eventually hf] with u hu v
  rw [residueCoeff_apply, hu.2.2 _ (Finset.univ.map (Fin.castAddEmb k)) (by simp), mul_zero]
  · rfl
  · intro j hj
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
    rw [Fin.castAddEmb_apply, Fin.append_left, anchor_single hJ]

/-- A continuous residue has no antiholomorphic factors. -/
theorem IsResidueAt.eventually_mem_antiLT (h : IsResidueAt T J η a u₀)
    (ha : ∀ᶠ u in 𝓝 u₀, ContinuousAt a u) : ∀ᶠ u in 𝓝 u₀,
      a u ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k := by
  obtain ⟨f, -, h⟩ := h
  filter_upwards [h.eventually_nhds, ha] with u hu hau
  refine (isClosed_antiLT _ 1 k).mem_of_frequently_of_tendsto
    (((frequently_ne_zero (otherIndex T J) u).and_eventually hu).mono fun w hw => ?_) hau
  have h1 : a w = restrictForm (d - m) k
      ((residueCoeff J f w).compContinuousLinearMap (frame (otherIndex T J) w)) := by
    ext v
    have h2 := hw.2 fun j => frame (otherIndex T J) w (v j)
    simp only [anchor_frame hw.1] at h2
    exact h2
  rw [h1]
  exact restrictForm_mem_antiLT _

end Model

open MultiplePoint

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M]
  {D : Set M} {η η' : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin (m + k)]→L[ℝ] ℂ}
  {α α' : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ}
  {p : MultiplePoint d D m} {x : M}

/-- A property of the points off the divisor near a point, in a crossing chart. -/
theorem IsCrossingChart.eventually_symm {e : OpenPartialHomeomorph M (Fin d → ℂ)}
    {T : Finset (Fin d)} (he : IsCrossingChart D e T) (hx : x ∈ e.source) {P : M → Prop}
    (h : ∀ᶠ y in 𝓝 x, y ∉ D → P y) :
    ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ ((∀ i ∈ T, z i ≠ 0) → P (e.symm z)) := by
  filter_upwards [(e.eventually_nhds' _ hx).2 h, e.open_target.mem_nhds (e.map_source hx)]
    with z hz hzt
  refine ⟨hzt, fun h0 => hz fun hzD => ?_⟩
  obtain ⟨j, hj, hj0⟩ := (he.mem_iff _ (e.map_target hzt)).1 hzD
  exact h0 j hj (by rwa [e.right_inv hzt] at hj0)

/-- A smooth form is continuous in a complex chart. -/
theorem IsComplexChart.eventually_continuousAt [IsManifold (𝓡 (2 * d)) ∞ M]
    {e : OpenPartialHomeomorph M (Fin d → ℂ)} (he : IsComplexChart e) (hx : x ∈ e.source)
    {θ : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ}
    (hθ : ∀ᶠ y in 𝓝 x, IsSmoothFormAt (𝓡 (2 * d)) θ y) :
    ∀ᶠ z in 𝓝 (e x), ContinuousAt (inChart e θ) z := by
  filter_upwards [(e.eventually_nhds' _ hx).2 hθ, e.open_target.mem_nhds (e.map_source hx)]
    with z hz hzt
  exact (he.contDiffAt_inChart hzt hz).continuousAt

/-- The coordinates of a multiple point with its branches in another order. -/
theorem MultiplePoint.complexSheetChart_smul {S : Sheet d D m} {p₀ p₁ : MultiplePoint d D m}
    (s : Equiv.Perm (Fin m)) (q : MultiplePoint d D m) :
    complexSheetChart (S.permute s) p₁ (s • q) = complexSheetChart S p₀ q := by
  rw [complexSheetChart_apply, complexSheetChart_apply]
  refine funext fun i => congrArg (S.chart q.point) (otherEquiv_congr ?_ i)
  show range (S.column ∘ ⇑s⁻¹) = range S.column
  exact s⁻¹.surjective.range_comp _

/-- A form in the chart of a sheet with its branches in another order. -/
theorem inChart_permute {S : Sheet d D m} {p₀ p₁ : MultiplePoint d D m} (s : Equiv.Perm (Fin m))
    {u : Fin (d - m) → ℂ} (hu : u ∈ (complexSheetChart S p₀).target)
    (α : (p : MultiplePoint d D m) → TangentSpace (𝓡 (2 * (d - m))) p [⋀^Fin k]→L[ℝ] ℂ) :
    inChart (complexSheetChart (S.permute s) p₁) α u = inChart (complexSheetChart S p₀)
      (Manifold.pullback (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m))) (s • ·) α) u := by
  let c := complexSheetChart S p₀
  let c' := complexSheetChart (S.permute s) p₁
  have hg : IsHolomorphicMap (d - m) (d - m) fun q : MultiplePoint d D m => s • q :=
    ⟨contMDiff_smul s, mfderiv_smul_complexStructure s⟩
  have h1 : c.symm u ∈ c.source := c.map_target hu
  have h2 := hg.inChart_pullback (isComplexChart_complexSheetChart S p₀)
    (isComplexChart_complexSheetChart (S.permute s) p₁) hu (Sheet.Contains.permute h1 s) α
  have h3 : c' ∘ (fun q : MultiplePoint d D m => s • q) ∘ c.symm =ᶠ[𝓝 u] id := by
    filter_upwards [c.open_target.mem_nhds hu] with w hw
    have h4 : c' (s • c.symm w) = c (c.symm w) := complexSheetChart_smul s _
    rw [Function.comp_apply, Function.comp_apply, h4, c.right_inv hw, id]
  rw [h3.fderiv_eq, h3.eq_of_nhds, fderiv_id] at h2
  exact h2.symm

namespace IsResidue

/-- Residues depend only on the values near the point and off the divisor. -/
theorem congr (h : IsResidue η α p) (hη : ∀ᶠ x in 𝓝 p.point, x ∉ D → η x = η' x)
    (hα : ∀ᶠ q in 𝓝 p, α q = α' q) : IsResidue η' α' p := by
  have hp := p.contains_sheet
  refine IsResidueAt.congr h ?_ ?_
  · rw [extendCoord_complexSheetChart hp]
    exact (p.sheet.isCrossingChart.eventually_symm hp.mem_source hη).mono fun z hz h0 =>
      congrArg (fun f : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin (m + k)]→L[ℝ] ℂ =>
        f.compContinuousLinearMap _) (hz.2 h0)
  · exact (((complexSheetChart p.sheet p).eventually_nhds' _ hp).2 hα).mono fun u hu =>
      congrArg (fun f : EuclideanSpace ℝ (Fin (2 * (d - m))) [⋀^Fin k]→L[ℝ] ℂ =>
        f.compContinuousLinearMap _) hu

theorem add (h : IsResidue η α p) (h' : IsResidue η' α' p) : IsResidue (η + η') (α + α') p :=
  IsResidueAt.add h h'

theorem smul (c : ℂ) (h : IsResidue η α p) : IsResidue (c • η) (c • α) p :=
  IsResidueAt.smul c h

/-- A residue at a point is one at the points nearby. -/
theorem eventually (h : IsResidue η α p) : ∀ᶠ q in 𝓝 p, IsResidue η α q := by
  have hp := p.contains_sheet
  filter_upwards [((complexSheetChart p.sheet p).continuousAt hp).eventually
    (IsResidueAt.eventually h), (isOpen_contains p.sheet).mem_nhds hp] with q hq hqS
  exact (isResidue_iff hqS p).2 hq

/-- The residue of a form with fewer poles is zero. -/
theorem of_isLogFormAt (h : IsLogFormAt D (m - 1) η p.point) : IsResidue η 0 p := by
  have hp := p.contains_sheet
  rw [p.sheet.isCrossingChart.isLogFormAt_iff hp.mem_source,
    ← extendCoord_complexSheetChart (p₀ := p) hp] at h
  exact h.isResidueAt_zero p.sheet.column_mem

/-- **The residue of the exterior derivative** is the exterior derivative of the residue. -/
protected theorem extDeriv [IsManifold (𝓡 (2 * d)) ∞ M] (h : IsResidue η α p)
    (hη : ∀ᶠ x in 𝓝 p.point, x ∉ D → IsSmoothFormAt (𝓡 (2 * d)) η x)
    (hα : ∀ᶠ q in 𝓝 p, IsSmoothFormAt (𝓡 (2 * (d - m))) α q) :
    IsResidue (k := k + 1) (Manifold.extDeriv (𝓡 (2 * d)) η)
      (Manifold.extDeriv (𝓡 (2 * (d - m))) α) p := by
  let c := complexSheetChart p.sheet p
  have hp := p.contains_sheet
  have hpc : c p ∈ c.target := c.map_source hp
  have hc : IsComplexChart c := isComplexChart_complexSheetChart p.sheet p
  have he := p.sheet.isCrossingChart
  refine (IsResidueAt.extDeriv p.sheet.column_mem h
    ((hc.contDiffAt_inChart hpc ?_).of_le (by simp))).congr ?_ ?_
  · exact ((c.eventually_nhds' _ hp).2 hα).self_of_nhds
  · rw [extendCoord_complexSheetChart hp]
    exact (he.eventually_symm hp.mem_source hη).mono fun z hz h0 =>
      he.toIsComplexChart.extDeriv_inChart hz.1 (hz.2 h0)
  · filter_upwards [(c.eventually_nhds' _ hp).2 hα, c.open_target.mem_nhds hpc] with u hu hut
    exact hc.extDeriv_inChart hut hu

/-- **The residue of a form with fewer poles** is zero. -/
theorem eventually_eq_zero (h : IsResidue η α p) (hη : IsLogFormAt D (m - 1) η p.point)
    (hα : ∀ᶠ q in 𝓝 p, IsSmoothFormAt (𝓡 (2 * (d - m))) α q) : ∀ᶠ q in 𝓝 p, α q = 0 := by
  let c := complexSheetChart p.sheet p
  have hp := p.contains_sheet
  have hc : IsComplexChart c := isComplexChart_complexSheetChart p.sheet p
  rw [p.sheet.isCrossingChart.isLogFormAt_iff hp.mem_source,
    ← extendCoord_complexSheetChart (p₀ := p) hp] at hη
  have h1 := IsResidueAt.eventuallyEq_zero p.sheet.column_mem h hη
    (hc.eventually_continuousAt hp hα)
  filter_upwards [(c.continuousAt hp).eventually h1, c.open_source.mem_nhds hp] with q hq hqS
  rw [← hc.ofChart_inChart hqS α]
  show (inChart c α (c q)).compContinuousLinearMap _ = 0
  rw [hq]
  rfl

/-- **Residues are holomorphic.** -/
theorem eventually_mem_holFiltration (h : IsResidue η α p)
    (hα : ∀ᶠ q in 𝓝 p, IsSmoothFormAt (𝓡 (2 * (d - m))) α q) :
    ∀ᶠ q in 𝓝 p, α q ∈ holFiltration (complexStructure (d - m)) k k := by
  let c := complexSheetChart p.sheet p
  have hp := p.contains_sheet
  have hc : IsComplexChart c := isComplexChart_complexSheetChart p.sheet p
  have h1 := IsResidueAt.eventually_mem_antiLT h (hc.eventually_continuousAt hp hα)
  have h2 : antiLT (complexStructure (d - m)) 1 k ≤
      holFiltration (complexStructure (d - m)) k k := by
    rw [holFiltration, show ((k : ℤ) + 1 - k).toNat = 1 by omega]
  filter_upwards [(c.continuousAt hp).eventually h1, c.open_source.mem_nhds hp] with q hq hqS
  rw [← hc.ofChart_inChart hqS α]
  exact h2 (compContinuousLinearMap_mem_antiLT (hc.mfderiv_coe_complexStructure hqS) hq)

/-- **Residues for another order of the branches.** -/
theorem pullback_smul (s : Equiv.Perm (Fin m)) (h : IsResidue η α (s • p)) :
    IsResidue η (((Equiv.Perm.sign s : ℤ) : ℂ) •
      Manifold.pullback (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m))) (s • ·) α) p := by
  have hp := p.contains_sheet
  let c := complexSheetChart p.sheet p
  have h1 := ((isResidue_iff (hp.permute s) p).1 h).perm s
  have h2 : s.toEmbedding.trans (p.sheet.permute s).column = p.sheet.column :=
    DFunLike.ext _ _ fun i => congrArg p.sheet.column (s.symm_apply_apply i)
  rw [h2, show complexSheetChart (p.sheet.permute s) p (s • p) = c p from
    complexSheetChart_smul s p] at h1
  refine IsResidueAt.congr h1 (Eventually.of_forall fun _ _ => rfl) ?_
  filter_upwards [c.open_target.mem_nhds (c.map_source hp)] with u hu
  exact (Int.cast_smul_eq_zsmul ℂ (Equiv.Perm.sign s : ℤ)
    (inChart (complexSheetChart (p.sheet.permute s) p) α u)).symm.trans
      (congrArg (((Equiv.Perm.sign s : ℤ) : ℂ) • ·) (inChart_permute s hu α))

end IsResidue

/-- **A logarithmic form without residues** has fewer poles. -/
theorem IsLogFormAt.sub_one (h : IsLogFormAt D m η x)
    (h0 : ∀ p : MultiplePoint d D m, p.point = x → IsResidue η 0 p) :
    IsLogFormAt D (m - 1) η x := by
  obtain ⟨e, T, he, hx, h⟩ := h
  refine ⟨e, T, he, hx, h.sub_one fun J hJ hxJ => ?_⟩
  let S : Sheet d D m := ⟨e, T, he, J, hJ⟩
  let p : MultiplePoint d D m := S.pointAt (e.map_source hx) hxJ
  have hp : S.Contains p.point p.germ := S.contains_pointAt _ _
  have hpx : p.point = x := e.left_inv hx
  have h1 := (isResidue_iff hp p).1 (h0 p hpx)
  have h2 : complexSheetChart S p p = restrictCoord J (e x) := by
    rw [complexSheetChart_apply, hpx]
  rwa [h2] at h1

end FurtherNotions.DeligneWeight
