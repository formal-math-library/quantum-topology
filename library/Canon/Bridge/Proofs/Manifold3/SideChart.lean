import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.HalfSpaceChart
import Canon.TopManifold.Submanifold
import Mathlib.Topology.Filter

/-!
# Charts adapted to a surface of a 3-manifold, and their sides

A side chart of a subset `S` of a space `M` is a chart to the closed half-space in which `S` is
the zero set of the coordinate of index `2`.  Such a chart has a side, where that coordinate is
positive; the germs of the sides at a point of `S` are two filters, the same for every side chart.

## Main results

* `Manifold3.IsSideChart.nhdsWithin_above_eq_or`: the two germs do not depend on the chart.
* `Manifold3.isProperSubmanifold_of_sideCharts`: a closed set with a side chart at each of its
  points is a proper surface.
-/

noncomputable section

open Set Filter Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}
  {e e' : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}

/-- A chart to the half-space in which the set `S` is the zero set of the coordinate of index
`2`. -/
def IsSideChart (S : Set M) (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Prop :=
  ∀ x ∈ e.source, x ∈ S ↔ (e x).1 2 = 0

/-- The part of the domain of a chart where the coordinate of index `2` is positive. -/
def chartAbove (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Set M :=
  e.source ∩ e ⁻¹' {z | 0 < z.1 2}

/-- The part of the domain of a chart where the coordinate of index `2` is not negative. -/
def chartUpper (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) : Set M :=
  e.source ∩ e ⁻¹' {z | 0 ≤ z.1 2}

/-- Changing the sign of the coordinate of index `2` of the half-space. -/
def halfSpaceFlip : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 where
  toFun z := ⟨!₂[z.1 0, z.1 1, -z.1 2], by simpa using z.2⟩
  invFun z := ⟨!₂[z.1 0, z.1 1, -z.1 2], by simpa using z.2⟩
  left_inv z := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
  right_inv z := Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The chart with the other side. -/
def chartFlip (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3)) :
    OpenPartialHomeomorph M (EuclideanHalfSpace 3) :=
  e.transHomeomorph halfSpaceFlip

@[simp] theorem chartFlip_source : (chartFlip e).source = e.source := rfl

/-- The coordinate of index `2` changes its sign with the side. -/
@[simp] theorem chartFlip_apply_two (x : M) : (chartFlip e x).1 2 = -(e x).1 2 := by
  simp [chartFlip, halfSpaceFlip]

/-- Changing the side keeps the surface the zero set. -/
theorem IsSideChart.flip (he : IsSideChart S e) : IsSideChart S (chartFlip e) := fun x hx => by
  rw [he x hx, chartFlip_apply_two, neg_eq_zero]

/-- The side of a chart is open. -/
theorem isOpen_chartAbove : IsOpen (chartAbove e) :=
  e.isOpen_inter_preimage (isOpen_lt continuous_const (by fun_prop))

/-- Every point of the domain is above in a chart or in the chart with the other side. -/
theorem mem_chartUpper_or_flip {x : M} (hx : x ∈ e.source) :
    x ∈ chartUpper e ∨ x ∈ chartUpper (chartFlip e) := by
  rcases le_total 0 ((e x).1 2) with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, by simpa using h⟩

/-- The two sides of a chart are disjoint. -/
theorem disjoint_chartAbove_flip : Disjoint (chartAbove e) (chartAbove (chartFlip e)) :=
  disjoint_left.2 fun x hx hx' => by
    have h1 : 0 < (e x).1 2 := hx.2
    have h2 : 0 < (chartFlip e x).1 2 := hx'.2
    rw [chartFlip_apply_two] at h2
    linarith

/-- The side does not meet the surface. -/
theorem IsSideChart.disjoint_chartAbove (he : IsSideChart S e) : Disjoint (chartAbove e) S :=
  disjoint_left.2 fun x hx hxS => hx.2.out.ne' ((he x hx.1).1 hxS)

/-- At a point of the side off the surface the germ of the side is the whole neighbourhood
filter. -/
theorem IsSideChart.nhdsWithin_above_eq_nhds (he : IsSideChart S e) {y : M}
    (hy : y ∈ chartUpper e) (hyS : y ∉ S) : 𝓝[chartAbove e] y = 𝓝 y := by
  refine isOpen_chartAbove.nhdsWithin_eq ⟨hy.1, ?_⟩
  exact lt_of_le_of_ne hy.2 fun h => hyS ((he y hy.1).2 h.symm)

/-- Near a point with a non-negative coordinate of index `2` there is, inside every neighbourhood,
a connected piece of the side that is a neighbourhood within the side. -/
theorem exists_isPreconnected_mem_nhdsWithin_above {y : M} (hy : y ∈ chartUpper e) {O : Set M}
    (hO : O ∈ 𝓝 y) :
    ∃ C, C.Nonempty ∧ IsPreconnected C ∧ C ⊆ O ∩ chartAbove e ∧ C ∈ 𝓝[chartAbove e] y := by
  have hpre : e.target ∩ e.symm ⁻¹' interior O ∈ 𝓝 (e y) :=
    (e.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨e.map_source hy.1, by
      rw [mem_preimage, e.left_inv hy.1]
      exact mem_interior_iff_mem_nhds.2 hO⟩
  let : PseudoMetricSpace (EuclideanHalfSpace 3) := Subtype.pseudoMetricSpace
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hpre
  let B : Set (EuclideanSpace ℝ (Fin 3)) :=
    Metric.ball (e y).1 r ∩ {w | 0 ≤ w 0} ∩ {w | 0 < w 2}
  have hBc : IsPreconnected B := by
    refine (((convex_ball _ _).inter ?_).inter ?_).isPreconnected
    · exact convex_halfSpace_ge ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0
    · exact convex_halfSpace_gt ⟨fun _ _ => by simp, fun _ _ => by simp⟩ 0
  let g : EuclideanSpace ℝ (Fin 3) → EuclideanHalfSpace 3 := TopManifold.clampZeroth
  have hg : ∀ w ∈ B, (g w).1 = w := fun w hw => by
    refine PiLp.ext fun i => ?_
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [g] using (TopManifold.clampZeroth_apply_zero w).trans (max_eq_left hw.1.2)
    · exact TopManifold.setZeroth_apply_of_ne _ _ hi
  have hgB : g '' B = Metric.ball (e y) r ∩ {z | 0 < z.1 2} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨by rw [Metric.mem_ball, Subtype.dist_eq, hg w hw]; exact hw.1.1, by
        rw [mem_ofPred_eq, hg w hw]; exact hw.2⟩
    · rintro ⟨hz, hz2⟩
      have hB : z.1 ∈ B := ⟨⟨hz, z.2⟩, hz2⟩
      exact ⟨z.1, hB, Subtype.ext (hg _ hB)⟩
  have hsub : g '' B ⊆ e.target := fun z hz => (hball (hgB.subset hz).1).1
  refine ⟨e.symm '' (g '' B), ?_, ((hBc.image g
    TopManifold.continuous_clampZeroth.continuousOn).image e.symm
      (e.continuousOn_symm.mono hsub)), ?_, ?_⟩
  · refine Nonempty.image _ (Nonempty.image _ ?_)
    refine ⟨(e y).1 + EuclideanSpace.single 2 (r / 2), ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp [abs_of_pos hr, hr]
    · simpa using (e y).2
    · have h : 0 ≤ (e y).1 2 := hy.2
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.single_apply, if_true]
      linarith
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨interior_subset (hball (hgB.subset hz).1).2, e.map_target (hsub hz), ?_⟩
    rw [mem_preimage, e.right_inv (hsub hz)]
    exact (hgB.subset hz).2
  · refine mem_nhdsWithin.2 ⟨e.source ∩ e ⁻¹' Metric.ball (e y) r,
      e.isOpen_inter_preimage Metric.isOpen_ball, ⟨hy.1, Metric.mem_ball_self hr⟩, ?_⟩
    rintro x ⟨⟨hx, hxb⟩, -, hx2⟩
    exact ⟨e x, hgB.superset ⟨hxb, hx2⟩, e.left_inv hx⟩

/-- The germ of the side at a point above is proper. -/
theorem neBot_nhdsWithin_above {y : M} (hy : y ∈ chartUpper e) :
    (𝓝[chartAbove e] y).NeBot := by
  refine nhdsWithin_neBot.2 fun O hO => ?_
  obtain ⟨C, hne, -, hC, -⟩ := exists_isPreconnected_mem_nhdsWithin_above hy hO
  exact hne.mono hC

/-- A point near which the side accumulates is above. -/
theorem mem_chartUpper_of_neBot {y : M} (hy : y ∈ e.source)
    (h : (𝓝[chartAbove e] y).NeBot) : y ∈ chartUpper e := by
  refine ⟨hy, ?_⟩
  by_contra hneg
  replace hneg : (e y).1 2 < 0 := not_le.1 hneg
  have hlow : e.source ∩ e ⁻¹' {z | z.1 2 < 0} ∈ 𝓝 y :=
    (e.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
      ⟨hy, hneg⟩
  obtain ⟨x, hx, hx'⟩ := nhdsWithin_neBot.1 h hlow
  exact lt_asymm (a := (e x).1 2) hx.2 hx'.2

/-- The germ of a side at a point of the surface is contained in that of one of the sides of
another chart. -/
theorem IsSideChart.nhdsWithin_above_le_or (he : IsSideChart S e) (he' : IsSideChart S e')
    {y : M} (hy : y ∈ chartUpper e) (hy' : y ∈ e'.source) :
    𝓝[chartAbove e] y ≤ 𝓝[chartAbove e'] y ∨
      𝓝[chartAbove e] y ≤ 𝓝[chartAbove (chartFlip e')] y := by
  obtain ⟨C, -, hC, hCsub, hCmem⟩ :=
    exists_isPreconnected_mem_nhdsWithin_above hy (e'.open_source.mem_nhds hy')
  have hcov : C ⊆ chartAbove e' ∪ chartAbove (chartFlip e') := fun x hx => by
    have hxS : x ∉ S := disjoint_left.1 he.disjoint_chartAbove (hCsub hx).2
    have hne : (e' x).1 2 ≠ 0 := fun h => hxS ((he' x (hCsub hx).1).2 h)
    rcases hne.lt_or_gt with h | h
    · exact Or.inr ⟨(hCsub hx).1, by simpa using h⟩
    · exact Or.inl ⟨(hCsub hx).1, h⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hC _ _ isOpen_chartAbove isOpen_chartAbove hcov
    (by rw [disjoint_chartAbove_flip.inter_eq, inter_empty]) with h | h
  · exact Or.inl (nhdsWithin_le_of_mem (mem_of_superset hCmem h))
  · exact Or.inr (nhdsWithin_le_of_mem (mem_of_superset hCmem h))

/-- The germs of the two sides of a chart at a point differ. -/
theorem not_nhdsWithin_above_le_flip {y : M} (hy : y ∈ chartUpper e) :
    ¬ 𝓝[chartAbove e] y ≤ 𝓝[chartAbove (chartFlip e)] y := fun h => by
  have := neBot_nhdsWithin_above hy
  obtain ⟨x, hx, hx'⟩ := Filter.nonempty_of_mem
    (inter_mem self_mem_nhdsWithin (h self_mem_nhdsWithin) :
      chartAbove e ∩ chartAbove (chartFlip e) ∈ 𝓝[chartAbove e] y)
  exact disjoint_left.1 disjoint_chartAbove_flip hx hx'

/-- **The germs of the sides do not depend on the chart**: at a point of the surface the germ of
the side of one chart is the germ of one of the two sides of any other. -/
theorem IsSideChart.nhdsWithin_above_eq_or (he : IsSideChart S e) (he' : IsSideChart S e')
    {y : M} (hyS : y ∈ S) (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    𝓝[chartAbove e] y = 𝓝[chartAbove e'] y ∨
      𝓝[chartAbove e] y = 𝓝[chartAbove (chartFlip e')] y := by
  have hup : ∀ {f : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}, IsSideChart S f →
      y ∈ f.source → y ∈ chartUpper f := fun hf hyf => ⟨hyf, ((hf y hyf).1 hyS).ge⟩
  have key : ∀ {f : OpenPartialHomeomorph M (EuclideanHalfSpace 3)}, IsSideChart S f →
      y ∈ f.source → 𝓝[chartAbove e] y ≤ 𝓝[chartAbove f] y →
      𝓝[chartAbove e] y = 𝓝[chartAbove f] y := fun hf hyf h => by
    rcases hf.nhdsWithin_above_le_or he (hup hf hyf) hy with h' | h'
    · exact le_antisymm h h'
    · exact absurd (h.trans h') (not_nhdsWithin_above_le_flip (hup he hy))
  rcases he.nhdsWithin_above_le_or he' (hup he hy) hy' with h | h
  · exact Or.inl (key he' hy' h)
  · exact Or.inr (key he'.flip hy' h)

/-- At every point off a closed set there is a chart in whose side that point lies and whose domain
misses the set. -/
theorem exists_sideChart_of_notMem (hM : TopManifold.IsTopologicalManifold 3 M) (hS : IsClosed S)
    {y : M} (hy : y ∉ S) : ∃ e, IsSideChart S e ∧ y ∈ chartAbove e := by
  obtain ⟨Φ, hΦ⟩ := hM.exists_halfSpace_chart y
  set c : ℝ := |(Φ y).1 2| + 2
  let shift : EuclideanHalfSpace 3 ≃ₜ EuclideanHalfSpace 3 :=
    { toFun := fun z => ⟨!₂[z.1 0, z.1 1, z.1 2 + c], by simpa using z.2⟩
      invFun := fun z => ⟨!₂[z.1 0, z.1 1, z.1 2 - c], by simpa using z.2⟩
      left_inv := fun z => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
      right_inv := fun z => Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let W : Set M := Φ.source ∩ Φ ⁻¹' {z | |z.1 2 - (Φ y).1 2| < 1} ∩ Sᶜ
  have hW : IsOpen W :=
    (Φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) continuous_const)).inter hS.isOpen_compl
  have hsrc : ((Φ.transHomeomorph shift).restrOpen W hW).source = W := by
    show Φ.source ∩ W = W
    exact inter_eq_right.2 fun x hx => hx.1.1
  have hval : ∀ x ∈ W, 0 < (shift (Φ x)).1 2 := fun x hx => by
    have h1 : |(Φ x).1 2 - (Φ y).1 2| < 1 := hx.1.2
    show (0 : ℝ) < (!₂[(Φ x).1 0, (Φ x).1 1, (Φ x).1 2 + c] : EuclideanSpace ℝ (Fin 3)) 2
    have h2 := neg_abs_le ((Φ y).1 2)
    have h3 := (abs_lt.1 h1).1
    simp [c]
    linarith
  refine ⟨(Φ.transHomeomorph shift).restrOpen W hW, fun x hx => ?_, ?_⟩
  · rw [hsrc] at hx
    exact iff_of_false hx.2 (hval x hx).ne'
  · have hyW : y ∈ W := ⟨⟨hΦ, by simp⟩, hy⟩
    exact ⟨hsrc.superset hyW, hval y hyW⟩

/-- A closed set with a side chart at each of its points is a proper surface of the manifold. -/
theorem isProperSubmanifold_of_sideCharts (hS : IsClosed S)
    (h : ∀ x ∈ S, ∃ e, IsSideChart S e ∧ x ∈ e.source) :
    TopManifold.IsProperSubmanifold 3 2 S := by
  refine ⟨by norm_num, hS, fun x hx => ?_⟩
  obtain ⟨e, he, hxe⟩ := h x hx
  have hplane : ∀ v : EuclideanSpace ℝ (Fin 3),
      v ∈ TopManifold.coordPlane 3 2 ↔ v 2 = 0 := fun v =>
    ⟨fun hv => hv 2 le_rfl, fun hv i hi => by
      obtain rfl : i = 2 := by
        apply Fin.ext
        have := i.2
        show (i : ℕ) = 2
        omega
      exact hv⟩
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ (e x).1 0 from (e x).2) with h0 | h0
  · refine Or.inr ⟨by norm_num, e, hxe, h0.symm, ?_⟩
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
      exact ⟨e.map_source hw, (hplane _).2 ((he w hw).1 hwS)⟩
    · rintro ⟨hz, hz2⟩
      exact ⟨e.symm z, ⟨e.map_target hz, (he _ (e.map_target hz)).2 (by
        rw [e.right_inv hz]; exact (hplane _).1 hz2)⟩, e.right_inv hz⟩
  · refine Or.inl ?_
    let U : Set (EuclideanHalfSpace 3) := {z | 0 < z.1 0}
    have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
    have hVo : IsOpen {v : EuclideanSpace ℝ (Fin 3) | 0 < v 0} :=
      isOpen_lt continuous_const (by fun_prop)
    let i : OpenPartialHomeomorph (EuclideanHalfSpace 3) (EuclideanSpace ℝ (Fin 3)) :=
      { toFun := fun z => z.1
        invFun := TopManifold.clampZeroth
        source := U
        target := {v | 0 < v 0}
        map_source' := fun z hz => hz
        map_target' := fun v hv => by
          show (0 : ℝ) < (TopManifold.clampZeroth v).1 0
          rw [TopManifold.clampZeroth_apply_zero]
          exact lt_max_of_lt_left hv
        left_inv' := fun z hz => Subtype.ext (PiLp.ext fun j => by
          rcases eq_or_ne j 0 with rfl | hj
          · exact (TopManifold.clampZeroth_apply_zero z.1).trans (max_eq_left z.2)
          · exact TopManifold.setZeroth_apply_of_ne _ _ hj)
        right_inv' := fun v hv => PiLp.ext fun j => by
          rcases eq_or_ne j 0 with rfl | hj
          · exact (TopManifold.clampZeroth_apply_zero v).trans (max_eq_left hv.out.le)
          · exact TopManifold.setZeroth_apply_of_ne _ _ hj
        open_source := hU
        open_target := hVo
        continuousOn_toFun := continuous_subtype_val.continuousOn
        continuousOn_invFun := TopManifold.continuous_clampZeroth.continuousOn }
    refine ⟨e.trans i, ⟨hxe, h0⟩, ?_⟩
    ext z
    constructor
    · rintro ⟨w, ⟨hw, hwS⟩, rfl⟩
      exact ⟨(e.trans i).map_source hw, (hplane _).2 ((he w hw.1).1 hwS)⟩
    · rintro ⟨hz, hz2⟩
      have hw : (e.trans i).symm z ∈ (e.trans i).source := (e.trans i).map_target hz
      refine ⟨_, ⟨hw, (he _ hw.1).2 ?_⟩, (e.trans i).right_inv hz⟩
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) ((e.trans i).right_inv hz)
      exact this.trans ((hplane z).1 hz2)

end Manifold3
