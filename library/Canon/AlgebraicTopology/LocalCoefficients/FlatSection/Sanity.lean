import Canon.AlgebraicTopology.LocalCoefficients.FlatSection
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.LocallyConstant.Basic

open CategoryTheory MonoidalCategory Filter Topology LocalCoefficients
open scoped Classical

noncomputable section

namespace LocalCoefficients.Sanity

/-- The trivial flat line bundle over `ℝ` (one chart). -/
def trivialLine : FlatVectorBundleCore ℝ ℝ ℝ Unit where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt _ := ()
  mem_baseSet_at _ := Set.mem_univ _
  coordChange _ _ _ := ContinuousLinearMap.id ℝ ℝ
  coordChange_self _ _ _ _ := rfl
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp _ _ _ _ _ _ := rfl
  eventually_coordChange_eq _ _ _ _ := Eventually.of_forall fun _ => rfl

/-- The trivial line bundle over `ℝ` with two global charts, `indexAt x = (0 ≤ x)`, and
coordinate change `-1` between different charts. -/
def twistedLine : FlatVectorBundleCore ℝ ℝ ℝ Bool where
  baseSet _ := Set.univ
  isOpen_baseSet _ := isOpen_univ
  indexAt x := decide (0 ≤ x)
  mem_baseSet_at _ := Set.mem_univ _
  coordChange i j _ := if i = j then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ
  coordChange_self i _ _ v := by simp
  continuousOn_coordChange _ _ := continuousOn_const
  coordChange_comp i j k _ _ v := by cases i <;> cases j <;> cases k <;> simp
  eventually_coordChange_eq _ _ _ _ := Eventually.of_forall fun _ => rfl

/-- `ℝ ∖ {0}`. -/
def punctured : TopologicalSpace.Opens ℝ := ⟨{x | x ≠ 0}, isOpen_ne⟩

/-- A step function on `ℝ ∖ {0}` is a flat section of the trivial line bundle over it:
flat means locally, not globally, constant. -/
theorem trivialLine_step_mem_flatSections :
    (fun x : punctured => if 0 < (x : ℝ) then (1 : ℝ) else 0) ∈
      trivialLine.flatSections punctured := by
  intro i t _
  simp only [trivialLine, ContinuousLinearMap.id_apply, ContinuousMap.coe_mk]
  rcases lt_or_gt_of_ne (show (t : ℝ) ≠ 0 from t.2) with h | h
  · filter_upwards [continuous_subtype_val.continuousAt.eventually (gt_mem_nhds h)] with t' ht'
    simp [not_lt.2 ht'.le, not_lt.2 h.le]
  · filter_upwards [continuous_subtype_val.continuousAt.eventually (lt_mem_nhds h)] with t' ht'
    simp [ht', h]

/-- The section `1` on `[0, ∞)`, `-1` on `(-∞, 0)` of the twisted line bundle is flat: it is
constant in every chart, though not locally constant as a function `ℝ → ℝ`. -/
theorem twistedLine_sign_mem_flatSectionsAlong :
    (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) ∈
      twistedLine.flatSectionsAlong (ContinuousMap.id ℝ) := by
  intro i t _
  have key : ∀ x : ℝ, twistedLine.coordChange (twistedLine.indexAt x) i x
      (if 0 ≤ x then 1 else -1) = if i = true then 1 else -1 := by
    intro x; by_cases hx : 0 ≤ x <;> cases i <;> simp [twistedLine, hx]
  exact Eventually.of_forall fun t' => (key t').trans (key t).symm

/-- The constant section `1` of the twisted line bundle is not flat: in the chart `true` it reads
`-1` on `(-∞, 0)` and `1` on `[0, ∞)`, which is not locally constant at `0`. -/
theorem const_not_mem_twistedLine :
    (fun _ : ℝ => (1 : ℝ)) ∉ twistedLine.flatSectionsAlong (ContinuousMap.id ℝ) := by
  intro h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h true 0 (Set.mem_univ _))
  have hx : dist (-(ε / 2)) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have key := hball hx
  have hneg : ¬ (0 : ℝ) ≤ -(ε / 2) := by linarith
  simp [twistedLine, hneg] at key
  norm_num at key

/-- A flat line bundle over `ℝ` with two proper charts: `false` over `(-∞, 1)`, `true` over
`(-1, ∞)`. The coordinate change is the identity on the overlap `(-1, 1)` and, between distinct
charts, multiplication by `x` off it, a value that no chart condition of a bundle ever reads. -/
def twoChart : FlatVectorBundleCore ℝ ℝ ℝ Bool where
  baseSet b := if b then Set.Ioi (-1) else Set.Iio 1
  isOpen_baseSet b := by cases b <;> simp [isOpen_Ioi, isOpen_Iio]
  indexAt x := if x < 1 then false else true
  mem_baseSet_at x := by
    by_cases hx : x < 1
    · simp [hx]
    · simp only [hx, if_false, if_true, Set.mem_Ioi]
      linarith
  coordChange i j x := if i = j ∨ x ∈ Set.Ioo (-1 : ℝ) 1 then ContinuousLinearMap.id ℝ ℝ
    else x • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    refine (continuousOn_const (c := ContinuousLinearMap.id ℝ ℝ)).congr fun x hx => ?_
    obtain ⟨hi, hj⟩ := hx
    by_cases hij : i = j
    · simp [hij]
    · have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by cases i <;> cases j <;> simp_all
      simp [hx']
  coordChange_comp i j k x hx v := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    by_cases h : x ∈ Set.Ioo (-1 : ℝ) 1
    · simp [h]
    · have e : ∀ a b : Bool, x ∈ (if a then Set.Ioi (-1) else Set.Iio 1) →
          x ∈ (if b then Set.Ioi (-1) else Set.Iio 1) → a = b := by
        intro a b ha hb
        cases a <;> cases b <;> simp only [Bool.false_eq_true, if_true, if_false, Set.mem_Iio,
          Set.mem_Ioi] at ha hb
        · rfl
        · exact absurd ⟨hb, ha⟩ h
        · exact absurd ⟨ha, hb⟩ h
        · rfl
      obtain rfl := e i j hi hj
      obtain rfl := e i k hi hk
      simp
  eventually_coordChange_eq i j x hx := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun y => by simp [hij]
    · have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by
        obtain ⟨hi, hj⟩ := hx
        cases i <;> cases j <;> simp_all
      filter_upwards [isOpen_Ioo.mem_nhds hx'] with y hy
      simp [hy, hx']

/-- The two charts of `twoChart` are `(-∞, 1)` and `(-1, ∞)`. -/
example : twoChart.baseSet false = Set.Iio 1 ∧ twoChart.baseSet true = Set.Ioi (-1) :=
  ⟨rfl, rfl⟩

/-- No chart of `twoChart` is all of `ℝ`. -/
example : ∀ b : Bool, twoChart.baseSet b ≠ Set.univ := by
  intro b h
  cases b
  · have h1 : (1 : ℝ) ∈ twoChart.baseSet false := h ▸ Set.mem_univ _
    change (1 : ℝ) < 1 at h1
    exact lt_irrefl _ h1
  · have h1 : (-1 : ℝ) ∈ twoChart.baseSet true := h ▸ Set.mem_univ _
    change (-1 : ℝ) < -1 at h1
    exact lt_irrefl _ h1

/-- Off the overlap, at `x ≥ 1`, the coordinate change from `true` to `false` is
multiplication by `x`. -/
example : ∀ x : ℝ, 1 ≤ x →
    twoChart.coordChange true false x = x • ContinuousLinearMap.id ℝ ℝ := by
  intro x hx
  simp only [twoChart, Bool.true_eq_false, Set.mem_Ioo, false_or]
  exact if_neg fun h => absurd h.2 (not_lt.2 hx)

/-- The constant section `1` of `twoChart` is flat: read in a chart `i` at a point of its base
set it is `1`. Flatness is asked only at points of the chart's base set: at `2`, outside the
base set of `false`, that chart would read it as `t'` near `2`, which is not constant. -/
theorem twoChart_const_flat :
    (fun _ : ℝ => (1 : ℝ)) ∈ twoChart.flatSectionsAlong (ContinuousMap.id ℝ) := by
  intro i t ht
  have key : ∀ x ∈ twoChart.baseSet i,
      twoChart.coordChange (twoChart.indexAt x) i x 1 = 1 := by
    intro x hx
    by_cases h : twoChart.indexAt x = i
    · rw [h]
      exact twoChart.coordChange_self i x hx 1
    · have hx2 : x ∈ (if i then Set.Ioi (-1) else Set.Iio 1) := hx
      have h2 : (if x < 1 then false else true) ≠ i := h
      have hx' : x ∈ Set.Ioo (-1 : ℝ) 1 := by
        cases i
        · have h3 : x < 1 := by simpa using hx2
          exact absurd (by simp [h3]) h2
        · have h3 : -1 < x := by simpa using hx2
          refine ⟨h3, ?_⟩
          by_contra h4
          exact h2 (by simp [h4])
      have e : (if twoChart.indexAt x = i ∨ x ∈ Set.Ioo (-1 : ℝ) 1 then ContinuousLinearMap.id ℝ ℝ
          else x • ContinuousLinearMap.id ℝ ℝ) = ContinuousLinearMap.id ℝ ℝ := if_pos (Or.inr hx')
      exact congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) e
  simp only [ContinuousMap.id_apply] at ht ⊢
  filter_upwards [(twoChart.isOpen_baseSet i).mem_nhds ht] with t' ht'
  rw [key t' ht', key t ht]

/-- The identity of `ℝ ∖ {0}` is not a flat section of the trivial line bundle: it is not
locally constant at `1`. -/
theorem id_not_mem_trivialLine_flatSections :
    (fun x : punctured => (x : ℝ)) ∉ trivialLine.flatSections punctured := by
  intro h
  have h1 : (1 : ℝ) ∈ punctured := one_ne_zero
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h () ⟨1, h1⟩ (Set.mem_univ _))
  have hmem : (1 + ε / 2 : ℝ) ∈ punctured := by
    change (1 + ε / 2 : ℝ) ≠ 0; positivity
  have hx : dist (⟨1 + ε / 2, hmem⟩ : punctured) ⟨1, h1⟩ < ε := by
    rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have key := hball hx
  simp only [trivialLine, ContinuousLinearMap.id_apply, ContinuousMap.coe_mk] at key
  linarith

/-! ### Flat sections of a flat bundle core: charts and coordinate changes -/

section FlatCore

variable {R B F ι : Type*} [NontriviallyNormedField R] [TopologicalSpace B] [NormedAddCommGroup F]
  [NormedSpace R F] (Z : FlatVectorBundleCore R B F ι)

/-- Flatness is local constancy in the sense of Mathlib: a section over `U` is flat exactly when,
for every chart, its representation in the chart is a locally constant map on the part of the
chart domain that lies in `U`. -/
theorem mem_flatSections_iff_isLocallyConstant (U : TopologicalSpace.Opens B) (s : U → F) :
    s ∈ Z.flatSections U ↔ ∀ i : ι, IsLocallyConstant
      fun x : {t : U // (t : B) ∈ Z.baseSet i} =>
        Z.coordChange (Z.indexAt (x : U)) i (x : U) (s x) := by
  have hopen : ∀ i, IsOpen {t : U | (t : B) ∈ Z.baseSet i} := fun i =>
    (Z.isOpen_baseSet i).preimage continuous_subtype_val
  refine forall_congr' fun i => ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  constructor
  · rintro h ⟨t, ht⟩
    have hc : ContinuousAt (Subtype.val : {t : U // (t : B) ∈ Z.baseSet i} → U) ⟨t, ht⟩ :=
      continuous_subtype_val.continuousAt
    exact hc.eventually (h t ht)
  · intro h t ht
    have hmap := (hopen i).isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t, ht⟩
    have h' := h ⟨t, ht⟩
    rw [← Filter.eventually_map (m := Subtype.val)
      (P := fun t' : U => Z.coordChange (Z.indexAt (t' : B)) i (t' : B) (s t') =
        Z.coordChange (Z.indexAt (t : B)) i (t : B) (s t))] at h'
    exact h'.filter_mono hmap.ge

/-- One chart at each point is enough: a section over `U` is flat exactly when, near every point
`t` of `U`, its representation in the chart `indexAt t` is constant. That the other charts
through `t` then agree rests on the coordinate changes being locally constant. -/
theorem mem_flatSections_iff_eventually_indexAt (U : TopologicalSpace.Opens B) (s : U → F) :
    s ∈ Z.flatSections U ↔ ∀ t : U, ∀ᶠ t' : U in 𝓝 t,
      Z.coordChange (Z.indexAt (t' : B)) (Z.indexAt (t : B)) (t' : B) (s t') = s t := by
  constructor
  · intro h t
    have := h (Z.indexAt (t : B)) t (Z.mem_baseSet_at _)
    simpa only [ContinuousMap.coe_mk, Z.coordChange_self _ _ (Z.mem_baseSet_at _)] using this
  · intro h i t ht
    have h1 : ∀ᶠ t' : U in 𝓝 t, (t' : B) ∈ Z.baseSet (Z.indexAt (t : B)) ∩ Z.baseSet i :=
      continuous_subtype_val.continuousAt.eventually
        (((Z.isOpen_baseSet _).inter (Z.isOpen_baseSet i)).mem_nhds ⟨Z.mem_baseSet_at _, ht⟩)
    have h2 : ∀ᶠ t' : U in 𝓝 t, Z.coordChange (Z.indexAt (t : B)) i (t' : B) =
        Z.coordChange (Z.indexAt (t : B)) i (t : B) :=
      continuous_subtype_val.continuousAt.eventually
        (Z.eventually_coordChange_eq _ i (t : B) ⟨Z.mem_baseSet_at _, ht⟩)
    filter_upwards [h t, h1, h2] with t' e1 e2 e3
    simp only [ContinuousMap.coe_mk]
    rw [← Z.coordChange_comp (Z.indexAt (t' : B)) (Z.indexAt (t : B)) i (t' : B)
      ⟨⟨Z.mem_baseSet_at _, e2.1⟩, e2.2⟩, e1, e3]

/-- The wording of the source: a section whose representation in every chart is constant on the
part of the chart domain lying in `U` is flat. -/
theorem mem_flatSections_of_const (U : TopologicalSpace.Opens B) (s : U → F)
    (h : ∀ i : ι, ∃ c : F, ∀ t : U, (t : B) ∈ Z.baseSet i →
      Z.coordChange (Z.indexAt (t : B)) i (t : B) (s t) = c) :
    s ∈ Z.flatSections U := by
  intro i t ht
  obtain ⟨c, hc⟩ := h i
  filter_upwards [continuous_subtype_val.continuousAt.eventually
    ((Z.isOpen_baseSet i).mem_nhds ht)] with t' ht'
  exact (hc t' ht').trans (hc t ht).symm

/-- The wording of the source, conversely: where the part of a chart domain lying in `U` is
connected, the representation of a flat section in that chart is constant on it. -/
theorem coordChange_eq_of_mem_flatSections_of_isPreconnected (U : TopologicalSpace.Opens B)
    (s : U → F) (hs : s ∈ Z.flatSections U) (i : ι)
    (hconn : IsPreconnected {t : U | (t : B) ∈ Z.baseSet i}) (x y : U)
    (hx : (x : B) ∈ Z.baseSet i) (hy : (y : B) ∈ Z.baseSet i) :
    Z.coordChange (Z.indexAt (x : B)) i (x : B) (s x) =
      Z.coordChange (Z.indexAt (y : B)) i (y : B) (s y) := by
  have : PreconnectedSpace {t : U // (t : B) ∈ Z.baseSet i} :=
    Subtype.preconnectedSpace hconn
  exact ((mem_flatSections_iff_isLocallyConstant Z U s).1 hs i).apply_eq_of_preconnectedSpace
    ⟨x, hx⟩ ⟨y, hy⟩

/-- Sections over the whole base: flatness over `⊤` is flatness along the identity map. -/
theorem mem_flatSections_top_iff (s : B → F) :
    (fun x : (⊤ : TopologicalSpace.Opens B) => s x) ∈ Z.flatSections ⊤ ↔
      s ∈ Z.flatSectionsAlong (ContinuousMap.id B) := by
  constructor
  · intro h i t ht
    have hc : Continuous fun b : B => (⟨b, trivial⟩ : (⊤ : TopologicalSpace.Opens B)) :=
      continuous_id.subtype_mk _
    exact hc.continuousAt.eventually (h i ⟨t, trivial⟩ ht)
  · intro h i t ht
    exact continuous_subtype_val.continuousAt.eventually (h i t ht)

/-- A flat section over `U` restricts to a flat section over every smaller open set. -/
theorem restrict_mem_flatSections {U V : TopologicalSpace.Opens B} (hVU : V ≤ U) (s : U → F)
    (hs : s ∈ Z.flatSections U) :
    (fun x : V => s ⟨x, hVU x.2⟩) ∈ Z.flatSections V := by
  intro i t ht
  have hc : Continuous fun x : V => (⟨x, hVU x.2⟩ : U) :=
    continuous_inclusion hVU
  exact hc.continuousAt.eventually (hs i ⟨t, hVU t.2⟩ ht)

end FlatCore

/-- The sign section of the twisted line bundle over all of `ℝ` is flat: it is constant in each
of the two charts, the coordinate change `-1` undoing its jump at `0`. -/
theorem twistedLine_sign_mem_flatSections :
    (fun x : (⊤ : TopologicalSpace.Opens ℝ) => if 0 ≤ (x : ℝ) then (1 : ℝ) else -1) ∈
      twistedLine.flatSections ⊤ :=
  (mem_flatSections_top_iff twistedLine _).2 twistedLine_sign_mem_flatSectionsAlong

/-- The constant section `1` of the twisted line bundle over all of `ℝ` is not flat: the frame
`indexAt` changes at `0`, and in a fixed chart the section jumps there. -/
theorem const_not_mem_twistedLine_flatSections :
    (fun _ : (⊤ : TopologicalSpace.Opens ℝ) => (1 : ℝ)) ∉ twistedLine.flatSections ⊤ :=
  fun h => const_not_mem_twistedLine ((mem_flatSections_top_iff twistedLine _).1 h)

/-- The constant section `1` of `twoChart` over all of `ℝ` is flat. A chart is consulted only
over its own domain: near `2`, outside the domain of the chart `false`, the coordinate change to
that chart is multiplication by the base point, and there the section would not read as a
locally constant map. -/
theorem twoChart_const_mem_flatSections :
    (fun _ : (⊤ : TopologicalSpace.Opens ℝ) => (1 : ℝ)) ∈ twoChart.flatSections ⊤ :=
  (mem_flatSections_top_iff twoChart _).2 twoChart_const_flat

/-- The coordinate change of `halfTwist` is locally constant off `0`. -/
theorem halfTwist_aux (i j : Bool) (x : ℝ) (hx : i = j ∨ x ≠ 0) :
    ∀ᶠ y in 𝓝 x, (if i = j ∨ 0 < y then ContinuousLinearMap.id ℝ ℝ
        else -ContinuousLinearMap.id ℝ ℝ) =
      if i = j ∨ 0 < x then ContinuousLinearMap.id ℝ ℝ else -ContinuousLinearMap.id ℝ ℝ := by
  rcases hx with rfl | hx
  · exact Eventually.of_forall fun y => by simp
  · rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      simp [not_lt.2 hy.le, not_lt.2 h.le]
    · filter_upwards [lt_mem_nhds h] with y hy
      simp [hy, h]

/-- A flat line bundle over `ℝ` with a global chart `false` and a second chart `true` over
`ℝ ∖ {0}`. The coordinate change between the two is `1` on `(0, ∞)` and `-1` on `(-∞, 0)`: it is
locally constant on the overlap `ℝ ∖ {0}`, which is not connected, and it is not constant. -/
def halfTwist : FlatVectorBundleCore ℝ ℝ ℝ Bool where
  baseSet b := if b then {x | x ≠ 0} else Set.univ
  isOpen_baseSet b := by cases b <;> simp [isOpen_ne]
  indexAt _ := false
  mem_baseSet_at _ := by simp
  coordChange i j x := if i = j ∨ 0 < x then ContinuousLinearMap.id ℝ ℝ
    else -ContinuousLinearMap.id ℝ ℝ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    intro x hx
    have hx' : i = j ∨ x ≠ 0 := by
      obtain ⟨hi, hj⟩ := hx
      cases i <;> cases j <;> simp_all
    exact (continuousAt_const.congr ((halfTwist_aux i j x hx').mono fun y hy => hy.symm)
      ).continuousWithinAt
  coordChange_comp i j k x _ v := by
    cases i <;> cases j <;> cases k <;> by_cases h : 0 < x <;> simp [h]
  eventually_coordChange_eq i j x hx := by
    have hx' : i = j ∨ x ≠ 0 := by
      obtain ⟨hi, hj⟩ := hx
      cases i <;> cases j <;> simp_all
    exact halfTwist_aux i j x hx'

/-- The departure that the passage allows is needed: the constant section `1` of `halfTwist`
(constant in the global chart) is flat, although in the chart `true` it reads `1` on `(0, ∞)` and
`-1` on `(-∞, 0)`, so that it is not the graph of a constant map there. -/
theorem halfTwist_const_mem_flatSections :
    (fun _ : (⊤ : TopologicalSpace.Opens ℝ) => (1 : ℝ)) ∈ halfTwist.flatSections ⊤ ∧
      ¬ ∃ c : ℝ, ∀ x : ℝ, x ≠ 0 → halfTwist.coordChange (halfTwist.indexAt x) true x 1 = c := by
  refine ⟨(mem_flatSections_iff_eventually_indexAt halfTwist ⊤ _).2 fun t =>
    Eventually.of_forall fun t' => by simp [halfTwist], ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc 1 one_ne_zero
  have h2 := hc (-1) (by norm_num)
  simp [halfTwist] at h1
  norm_num [halfTwist] at h2
  linarith

/-- Every chart counts: the sign section of `halfTwist` reads as the constant `1` in the chart
`true`, all over its domain `ℝ ∖ {0}`, and still it is not flat, because in the global chart
`false` it jumps at `0`. -/
theorem halfTwist_sign_not_mem_flatSections :
    (∀ x : ℝ, x ≠ 0 → halfTwist.coordChange (halfTwist.indexAt x) true x
        (if 0 ≤ x then (1 : ℝ) else -1) = 1) ∧
      (fun x : (⊤ : TopologicalSpace.Opens ℝ) => if 0 ≤ (x : ℝ) then (1 : ℝ) else -1) ∉
        halfTwist.flatSections ⊤ := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · rcases lt_or_gt_of_ne hx with h | h
    · simp [halfTwist, not_lt.2 h.le, not_le.2 h]
    · simp [halfTwist, h, h.le]
  · have h0 := (mem_flatSections_top_iff halfTwist
      (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1)).1 h false 0 (Set.mem_univ _)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h0
    have hx : dist (-(ε / 2)) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]; exact half_lt_self hε
    have key := hball hx
    have hneg : ¬ (0 : ℝ) ≤ -(ε / 2) := by linarith
    simp [halfTwist, hneg] at key
    norm_num at key

/-- The sign `±1` of a real number, `1` on `[0, ∞)`. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma sgn_mul_self (x : ℝ) : sgn x * sgn x = 1 := by unfold sgn; split_ifs <;> norm_num

/-- The sign local system on `ℝ`: fibres `ℝ`, transport `x ⟶ y` multiplication by
`sgn y · sgn x`. -/
def signLS : FundamentalGroupoid ℝ ⥤ ModuleCat.{0} ℝ where
  obj _ := ModuleCat.of ℝ ℝ
  map {x y} _ := ModuleCat.ofHom ((sgn y.as * sgn x.as) • LinearMap.id)
  map_id x := by ext; simp [sgn_mul_self]
  map_comp {x y z} _ _ := by
    ext
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, smul_eq_mul]
    linear_combination (-(sgn z.as * sgn x.as)) * sgn_mul_self y.as

/-- `diag(2, 1/2) ∈ SL₂(ℚ)`. -/
def diag2 : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![2, 0; 0, 1 / 2], by norm_num [Matrix.det_fin_two]⟩

/-- `E = [[0, 1], [0, 0]] ∈ 𝔰𝔩₂(ℚ)`. -/
def eUp : LieAlgebra.SpecialLinear.sl (Fin 2) ℚ :=
  ⟨!![0, 1; 0, 0], by show Matrix.trace (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) = 0; simp⟩

/-- `Ad(diag(2, 1/2)) E = 4E` (conjugation `g E g⁻¹`, not `g⁻¹ E g` nor the trivial action). -/
theorem adSL2_diag2_eUp : adSL2 ℚ diag2 eUp = (4 : ℚ) • eUp := by
  apply Subtype.ext
  change (diag2 : Matrix (Fin 2) (Fin 2) ℚ) * eUp.1 *
    ((diag2⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) = (4 : ℚ) • eUp.1
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [diag2, eUp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two]

/-- The holonomy at the basepoint of the local system of `ρ` is `ρ`. -/
theorem ofRep_map_basepoint {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)
    {V : Type} [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ (FundamentalGroup X x₀) V)
    (g : FundamentalGroup X x₀) : (ofRep x₀ ρ).map g = ModuleCat.ofHom (ρ g) := by
  simp [ofRep]

/-- The constant local system `ℝ` on `ℝ`. -/
def constLS : FundamentalGroupoid ℝ ⥤ ModuleCat.{0} ℝ :=
  (Functor.const _).obj (ModuleCat.of ℝ ℝ)

/-- Multiplication `ℝ ⊗ ℝ → ℝ` as a pairing of the constant local system with itself. -/
def mulκ : constLS ⊗ constLS ⟶ constLS where
  app _ := ModuleCat.ofHom (TensorProduct.lift (LinearMap.mul ℝ ℝ))
  naturality _ _ _ := by simp [constLS]; rfl

/-- The weighted total `Σ_σ w(σ) c(σ)` of a chain with constant coefficients. -/
def total {n : ℕ} (w : C(stdSimplex ℝ (Fin (n + 1)), ℝ) → ℝ) : Chain constLS n →ₗ[ℝ] ℝ :=
  DFinsupp.lsum ℝ fun σ => w σ • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

/-- The weighted total of a one-term chain. -/
theorem total_single {n : ℕ} (w : C(stdSimplex ℝ (Fin (n + 1)), ℝ) → ℝ)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) (v : ℝ) :
    total w (DFinsupp.single σ v) = w σ * v := by
  unfold total
  erw [DFinsupp.lsum_single]
  rfl

/-- The segment `Δ¹ → ℝ` from `1` to `3`. -/
def seg : C(stdSimplex ℝ (Fin 2), ℝ) :=
  ⟨fun x => x.1 0 + 3 * x.1 1, ((continuous_apply 0).comp continuous_subtype_val).add
    (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩

/-- The triangle `Δ² → ℝ` with vertices `1, 2, 3`. -/
def tri : C(stdSimplex ℝ (Fin 3), ℝ) :=
  ⟨fun x => x.1 0 + 2 * x.1 1 + 3 * x.1 2,
    have h (i : Fin 3) : Continuous fun x : stdSimplex ℝ (Fin 3) => x.1 i :=
      (continuous_apply i).comp continuous_subtype_val
    ((h 0).add (continuous_const.mul (h 1))).add (continuous_const.mul (h 2))⟩

/-- Evaluation at the leading vertex. -/
def atV0 {n : ℕ} (τ : C(stdSimplex ℝ (Fin (n + 1)), ℝ)) : ℝ := τ (stdSimplex.vertex 0)

/-- `∂[1 → 3]` weighted by the leading vertex is `3 - 1 = 2` (sign `(-1)ⁱ` on face `i`). -/
theorem totalC_boundary_seg :
    total atV0 (boundary constLS 0 (DFinsupp.single seg (show ℝ from 1))) = 2 := by
  unfold boundary
  erw [DFinsupp.lsum_single, LinearMap.sum_apply, Fin.sum_univ_two, map_add]
  erw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    map_smul, map_smul, DFinsupp.lsingle_apply, DFinsupp.lsingle_apply, total_single, total_single]
  change (-1 : ℝ) ^ (0 : ℕ) * (atV0 (seg.comp (simplexMap (Fin.succAbove 0))) * 1) +
    (-1 : ℝ) ^ (1 : ℕ) * (atV0 (seg.comp (simplexMap (Fin.succAbove 1))) * 1) = 2
  simp [atV0, seg, simplexMap, stdSimplex.map_vertex]
  norm_num

/-- The cochain `τ ↦ τ e₀`. -/
def cv0 (n : ℕ) : Cochain constLS n := fun τ => (τ (stdSimplex.vertex 0) : ℝ)

/-- The cochain `τ ↦ τ e₁`. -/
def cv1 (n : ℕ) : Cochain constLS (n + 1) := fun τ => (τ (stdSimplex.vertex 1) : ℝ)

/-- `δ(τ ↦ τ e₀)[1 → 3] = 3 - 1 = 2` for the constant local system. -/
theorem coboundary_seg : coboundary constLS 0 (cv0 0) seg = (show ℝ from 2) := by
  unfold coboundary
  erw [LinearMap.pi_apply]
  erw [LinearMap.sum_apply, Fin.sum_univ_two]
  erw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change (-1 : ℝ) ^ (0 : ℕ) * seg.comp (simplexMap (Fin.succAbove 0)) (stdSimplex.vertex 0) +
    (-1 : ℝ) ^ (1 : ℕ) * seg.comp (simplexMap (Fin.succAbove 1)) (stdSimplex.vertex 0) = 2
  simp [seg, simplexMap, stdSimplex.map_vertex]
  norm_num

/-- `δ(τ ↦ τ e₁)[1, 2, 3] = 3 - 3 + 2 = 2`. -/
theorem coboundary_tri : coboundary constLS 1 (cv1 0) tri = (show ℝ from 2) := by
  unfold coboundary
  erw [LinearMap.pi_apply]
  erw [LinearMap.sum_apply, Fin.sum_univ_three]
  erw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
  change (-1 : ℝ) ^ (0 : ℕ) * tri.comp (simplexMap (Fin.succAbove 0)) (stdSimplex.vertex 1) +
    (-1 : ℝ) ^ (1 : ℕ) * tri.comp (simplexMap (Fin.succAbove 1)) (stdSimplex.vertex 1) +
    (-1 : ℝ) ^ (2 : ℕ) * tri.comp (simplexMap (Fin.succAbove 2)) (stdSimplex.vertex 1) = 2
  have e : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  simp [tri, simplexMap, stdSimplex.map_vertex, e]

/-- Alexander–Whitney: `(α ∪ β)[1, 2, 3] = α[1, 2] · β[2, 3] = 1 · 3` for `α = (τ ↦ τ e₀)`,
`β = (τ ↦ τ e₁)`. -/
theorem cup_tri : cup mulκ 1 1 (cv0 1) (cv1 0) tri = (show ℝ from 3) := by
  change tri.comp (simplexMap fun i : Fin 2 => (⟨i, by omega⟩ : Fin 3)) (stdSimplex.vertex 0) *
    tri.comp (simplexMap fun j : Fin 2 => (⟨1 + j, by omega⟩ : Fin 3)) (stdSimplex.vertex 1) = 3
  simp [tri, simplexMap, stdSimplex.map_vertex]

/-- `(α ∪ β)[1 → 3] = α[1] · β[1 → 3] = 1 · 3` for `α = (τ ↦ τ e₀)` of degree `0`. -/
theorem cup_seg : cup mulκ 0 1 (cv0 0) (cv1 0) seg = (show ℝ from 3) := by
  change seg.comp (simplexMap fun i : Fin 1 => (⟨i, by omega⟩ : Fin 2)) (stdSimplex.vertex 0) *
    seg.comp (simplexMap fun j : Fin 2 => (⟨0 + j, by omega⟩ : Fin 2)) (stdSimplex.vertex 1) = 3
  simp [seg, simplexMap, stdSimplex.map_vertex]

/-- Evaluation at the vertex `e₁` of a 1-simplex. -/
def atV1 (τ : C(stdSimplex ℝ (Fin 2), ℝ)) : ℝ := τ (stdSimplex.vertex 1)

/-- `α ∩ [1, 2, 3] = α[1, 2] · [2, 3]`, `α = (τ ↦ τ e₀)`; weighted by `τ e₁` its total is
`1 · 3`. -/
theorem totalC_cap_tri :
    total atV1 (cap mulκ 1 1 (cv0 1) (DFinsupp.single tri (show ℝ from 1))) = 3 := by
  unfold cap
  erw [LinearMap.comp_apply, LinearEquiv.coe_coe, DFinsupp.lsum_single, LinearMap.pi_apply]
  change total atV1 (DFinsupp.single
    (tri.comp (simplexMap fun j : Fin 2 => (⟨1 + j, by omega⟩ : Fin 3)))
    (tri.comp (simplexMap fun i : Fin 2 => (⟨i, by omega⟩ : Fin 3)) (stdSimplex.vertex 0) *
      (show ℝ from 1))) = 3
  rw [total_single]
  simp [atV1, tri, simplexMap, stdSimplex.map_vertex]

/-- `α ∩ [1 → 3] = α[1] · [1 → 3]` for `α = (τ ↦ τ e₀)` of degree `0`; weighted by `τ e₀` its
total is `1 · 1`. -/
theorem totalC_cap_seg :
    total atV0 (cap mulκ 0 1 (cv0 0) (DFinsupp.single seg (show ℝ from 1))) = 1 := by
  unfold cap
  erw [LinearMap.comp_apply, LinearEquiv.coe_coe, DFinsupp.lsum_single, LinearMap.pi_apply]
  change total atV0 (DFinsupp.single
    (seg.comp (simplexMap fun j : Fin 2 => (⟨0 + j, by omega⟩ : Fin 2)))
    (seg.comp (simplexMap fun i : Fin 1 => (⟨i, by omega⟩ : Fin 2)) (stdSimplex.vertex 0) *
      (show ℝ from 1))) = 1
  rw [total_single]
  simp [atV0, seg, simplexMap, stdSimplex.map_vertex]

/-- `∂[1, 2, 3] = [2, 3] - [1, 3] + [1, 2]`; weighted by `τ e₁` its total is `3 - 3 + 2`. -/
theorem totalC_boundary_tri :
    total atV1 (boundary constLS 1 (DFinsupp.single tri (show ℝ from 1))) = 2 := by
  unfold boundary
  erw [DFinsupp.lsum_single, LinearMap.sum_apply, Fin.sum_univ_three, map_add, map_add]
  erw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, map_smul, map_smul, map_smul,
    DFinsupp.lsingle_apply, DFinsupp.lsingle_apply, DFinsupp.lsingle_apply,
    total_single, total_single, total_single]
  change (-1 : ℝ) ^ (0 : ℕ) * (atV1 (tri.comp (simplexMap (Fin.succAbove 0))) * 1) +
    (-1 : ℝ) ^ (1 : ℕ) * (atV1 (tri.comp (simplexMap (Fin.succAbove 1))) * 1) +
    (-1 : ℝ) ^ (2 : ℕ) * (atV1 (tri.comp (simplexMap (Fin.succAbove 2))) * 1) = 2
  have e : Fin.succAbove (2 : Fin 3) 1 = 1 := rfl
  simp [atV1, tri, simplexMap, stdSimplex.map_vertex, e]

/-- The loop `t ↦ t (1 - t)²` at `0` in `ℝ`; it is not its own reverse. -/
def bump : Path (0 : ℝ) 0 where
  toFun t := (t : ℝ) * (1 - t) ^ 2
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The point `(2/3, 1/3)` of `Δ¹`. -/
def third : stdSimplex ℝ (Fin 2) :=
  ⟨![2 / 3, 1 / 3], fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩

/-- `bump ⊗ 1` weighted by the value at `(2/3, 1/3)` is `bump(1/3) = 4/27`; the reversed loop
would give `bump(2/3) = 2/27`. -/
theorem totalC_curveCycle_bump :
    total (fun τ => τ third) (curveCycle (L := constLS) bump ⟨(1 : ℝ), rfl⟩) = 4 / 27 := by
  change total (fun τ => τ third) (DFinsupp.single (loopSimplex bump) (1 : ℝ)) = 4 / 27
  rw [total_single]
  change bump ⟨1 / 3, _⟩ * 1 = 4 / 27
  norm_num [bump]

section General

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]
  (L : FundamentalGroupoid X ⥤ ModuleCat.{0} R)

/-- `Δⁿ` is convex, hence simply connected. -/
instance (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  haveI := (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace
    ⟨_, single_mem_stdSimplex ℝ (0 : Fin (n + 1))⟩
  inferInstance

/-- The class of a path with re-labelled endpoints. -/
theorem fromPath_cast {x y x' y' : X} (γ : Path x y) (hx : x' = x) (hy : y' = y) :
    FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (γ.cast hx hy)) =
      eqToHom (congrArg FundamentalGroupoid.mk hx) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) ≫
          eqToHom (congrArg FundamentalGroupoid.mk hy.symm) := by
  subst hx hy; simp

/-- Vectors in two equal fibres are `HEq` when `eqToHom` carries one to the other. -/
theorem heq_of_map_eqToHom {a b : FundamentalGroupoid X} (h : a = b) (x : L.obj a) (y : L.obj b)
    (hxy : (L.map (eqToHom h)).hom x = y) : HEq x y := by
  subst h; subst hxy; simp

/-- Degenerate case: transport from a point of `Δⁿ` to itself is the identity. -/
theorem transport_self {n : ℕ} (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (p : stdSimplex ℝ (Fin (n + 1))) (w) : transport L σ p p w = w := by
  have h1 : FundamentalGroupoid.fromPath
      (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath p p)) = 𝟙 _ :=
    Subsingleton.elim (α := Path.Homotopic.Quotient p p) _ _
  unfold transport
  rw [h1, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

/-- A vector fixed by the holonomy of `α` is carried to itself along any reparametrisation of
`α` with moved endpoints. -/
theorem map_eqToHom_holonomy {p q₀ q₁ : X} (α : Path p p) (β : Path q₀ q₁) (h0 : q₀ = p)
    (h1 : q₁ = p) (hβ : β = α.cast h0 h1) (v : L.obj ⟨p⟩)
    (hv : (L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk α))).hom v = v) :
    (L.map (eqToHom (congrArg FundamentalGroupoid.mk (h1.trans h0.symm)))).hom
      ((L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk β))).hom
        ((L.map (eqToHom (congrArg FundamentalGroupoid.mk h0.symm))).hom v)) =
      (L.map (eqToHom (congrArg FundamentalGroupoid.mk h0.symm))).hom v := by
  subst h0 h1 hβ
  simpa using hv

open scoped Classical in
/-- A 1-simplex with equal endpoints and a coefficient carried to itself around it is a cycle. -/
theorem boundary_single_of_loop (σ : C(stdSimplex ℝ (Fin 2), X))
    (w : L.obj ⟨σ (stdSimplex.vertex 0)⟩) (hσ : σ (stdSimplex.vertex 1) = σ (stdSimplex.vertex 0))
    (hw : (L.map (eqToHom (congrArg FundamentalGroupoid.mk hσ))).hom
      (transport L σ (stdSimplex.vertex 0) (stdSimplex.vertex 1) w) = w) :
    boundary L 0 (DFinsupp.single σ w) = 0 := by
  unfold boundary
  erw [DFinsupp.lsum_single, LinearMap.sum_apply, Fin.sum_univ_two]
  erw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    DFinsupp.lsingle_apply, DFinsupp.lsingle_apply]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    ← sub_eq_add_neg, sub_eq_zero]
  rw [DFinsupp.single_eq_single_iff]
  left
  have h0 : simplexMap (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
    simp [simplexMap, stdSimplex.map_vertex]
  have h1 : simplexMap (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
    simp [simplexMap, stdSimplex.map_vertex]
  constructor
  · ext x
    rw [Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) x (stdSimplex.vertex 0)]
    simp only [ContinuousMap.comp_apply, h0, h1, hσ]
  · show HEq (transport L σ (stdSimplex.vertex 0)
        (simplexMap (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0)) w)
      (transport L σ (stdSimplex.vertex 0)
        (simplexMap (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0)) w)
    rw [h0, h1, transport_self]
    exact heq_of_map_eqToHom L _ _ _ hw

open scoped Classical in
/-- The statement's conclusion: `α ⊗ v` is a 1-cycle for `v` fixed by the holonomy `L[α]`. -/
theorem boundary_curveCycle {p : X} (α : Path p p)
    (v : LinearMap.eqLocus
      (L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk α))).hom LinearMap.id) :
    boundary L 0 (curveCycle α v) = 0 := by
  obtain ⟨v, hv⟩ := v
  have hv' : (L.map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk α))).hom v = v := hv
  have hp0 : loopSimplex α (stdSimplex.vertex 0) = p := by
    simp [loopSimplex]
  have hp1 : loopSimplex α (stdSimplex.vertex 1) = p := by
    simp [loopSimplex]
  refine boundary_single_of_loop L (loopSimplex α)
    ((L.map (eqToHom (congrArg FundamentalGroupoid.mk hp0.symm))).hom v) (hp1.trans hp0.symm) ?_
  let H := stdSimplexHomeomorphUnitInterval
  let γ : Path (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) (stdSimplex.vertex 1) :=
    { toFun := fun t => H.symm t
      continuous_toFun := H.symm.continuous
      source' := by rw [H.symm_apply_eq]; simp [H]
      target' := by rw [H.symm_apply_eq]; simp [H] }
  have hs : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2))
        (stdSimplex.vertex 1))) = FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ) :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  have hγ : γ.map (loopSimplex α).continuous = α.cast hp0 hp1 := by
    ext t
    change α (H (H.symm t)) = α t
    rw [Homeomorph.apply_symm_apply]
  unfold transport
  rw [hs]
  exact map_eqToHom_holonomy L α _ hp0 hp1 hγ v hv'

/-- Degenerate case: on empty `X` there are no singular simplices, so `C_n(X; L) = 0`. -/
theorem chain_subsingleton_of_isEmpty [IsEmpty X] (n : ℕ) : Subsingleton (Chain L n) :=
  ⟨fun _ _ => DFinsupp.ext fun σ => (IsEmpty.false (σ (stdSimplex.vertex 0))).elim⟩

/-- Degenerate case: on empty `X`, `C^n(X; L) = 0`. -/
theorem cochain_subsingleton_of_isEmpty [IsEmpty X] (n : ℕ) : Subsingleton (Cochain L n) :=
  ⟨fun _ _ => funext fun σ => (IsEmpty.false (σ (stdSimplex.vertex 0))).elim⟩

variable {L}

end General

/-- Degenerate case: `-1 ∈ SL₂` acts trivially in the adjoint representation. -/
theorem adSL2_neg_one (k : Type*) [CommRing k] : adSL2 k (-1) = 1 := by
  ext A : 1
  simp only [adSL2, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Module.End.one_apply]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

section Adjoint

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X]

/-- Degenerate case: the local system of the trivial representation has identity transport. -/
theorem ofRep_trivial_map {R : Type} [CommRing R] (x₀ : X) {V : Type} [AddCommGroup V]
    [Module R V] {x y : FundamentalGroupoid X} (p : x ⟶ y) :
    (ofRep x₀ (Representation.trivial R (FundamentalGroup X x₀) V)).map p = 𝟙 _ := by
  simp [ofRep]

/-- Transport of `ofRep x₀ ρ` along a path between points equal to `x₀` is `ρ` of its class. -/
theorem ofRep_map_of_eq {R : Type} [CommRing R] (x₀ : X) {V : Type} [AddCommGroup V]
    [Module R V] (ρ : Representation R (FundamentalGroup X x₀) V) {a b : X}
    (ha : a = x₀) (hb : b = x₀) (β : Path a b) :
    (ofRep x₀ ρ).map (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk β)) =
      ModuleCat.ofHom
        (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (β.cast ha.symm hb.symm)))) := by
  subst ha hb
  simp [ofRep]

/-- Transport in `ofRep x₀ ρ` (constant fibre `V`) only depends on the source point's value. -/
theorem transport_ofRep_congr {R : Type} [CommRing R] (x₀ : X) {V : Type} [AddCommGroup V]
    [Module R V] (ρ : Representation R (FundamentalGroup X x₀) V) {n : ℕ}
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) {p p' : stdSimplex ℝ (Fin (n + 1))} (h : p = p')
    (q : stdSimplex ℝ (Fin (n + 1))) (v : V) :
    transport (ofRep x₀ ρ) σ p q v = transport (ofRep x₀ ρ) σ p' q v := by
  subst h; rfl

/-- Transport in `ofRep x₀ ρ` from `e₁` back to `e₀` along `loopSimplex γ` is `ρ [γ]⁻¹`. -/
theorem transport_loopSimplex_ofRep {R : Type} [CommRing R] (x₀ : X) {V : Type}
    [AddCommGroup V] [Module R V] (ρ : Representation R (FundamentalGroup X x₀) V)
    (γ : Path x₀ x₀) (v : V) :
    transport (ofRep x₀ ρ) (loopSimplex γ) (stdSimplex.vertex 1) (stdSimplex.vertex 0) v =
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ v := by
  have hp0 : loopSimplex γ (stdSimplex.vertex 0) = x₀ := by simp [loopSimplex]
  have hp1 : loopSimplex γ (stdSimplex.vertex 1) = x₀ := by simp [loopSimplex]
  let H := stdSimplexHomeomorphUnitInterval
  let γ' : Path (stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)) (stdSimplex.vertex 1) :=
    { toFun := fun t => H.symm t
      continuous_toFun := H.symm.continuous
      source' := by rw [H.symm_apply_eq]; simp [H]
      target' := by rw [H.symm_apply_eq]; simp [H] }
  have hs : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk
      (PathConnectedSpace.somePath (stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2))
        (stdSimplex.vertex 0))) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk γ'.symm) :=
    Subsingleton.elim (α := Path.Homotopic.Quotient _ _) _ _
  have hγ : (γ'.symm.map (loopSimplex γ).continuous).cast hp1.symm hp0.symm = γ.symm := by
    ext t
    change γ (H (H.symm (unitInterval.symm t))) = γ (unitInterval.symm t)
    rw [Homeomorph.apply_symm_apply]
  unfold transport
  rw [hs]
  erw [ofRep_map_of_eq x₀ ρ hp1 hp0 (γ'.symm.map (loopSimplex γ).continuous)]
  rw [hγ]
  rfl

/-- In `C^•(X, Ad_ρ)`, `δ` of the constant 0-cochain `A` on the loop `γ` at `x₀` is
`Ad(ρ [γ]⁻¹) A - A` (zero for the trivial representation). -/
theorem coboundary_const_loopSimplex {k : Type} [CommRing k] (x₀ : X)
    (ρ : FundamentalGroup X x₀ →* Matrix.SpecialLinearGroup (Fin 2) k) (γ : Path x₀ x₀)
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) k) :
    coboundary (ofRep x₀ ((adSL2 k).comp ρ)) 0 (fun _ => A : adjointCochain x₀ ρ 0)
        (loopSimplex γ) =
      (adSL2 k (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹) A - A :
        LieAlgebra.SpecialLinear.sl (Fin 2) k) := by
  unfold coboundary
  erw [LinearMap.pi_apply, LinearMap.sum_apply, Fin.sum_univ_two]
  erw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  have h0 : simplexMap (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0) = stdSimplex.vertex 1 := by
    simp [simplexMap, stdSimplex.map_vertex]
  have h1 : simplexMap (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0) = stdSimplex.vertex 0 := by
    simp [simplexMap, stdSimplex.map_vertex]
  change (-1 : k) ^ (0 : ℕ) • transport (ofRep x₀ ((adSL2 k).comp ρ)) (loopSimplex γ)
      (simplexMap (Fin.succAbove (0 : Fin 2)) (stdSimplex.vertex 0)) (stdSimplex.vertex 0) A +
    (-1 : k) ^ (1 : ℕ) • transport (ofRep x₀ ((adSL2 k).comp ρ)) (loopSimplex γ)
      (simplexMap (Fin.succAbove (1 : Fin 2)) (stdSimplex.vertex 0)) (stdSimplex.vertex 0) A = _
  rw [transport_ofRep_congr _ _ _ h0, transport_ofRep_congr _ _ _ h1]
  erw [transport_self, transport_loopSimplex_ofRep]
  change (-1 : k) ^ (0 : ℕ) • adSL2 k (ρ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk γ))⁻¹) A + (-1 : k) ^ (1 : ℕ) • A = _
  rw [pow_zero, pow_one, one_smul, neg_one_smul, ← sub_eq_add_neg]

end Adjoint

end LocalCoefficients.Sanity
