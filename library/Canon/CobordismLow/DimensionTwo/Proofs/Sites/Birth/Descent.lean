import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarCover

/-!
# Two critical points on the fold of a star family

In a chart of a star family a member has two critical points exactly when the critical values
descend somewhere along its fold.  Where they do not rise the fold lies between the intervals, so
these points have one slot over the family: that of the two critical points.

## Main definitions

* `CobordismLow.Sites.BirthChart.HasDescent`: two critical points in each member.

## Main results

* `CobordismLow.Sites.BirthChart.mem_criticalPoints_iff`: the critical points in the chart.
* `CobordismLow.Sites.BirthChart.slotAt_descent_eq`: one slot over the family.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set Filter
  Function Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo (criticalPoints)
open CobordismLow.DimensionTwo.Framed (labelType)
open CobordismLow.Local (unitIndex vertexMap boundary part corep)
open CobordismLow.Local.DiagonalCylinder (start)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (Directions)
open scoped Topology

noncomputable section

namespace CobordismLow.Sites

namespace BirthChart

variable {m : ℕ} {k : Fin 2 → ℕ} {a b : SimplexCategory} {ε : ℝ}
  {σ : StructuredFamily (fieldStructure labelType) m k a} (C : BirthChart ε σ)

/-! ### Two critical points in each member -/

/-- The slope of the critical values along the fold. -/
abbrev slope (z : ℝ × Canon.TopologicalSimplex a.len) : ℝ :=
  deriv (fun X ↦ C.profile (X, z.2)) z.1

/-- The slope is continuous. -/
theorem continuous_slope : Continuous C.slope :=
  ((continuousOn_univ.1 (C.smooth.fibreDeriv isOpen_univ).continuousOn).clm_apply
    continuous_const (g := fun _ ↦ (1 : ℝ))).congr fun z ↦
      ((C.smooth.hasFDerivAt (q := z) trivial).hasDerivAt.deriv).symm

/-- The critical values descend somewhere along the fold in each member: each member has two
critical points. -/
def HasDescent : Prop := ∀ s, ∃ x ∈ C.foldSet s, C.slope (x, s) < 0

/-- Whether the critical values descend does not depend on the chart. -/
theorem HasDescent.congr {C : BirthChart ε σ} (h : C.HasDescent) (C' : BirthChart ε σ) :
    C'.HasDescent := fun s ↦ by
  obtain ⟨x, hx, hd⟩ := h s
  obtain ⟨hx', -, he⟩ := C.fold_eq C' hx
  refine ⟨x, hx', ?_⟩
  have e := he 1
  simp only [iteratedDeriv_one] at e
  exact e.trans_lt hd

/-- A reindexed chart with descent has descent. -/
theorem HasDescent.reindex {C : BirthChart ε σ} (h : C.HasDescent) (f : b ⟶ a) :
    (C.reindex f).HasDescent := fun s ↦ by
  obtain ⟨x, hx, hd⟩ := h (Canon.TopologicalSimplex.map f s)
  exact ⟨x, (C.foldSet_reindex f s).symm ▸ hx, hd⟩

/-- The first times of the fold form a convex set. -/
theorem convex_foldSet (s : Canon.TopologicalSimplex a.len) : Convex ℝ (C.foldSet s) := by
  obtain ⟨p, q, -, hI, -⟩ := C.isStarFold.exists_eq_Ioo C.smooth s
  exact hI ▸ convex_Ioo p q

/-- The slope is a convex function of the first time. -/
theorem convexOn_slope (s : Canon.TopologicalSimplex a.len) :
    ConvexOn ℝ univ fun x ↦ C.slope (x, s) :=
  (strictConvexOn_deriv (contDiff_iff_contDiffAt.2 fun x ↦ (C.smooth.1 (x, s) trivial).of_le
    (WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ ⊤))) (C.third s)).convexOn

/-- Where the critical values do not rise the times of the fold lie between the intervals. -/
theorem isBetween_fold {x : ℝ} {s : Canon.TopologicalSimplex a.len} (hx : x ∈ C.foldSet s)
    (hd : C.slope (x, s) ≤ 0) :
    IsBetween (σ.family.intervals 0) x s ∧
      IsBetween (σ.family.intervals 1) (C.profile (x, s)) s := by
  refine ⟨C.isStarFold.avoid s x hx, fun j hj ↦ ?_⟩
  rcases hd.lt_or_eq with hlt | heq
  · set f : ℝ → ℝ := fun X ↦ C.profile (X, s)
    set lo := (σ.family.intervals 1).lo j s
    set hi := (σ.family.intervals 1).hi j s
    have hf : HasDerivAt f (C.slope (x, s)) x :=
      ((C.smooth.1 (x, s) trivial).differentiableAt (by simp)).hasDerivAt
    have hneg : ∀ᶠ y in 𝓝[≠] x, _root_.slope f x y < 0 :=
      (hasDerivAt_iff_tendsto_slope.1 hf).eventually_lt_const hlt
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ C.foldSet s ∧ C.slope (y, s) < 0 :=
      ((C.isStarFold.isOpen_at s).eventually_mem hx).and
        ((C.continuous_slope.comp (Continuous.prodMk_left s)).continuousAt.eventually_lt
          continuousAt_const hlt)
    have hno : ∀ y, y ∈ C.foldSet s → C.slope (y, s) < 0 → f y ∉ Ioo lo hi :=
      fun y hy hy' hI ↦
      hy'.not_gt (C.isStarFold.rise s j (f y) hI y hy rfl)
    have hc : ContinuousAt f x := hf.continuousAt
    have hlh : lo < hi := (σ.family.intervals 1).lo_lt_hi j s
    rcases hj.1.eq_or_lt with elo | hlo
    · obtain ⟨y, ⟨hy, hy'⟩, hyn, hy₁, hyx⟩ :=
        ((hnear.filter_mono nhdsWithin_le_nhds).and
          ((hneg.filter_mono (nhdsWithin_mono x (show Iio x ⊆ {x}ᶜ from
            fun _ h ↦ ne_of_lt h))).and
            (((hc.eventually_lt continuousAt_const
              (show f x < hi from elo.symm.trans_lt hlh)).filter_mono
              nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio x))))).exists
      refine hno y hy hy' ⟨elo.trans_lt ?_, hy₁⟩
      rw [slope_def_field, div_lt_iff_of_neg (sub_neg.2 hyx), zero_mul, sub_pos] at hyn
      exact hyn
    rcases hj.2.eq_or_lt with ehi | hhi
    · obtain ⟨y, ⟨hy, hy'⟩, hyn, hy₁, hyx⟩ :=
        ((hnear.filter_mono nhdsWithin_le_nhds).and
          ((hneg.filter_mono (nhdsWithin_mono x (show Ioi x ⊆ {x}ᶜ from
            fun _ h ↦ ne_of_gt h))).and
            (((continuousAt_const.eventually_lt hc (show lo < f x from hlo)).filter_mono
              nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi x))))).exists
      refine hno y hy hy' ⟨hy₁, ?_⟩
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hyx), zero_mul, sub_neg] at hyn
      exact hyn.trans_eq ehi
    exact hno x hx hlt ⟨hlo, hhi⟩
  · have h := (fold_critical_iff C.ne_zero C.isPatch C.smooth (fun q hq ↦ (C.times q hq).2)
      (q := (![x, 0], s)) hx).2 ⟨rfl, by simpa using heq⟩
    have hmem := (C.isPatch.mem_inter (q := (![x, 0], s)) hx).2
    refine isBetween_of_not_surjects (i := 1) hmem le_rfl h j ?_
    have e : C.profile (x, s) = (C.map (![x, 0], s)).2 1 := by
      simpa using (C.times (![x, 0], s) hx).2.symm
    rw [e] at hj
    rw [inclPoint_eq]
    exact hj

/-- The point of the fold over a first time. -/
abbrev foldPoint (z : ℝ × Canon.TopologicalSimplex a.len) : Point 2 a.len :=
  C.point (![z.1, 0], z.2)

/-- The points of the fold move continuously. -/
theorem continuousOn_foldPoint :
    ContinuousOn C.foldPoint {z | z.1 ∈ C.foldSet z.2} := by
  have h : ContinuousOn (fun q ↦ C.point q) C.dom :=
    (continuous_inclPoint _).comp_continuousOn
      (C.isPatch.smooth.continuousOn.prodMk continuousOn_snd)
  exact h.comp
    (f := fun z : ℝ × Canon.TopologicalSimplex a.len ↦ ((![z.1, 0] : Fin 2 → ℝ), z.2))
    (by fun_prop) fun z hz ↦ hz

/-- A member with descent has a critical point on the fold. -/
theorem exists_slope_eq_zero (h : C.HasDescent) (s : Canon.TopologicalSimplex a.len) :
    ∃ x ∈ C.foldSet s, C.slope (x, s) = 0 := by
  obtain ⟨x, hx, hd⟩ := h s
  have hl : IsLevel C.grid C.baseLevel := isLevel_lowerLevel (by norm_num) (by norm_num)
  obtain ⟨hc, ec⟩ := C.isStarFold.levelPoint_spec hl s
  obtain ⟨j, hj⟩ := hl s
  have hpos : 0 < C.slope (C.centre s, s) := C.isStarFold.rise s j _ hj _ hc ec
  have hcont : ContinuousOn (fun y ↦ C.slope (y, s)) (C.foldSet s) :=
    (C.continuous_slope.comp (Continuous.prodMk_left s)).continuousOn
  exact (C.convex_foldSet s).isPreconnected.intermediate_value hx hc hcont
    ⟨hd.le, hpos.le⟩

/-- The critical points of the family are the points of the fold where the slope vanishes. -/
theorem mem_criticalPoints_iff {p : Point 2 a.len} :
    p ∈ criticalPoints σ.family 1 ↔
      ∃ x ∈ C.foldSet p.2, C.slope (x, p.2) = 0 ∧ C.foldPoint (x, p.2) = p := by
  constructor
  · rintro ⟨hp, hcrit⟩
    obtain ⟨⟨u, s⟩, hu, rfl⟩ : p ∈ (fun q ↦ inclPoint C.size (C.map q, q.2)) '' C.dom :=
      C.isPatch.image_eq.symm ▸ ⟨trivial, hp⟩
    obtain ⟨h₀, h₁⟩ :=
      (fold_critical_iff C.ne_zero C.isPatch C.smooth (fun q hq ↦ (C.times q hq).2) hu).1 hcrit
    have e : u = ![u 0, 0] := funext (Fin.forall_fin_two.2 ⟨rfl, h₀⟩)
    have hs : (inclPoint C.size (C.map (u, s), s)).2 = s := C.point_snd (q := (u, s))
    rw [e] at hu
    refine ⟨u 0, ?_, ?_, ?_⟩
    · rw [hs]
      exact hu
    · rw [hs]
      exact h₁
    · rw [hs, foldPoint, ← e]
      rfl
  · rintro ⟨x, hx, hd, e⟩
    rw [← e]
    exact ⟨C.point_mem hx, (fold_critical_iff C.ne_zero C.isPatch C.smooth
      (fun q hq ↦ (C.times q hq).2) (q := (![x, 0], _)) hx).2 ⟨rfl, by simpa using hd⟩⟩

section Slot

variable {d : Local.Index 2} {L : SimplexCategoryᵒᵖ} {z : ((fieldBord labelType).obj d).obj L}
  (C : BirthChart ε (z : StructuredFamily (fieldStructure labelType) _ _ L.unop))

/-- Where the critical values do not rise the points of the fold lie between the intervals. -/
theorem isBetweenAll_fold {x : ℝ} {s : Canon.TopologicalSimplex L.unop.len}
    (hx : x ∈ C.foldSet s) (hd : C.slope (x, s) ≤ 0) : IsBetweenAll z (C.foldPoint (x, s)) := by
  refine ⟨C.point_mem hx, fun i ↦ ?_⟩
  rw [C.point_time, C.point_snd, C.times_eq hx]
  fin_cases i
  · simpa using (C.isBetween_fold hx hd).1
  · simpa using (C.isBetween_fold hx hd).2

/-- **A family with descent has one slot where the critical values do not rise.** -/
theorem slotAt_descent_eq (h : C.HasDescent) {x y : ℝ}
    {s t : Canon.TopologicalSimplex L.unop.len} (hx : x ∈ C.foldSet s)
    (hdx : C.slope (x, s) ≤ 0) (hy : y ∈ C.foldSet t) (hdy : C.slope (y, t) ≤ 0) :
    slotAt z ⟨C.foldPoint (x, s), C.point_mem hx⟩ =
      slotAt z ⟨C.foldPoint (y, t), C.point_mem hy⟩ := by
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const
    (t := fun s ↦ C.foldSet s ∩ {x | x ∈ univ ∧ C.slope (x, s) < 0})
    (fun s ↦ (C.convex_foldSet s).inter ((C.convexOn_slope s).convex_lt 0))
    fun s ↦ by
      obtain ⟨x₀, hx₀, hd₀⟩ := h s
      refine ⟨x₀, ?_⟩
      filter_upwards [(C.isStarFold.isOpen.preimage (Continuous.prodMk_right x₀)).mem_nhds hx₀,
        (C.continuous_slope.comp (Continuous.prodMk_right x₀)).continuousAt.eventually_lt
          continuousAt_const hd₀] with s' h₁ h₂
      exact ⟨h₁, trivial, h₂⟩
  have fibre : ∀ (s : Canon.TopologicalSimplex L.unop.len) {x : ℝ} (hx : x ∈ C.foldSet s)
      (_ : C.slope (x, s) ≤ 0),
      slotAt z ⟨C.foldPoint (x, s), C.point_mem hx⟩ =
        slotAt z ⟨C.foldPoint (g s, s), C.point_mem (hg s).1⟩ := by
    intro s x hx hdx
    set T := C.foldSet s ∩ {y | y ∈ univ ∧ C.slope (y, s) ≤ 0}
    have : PreconnectedSpace T := Subtype.preconnectedSpace
      ((C.convex_foldSet s).inter
        ((C.convexOn_slope s).convex_le 0)).isPreconnected
    exact slotAt_eq_of_continuous
      (c := fun y : T ↦ ⟨C.foldPoint (y.1, s), C.point_mem y.2.1⟩)
      ((C.continuousOn_foldPoint.comp_continuous (by fun_prop) fun y : T ↦ y.2.1).subtype_mk _)
      (fun y ↦ C.isBetweenAll_fold y.2.1 y.2.2.2) ⟨x, hx, trivial, hdx⟩
      ⟨g s, (hg s).1, trivial, (hg s).2.2.le⟩
  rw [fibre s hx hdx, fibre t hy hdy]
  exact slotAt_eq_of_section
    (c := fun r ↦ ⟨C.foldPoint (g r, r), C.point_mem (hg r).1⟩)
    ((C.continuousOn_foldPoint.comp_continuous (by fun_prop) fun r ↦ (hg r).1).subtype_mk _)
    (fun r ↦ C.isBetweenAll_fold (hg r).1 (hg r).2.2.le) s t

end Slot

end BirthChart

end CobordismLow.Sites
