import Canon.CobordismProgram.Wall.Proofs.Strands.Velocity
import Canon.Other.Proofs.Lemmas.HigherCategory.BordismFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Occupancy

/-!
# Families of curves given by graphs

Finitely many maps of times and parameters into `ℝ^∞`, smooth in the time, bounded and nowhere
equal, have graphs over the box of a grid which together form a family of curves.  The time is
nowhere critical on it and its tangent lines are spanned by the velocities.

## Main definitions

* `CobordismProgram.Strands.IsGraphData J F`: the conditions on the maps.
* `CobordismProgram.Strands.graphs J F S`: the union of some of the graphs.

## Main results

* `CobordismProgram.Strands.IsGraphData.isBordismFamily_graphs`: it is a family of curves.
* `CobordismProgram.Strands.IsGraphData.liftVelocity_mem`: its tangent lines.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Strands

variable {l : ℕ} {k : Fin 1 → ℕ} {ι : Type} {J : IntervalGrid k l}
  {F : ι → ℝ × TopologicalSimplex l → ℕ → ℝ}

/-- Maps of times and parameters whose graphs over the box of a grid form a family of curves. -/
structure IsGraphData (J : IntervalGrid k l) (F : ι → ℝ × TopologicalSimplex l → ℕ → ℝ) :
    Prop where
  /-- Over the box the maps have finitely many coordinates and are smooth in the time. -/
  exists_bound : ∃ N : ℕ, (∀ i, ∀ q ∈ span J, ∀ j, N ≤ j → F i q j = 0) ∧
    ∀ i, IsSmoothAlongFibres (fun q (j : Fin N) ↦ F i q j) (span J)
  /-- Each coordinate is bounded over the box. -/
  bounded : ∀ i j, Bornology.IsBounded ((fun q ↦ F i q j) '' span J)
  /-- The maps differ everywhere over the box. -/
  injective : ∀ q ∈ span J, Function.Injective (F · q)

variable (J F) in
/-- The graphs over the box of the maps with index in a set. -/
def graphs (S : Set ι) : Set (Point 1 l) :=
  {p | (p.1.2 0, p.2) ∈ span J ∧ ∃ i ∈ S, F i (p.1.2 0, p.2) = p.1.1}

/-- A point is the point of a graph over its time and parameter. -/
theorem eq_sheetPoint {G : ℝ × TopologicalSimplex l → ℕ → ℝ} {p : Point 1 l}
    (h : G (p.1.2 0, p.2) = p.1.1) : p = sheetPoint G (p.1.2 0, p.2) :=
  Prod.ext (Prod.ext h.symm (funext fun j ↦ by
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) j 0
    rfl)) rfl

/-- The points over the box on the graphs lie in their union. -/
theorem sheetPoint_mem_graphs {S : Set ι} {i : ι} (hi : i ∈ S) {q : ℝ × TopologicalSimplex l}
    (hq : q ∈ span J) : sheetPoint (F i) q ∈ graphs J F S :=
  ⟨hq, i, hi, rfl⟩

/-- One graph is a fibrewise submanifold of dimension one. -/
theorem isFibrewiseSubmanifold_graph {N : ℕ}
    (hz : ∀ i, ∀ q ∈ span J, ∀ j, N ≤ j → F i q j = 0)
    (hs : ∀ i, IsSmoothAlongFibres (fun q (j : Fin N) ↦ F i q j) (span J)) (i : ι) :
    IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' graphs J F {i}) := by
  let inr : (Fin 1 → ℝ) →L[ℝ] (Fin N → ℝ) × (Fin 1 → ℝ) :=
    ContinuousLinearMap.inr ℝ (Fin N → ℝ) (Fin 1 → ℝ)
  let T : Submodule ℝ ((Fin N → ℝ) × (Fin 1 → ℝ)) := LinearMap.range inr.toLinearMap
  let π : (Fin N → ℝ) × (Fin 1 → ℝ) →L[ℝ] T :=
    (inr.comp (ContinuousLinearMap.snd ℝ _ _)).codRestrict T fun _ ↦ LinearMap.mem_range_self _ _
  have hπ : ∀ x : T, π x = x := fun x ↦ Subtype.ext (by
    obtain ⟨w, hw⟩ := x.2
    change inr x.1.2 = x.1
    rw [← hw]
    rfl)
  let τ : T →L[ℝ] ℝ := ((ContinuousLinearMap.proj 0).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ))).comp T.subtypeL
  let O : Set (T × TopologicalSimplex l) := {y | (τ y.1, y.2) ∈ span J}
  have hO : IsOpen O :=
    (isOpen_span J).preimage ((τ.continuous.comp continuous_fst).prodMk continuous_snd)
  let s : T × TopologicalSimplex l → (Fin N → ℝ) × (Fin 1 → ℝ) :=
    fun y ↦ (fun j ↦ F i (τ y.1, y.2) j, y.1.1.2)
  have hsmooth : IsSmoothAlongFibres s O :=
    (((hs i).comp_right (isOpen_span J) τ)).prodMk
      ((IsSmoothAlongFibres.of_contDiff (g := fun e : T ↦ e.1.2)
        ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 1 → ℝ)).comp T.subtypeL).contDiff).mono
          fun _ _ ↦ mem_univ _)
  have hsec : ∀ y ∈ O, π (s y) = y.1 := fun y _ ↦ by
    exact Eq.trans (Subtype.ext rfl) (hπ y.1)
  intro x hx
  refine ⟨graphChart T π hπ O hO s hsmooth hsec, T, hx.1, ?_, fun _ _ ↦ rfl,
    isSmoothAlongFibres_graphChart.1, isSmoothAlongFibres_graphChart.2, fun q hq ↦ ?_⟩
  · rw [show T = LinearMap.range inr.toLinearMap from rfl,
      LinearMap.finrank_range_of_inj (fun a b e ↦ congrArg Prod.snd e), Module.finrank_fin_fun]
  · refine Iff.trans ?_ (graphChart_mem_iff hq).symm
    constructor
    · rintro ⟨-, i', rfl, hi⟩
      exact Prod.ext (funext fun j ↦ (congrFun hi j).trans (dif_pos j.2)) rfl
    · refine fun e ↦ ⟨hq, i, rfl, funext fun j ↦ ?_⟩
      by_cases hj : j < N
      · exact (congrFun (congrArg Prod.fst e) ⟨j, hj⟩).trans (by simp [inclPoint, hj])
      · exact (hz i _ hq j (not_lt.1 hj)).trans (by simp [inclPoint, hj])

namespace IsGraphData

variable (h : IsGraphData J F)

include h

/-- Over the box a point lies on one graph. -/
theorem eq_of_apply_eq {p : Point 1 l} (hp : (p.1.2 0, p.2) ∈ span J) {i i' : ι}
    (hi : F i (p.1.2 0, p.2) = p.1.1) (hi' : F i' (p.1.2 0, p.2) = p.1.1) : i = i' :=
  h.injective _ hp (hi.trans hi'.symm)

/-- Each coordinate is smooth in the time over the box. -/
theorem exists_bound_le : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    (∀ i, ∀ q ∈ span J, ∀ j, N ≤ j → F i q j = 0) ∧
      ∀ i, IsSmoothAlongFibres (fun q (j : Fin N) ↦ F i q j) (span J) := by
  obtain ⟨N₀, hz, hs⟩ := h.exists_bound
  refine ⟨N₀, fun N hN ↦ ⟨fun i q hq j hj ↦ hz i q hq j (hN.trans hj), fun i ↦ ?_⟩⟩
  let L : (Fin N₀ → ℝ) →L[ℝ] Fin N → ℝ := ContinuousLinearMap.pi fun j ↦
    if hj : (j : ℕ) < N₀ then ContinuousLinearMap.proj ⟨j, hj⟩ else 0
  refine ((hs i).comp_left L).congr (isOpen_span J) fun q hq ↦ funext fun j ↦ ?_
  by_cases hj : (j : ℕ) < N₀
  · simp [L, hj]
  · simp [L, hj, hz i q hq j (not_lt.1 hj)]

/-- The maps are continuous over the box. -/
theorem continuousOn (i : ι) : ContinuousOn (F i) (span J) := by
  refine continuousOn_pi.2 fun j ↦ ?_
  obtain ⟨N₀, hN⟩ := h.exists_bound_le
  obtain ⟨-, hs⟩ := hN (max N₀ (j + 1)) (le_max_left _ _)
  exact (continuous_apply (⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)⟩ :
    Fin (max N₀ (j + 1)))).comp_continuousOn (hs i).continuousOn

/-- Each coordinate has the velocity as derivative. -/
theorem hasDerivAt (i : ι) {q : ℝ × TopologicalSimplex l} (hq : q ∈ span J) (j : ℕ) :
    HasDerivAt (fun t ↦ F i (t, q.2) j) (velocity (F i) q j) q.1 := by
  obtain ⟨N₀, hN⟩ := h.exists_bound_le
  obtain ⟨-, hs⟩ := hN (max N₀ (j + 1)) (le_max_left _ _)
  exact ((contDiffAt_pi.1 ((hs i).1 q hq) ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j)
    (le_max_right _ _)⟩).differentiableAt (by simp)).hasDerivAt

/-- The velocities are continuous over the box. -/
theorem continuousOn_liftVelocity (i : ι) : ContinuousOn (liftVelocity (F i)) (span J) := by
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun j ↦ ?_) continuousOn_const
  obtain ⟨N₀, hN⟩ := h.exists_bound_le
  obtain ⟨-, hs⟩ := hN (max N₀ (j + 1)) (le_max_left _ _)
  let j' : Fin (max N₀ (j + 1)) := ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) (le_max_right _ _)⟩
  have hg : IsSmoothAlongFibres (fun q ↦ F i q j) (span J) :=
    (hs i).comp_left (ContinuousLinearMap.proj j')
  refine ((hg.fibreDeriv (isOpen_span J)).continuousOn.clm_apply
    (continuousOn_const (c := (1 : ℝ)))).congr fun q hq ↦ ?_
  exact (h.hasDerivAt i hq j).unique ((hg.hasFDerivAt hq).hasDerivAt)

/-- Near a point over the box of one graph there are no others. -/
theorem eventually_eq [Finite ι] {p : Point 1 l} (hp : (p.1.2 0, p.2) ∈ span J) {i : ι}
    (hi : F i (p.1.2 0, p.2) = p.1.1) :
    ∀ᶠ x in 𝓝 p, (x.1.2 0, x.2) ∈ span J ∧
      ∀ i', F i' (x.1.2 0, x.2) = x.1.1 → i' = i := by
  have hc : Continuous fun x : Point 1 l ↦ (x.1.2 0, x.2) := by fun_prop
  refine (hc.continuousAt.eventually_mem ((isOpen_span J).mem_nhds hp)).and
    (eventually_all.2 fun i' ↦ ?_)
  by_cases e : i' = i
  · exact Eventually.of_forall fun _ _ ↦ e
  · have hne : F i' (p.1.2 0, p.2) ≠ p.1.1 := fun e' ↦ e (h.eq_of_apply_eq hp e' hi)
    have hcont : ContinuousAt (fun x : Point 1 l ↦ F i' (x.1.2 0, x.2)) p :=
      ((h.continuousOn i').continuousAt ((isOpen_span J).mem_nhds hp)).comp
        (f := fun x : Point 1 l ↦ (x.1.2 0, x.2)) hc.continuousAt
    filter_upwards [(hcont.prodMk (continuous_fst.comp continuous_fst).continuousAt).eventually_mem
      (isClosed_diagonal.isOpen_compl.mem_nhds hne)] with x hx hx'
    exact absurd hx' hx

/-- The coordinates of the points on graphs. -/
theorem apply_eq_zero {N : ℕ} (hz : ∀ i, ∀ q ∈ span J, ∀ j, N ≤ j → F i q j = 0) {S : Set ι} :
    ∀ p ∈ graphs J F S, ∀ j, N ≤ j → p.1.1 j = 0 := by
  have := h
  rintro p ⟨hp, i, -, hi⟩ j hj
  rw [← hi]
  exact hz i _ hp j hj

/-- The velocities are tangent to the graphs. -/
theorem liftVelocity_mem {S : Set ι} {i : ι} (hi : i ∈ S) {q : ℝ × TopologicalSimplex l}
    (hq : q ∈ span J) :
    liftVelocity (F i) q ∈ verticalTangent (graphs J F S) (sheetPoint (F i) q) := by
  obtain ⟨N, hz, -⟩ := h.exists_bound
  refine mem_verticalTangent_of_curve (h.apply_eq_zero hz) ?_ fun j _ ↦ h.hasDerivAt i hq j
  filter_upwards [((isOpen_span J).preimage (Continuous.prodMk_left q.2)).mem_nhds (x := q.1) hq]
    with t ht
  exact sheetPoint_mem_graphs hi ht

variable [Finite ι]

/-- **The graphs form a family of curves.** -/
theorem isBordismFamily_graphs (S : Set ι) : IsBordismFamily J (graphs J F S) := by
  obtain ⟨N, hz, hs⟩ := h.exists_bound
  have hclosed : ∀ p ∈ closure (graphs J F S), timeParam p ∈ J.box → p ∈ graphs J F S := by
    intro p hp hbox
    have hq := (timeParam_mem_box_iff J p).1 hbox
    by_contra hne
    have hall : ∀ᶠ x in 𝓝 p, ∀ i, i ∈ S → F i (x.1.2 0, x.2) ≠ x.1.1 := by
      refine eventually_all.2 fun i ↦ ?_
      by_cases hi : i ∈ S
      · have hc : Continuous fun x : Point 1 l ↦ (x.1.2 0, x.2) := by fun_prop
        have hcont : ContinuousAt (fun x : Point 1 l ↦ F i (x.1.2 0, x.2)) p :=
          ((h.continuousOn i).continuousAt ((isOpen_span J).mem_nhds hq)).comp
            (f := fun x : Point 1 l ↦ (x.1.2 0, x.2)) hc.continuousAt
        filter_upwards [(hcont.prodMk (continuous_fst.comp
          continuous_fst).continuousAt).eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds
            (x := (F i (p.1.2 0, p.2), p.1.1)) fun e ↦ hne ⟨hq, i, hi, e⟩)] with x hx _ using hx
      · exact Eventually.of_forall fun _ h' ↦ absurd h' hi
    obtain ⟨x, ⟨-, i, hi, hix⟩, hx⟩ :=
      ((mem_closure_iff_frequently.1 hp).and_eventually hall).exists
    exact hx i hi hix
  have hbdd : Bornology.IsBounded ((fun p : Point 1 l ↦ p.1.1) '' graphs J F S) := by
    refine Bornology.forall_isBounded_image_eval_iff.1 fun j ↦ ?_
    rw [image_image]
    refine (Bornology.isBounded_iUnion.2 fun i ↦ h.bounded i j).subset ?_
    rintro _ ⟨p, ⟨hq, i, -, hi⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, _, hq, congrFun hi j⟩
  refine
    { mem_box := fun p hp ↦ (timeParam_mem_box_iff J p).2 hp.1
      exists_chart := ⟨N, h.apply_eq_zero hz, IsFibrewiseSubmanifold.of_local fun x hx ↦ ?_⟩
      isClosed := hclosed
      proper := fun K hK hKb ↦ isCompact_of_isClosed_of_bounded hclosed hbdd hK hKb
      bounded := hbdd
      submersive := fun p hp e _ _ w ↦ ?_ }
  · obtain ⟨hq, i, hiS, hi⟩ := hx
    obtain ⟨W, hWS, hW, hxW⟩ := mem_nhds_iff.1
      ((continuous_inclPoint N).continuousAt.eventually (h.eventually_eq hq hi))
    refine ⟨_, W, isFibrewiseSubmanifold_graph hz hs i, ⟨hq, i, rfl, hi⟩, hW, hxW,
      fun y hy ↦ ⟨fun ⟨hy', i', _, hi'⟩ ↦ ?_, fun ⟨hy', i', hi'', hi'⟩ ↦ ?_⟩⟩
    · exact ⟨hy', i', (hWS hy).2 i' hi', hi'⟩
    · exact ⟨hy', i', hi''.symm ▸ hiS, hi'⟩
  · obtain ⟨hq, i, hiS, hi⟩ := hp
    refine ⟨w 0 • liftVelocity (F i) (p.1.2 0, p.2), ?_, fun e' _ ↦ ?_⟩
    · refine Submodule.smul_mem _ _ ?_
      rw [eq_sheetPoint hi]
      exact h.liftVelocity_mem hiS hq
    · obtain rfl : e' = 0 := Subsingleton.elim (α := Fin 1) e' 0
      simp [liftVelocity]

end IsGraphData

end CobordismProgram.Strands
