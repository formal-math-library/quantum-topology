import Canon.CobordismProgram.Noncompact.Proofs.Components

/-!
# Meeting the upper cuts does not depend on the parameter

In a continuous family of surfaces the parameters at which all components of a cell meet its upper
interval are open and closed.  They are open since nearby components are at most larger, and
closed since a component which stays below the upper interval stays inside a compact window away
from the sides, and near it the components stay there.  So a family whose member at one parameter
meets its upper cuts does so at every parameter.

## Main results

* `CobordismProgram.Noncompact.isClopen_setOf_reaches`
* `CobordismProgram.Noncompact.isUpper_of_atParam`
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.Generic (atParam)
open scoped Topology

noncomputable section

namespace CobordismProgram.Noncompact

variable {m l : ℕ} {k : Fin 2 → ℕ} {σ : BordismFamily 2 m k l} {β : Fin m}
  {s₀ : TopologicalSimplex l} {lo hi : ∀ i, Fin (k i + 1)}

/-- All components of one cell reach the upper interval at a parameter. -/
def Reaches (σ : BordismFamily 2 m k l) (β : Fin m) (lo hi : ∀ i, Fin (k i + 1))
    (s : TopologicalSimplex l) : Prop :=
  ∀ x ∈ cell σ β s lo hi, ∃ y ∈ connectedComponentIn (cell σ β s lo hi) x,
    (σ.intervals 1).lo (hi 1) s ≤ y.2 1

/-- When the lower interval of a cell comes up to the upper one, all components reach it. -/
theorem reaches_of_le {s : TopologicalSimplex l}
    (h : (σ.intervals 1).lo (hi 1) s ≤ (σ.intervals 1).hi (lo 1) s) : Reaches σ β lo hi s := by
  intro x hx
  rcases le_or_gt ((σ.intervals 1).lo (hi 1) s) (x.2 1) with hle | hlt
  · exact ⟨x, mem_connectedComponentIn hx, hle⟩
  · exact exists_raise hx (r := lo 1) (hx.2 1).1.le h ((σ.intervals 1).lo_lt_hi _ _)

/-- An open set around the part of a cell over a fixed window contains the parts over nearby
parameters. -/
theorem eventually_window_subset {c₀ c₁ a c₂ : ℝ}
    (h₀ : (σ.intervals 0).lo (lo 0) s₀ < c₀) (h₁ : c₁ < (σ.intervals 0).hi (hi 0) s₀)
    (ha : (σ.intervals 1).lo (lo 1) s₀ < a) (h₂ : c₂ < (σ.intervals 1).hi (hi 1) s₀)
    {G : Set (Point 2 l)} (hG : IsOpen G)
    (hG₀ : ∀ x ∈ cell σ β s₀ lo hi, x.2 0 ∈ Icc c₀ c₁ → x.2 1 ∈ Icc a c₂ → (x, s₀) ∈ G) :
    ∀ᶠ s in 𝓝 s₀, ∀ x ∈ cell σ β s lo hi,
      x.2 0 ∈ Icc c₀ c₁ → x.2 1 ∈ Icc a c₂ → (x, s) ∈ G := by
  have : CompactSpace (TopologicalSimplex l) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (l + 1)))
  have hev : ∀ᶠ s in 𝓝 s₀, (σ.intervals 0).lo (lo 0) s < c₀ ∧ c₁ < (σ.intervals 0).hi (hi 0) s ∧
      (σ.intervals 1).lo (lo 1) s < a ∧ c₂ < (σ.intervals 1).hi (hi 1) s :=
    (((σ.intervals 0).continuous_lo _).continuousAt.eventually (eventually_lt_nhds h₀)).and
      ((((σ.intervals 0).continuous_hi _).continuousAt.eventually (eventually_gt_nhds h₁)).and
        ((((σ.intervals 1).continuous_lo _).continuousAt.eventually (eventually_lt_nhds ha)).and
          (((σ.intervals 1).continuous_hi _).continuousAt.eventually (eventually_gt_nhds h₂))))
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let N : Set (TopologicalSimplex l) := Metric.closedBall s₀ (η / 2)
  have hN : ∀ s ∈ N, dist s s₀ < η := fun s hs ↦
    (Metric.mem_closedBall.1 hs).trans_lt (half_lt_self hη)
  let R : Set ((Fin 2 → ℝ) × TopologicalSimplex l) := (univ.pi ![Icc c₀ c₁, Icc a c₂]) ×ˢ N
  have hR : IsCompact R := (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc).prod
    Metric.isClosed_closedBall.isCompact
  have hbox : ∀ t ∈ R, ∀ i, t.1 i ∈ Ioo ((σ.intervals i).lo (lo i) t.2)
      ((σ.intervals i).hi (hi i) t.2) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩ i
    obtain ⟨e₀, e₁, e₂, e₃⟩ := hball (hN s hs)
    have ht₀ : t 0 ∈ Icc c₀ c₁ := ht 0 trivial
    have ht₁ : t 1 ∈ Icc a c₂ := ht 1 trivial
    fin_cases i
    · exact ⟨e₀.trans_le ht₀.1, ht₀.2.trans_lt e₁⟩
    · exact ⟨e₂.trans_le ht₁.1, ht₁.2.trans_lt e₃⟩
  have hRI : R ⊆ σ.intervals.box := fun t ht i ↦
    ⟨((σ.intervals i).monotone_lo _ (Fin.zero_le _)).trans_lt (hbox t ht i).1,
      (hbox t ht i).2.trans_le ((σ.intervals i).monotone_hi _ (Fin.le_last _))⟩
  have hbad := (((σ.isBordismFamily β).proper R hR hRI).diff hG).image continuous_snd
  have hs₀ : s₀ ∉ (fun p : Point 2 l ↦ p.2) '' ((σ.part β ∩ timeParam ⁻¹' R) \ G) := by
    rintro ⟨⟨x, s⟩, ⟨⟨hx, ht⟩, hxG⟩, rfl : s = s₀⟩
    exact hxG (hG₀ x ⟨hx, hbox _ ht⟩ (ht.1 0 trivial) (ht.1 1 trivial))
  filter_upwards [hbad.isClosed.isOpen_compl.eventually_mem hs₀,
    Metric.closedBall_mem_nhds s₀ (half_pos hη)] with s hs hsN x hx hx₀ hx₁
  by_contra hxG
  exact hs ⟨(x, s), ⟨⟨hx.1, fun i _ ↦ by fin_cases i <;> [exact hx₀; exact hx₁], hsN⟩, hxG⟩, rfl⟩

/-- Reaching the upper interval is an open condition on the parameter. -/
theorem Reaches.eventually (h : Reaches σ β lo hi s₀) : ∀ᶠ s in 𝓝 s₀, Reaches σ β lo hi s := by
  have hA₁ : (σ.intervals 1).lo (lo 1) s₀ < (σ.intervals 1).hi (lo 1) s₀ :=
    (σ.intervals 1).lo_lt_hi _ _
  rcases lt_or_ge ((σ.intervals 1).lo (hi 1) s₀) ((σ.intervals 1).hi (lo 1) s₀) with hlt | hge
  · exact ((((σ.intervals 1).continuous_lo (hi 1)).continuousAt.eventually_lt
      ((σ.intervals 1).continuous_hi (lo 1)).continuousAt hlt)).mono fun s hs ↦ reaches_of_le hs.le
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_between ((σ.intervals 0).lo_lt_hi (lo 0) s₀)
  obtain ⟨c₁, hc₁', hc₁⟩ := exists_between ((σ.intervals 0).lo_lt_hi (hi 0) s₀)
  obtain ⟨c₂, hc₂', hc₂⟩ := exists_between ((σ.intervals 1).lo_lt_hi (hi 1) s₀)
  obtain ⟨a, ha, ha'⟩ := exists_between hA₁
  let good : Set (Point 2 l) := {q | q ∈ σ.part β →
    ∃ y ∈ connectedComponentIn (cell σ β q.2 lo hi) q.1, (σ.intervals 1).lo (hi 1) q.2 ≤ y.2 1}
  have hgood : ∀ x ∈ cell σ β s₀ lo hi, (x, s₀) ∈ interior good := by
    intro x hx
    obtain ⟨y, hy, hyL⟩ := h x hx
    have hyC := connectedComponentIn_subset _ _ hy
    obtain ⟨y', hy', hy'c⟩ := exists_raise hyC (r := hi 1) hyL hc₂.le hc₂
    rw [← connectedComponentIn_eq hy] at hy'
    refine mem_interior_iff_mem_nhds.2 ?_
    have hV : {p : Point 2 l | (σ.intervals 1).lo (hi 1) p.2 < p.1.2 1} ∈ 𝓝 (y', s₀) :=
      (isOpen_lt (((σ.intervals 1).continuous_lo _).comp continuous_snd) (by fun_prop)).mem_nhds
        (hc₂'.trans_le hy'c)
    filter_upwards [eventually_exists_joinedIn (σ.isBordismFamily β) (isOpen_slabBox σ lo hi)
      hx hy' hV] with q hq hqM
    obtain ⟨q', ⟨-, hq'V⟩, hq'2, hj⟩ := hq hqM
    refine ⟨q'.1, mem_component_of_joinedIn hj, ?_⟩
    rw [← hq'2]
    exact le_of_lt hq'V
  filter_upwards [eventually_window_subset hc₀ hc₁ ha hc₂ isOpen_interior
      fun x hx _ _ ↦ hgood x hx,
    ((σ.intervals 0).continuous_hi (lo 0)).continuousAt.eventually (eventually_gt_nhds hc₀'),
    ((σ.intervals 0).continuous_lo (hi 0)).continuousAt.eventually (eventually_lt_nhds hc₁'),
    ((σ.intervals 1).continuous_lo (hi 1)).continuousAt.eventually (eventually_lt_nhds hc₂'),
    ((σ.intervals 1).continuous_lo (lo 1)).continuousAt.eventually (eventually_lt_nhds ha),
    ((σ.intervals 1).continuous_hi (lo 1)).continuousAt.eventually (eventually_gt_nhds ha'),
    ((σ.intervals 1).continuous_hi (hi 1)).continuousAt.eventually (eventually_gt_nhds
      ((ha'.trans_le hge).trans ((σ.intervals 1).lo_lt_hi _ _)))]
    with s hwin hH₀ hL₀ hLc hA hH₁ hB x hx
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ connectedComponentIn (cell σ β s lo hi) x, a ≤ z.2 1 := by
    rcases le_or_gt a (x.2 1) with hle | hlt
    · exact ⟨x, mem_connectedComponentIn hx, hle⟩
    · exact exists_raise hx (r := lo 1) (hx.2 1).1.le hH₁.le hB
  rw [connectedComponentIn_eq hz]
  have hzC := connectedComponentIn_subset _ _ hz
  rcases le_or_gt ((σ.intervals 1).lo (hi 1) s) (z.2 1) with hle | hlt
  · exact ⟨z, mem_connectedComponentIn hzC, hle⟩
  by_cases hside : z.2 0 ≤ (σ.intervals 0).hi (lo 0) s ∨ (σ.intervals 0).lo (hi 0) s ≤ z.2 0
  · exact exists_above_of_collar hzC hside ((σ.intervals 1).lo_lt_hi _ _)
  rw [not_or, not_le, not_le] at hside
  exact interior_subset (hwin z hzC ⟨(hH₀.trans hside.1).le, (hside.2.trans hL₀).le⟩
    ⟨hza, (hlt.trans hLc).le⟩) hzC.1

/-- Failing to reach the upper interval is an open condition on the parameter. -/
theorem eventually_not_reaches (h : ¬ Reaches σ β lo hi s₀) :
    ∀ᶠ s in 𝓝 s₀, ¬ Reaches σ β lo hi s := by
  have hHL : (σ.intervals 1).hi (lo 1) s₀ < (σ.intervals 1).lo (hi 1) s₀ :=
    lt_of_not_ge fun hle' ↦ h (reaches_of_le hle')
  simp only [Reaches, not_forall, not_exists, not_and, not_le] at h
  obtain ⟨x, hx, hQ⟩ := h
  set C := cell σ β s₀ lo hi
  set Q := connectedComponentIn C x
  have hside : ∀ y ∈ Q,
      (σ.intervals 0).hi (lo 0) s₀ < y.2 0 ∧ y.2 0 < (σ.intervals 0).lo (hi 0) s₀ := by
    intro y hy
    by_contra hy'
    rw [not_and_or, not_lt, not_lt] at hy'
    obtain ⟨w, hw, hwL⟩ := exists_above_of_collar (connectedComponentIn_subset _ _ hy) hy'
      ((σ.intervals 1).lo_lt_hi (hi 1) s₀)
    rw [← connectedComponentIn_eq hy] at hw
    exact (hQ w hw).not_ge hwL
  obtain ⟨c₀, hc₀, hc₀'⟩ := exists_between ((σ.intervals 0).lo_lt_hi (lo 0) s₀)
  obtain ⟨c₁, hc₁', hc₁⟩ := exists_between ((σ.intervals 0).lo_lt_hi (hi 0) s₀)
  obtain ⟨c₂, hc₂', hc₂⟩ := exists_between ((σ.intervals 1).lo_lt_hi (hi 1) s₀)
  obtain ⟨a, ha, ha'⟩ := exists_between ((σ.intervals 1).lo_lt_hi (lo 1) s₀)
  obtain ⟨a', haa', ha'H⟩ := exists_between ha'
  obtain ⟨z, hz, hza⟩ : ∃ z ∈ Q, a < z.2 1 := by
    rcases lt_or_ge a (x.2 1) with hlt | hge
    · exact ⟨x, mem_connectedComponentIn hx, hlt⟩
    · obtain ⟨z, hz, hza⟩ := exists_raise hx (r := lo 1) (hx.2 1).1.le ha'H.le
        ((ha'H.trans hHL).trans ((σ.intervals 1).lo_lt_hi _ _))
      exact ⟨z, hz, haa'.trans_le hza⟩
  have hzC : z ∈ C := connectedComponentIn_subset _ _ hz
  set W := C ∩ {w | w.2 0 ∈ Icc c₀ c₁ ∧ w.2 1 ∈ Icc a c₂}
  have hW : IsCompact W := isCompact_cell_inter hc₀ hc₁ ha hc₂
  have hloc : ∀ w ∈ C, ∃ W' ∈ 𝓝 w, ∀ w' ∈ C ∩ W', (w' ∈ Q ↔ w ∈ Q) := by
    intro w hw
    obtain ⟨W', hW', -, hjoin, -⟩ :=
      exists_nhds_joinedIn (σ.isBordismFamily β) (isOpen_slabBox σ lo hi) hw.1 hw.2
    refine ⟨_, (Continuous.prodMk_left s₀).continuousAt.preimage_mem_nhds hW', fun w' hw' ↦ ?_⟩
    have hc := connectedComponentIn_eq (mem_component_of_joinedIn
      (hjoin (w, s₀) ⟨hw.1, mem_of_mem_nhds hW'⟩ (w', s₀) ⟨hw'.1.1, hw'.2⟩ rfl))
    constructor <;> intro hmem
    · rw [show Q = connectedComponentIn C w' from connectedComponentIn_eq hmem, ← hc]
      exact mem_connectedComponentIn hw
    · rw [show Q = connectedComponentIn C w from connectedComponentIn_eq hmem, hc]
      exact mem_connectedComponentIn hw'.1
  let ext : Ambient 2 → Point 2 l := fun w ↦ (w, s₀)
  have hext : Continuous ext := Continuous.prodMk_left s₀
  have hKQ : IsCompact (ext '' (W \ interior {w | w ∈ C → w ∉ Q})) :=
    (hW.diff isOpen_interior).image hext
  have hKR : IsCompact (ext '' (W \ interior {w | w ∈ C → w ∈ Q})) :=
    (hW.diff isOpen_interior).image hext
  have hint : ∀ w ∈ C, (w ∉ Q → w ∈ interior {w | w ∈ C → w ∉ Q}) ∧
      (w ∈ Q → w ∈ interior {w | w ∈ C → w ∈ Q}) := by
    intro w hw
    obtain ⟨W', hW', hiff⟩ := hloc w hw
    refine ⟨fun hw' ↦ ?_, fun hw' ↦ ?_⟩ <;> refine mem_interior_iff_mem_nhds.2 ?_ <;>
      filter_upwards [hW'] with w' hw'' hC
    · exact fun hQ' ↦ hw' ((hiff w' ⟨hC, hw''⟩).1 hQ')
    · exact (hiff w' ⟨hC, hw''⟩).2 hw'
  obtain ⟨U₀, V, hU₀, hV, hKU, hKV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact hKQ hKR (by
    refine disjoint_left.2 ?_
    rintro _ ⟨w, ⟨hw, hwQ⟩, rfl⟩ ⟨w', ⟨-, hwR⟩, hww'⟩
    obtain rfl : w' = w := congrArg Prod.fst hww'
    by_cases hmem : w' ∈ Q
    · exact hwR ((hint w' hw.1).2 hmem)
    · exact hwQ ((hint w' hw.1).1 hmem))
  let safe : Set (Point 2 l) :=
    {p | c₀ < p.1.2 0 ∧ p.1.2 0 < c₁ ∧ p.1.2 1 < (σ.intervals 1).lo (hi 1) p.2}
  have hc : ∀ i : Fin 2, Continuous fun p : Point 2 l ↦ p.1.2 i := fun i ↦ by fun_prop
  have hsafe : IsOpen safe :=
    IsOpen.inter (s := {p : Point 2 l | c₀ < p.1.2 0}) (isOpen_lt continuous_const (hc 0))
      (IsOpen.inter (s := {p : Point 2 l | p.1.2 0 < c₁}) (isOpen_lt (hc 0) continuous_const)
        (isOpen_lt (hc 1) (((σ.intervals 1).continuous_lo _).comp continuous_snd)))
  have hin : ∀ w ∈ W, (w, s₀) ∈ U₀ ∩ safe ∨ (w, s₀) ∈ V := by
    intro w hw
    by_cases hmem : w ∈ Q
    · exact Or.inl ⟨hKU ⟨w, ⟨hw, fun h' ↦ interior_subset h' hw.1 hmem⟩, rfl⟩,
        hc₀'.trans (hside w hmem).1, (hside w hmem).2.trans hc₁', hQ w hmem⟩
    · exact Or.inr (hKV ⟨w, ⟨hw, fun h' ↦ hmem (interior_subset h' hw.1)⟩, rfl⟩)
  have hzU : (z, s₀) ∈ (U₀ ∩ safe) ∩ {p | a < p.1.2 1} ∩ slabBox σ lo hi :=
    ⟨⟨(hin z ⟨hzC, ⟨(hc₀'.trans (hside z hz).1).le, ((hside z hz).2.trans hc₁').le⟩, hza.le,
      ((hQ z hz).trans hc₂').le⟩).resolve_right fun hzV ↦ disjoint_left.1 hUV
        (hKU ⟨z, ⟨⟨hzC, ⟨(hc₀'.trans (hside z hz).1).le, ((hside z hz).2.trans hc₁').le⟩, hza.le,
          ((hQ z hz).trans hc₂').le⟩, fun h' ↦ interior_subset h' hzC hz⟩, rfl⟩) hzV,
      hza⟩, hzC.2⟩
  have hUo : IsOpen ((U₀ ∩ safe) ∩ {p : Point 2 l | a < p.1.2 1} ∩ slabBox σ lo hi) :=
    ((hU₀.inter hsafe).inter (isOpen_lt continuous_const (by fun_prop))).inter
      (isOpen_slabBox σ lo hi)
  obtain ⟨-, -, -, -, hex⟩ :=
    exists_nhds_joinedIn (σ.isBordismFamily β) (isOpen_slabBox σ lo hi) hzC.1 hzC.2
  filter_upwards [hex _ (hUo.mem_nhds hzU),
    eventually_window_subset hc₀ hc₁ ha hc₂ ((hU₀.inter hsafe).union hV)
      fun w hw hw₀ hw₁ ↦ hin w ⟨hw, hw₀, hw₁⟩,
    ((σ.intervals 1).continuous_lo (hi 1)).continuousAt.eventually (eventually_lt_nhds hc₂'),
    ((σ.intervals 1).continuous_lo (hi 1)).continuousAt.eventually
      (eventually_gt_nhds (ha'.trans hHL)),
    ((σ.intervals 1).continuous_lo (lo 1)).continuousAt.eventually (eventually_lt_nhds ha),
    ((σ.intervals 1).continuous_hi (lo 1)).continuousAt.eventually (eventually_gt_nhds ha')]
    with s hq hwin hLc haL hA hH hR
  obtain ⟨⟨q, s'⟩, ⟨hqM, ⟨hqU, hqa⟩, hqbox⟩, rfl : s' = s⟩ := hq
  have hqC : q ∈ cell σ β s' lo hi := ⟨hqM, hqbox⟩
  obtain ⟨y, hy, hyL⟩ := hR q hqC
  have hj := joinedIn_above (joinedIn_cell hqC hy) hA hH.le (le_of_lt hqa)
    (haL.le.trans hyL)
  let γ := hj.somePath
  have hγ : Continuous fun θ ↦ ((γ θ, s') : Point 2 l) := γ.continuous.prodMk continuous_const
  let T := (fun θ ↦ ((γ θ, s') : Point 2 l)) ⁻¹' (U₀ ∩ safe)
  have hT : IsClopen T := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun θ hθ ↦ ?_),
      (hU₀.inter hsafe).preimage hγ⟩
    obtain ⟨hC, hθa⟩ := hj.somePath_mem θ
    by_cases hwθ : (γ θ).2 0 ∈ Icc c₀ c₁ ∧ (γ θ).2 1 ≤ c₂
    · filter_upwards [(hV.preimage hγ).mem_nhds
        ((hwin _ hC hwθ.1 ⟨hθa, hwθ.2⟩).resolve_left hθ)] with θ' hθ' hθ''
      exact disjoint_left.1 hUV hθ''.1 hθ'
    · have ho : IsOpen {p : Point 2 l | p.1.2 0 < c₀ ∨ c₁ < p.1.2 0 ∨ c₂ < p.1.2 1} :=
        IsOpen.union (s₁ := {p : Point 2 l | p.1.2 0 < c₀}) (isOpen_lt (hc 0) continuous_const)
          (IsOpen.union (s₁ := {p : Point 2 l | c₁ < p.1.2 0}) (isOpen_lt continuous_const (hc 0))
            (isOpen_lt continuous_const (hc 1)))
      have hmem : ((γ θ, s') : Point 2 l) ∈
          {p : Point 2 l | p.1.2 0 < c₀ ∨ c₁ < p.1.2 0 ∨ c₂ < p.1.2 1} := by
        simp only [mem_Icc, not_and_or, not_le, or_assoc] at hwθ
        exact hwθ
      filter_upwards [(ho.preimage hγ).mem_nhds hmem] with θ' hθ' hθ''
      obtain ⟨-, h₀, h₁, h₂⟩ := hθ''
      rcases hθ' with h' | h' | h' <;> linarith
  have hne : T.Nonempty := ⟨0, show ((γ 0, s') : Point 2 l) ∈ U₀ ∩ safe by rwa [γ.source]⟩
  have h1 : ((γ 1, s') : Point 2 l) ∈ U₀ ∩ safe :=
    eq_univ_iff_forall.1 (hT.eq_univ hne) 1
  rw [γ.target] at h1
  exact h1.2.2.2.not_ge hyL

/-- The parameters at which a cell reaches its upper interval are open and closed. -/
theorem isClopen_setOf_reaches : IsClopen {s | Reaches σ β lo hi s} :=
  ⟨isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun _ hs ↦ eventually_not_reaches hs),
    isOpen_iff_eventually.2 fun _ hs ↦ hs.eventually⟩

/-- **A family meets its upper cuts if it does at one parameter.** -/
theorem isUpper_of_atParam {D : FieldType 2} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure D) m k a) (s₀ : TopologicalSimplex a.len)
    (h : IsUpper (atParam σ s₀).family) : IsUpper σ.family := by
  intro β s lo hi hle
  have : PreconnectedSpace (TopologicalSimplex a.len) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have h₀ : Reaches σ.family β lo hi s₀ := fun x hx ↦ h β (stdSimplex.vertex 0) lo hi hle x hx
  exact eq_univ_iff_forall.1
    ((isClopen_setOf_reaches (σ := σ.family) (β := β)).eq_univ ⟨s₀, h₀⟩) s

end CobordismProgram.Noncompact
