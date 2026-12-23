import Canon.Bridge.Proofs.Knot.BridgePlat.Position
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced

/-!
# The monotone branches of a knot in sliced position

Between neighbouring turning parameters the height of a knot in sliced position is strictly
monotone, so each of these branches meets a level at most once. The branches that meet a level
away from the heights of double points and turning points do so at different places and form a
line, read from left to right; the line stays as long as no such height is passed.

## Main definitions

* `Canon.BridgePlat.IsLine`: the branches meeting a level, from left to right.

## Main results

* `Canon.BridgePlat.IsSlicedPosition.dirLeads_place`
* `Canon.BridgePlat.IsSlicedPosition.special_of_place_eq`
* `Canon.BridgePlat.IsSlicedPosition.exists_gap`
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgePlat

variable (K : Knot) (t : ℤ → ℝ)

/-- The second coordinate of the shadow, read as height. -/
def level (s : ℝ) : ℝ := K.curve s 1

/-- A double point or a turning point of the shadow. -/
def Special (s : ℝ) : Prop := IsCrossed K s ∨ deriv (level K) s = 0

/-- The level holds no double point and no turning point. -/
def Regular (r : ℝ) : Prop := ∀ s, Special K s → level K s ≠ r

/-- The heights taken on the branch after the turning parameter of number `i`. -/
def levels (i : ℤ) : Set ℝ := level K '' Icc (t i) (t (i + 1))

/-- The parameter at which the branch meets the height. -/
def param (i : ℤ) (r : ℝ) : ℝ := invFunOn (level K) (Icc (t i) (t (i + 1))) r

/-- The point at which the branch meets the height. -/
def place (i : ℤ) (r : ℝ) : EuclideanSpace ℝ (Fin 3) := K.curve (param K t i r)

/-- The end of a branch on a level: its direction is upwards after a lower turning point. -/
def endAt (i : ℤ) : TangleEnd Unit := ((), decide (Even i))

/-- The branches that meet a level, named by `0, …, 3`, from left to right. -/
structure IsLine (r : ℝ) (L : List ℤ) : Prop where
  pairwise : L.Pairwise fun i j => place K t i r 0 < place K t j r 0
  mem_iff : ∀ i, i ∈ L ↔ i ∈ Ico (0 : ℤ) 4 ∧ r ∈ levels K t i

variable {K t} {c : ℝ}

/-- The height is smooth. -/
theorem contDiff_level : ContDiff ℝ ∞ (level K) := K.contDiff_curve_apply 1

/-- The height repeats with the periods. -/
theorem level_add_int (s : ℝ) (k : ℤ) : level K (s + k) = level K s :=
  congrArg (·.2) (shadowAt_add_int K s k)

/-- The velocity of the height repeats with the periods. -/
theorem deriv_level_add_int (s : ℝ) (k : ℤ) : deriv (level K) (s + k) = deriv (level K) s := by
  rw [← deriv_comp_add_const, show (fun u => level K (u + k)) = level K from
    funext fun u => level_add_int u k]

/-- Special parameters repeat with the periods. -/
theorem special_add_int (s : ℝ) (k : ℤ) : Special K (s + k) ↔ Special K s := by
  simp only [Special, isCrossed_add_int, deriv_level_add_int]

/-- A continuous function without zero on an interval keeps its sign. -/
theorem neg_iff_neg_of_ne_zero {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (uIcc a b))
    (h : ∀ u ∈ uIcc a b, g u ≠ 0) : g a < 0 ↔ g b < 0 := by
  by_contra hne
  have h0 : (0 : ℝ) ∈ uIcc (g a) (g b) := by
    rw [mem_uIcc]
    by_cases ha : g a < 0
    · exact .inl ⟨ha.le, not_lt.1 fun hb => hne ⟨fun _ => hb, fun _ => ha⟩⟩
    · exact .inr ⟨(not_not.1 fun hb => hne ⟨fun x => absurd x ha, fun x => absurd x hb⟩ :
        g b < 0).le, not_lt.1 ha⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hg h0
  exact h u hu hu0

/-- A list ordered by a predicate that passes leftwards is split by it. -/
theorem exists_split_of_pairwise {α : Type*} {p : α → Prop} : ∀ {L : List α},
    L.Pairwise (fun a b => p b → p a) →
      ∃ l r, L = l ++ r ∧ (∀ a ∈ l, p a) ∧ ∀ a ∈ r, ¬ p a
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | a :: L, h => by
    obtain ⟨ha, hL⟩ := List.pairwise_cons.1 h
    obtain ⟨l, r, rfl, hl, hr⟩ := exists_split_of_pairwise hL
    by_cases hp : p a
    · exact ⟨a :: l, r, rfl, List.forall_mem_cons.2 ⟨hp, hl⟩, hr⟩
    · refine ⟨[], a :: (l ++ r), rfl, by simp, List.forall_mem_cons.2 ⟨hp, fun b hb => ?_⟩⟩
      rcases List.mem_append.1 hb with hb' | hb'
      · exact fun _ => hp (ha b hb (hl b hb'))
      · exact hr b hb'

namespace IsSlicedPosition

variable (h : IsSlicedPosition K t c)
include h

/-- The height is two-peaked. -/
theorem peaked_level : IsTwoPeaked (level K) t c := h.peaked

/-- A double point is no turning point. -/
theorem deriv_level_ne {s : ℝ} (hs : IsCrossed K s) : deriv (level K) s ≠ 0 := h.crossed_ne s hs

/-- Special points of one height lie over one point of the plane. -/
theorem shadowAt_eq {s u : ℝ} (hs : Special K s) (hu : Special K u)
    (he : level K s = level K u) : shadowAt K s = shadowAt K u := h.separated s u hs hu he

/-- Turning points of one height are one point. -/
theorem eq_add_int_of_deriv_eq_zero {s u : ℝ} (hs : deriv (level K) s = 0) (hu : Special K u)
    (he : level K u = level K s) : ∃ k : ℤ, s = u + k := by
  by_contra hne
  exact h.deriv_level_ne ⟨u, hne, h.shadowAt_eq hu (.inr hs) he⟩ hs

/-- The height is injective on each branch. -/
theorem injOn_level (i : ℤ) : InjOn (level K) (Icc (t i) (t (i + 1))) := by
  by_cases he : Even i
  · exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_level.continuous.continuousOn
      fun s hs => h.peaked_level.rises i he s (by rwa [interior_Icc] at hs)).injOn
  · exact (strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_level.continuous.continuousOn
      fun s hs => h.peaked_level.falls i he s (by rwa [interior_Icc] at hs)).injOn

omit h in
/-- The parameter of a height lies on the branch. -/
theorem param_mem {i : ℤ} {r : ℝ} (hr : r ∈ levels K t i) :
    param K t i r ∈ Icc (t i) (t (i + 1)) := invFunOn_mem hr

omit h in
/-- The parameter of a height has that height. -/
theorem level_param {i : ℤ} {r : ℝ} (hr : r ∈ levels K t i) : level K (param K t i r) = r :=
  invFunOn_eq hr

/-- The parameter of the height of a point of a branch is its parameter. -/
theorem param_level {i : ℤ} {s : ℝ} (hs : s ∈ Icc (t i) (t (i + 1))) :
    param K t i (level K s) = s :=
  h.injOn_level i (param_mem ⟨s, hs, rfl⟩) hs (level_param ⟨s, hs, rfl⟩)

omit h in
/-- The heights of a branch form an interval. -/
theorem Icc_subset_levels {i : ℤ} {a b : ℝ} (ha : a ∈ levels K t i) (hb : b ∈ levels K t i) :
    Icc a b ⊆ levels K t i :=
  (isPreconnected_Icc.image _ contDiff_level.continuous.continuousOn).ordConnected.out ha hb

/-- The parameter depends continuously on the height. -/
theorem continuousOn_param (i : ℤ) : ContinuousOn (param K t i) (levels K t i) := by
  refine continuousOn_iff_isClosed.2 fun S hS => ⟨level K '' (S ∩ Icc (t i) (t (i + 1))),
    ((isCompact_Icc.inter_left hS).image contDiff_level.continuous).isClosed, ?_⟩
  refine Subset.antisymm (fun r ⟨hr, hl⟩ => ⟨⟨_, ⟨hr, param_mem hl⟩, level_param hl⟩, hl⟩) ?_
  rintro r ⟨⟨s, ⟨hs, hsI⟩, rfl⟩, hl⟩
  exact ⟨show param K t i (level K s) ∈ S by rwa [h.param_level hsI], hl⟩

/-- The coordinates of the point of a branch depend continuously on the height. -/
theorem continuousOn_place (i : ℤ) (j : Fin 3) :
    ContinuousOn (fun r => place K t i r j) (levels K t i) :=
  (K.contDiff_curve_apply j).continuous.comp_continuousOn (h.continuousOn_param i)

/-- A parameter between two turning parameters lies on one branch only. -/
theorem index_eq {i j : ℤ} {s : ℝ} (hi : s ∈ Ioo (t i) (t (i + 1)))
    (hj : s ∈ Icc (t j) (t (j + 1))) : j = i := by
  have hm := h.peaked_level.strictMono
  have h₁ := hm.lt_iff_lt.1 (hj.1.trans_lt hi.2)
  have h₂ := hm.lt_iff_lt.1 (hi.1.trans_le hj.2)
  omega

/-- A parameter that is not turning lies inside its branch. -/
theorem mem_Ioo_of_deriv_ne {i : ℤ} {s : ℝ} (hs : s ∈ Icc (t i) (t (i + 1)))
    (hd : deriv (level K) s ≠ 0) : s ∈ Ioo (t i) (t (i + 1)) :=
  ⟨hs.1.lt_of_ne fun e => hd (e ▸ h.peaked_level.crit i),
    hs.2.lt_of_ne fun e => hd (e.symm ▸ h.peaked_level.crit (i + 1))⟩

/-- Shifting the number of a branch by four shifts its parameters by a period. -/
theorem add_mem_Icc_add_four {i k : ℤ} {s : ℝ} :
    s + k ∈ Icc (t (i + 4 * k)) (t (i + 4 * k + 1)) ↔ s ∈ Icc (t i) (t (i + 1)) := by
  rw [show i + 4 * k + 1 = i + 1 + 4 * k by ring, h.peaked_level.add_four_mul,
    h.peaked_level.add_four_mul, mem_Icc, mem_Icc, add_le_add_iff_right, add_le_add_iff_right]

/-- Branches repeat with period four. -/
theorem levels_add_four (i k : ℤ) : levels K t (i + 4 * k) = levels K t i := by
  ext r
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨s + (-k : ℤ), ?_, level_add_int s _⟩
    rw [← h.add_mem_Icc_add_four (k := k)]
    push_cast
    simpa using hs
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s + k, h.add_mem_Icc_add_four.2 hs, level_add_int s k⟩

/-- The parameters repeat with the branches. -/
theorem param_add_four {i : ℤ} (k : ℤ) {r : ℝ} (hr : r ∈ levels K t i) :
    param K t (i + 4 * k) r = param K t i r + k := by
  conv_lhs => rw [← level_param hr, ← level_add_int (param K t i r) k]
  exact h.param_level (h.add_mem_Icc_add_four.2 (param_mem hr))

/-- The points repeat with the branches. -/
theorem place_add_four {i : ℤ} (k : ℤ) {r : ℝ} (hr : r ∈ levels K t i) :
    place K t (i + 4 * k) r = place K t i r := by
  rw [place, h.param_add_four k hr]
  exact K.1.curve_add_int (component K) _ k

/-- Every parameter lies, up to periods, on a branch numbered `0, …, 3`. -/
theorem exists_branch (s : ℝ) :
    ∃ i ∈ Ico (0 : ℤ) 4, ∃ k : ℤ, s + k ∈ Icc (t i) (t (i + 1)) := by
  obtain ⟨n, hn⟩ := h.peaked_level.exists_mem_Ico s
  refine ⟨n % 4, ⟨by omega, by omega⟩, -(n / 4), ?_⟩
  rw [← h.add_mem_Icc_add_four (k := n / 4), show n % 4 + 4 * (n / 4) = n by omega]
  push_cast
  simpa using Ico_subset_Icc_self hn

/-- Two branches that pass through one point of the plane do so at a special parameter. -/
theorem special_of_place_eq {i j : ℤ} {r : ℝ} (hi : i ∈ Ico (0 : ℤ) 4) (hj : j ∈ Ico (0 : ℤ) 4)
    (hne : i ≠ j) (hri : r ∈ levels K t i) (hrj : r ∈ levels K t j)
    (he : place K t i r 0 = place K t j r 0) : Special K (param K t i r) := by
  have hsh : shadowAt K (param K t j r) = shadowAt K (param K t i r) :=
    Prod.ext he.symm ((level_param hrj).trans (level_param hri).symm)
  by_cases hc : ∃ k : ℤ, param K t i r = param K t j r + k
  · refine .inr (by_contra fun hd => ?_)
    obtain ⟨k, hk⟩ := hc
    have := h.index_eq (h.mem_Ioo_of_deriv_ne (param_mem hri) hd) (j := j + 4 * k)
      (hk ▸ h.add_mem_Icc_add_four.2 (param_mem hrj))
    have := hi.1; have := hi.2; have := hj.1; have := hj.2
    omega
  · exact .inl ⟨_, hc, hsh⟩

/-- At a regular height different branches are at different places. -/
theorem place_ne {i j : ℤ} {r : ℝ} (hreg : Regular K r) (hi : i ∈ Ico (0 : ℤ) 4)
    (hj : j ∈ Ico (0 : ℤ) 4) (hne : i ≠ j) (hri : r ∈ levels K t i) (hrj : r ∈ levels K t j) :
    place K t i r 0 ≠ place K t j r 0 := fun he =>
  hreg _ (h.special_of_place_eq hi hj hne hri hrj he) (level_param hri)

omit h in
/-- The points of a regular level are simple. -/
theorem isSimplePoint_place {i : ℤ} {r : ℝ} (hreg : Regular K r) (hr : r ∈ levels K t i) :
    K.1.IsSimplePoint (place K t i r) := fun j u hu hd => by
  rw [K.curve_apply] at hu
  refine hreg u (.inl ((isDoublePoint_iff j u).1 hd)) ?_
  change K.curve u 1 = r
  rw [hu]
  exact level_param hr

/-- The knot runs along a branch from one height to another through no double point if the
branch has none between. -/
theorem dirLeads_place {i : ℤ} {r r' : ℝ} (hr : r ∈ levels K t i) (hr' : r' ∈ levels K t i)
    (hlt : r < r')
    (hfree : ∀ s ∈ Icc (t i) (t (i + 1)), level K s ∈ Ioo r r' → ¬ IsCrossed K s) :
    K.1.DirLeads (endAt i).2 (place K t i r) (place K t i r') := by
  by_cases he : Even i
  · have hm : StrictMonoOn (level K) (Icc (t i) (t (i + 1))) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_level.continuous.continuousOn
        fun s hs => h.peaked_level.rises i he s (by rwa [interior_Icc] at hs)
    have hss : param K t i r < param K t i r' := by
      rwa [← hm.lt_iff_lt (param_mem hr) (param_mem hr'), level_param hr, level_param hr']
    simp only [Link.DirLeads, endAt, he, decide_true, if_true]
    refine ⟨component K, _, _, hss, rfl, rfl, fun u hu hd => ?_⟩
    have huI : u ∈ Icc (t i) (t (i + 1)) :=
      ⟨(param_mem hr).1.trans hu.1.le, hu.2.le.trans (param_mem hr').2⟩
    refine hfree u huI ⟨?_, ?_⟩ ((isDoublePoint_iff _ u).1 hd)
    · simpa [level_param hr] using hm (param_mem hr) huI hu.1
    · simpa [level_param hr'] using hm huI (param_mem hr') hu.2
  · have hm : StrictAntiOn (level K) (Icc (t i) (t (i + 1))) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) contDiff_level.continuous.continuousOn
        fun s hs => h.peaked_level.falls i he s (by rwa [interior_Icc] at hs)
    have hss : param K t i r' < param K t i r := by
      rwa [← hm.lt_iff_gt (param_mem hr) (param_mem hr'), level_param hr, level_param hr']
    simp only [Link.DirLeads, endAt, he, decide_false, Bool.false_eq_true, if_false]
    refine ⟨component K, _, _, hss, rfl, rfl, fun u hu hd => ?_⟩
    have huI : u ∈ Icc (t i) (t (i + 1)) :=
      ⟨(param_mem hr').1.trans hu.1.le, hu.2.le.trans (param_mem hr).2⟩
    refine hfree u huI ⟨?_, ?_⟩ ((isDoublePoint_iff _ u).1 hd)
    · simpa [level_param hr] using hm huI (param_mem hr) hu.2
    · simpa [level_param hr'] using hm (param_mem hr') huI hu.1

omit h in
/-- A branch meets both ends of an interval of heights when it meets one and has no turning
height in it. -/
theorem mem_levels_iff {i : ℤ} {r r' : ℝ}
    (h₁ : level K (t i) ∉ uIcc r r') (h₂ : level K (t (i + 1)) ∉ uIcc r r')
    (hmono : InjOn (level K) (Icc (t i) (t (i + 1)))) (hti : t i ≤ t (i + 1)) :
    r ∈ levels K t i ↔ r' ∈ levels K t i := by
  have hI : levels K t i = uIcc (level K (t i)) (level K (t (i + 1))) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hti
        contDiff_level.continuous.continuousOn hmono with hm | hm
      · exact Icc_subset_uIcc ⟨hm.monotoneOn (left_mem_Icc.2 hti) hs hs.1,
          hm.monotoneOn hs (right_mem_Icc.2 hti) hs.2⟩
      · exact Icc_subset_uIcc' ⟨hm.antitoneOn hs (right_mem_Icc.2 hti) hs.2,
          hm.antitoneOn (left_mem_Icc.2 hti) hs hs.1⟩
    · rw [levels, ← uIcc_of_le hti]
      exact intermediate_value_uIcc contDiff_level.continuous.continuousOn
  simp only [hI, mem_uIcc, not_or, not_and, not_le] at h₁ h₂ ⊢
  constructor <;> rintro (⟨a, b⟩ | ⟨a, b⟩) <;>
    rcases le_total r r' with hrr | hrr <;>
    first
      | exact .inl ⟨by grind, by grind⟩
      | exact .inr ⟨by grind, by grind⟩

/-- A branch meets both ends of an interval of heights when it meets one and has no turning
height in it. -/
theorem mem_levels_iff_of_band {i : ℤ} {r r' : ℝ} (h₁ : level K (t i) ∉ uIcc r r')
    (h₂ : level K (t (i + 1)) ∉ uIcc r r') : r ∈ levels K t i ↔ r' ∈ levels K t i :=
  mem_levels_iff h₁ h₂ (h.injOn_level i) (h.peaked_level.lt_succ i).le

/-- There are finitely many special heights. -/
theorem finite_special_levels : (level K '' {s | Special K s}).Finite := by
  refine (((finite_isCrossed h.generic (t 0) (t 4)).union
    ((h.peaked_level.hasSimpleCriticalPoints.finite_critical contDiff_level (t 0) (t 4)))).image
    (level K)).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨i, hi, k, hk⟩ := h.exists_branch s
  have hm := h.peaked_level.strictMono.monotone
  have hI : s + k ∈ Icc (t 0) (t 4) :=
    ⟨(hm hi.1).trans hk.1, hk.2.trans (hm (by have := hi.2; omega))⟩
  refine ⟨s + k, ?_, level_add_int s k⟩
  rcases (special_add_int s k).2 hs with h' | h'
  exacts [.inl ⟨hI, h'⟩, .inr ⟨hI, h'⟩]

/-- Above any height there is a regular one with no special height between. -/
theorem exists_gap {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b, Regular K r ∧ ∀ s, Special K s → level K s ∉ Ioc a r := by
  have hN : (level K '' {s | Special K s} \ {a})ᶜ ∈ 𝓝 a :=
    h.finite_special_levels.sdiff.isClosed.isOpen_compl.mem_nhds fun hm => hm.2 rfl
  obtain ⟨u, hua, hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (nhdsWithin_le_nhds hN :
    (level K '' {s | Special K s} \ {a})ᶜ ∈ 𝓝[>] a)
  have ha : a < min u b := lt_min hua hab
  obtain ⟨r, hr⟩ := exists_between ha
  refine ⟨r, ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩, fun s hs e => ?_, fun s hs hm => ?_⟩
  · exact hu ⟨hr.1, (hr.2.trans_le (min_le_left _ _)).le⟩ ⟨⟨s, hs, e⟩, hr.1.ne'⟩
  · exact hu ⟨hm.1, hm.2.trans (hr.2.trans_le (min_le_left _ _)).le⟩ ⟨⟨s, hs, rfl⟩, hm.1.ne'⟩

end IsSlicedPosition

end Canon.BridgePlat

end
