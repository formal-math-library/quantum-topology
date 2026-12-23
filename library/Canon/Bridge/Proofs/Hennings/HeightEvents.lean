/-
The events of the height along the components of a link in general position.
-/
import Canon.Lemmas.QuantumInvariant.Proofs.ContourSweep.Contour
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced

/-!
# Events of the height

The height of the shadow of a link is the second coordinate. Its events along a component are
the double points and the critical points of the height. Between two events that follow each
other the height is strictly monotone, so such an edge is a graph over an interval of heights, and
two edges do not meet over the inside of their intervals: the shadow is a contour.

## Main definitions

* `Canon.Link.IsHeightEvent`: a double point or a critical point of the height.
* `Canon.Link.IsHeightGeneric`: critical points of the height are non-degenerate and simple.
* `Canon.Link.HeightEvents`: the events of every component, numbered along it.
* `Canon.Link.HeightEvents.x`: the horizontal coordinate of an edge at a height.
* `Canon.Link.HeightEvents.contour`: the shadow as a contour.
-/

noncomputable section

open Set Filter
open scoped Topology

/-- The inverse of a continuous injective function on a compact set is continuous. -/
theorem Set.InjOn.continuousOn_invFunOn_of_isCompact {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space α] [T2Space β] [Nonempty α] {f : α → β} {s : Set α}
    (hinj : InjOn f s) (hf : ContinuousOn f s) (hs : IsCompact s) :
    ContinuousOn (Function.invFunOn f s) (f '' s) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (s ∩ t), ((hs.inter_right ht).image_of_continuousOn
    (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext z
  constructor
  · rintro ⟨h, a, ha, rfl⟩
    exact ⟨⟨a, ⟨ha, by simpa [hinj.leftInvOn_invFunOn ha] using h⟩, rfl⟩, a, ha, rfl⟩
  · rintro ⟨⟨a, ⟨ha, hat⟩, rfl⟩, -⟩
    exact ⟨by simpa [hinj.leftInvOn_invFunOn ha] using hat, a, ha, rfl⟩

namespace Canon

open BeadCalculus.Sweep

namespace Link

variable (K : Link)

/-- The horizontal coordinate of the shadow. -/
def abscissa (i : Fin K.numComponents) (t : ℝ) : ℝ := K.curve i t 0

/-- The height of the shadow. -/
def ordinate (i : Fin K.numComponents) (t : ℝ) : ℝ := K.curve i t 1

/-- A double point of the projection or a critical point of the height. -/
def IsHeightEvent (p : Fin K.numComponents × ℝ) : Prop :=
  K.IsDoublePoint p ∨ deriv (K.ordinate p.1) p.2 = 0

/-- The projection is in general position and the critical points of the height are non-degenerate
and are no double points. -/
structure IsHeightGeneric : Prop where
  isGeneric : K.IsGeneric
  second_ne_zero : ∀ i t, deriv (K.ordinate i) t = 0 → deriv (deriv (K.ordinate i)) t ≠ 0
  not_double : ∀ i t, deriv (K.ordinate i) t = 0 → ¬ K.IsDoublePoint (i, t)

/-- The events of the height, numbered along each component: `next e` is the parameter of the
event after `e`. -/
structure HeightEvents (N : Fin K.numComponents → ℕ) where
  /-- The parameter of an event. -/
  time : Ev N → ℝ
  /-- The parameter of the following event. -/
  next : Ev N → ℝ
  lt_next : ∀ e, time e < next e
  next_eq : ∀ e, ∃ z : ℤ, next e = time (succEv e) + z
  isEvent : ∀ e, K.IsHeightEvent (e.1, time e)
  not_isEvent : ∀ e, ∀ u ∈ Ioo (time e) (next e), ¬ K.IsHeightEvent (e.1, u)
  exists_time : ∀ i u, K.IsHeightEvent (i, u) → ∃ e : Ev N, e.1 = i ∧ ∃ z : ℤ, u = time e + z
  time_inj : ∀ e e' : Ev N, e.1 = e'.1 → (∃ z : ℤ, time e = time e' + z) → e = e'

lemma contDiff_coord (i : Fin K.numComponents) (j : Fin 3) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun t => K.curve i t j :=
  contDiff_euclidean.1 (K.smooth i) j

lemma hasDerivAt_abscissa (i : Fin K.numComponents) (t : ℝ) :
    HasDerivAt (K.abscissa i) (deriv (K.abscissa i) t) t :=
  ((K.contDiff_coord i 0).differentiable (by simp) t).hasDerivAt

lemma hasDerivAt_ordinate (i : Fin K.numComponents) (t : ℝ) :
    HasDerivAt (K.ordinate i) (deriv (K.ordinate i) t) t :=
  ((K.contDiff_coord i 1).differentiable (by simp) t).hasDerivAt

lemma continuous_abscissa (i : Fin K.numComponents) : Continuous (K.abscissa i) :=
  (K.contDiff_coord i 0).continuous

lemma continuous_ordinate (i : Fin K.numComponents) : Continuous (K.ordinate i) :=
  (K.contDiff_coord i 1).continuous

lemma continuous_deriv_ordinate (i : Fin K.numComponents) :
    Continuous (deriv (K.ordinate i)) :=
  (contDiff_infty_iff_deriv.mp (K.contDiff_coord i 1)).2.continuous

lemma shadow_eq (i : Fin K.numComponents) (t : ℝ) :
    K.shadow i t = (K.abscissa i t, K.ordinate i t) := rfl

lemma deriv_shadow_eq (i : Fin K.numComponents) (t : ℝ) :
    deriv (K.shadow i) t = (deriv (K.abscissa i) t, deriv (K.ordinate i) t) :=
  ((K.hasDerivAt_abscissa i t).prodMk (K.hasDerivAt_ordinate i t)).deriv

lemma ordinate_add_int (i : Fin K.numComponents) (t : ℝ) (z : ℤ) :
    K.ordinate i (t + z) = K.ordinate i t :=
  congrArg Prod.snd (K.shadow_add_int i t z)

lemma deriv_ordinate_add_int (i : Fin K.numComponents) (t : ℝ) (z : ℤ) :
    deriv (K.ordinate i) (t + z) = deriv (K.ordinate i) t := by
  have h := K.deriv_shadow_add_int i t z
  rw [deriv_shadow_eq, deriv_shadow_eq] at h
  exact congrArg Prod.snd h

lemma isHeightEvent_add_int (i : Fin K.numComponents) (t : ℝ) (z : ℤ) :
    K.IsHeightEvent (i, t + z) ↔ K.IsHeightEvent (i, t) := by
  simp only [IsHeightEvent, isDoublePoint_iff_of_eq_add_int, deriv_ordinate_add_int]

variable {K}

/-- Two parameters over one point of the shadow that are not congruent are double points. -/
lemma isDoublePoint_of_shadow_eq_of_not_congr {i j : Fin K.numComponents} {s u : ℝ}
    (h : K.shadow i s = K.shadow j u) (hne : ¬(j = i ∧ ∃ z : ℤ, s = u + z)) :
    K.IsDoublePoint (i, s) := by
  refine ⟨(j, u + ((-⌊u⌋ : ℤ) : ℝ)), ⟨?_, ?_⟩, fun ⟨hji, z, hz⟩ => hne ⟨hji, z + -⌊u⌋, ?_⟩,
    (K.shadow_add_int j u _).trans h.symm⟩
  · have := Int.floor_le u
    push_cast
    linarith
  · have := Int.lt_floor_add_one u
    push_cast
    linarith
  · simp only at hz
    push_cast at hz ⊢
    linarith

namespace HeightEvents

variable {N : Fin K.numComponents → ℕ} (E : K.HeightEvents N)

/-- The point of the shadow at an event. -/
def point (e : Ev N) : ℝ × ℝ := K.shadow e.1 (E.time e)

/-- The end of an edge has the point of the following event. -/
lemma shadow_next (e : Ev N) : K.shadow e.1 (E.next e) = E.point (succEv e) := by
  obtain ⟨z, hz⟩ := E.next_eq e
  rw [hz, K.shadow_add_int]
  rfl

/-- The middle of an edge. -/
def middle (e : Ev N) : ℝ := (E.time e + E.next e) / 2

lemma middle_mem (e : Ev N) : E.middle e ∈ Ioo (E.time e) (E.next e) := by
  have := E.lt_next e
  constructor <;> simp only [middle] <;> linarith

/-- The edge points upwards. -/
def up (e : Ev N) : Bool :=
  @decide (0 < deriv (K.ordinate e.1) (E.middle e)) (Classical.propDecidable _)

/-- The height has no critical point inside an edge, and its derivative has one sign there. -/
lemma sign_deriv (e : Ev N) {u : ℝ} (hu : u ∈ Icc (E.time e) (E.next e))
    (h0 : deriv (K.ordinate e.1) u ≠ 0) :
    (E.up e = true ↔ 0 < deriv (K.ordinate e.1) u) := by
  have hne : ∀ w ∈ Ioo (E.time e) (E.next e), deriv (K.ordinate e.1) w ≠ 0 := fun w hw h =>
    E.not_isEvent e w hw (.inr h)
  have key : ∀ a b : ℝ, a ∈ Icc (E.time e) (E.next e) → b ∈ Icc (E.time e) (E.next e) →
      deriv (K.ordinate e.1) a < 0 → 0 < deriv (K.ordinate e.1) b → False := by
    intro a b ha hb han hbp
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc
      (K.continuous_deriv_ordinate e.1).continuousOn
      (show (0 : ℝ) ∈ uIcc (deriv (K.ordinate e.1) a) (deriv (K.ordinate e.1) b) from
        Icc_subset_uIcc ⟨han.le, hbp.le⟩)
    have hw' : w ∈ Icc (E.time e) (E.next e) := uIcc_subset_Icc ha hb hw
    rcases eq_or_lt_of_le hw'.1 with h1 | h1
    · rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at hw
        have : a = w := le_antisymm hw.1 (h1 ▸ ha.1)
        rw [this, hw0] at han
        exact lt_irrefl _ han
      · rw [uIcc_of_ge hab] at hw
        have : b = w := le_antisymm hw.1 (h1 ▸ hb.1)
        rw [this, hw0] at hbp
        exact lt_irrefl _ hbp
    rcases eq_or_lt_of_le hw'.2 with h2 | h2
    · rcases le_total a b with hab | hab
      · rw [uIcc_of_le hab] at hw
        have : b = w := le_antisymm (h2.symm ▸ hb.2) hw.2
        rw [this, hw0] at hbp
        exact lt_irrefl _ hbp
      · rw [uIcc_of_ge hab] at hw
        have : a = w := le_antisymm (h2.symm ▸ ha.2) hw.2
        rw [this, hw0] at han
        exact lt_irrefl _ han
    exact hne w ⟨h1, h2⟩ hw0
  have hm := Ioo_subset_Icc_self (E.middle_mem e)
  simp only [up, decide_eq_true_iff]
  rcases lt_or_gt_of_ne (hne _ (E.middle_mem e)) with h | h
  · exact ⟨fun h' => absurd h' (not_lt.2 h.le), fun h' => (key _ _ hm hu h h').elim⟩
  · exact ⟨fun _ => (lt_or_gt_of_ne h0).resolve_left fun h' => key _ _ hu hm h' h, fun _ => h⟩

/-- The height is strictly monotone along an edge. -/
lemma strictMonoOn_or (e : Ev N) :
    if E.up e then StrictMonoOn (K.ordinate e.1) (Icc (E.time e) (E.next e))
    else StrictAntiOn (K.ordinate e.1) (Icc (E.time e) (E.next e)) := by
  have hne : ∀ w ∈ Ioo (E.time e) (E.next e), deriv (K.ordinate e.1) w ≠ 0 := fun w hw h =>
    E.not_isEvent e w hw (.inr h)
  cases hup : E.up e
  · refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (K.continuous_ordinate e.1).continuousOn
      fun w hw => ?_
    rw [interior_Icc] at hw
    have h := E.sign_deriv e (Ioo_subset_Icc_self hw) (hne w hw)
    exact (lt_or_gt_of_ne (hne w hw)).resolve_right fun h' => by simp [hup] at h; linarith
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (K.continuous_ordinate e.1).continuousOn
      fun w hw => ?_
    rw [interior_Icc] at hw
    exact (E.sign_deriv e (Ioo_subset_Icc_self hw) (hne w hw)).1 hup

lemma injOn_ordinate (e : Ev N) : InjOn (K.ordinate e.1) (Icc (E.time e) (E.next e)) := by
  have h := E.strictMonoOn_or e
  cases hup : E.up e <;> simp only [hup, if_true, if_false, Bool.false_eq_true] at h <;>
    exact h.injOn

/-- The height at the lower end of an edge. -/
def lo (e : Ev N) : ℝ :=
  if E.up e then K.ordinate e.1 (E.time e) else K.ordinate e.1 (E.next e)

/-- The height at the upper end of an edge. -/
def hi (e : Ev N) : ℝ :=
  if E.up e then K.ordinate e.1 (E.next e) else K.ordinate e.1 (E.time e)

lemma lo_lt_hi (e : Ev N) : E.lo e < E.hi e := by
  have h := E.strictMonoOn_or e
  have hl := E.lt_next e
  cases hup : E.up e <;>
    simp only [hup, if_true, if_false, Bool.false_eq_true, lo, hi] at h ⊢ <;>
    exact h (left_mem_Icc.2 hl.le) (right_mem_Icc.2 hl.le) hl

/-- The parameters of an edge go onto its interval of heights. -/
lemma image_ordinate (e : Ev N) :
    K.ordinate e.1 '' Icc (E.time e) (E.next e) = Icc (E.lo e) (E.hi e) := by
  have h := E.strictMonoOn_or e
  have hl := (E.lt_next e).le
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨w, hw, rfl⟩
    cases hup : E.up e <;>
      simp only [hup, if_true, if_false, Bool.false_eq_true, lo, hi, mem_Icc] at h ⊢
    · exact ⟨h.antitoneOn hw (right_mem_Icc.2 hl) hw.2, h.antitoneOn (left_mem_Icc.2 hl) hw hw.1⟩
    · exact ⟨h.monotoneOn (left_mem_Icc.2 hl) hw hw.1, h.monotoneOn hw (right_mem_Icc.2 hl) hw.2⟩
  · cases hup : E.up e <;> simp only [hup, if_true, if_false, Bool.false_eq_true, lo, hi] at hz
    · exact intermediate_value_Icc' hl (K.continuous_ordinate e.1).continuousOn hz
    · exact intermediate_value_Icc hl (K.continuous_ordinate e.1).continuousOn hz

/-- The parameter of the edge at a height. -/
def param (e : Ev N) (z : ℝ) : ℝ :=
  Function.invFunOn (K.ordinate e.1) (Icc (E.time e) (E.next e)) z

lemma param_spec {e : Ev N} {z : ℝ} (hz : z ∈ Icc (E.lo e) (E.hi e)) :
    E.param e z ∈ Icc (E.time e) (E.next e) ∧ K.ordinate e.1 (E.param e z) = z := by
  rw [← E.image_ordinate e] at hz
  exact Function.invFunOn_pos hz

lemma param_ordinate {e : Ev N} {w : ℝ} (hw : w ∈ Icc (E.time e) (E.next e)) :
    E.param e (K.ordinate e.1 w) = w :=
  (E.injOn_ordinate e).leftInvOn_invFunOn hw

lemma param_mem_Ioo {e : Ev N} {z : ℝ} (hz : z ∈ Ioo (E.lo e) (E.hi e)) :
    E.param e z ∈ Ioo (E.time e) (E.next e) := by
  obtain ⟨hm, hv⟩ := E.param_spec (Ioo_subset_Icc_self hz)
  refine ⟨lt_of_le_of_ne hm.1 fun h => ?_, lt_of_le_of_ne hm.2 fun h => ?_⟩
  · rw [← h] at hv
    cases hup : E.up e <;>
      simp only [hup, if_true, if_false, Bool.false_eq_true, lo, hi, hv, mem_Ioo] at hz
    · exact lt_irrefl _ hz.2
    · exact lt_irrefl _ hz.1
  · rw [h] at hv
    cases hup : E.up e <;>
      simp only [hup, if_true, if_false, Bool.false_eq_true, lo, hi, hv, mem_Ioo] at hz
    · exact lt_irrefl _ hz.1
    · exact lt_irrefl _ hz.2

lemma continuousOn_param (e : Ev N) : ContinuousOn (E.param e) (Icc (E.lo e) (E.hi e)) := by
  rw [← E.image_ordinate e]
  exact (E.injOn_ordinate e).continuousOn_invFunOn_of_isCompact
    (K.continuous_ordinate e.1).continuousOn isCompact_Icc

/-- The horizontal coordinate of the edge at a height. -/
def x (e : Ev N) (z : ℝ) : ℝ := K.abscissa e.1 (E.param e z)

lemma continuousOn_x (e : Ev N) : ContinuousOn (E.x e) (Icc (E.lo e) (E.hi e)) :=
  (K.continuous_abscissa e.1).comp_continuousOn (E.continuousOn_param e)

lemma shadow_param {e : Ev N} {z : ℝ} (hz : z ∈ Icc (E.lo e) (E.hi e)) :
    K.shadow e.1 (E.param e z) = (E.x e z, z) := by
  rw [shadow_eq, (E.param_spec hz).2]
  rfl

/-- An inner parameter of one edge is no inner parameter of another edge, nor congruent to one. -/
lemma eq_of_congr {a b : Ev N} (hab : b.1 = a.1) {s u : ℝ} {z : ℤ}
    (hs : s ∈ Ioo (E.time a) (E.next a)) (hu : u ∈ Ioo (E.time b) (E.next b))
    (h : s = u + z) : a = b := by
  refine E.time_inj a b hab.symm ⟨z, ?_⟩
  rcases lt_trichotomy (E.time a) (E.time b + z) with hlt | heq | hlt
  · refine absurd ?_ (E.not_isEvent a (E.time b + z) ⟨hlt, by linarith [hu.1, hs.2]⟩)
    rw [K.isHeightEvent_add_int, ← hab]
    exact E.isEvent b
  · exact heq
  · refine absurd ?_ (E.not_isEvent b (E.time a + (-z : ℤ))
      ⟨by push_cast; linarith, by push_cast; linarith [hs.1, hu.2]⟩)
    rw [K.isHeightEvent_add_int, hab]
    exact E.isEvent a

/-- The shadow of the link, cut at the events of the height, is a contour. -/
def contour : Contour N where
  curve := K.shadow
  continuous_curve i := (K.continuous_abscissa i).prodMk (K.continuous_ordinate i)
  curve_add_int := K.shadow_add_int
  time := E.time
  next := E.next
  lt_next := E.lt_next
  next_eq := E.next_eq
  up := E.up
  monotone := E.strictMonoOn_or
  simple a b hab s hs u hu h := by
    have hs' := E.not_isEvent a s hs
    refine hs' (.inl (isDoublePoint_of_shadow_eq_of_not_congr h ?_))
    rintro ⟨hba, z, rfl⟩
    rw [K.isHeightEvent_add_int, ← hba] at hs'
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · exact hs' (E.isEvent b)
    rcases eq_or_lt_of_le hu.2 with rfl | h2
    · obtain ⟨z', hz'⟩ := E.next_eq b
      rw [hz', K.isHeightEvent_add_int] at hs'
      exact hs' (E.isEvent (succEv b))
    · exact hab (E.eq_of_congr hba hs ⟨h1, h2⟩ rfl)

/-- An edge is to the left of another if it is at one height of both. -/
lemma left_of_x_lt {a b : Ev N} {z : ℝ} (ha : z ∈ Icc (E.lo a) (E.hi a))
    (hb : z ∈ Icc (E.lo b) (E.hi b)) (h : E.x a z < E.x b z) : E.contour.Left a b :=
  ⟨_, (E.param_spec ha).1, _, (E.param_spec hb).1,
    (E.param_spec ha).2.trans (E.param_spec hb).2.symm, h⟩

end HeightEvents

end Link

end Canon

end
