/-
The picture of the events of the height along a link, and the edges at an event.
-/
import Canon.Bridge.Proofs.Hennings.HeightEvents

/-!
# The picture of the events of the height

A numbering of the crossings gives the events of the height of a link the data of a picture. At
a crossing the strand whose slope `dx / dy` is greater comes from the lower left; at an extremum
the side of an edge is decided by the horizontal velocity.

## Main definitions

* `Canon.Link.HeightEvents.predEv`: the event before an event.
* `Canon.Link.HeightEvents.picture`: the picture of the events.

## Main results

* `Canon.Link.HeightEvents.up_critical`: the directions at an extremum.
* `Canon.Link.HeightEvents.left_of_slope_lt_below`, `Canon.Link.HeightEvents.left_at_critical`:
  the sides of the edges near an event.
-/

noncomputable section

open Set Filter
open scoped Topology

namespace Canon

open BeadCalculus.Sweep

namespace Link

variable {K : Link}

/-- The slope `dx / dy` of the shadow. -/
def slopeAt (K : Link) (i : Fin K.numComponents) (t : ℝ) : ℝ :=
  deriv (K.abscissa i) t / deriv (K.ordinate i) t

lemma slopeAt_add_int (i : Fin K.numComponents) (t : ℝ) (z : ℤ) :
    K.slopeAt i (t + z) = K.slopeAt i t := by
  have h := K.deriv_shadow_add_int i t z
  rw [deriv_shadow_eq, deriv_shadow_eq] at h
  obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ h
  rw [slopeAt, slopeAt, h1, h2]

namespace HeightEvents

variable {N : Fin K.numComponents → ℕ} (E : K.HeightEvents N)

/-- The event before an event. -/
def predEv (e : Ev N) : Ev N := ⟨e.1, (finRotate _).symm e.2⟩

@[simp] lemma succEv_predEv (e : Ev N) : succEv (predEv e) = e := by
  obtain ⟨i, q⟩ := e
  exact congrArg (Sigma.mk i) (Equiv.apply_symm_apply _ _)

@[simp] lemma predEv_succEv (e : Ev N) : predEv (succEv e) = e := by
  obtain ⟨i, q⟩ := e
  exact congrArg (Sigma.mk i) (Equiv.symm_apply_apply _ _)

/-- The parameter at which the edge before an event reaches it. -/
lemma exists_next_predEv (p : Ev N) : ∃ z : ℤ, E.next (predEv p) = E.time p + z := by
  obtain ⟨z, hz⟩ := E.next_eq (predEv p)
  rw [succEv_predEv] at hz
  exact ⟨z, hz⟩

lemma deriv_ordinate_next_predEv (p : Ev N) :
    deriv (K.ordinate p.1) (E.next (predEv p)) = deriv (K.ordinate p.1) (E.time p) := by
  obtain ⟨z, hz⟩ := E.exists_next_predEv p
  rw [hz, deriv_ordinate_add_int]

lemma deriv_abscissa_next_predEv (p : Ev N) :
    deriv (K.abscissa p.1) (E.next (predEv p)) = deriv (K.abscissa p.1) (E.time p) := by
  obtain ⟨z, hz⟩ := E.exists_next_predEv p
  have h := K.deriv_shadow_add_int p.1 (E.time p) z
  rw [deriv_shadow_eq, deriv_shadow_eq] at h
  rw [hz]
  exact congrArg Prod.fst h

/-- At a double point the two edges have the direction of the height there. -/
lemma up_double (hK : K.IsHeightGeneric) {p : Ev N} (hd : K.IsDoublePoint (p.1, E.time p)) :
    (E.up p = true ↔ 0 < deriv (K.ordinate p.1) (E.time p)) ∧
      E.up (predEv p) = E.up p := by
  have h0 : deriv (K.ordinate p.1) (E.time p) ≠ 0 := fun h => hK.not_double _ _ h hd
  have h1 := E.sign_deriv p (left_mem_Icc.2 (E.lt_next p).le) h0
  have h2 := E.sign_deriv (predEv p) (right_mem_Icc.2 (E.lt_next _).le)
    (by show deriv (K.ordinate p.1) _ ≠ 0; rw [E.deriv_ordinate_next_predEv]; exact h0)
  refine ⟨h1, Bool.eq_iff_iff.2 (h2.trans ?_)⟩
  show 0 < deriv (K.ordinate p.1) (E.next (predEv p)) ↔ _
  rw [E.deriv_ordinate_next_predEv, h1]

/-- At an extremum the edge after it points upwards exactly if it is a minimum, and the edge
before it points the other way. -/
lemma up_critical (hK : K.IsHeightGeneric) {p : Ev N}
    (h0 : deriv (K.ordinate p.1) (E.time p) = 0) :
    (E.up p = true ↔ 0 < deriv (deriv (K.ordinate p.1)) (E.time p)) ∧
      E.up (predEv p) = !E.up p := by
  set y' := deriv (K.ordinate p.1)
  set w := deriv y' (E.time p)
  have hw : w ≠ 0 := hK.second_ne_zero _ _ h0
  have hd : HasDerivAt y' w (E.time p) :=
    ((contDiff_infty_iff_deriv.mp (K.contDiff_coord p.1 1)).2.differentiable (by simp)
      _).hasDerivAt
  have hs := hd.tendsto_slope
  have hne : ∀ e : Ev N, ∀ u ∈ Ioo (E.time e) (E.next e), deriv (K.ordinate e.1) u ≠ 0 :=
    fun e u hu h => E.not_isEvent e u hu (.inr h)
  have hev : ∀ᶠ u in 𝓝[≠] E.time p, (0 < slope y' (E.time p) u ↔ 0 < w) := by
    rcases lt_or_gt_of_ne hw with h | h
    · filter_upwards [hs.eventually_lt_const h] with u hu
      exact ⟨fun h' => absurd h' (not_lt.2 hu.le), fun h' => absurd h' (not_lt.2 h.le)⟩
    · filter_upwards [hs.eventually_const_lt h] with u hu
      exact iff_of_true hu h
  obtain ⟨z, hz⟩ := E.exists_next_predEv p
  have right : E.up p = true ↔ 0 < w := by
    obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsGT_le_nhdsNE _)).and
      (Ioo_mem_nhdsGT (E.lt_next p))).exists
    rw [E.sign_deriv p (Ioo_subset_Icc_self hu') (hne p u hu'), ← hu, slope_def_field, h0,
      sub_zero]
    exact ⟨fun h => div_pos h (sub_pos.2 hu'.1),
      fun h => (div_pos_iff_of_pos_right (sub_pos.2 hu'.1)).1 h⟩
  have left : E.up (predEv p) = true ↔ ¬ 0 < w := by
    have hlt : E.time (predEv p) - z < E.time p := by linarith [E.lt_next (predEv p)]
    obtain ⟨u, hu, hu'⟩ := ((hev.filter_mono (nhdsLT_le_nhdsNE _)).and
      (Ioo_mem_nhdsLT hlt)).exists
    have hm : u + z ∈ Ioo (E.time (predEv p)) (E.next (predEv p)) :=
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    rw [E.sign_deriv _ (Ioo_subset_Icc_self hm) (hne _ _ hm), ← hu, slope_def_field, h0, sub_zero]
    show 0 < deriv (K.ordinate p.1) (u + z) ↔ _
    rw [deriv_ordinate_add_int]
    have hneg : u - E.time p < 0 := sub_neg.2 hu'.2
    have hu0 : y' u ≠ 0 := by
      have := hne _ _ hm
      change deriv (K.ordinate p.1) (u + z) ≠ 0 at this
      rwa [deriv_ordinate_add_int] at this
    refine ⟨fun h h' => ?_, fun h => (lt_or_gt_of_ne hu0).resolve_left fun h' => h ?_⟩
    · exact absurd (div_neg_of_pos_of_neg h hneg) (not_lt.2 h'.le)
    · exact div_pos_of_neg_of_neg h' hneg
  refine ⟨right, ?_⟩
  cases hp : E.up p <;> cases hq : E.up (predEv p) <;> simp_all

/-- Near a parameter at which an edge ends, the parameter of a height tends to it from inside. -/
lemma tendsto_param {e : Ev N} {t : ℝ} (ht : t ∈ Icc (E.time e) (E.next e)) :
    Tendsto (E.param e) (𝓝[Ioo (E.lo e) (E.hi e)] (K.ordinate e.1 t))
      (𝓝[Ioo (E.time e) (E.next e)] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hz : K.ordinate e.1 t ∈ Icc (E.lo e) (E.hi e) := E.image_ordinate e ▸ mem_image_of_mem _ ht
    have h := ((E.continuousOn_param e) _ hz).mono Ioo_subset_Icc_self
    rw [ContinuousWithinAt, E.param_ordinate ht] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with z hz using E.param_mem_Ioo hz

/-- Near an end at which the height is regular, an edge has the slope of the shadow there. -/
lemma tendsto_slope_x {e : Ev N} {t : ℝ} (ht : t = E.time e ∨ t = E.next e)
    (h0 : deriv (K.ordinate e.1) t ≠ 0) :
    Tendsto (fun z => (E.x e z - K.abscissa e.1 t) / (z - K.ordinate e.1 t))
      (𝓝[Ioo (E.lo e) (E.hi e)] (K.ordinate e.1 t)) (𝓝 (K.slopeAt e.1 t)) := by
  have htm : t ∈ Icc (E.time e) (E.next e) := by
    have := (E.lt_next e).le
    rcases ht with rfl | rfl <;> constructor <;> linarith
  have hsub : Ioo (E.time e) (E.next e) ⊆ {t}ᶜ := fun s hs h => by
    rcases ht with rfl | rfl <;> rw [mem_singleton_iff] at h <;> subst h
    exacts [lt_irrefl _ hs.1, lt_irrefl _ hs.2]
  have hp := (E.tendsto_param htm).mono_right (nhdsWithin_mono _ hsub)
  have h := ((K.hasDerivAt_abscissa e.1 t).tendsto_slope.comp hp).div
    ((K.hasDerivAt_ordinate e.1 t).tendsto_slope.comp hp) h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨-, hz'⟩ := E.param_spec (Ioo_subset_Icc_self hz)
  have hne : E.param e z - t ≠ 0 := sub_ne_zero.2 (hsub (E.param_mem_Ioo hz))
  simp only [Pi.div_apply, Function.comp_apply, slope_def_field, x, hz']
  rw [div_div_div_cancel_right₀ hne]

/-- Of two edges that end at a regular point above, the one of greater slope is to the left. -/
lemma left_of_slope_lt_below {a b : Ev N} {s u : ℝ} (hs : s = E.time a ∨ s = E.next a)
    (hu : u = E.time b ∨ u = E.next b) (hsa : K.ordinate a.1 s = E.hi a)
    (hub : K.ordinate b.1 u = E.hi b) (h0s : deriv (K.ordinate a.1) s ≠ 0)
    (h0u : deriv (K.ordinate b.1) u ≠ 0) (hp : K.shadow a.1 s = K.shadow b.1 u)
    (h : K.slopeAt b.1 u < K.slopeAt a.1 s) : E.contour.Left a b := by
  have hx : K.abscissa a.1 s = K.abscissa b.1 u := congrArg Prod.fst hp
  have hy : K.ordinate a.1 s = K.ordinate b.1 u := congrArg Prod.snd hp
  have ha := E.tendsto_slope_x hs h0s
  have hb := E.tendsto_slope_x hu h0u
  rw [hsa, nhdsWithin_Ioo_eq_nhdsLT (E.lo_lt_hi a)] at ha
  rw [hub, nhdsWithin_Ioo_eq_nhdsLT (E.lo_lt_hi b), ← hub, ← hy, hsa, ← hx] at hb
  have hh : E.hi b = E.hi a := by rw [← hub, ← hy, hsa]
  obtain ⟨z, ⟨hz, hza⟩, hzb⟩ := (((hb.eventually_lt ha h).and
    (Ioo_mem_nhdsLT (E.lo_lt_hi a))).and (Ioo_mem_nhdsLT (hh ▸ E.lo_lt_hi b))).exists
  refine E.left_of_x_lt (Ioo_subset_Icc_self hza) ⟨hzb.1.le, hh ▸ hzb.2.le⟩ ?_
  have hneg : z - E.hi a < 0 := sub_neg.2 hza.2
  rw [div_lt_div_right_of_neg hneg] at hz
  linarith

/-- Of two edges that start at a regular point below, the one of smaller slope is to the left. -/
lemma left_of_slope_lt_above {a b : Ev N} {s u : ℝ} (hs : s = E.time a ∨ s = E.next a)
    (hu : u = E.time b ∨ u = E.next b) (hsa : K.ordinate a.1 s = E.lo a)
    (hub : K.ordinate b.1 u = E.lo b) (h0s : deriv (K.ordinate a.1) s ≠ 0)
    (h0u : deriv (K.ordinate b.1) u ≠ 0) (hp : K.shadow a.1 s = K.shadow b.1 u)
    (h : K.slopeAt a.1 s < K.slopeAt b.1 u) : E.contour.Left a b := by
  have hx : K.abscissa a.1 s = K.abscissa b.1 u := congrArg Prod.fst hp
  have hy : K.ordinate a.1 s = K.ordinate b.1 u := congrArg Prod.snd hp
  have ha := E.tendsto_slope_x hs h0s
  have hb := E.tendsto_slope_x hu h0u
  rw [hsa, nhdsWithin_Ioo_eq_nhdsGT (E.lo_lt_hi a)] at ha
  rw [hub, nhdsWithin_Ioo_eq_nhdsGT (E.lo_lt_hi b), ← hub, ← hy, hsa, ← hx] at hb
  have hh : E.lo b = E.lo a := by rw [← hub, ← hy, hsa]
  obtain ⟨z, ⟨hz, hza⟩, hzb⟩ := (((ha.eventually_lt hb h).and
    (Ioo_mem_nhdsGT (E.lo_lt_hi a))).and (Ioo_mem_nhdsGT (hh ▸ E.lo_lt_hi b))).exists
  refine E.left_of_x_lt (Ioo_subset_Icc_self hza) ⟨hh ▸ hzb.1.le, hzb.2.le⟩ ?_
  have hpos : 0 < z - E.lo a := sub_pos.2 hza.1
  rw [div_lt_div_iff_of_pos_right hpos] at hz
  linarith

/-- A curve that moves to the right is right of a point just after it and left of it just
before. -/
lemma eventually_side {i : Fin K.numComponents} {t : ℝ} (h : 0 < deriv (K.abscissa i) t) :
    (∀ᶠ u in 𝓝[>] t, K.abscissa i t < K.abscissa i u) ∧
      ∀ᶠ u in 𝓝[<] t, K.abscissa i u < K.abscissa i t := by
  have hs := (K.hasDerivAt_abscissa i t).tendsto_slope.eventually_const_lt h
  constructor
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field] at hu
    exact sub_pos.1 ((div_pos_iff_of_pos_right (sub_pos.2 hu')).1 hu)
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field] at hu
    rcases div_pos_iff.1 hu with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (not_lt.2 (sub_nonpos.2 (le_of_lt hu')))
    · exact sub_neg.1 h1

/-- A curve that moves to the left is left of a point just after it and right of it just
before. -/
lemma eventually_side' {i : Fin K.numComponents} {t : ℝ} (h : deriv (K.abscissa i) t < 0) :
    (∀ᶠ u in 𝓝[>] t, K.abscissa i u < K.abscissa i t) ∧
      ∀ᶠ u in 𝓝[<] t, K.abscissa i t < K.abscissa i u := by
  have hs := (K.hasDerivAt_abscissa i t).tendsto_slope.eventually_lt_const h
  constructor
  · filter_upwards [hs.filter_mono (nhdsGT_le_nhdsNE _), self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field] at hu
    rcases div_neg_iff.1 hu with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact absurd h2 (not_lt.2 (sub_nonneg.2 (le_of_lt hu')))
    · exact sub_neg.1 h1
  · filter_upwards [hs.filter_mono (nhdsLT_le_nhdsNE _), self_mem_nhdsWithin] with u hu hu'
    rw [slope_def_field] at hu
    rcases div_neg_iff.1 hu with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact sub_pos.1 h1
    · exact absurd h2 (not_lt.2 (sub_nonpos.2 (le_of_lt hu')))

/-- At an extremum the edge after it is to the right exactly if the shadow moves to the right. -/
lemma left_at_critical (hK : K.IsHeightGeneric) {p : Ev N}
    (h0 : deriv (K.ordinate p.1) (E.time p) = 0) :
    (0 < deriv (K.abscissa p.1) (E.time p) → E.contour.Left (predEv p) p) ∧
      (deriv (K.abscissa p.1) (E.time p) < 0 → E.contour.Left p (predEv p)) := by
  obtain ⟨z, hz⟩ := E.exists_next_predEv p
  have hnx : K.ordinate p.1 (E.next (predEv p)) = K.ordinate p.1 (E.time p) := by
    rw [hz, K.ordinate_add_int]
  have hax : K.abscissa p.1 (E.next (predEv p)) = K.abscissa p.1 (E.time p) := by
    rw [hz]
    exact congrArg Prod.fst (K.shadow_add_int p.1 (E.time p) z)
  have hp := E.tendsto_param (e := p) (left_mem_Icc.2 (E.lt_next p).le)
  have hq := E.tendsto_param (e := predEv p) (right_mem_Icc.2 (E.lt_next _).le)
  rw [nhdsWithin_Ioo_eq_nhdsGT (E.lt_next p)] at hp
  rw [nhdsWithin_Ioo_eq_nhdsLT (E.lt_next (predEv p))] at hq
  change Tendsto _ (𝓝[_] K.ordinate p.1 (E.next (predEv p))) _ at hq
  rw [hnx] at hq
  set y := K.ordinate p.1 (E.time p) with hy
  have hne : (𝓝[Ioo (E.lo p) (E.hi p) ∩ Ioo (E.lo (predEv p)) (E.hi (predEv p))] y).NeBot := by
    obtain ⟨-, hpq⟩ := E.up_critical hK h0
    cases hup : E.up p
    · rw [hup] at hpq
      have e1 : y = E.hi p := by simp [hi, hup, hy]
      have e2 : y = E.hi (predEv p) := by
        simp only [hi, hpq, Bool.not_false, if_true]
        exact hnx.symm
      rw [Ioo_inter_Ioo, ← e1, ← e2, min_self]
      rw [nhdsWithin_Ioo_eq_nhdsLT (max_lt (e1 ▸ E.lo_lt_hi p) (e2 ▸ E.lo_lt_hi _))]
      infer_instance
    · rw [hup] at hpq
      have e1 : y = E.lo p := by simp [lo, hup, hy]
      have e2 : y = E.lo (predEv p) := by
        simp only [lo, hpq, Bool.not_true, if_false, Bool.false_eq_true]
        exact hnx.symm
      rw [Ioo_inter_Ioo, ← e1, ← e2, max_self]
      rw [nhdsWithin_Ioo_eq_nhdsGT (lt_min (e1 ▸ E.lo_lt_hi p) (e2 ▸ E.lo_lt_hi _))]
      infer_instance
  have hp' := hp.mono_left (nhdsWithin_mono _ (inter_subset_left
    (t := Ioo (E.lo (predEv p)) (E.hi (predEv p)))))
  have hq' := hq.mono_left (nhdsWithin_mono _ (inter_subset_right (s := Ioo (E.lo p) (E.hi p))))
  have hmem := eventually_mem_nhdsWithin (a := y)
    (s := Ioo (E.lo p) (E.hi p) ∩ Ioo (E.lo (predEv p)) (E.hi (predEv p)))
  constructor <;> intro h
  · have h' : 0 < deriv (K.abscissa p.1) (E.next (predEv p)) := by
      rwa [E.deriv_abscissa_next_predEv]
    obtain ⟨w, ⟨h1, h2⟩, hw⟩ := (((hp'.eventually (eventually_side h).1).and
      (hq'.eventually (eventually_side h').2)).and hmem).exists
    refine E.left_of_x_lt (Ioo_subset_Icc_self hw.2) (Ioo_subset_Icc_self hw.1) ?_
    show K.abscissa p.1 (E.param (predEv p) w) < K.abscissa p.1 (E.param p w)
    linarith [hax]
  · have h' : deriv (K.abscissa p.1) (E.next (predEv p)) < 0 := by
      rwa [E.deriv_abscissa_next_predEv]
    obtain ⟨w, ⟨h1, h2⟩, hw⟩ := (((hp'.eventually (eventually_side' h).1).and
      (hq'.eventually (eventually_side' h').2)).and hmem).exists
    refine E.left_of_x_lt (Ioo_subset_Icc_self hw.1) (Ioo_subset_Icc_self hw.2) ?_
    show K.abscissa p.1 (E.param p w) < K.abscissa p.1 (E.param (predEv p) w)
    linarith [hax]

variable {m : ℕ} (cr : Fin m → ℝ × ℝ)

open Classical in
/-- Whether the branch of an event lies above every other branch over its point. -/
def over (e : Ev N) : Bool :=
  decide (∀ e', e' ≠ e → E.point e' = E.point e →
    K.curve e'.1 (E.time e') 2 < K.curve e.1 (E.time e) 2)

open Classical in
/-- The picture of the events, the crossings numbered by their points. -/
def picture : Picture N (Fin m) where
  up := E.up
  kind e := if h : ∃ c, cr c = E.point e then some (h.choose, E.over e) else none
  leftOver c := decide (∃ o u, E.point o = cr c ∧ E.point u = cr c ∧ E.over o = true ∧
    E.over u = false ∧ K.slopeAt u.1 (E.time u) < K.slopeAt o.1 (E.time o))
  turn e := if 0 < deriv (K.abscissa e.1) (E.time e) then
    (if 0 < deriv (deriv (K.ordinate e.1)) (E.time e) then 1 else -1) else 0

lemma picture_up : (E.picture cr).up = E.up := rfl

end HeightEvents

end Link

end Canon

end
