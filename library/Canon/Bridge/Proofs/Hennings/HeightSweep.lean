/-
The events of the height of a link in general position are swept from the bottom.
-/
import Canon.Bridge.Proofs.Hennings.HeightPicture

/-!
# The sweep of a link

The shadow of a link, cut at the events of its height, is a contour. At a crossing the slopes of the
strands decide which edge is to the left, and so the events are swept.

## Main results

* `Canon.Link.HeightEvents.isDoublePoint_iff`, `Canon.Link.HeightEvents.eq_or_eq_of_point_eq`:
  the events over one point.
* `Canon.Link.HeightEvents.exists_steps`: the sweep of all events.
-/

noncomputable section

open Set Filter

namespace Canon

open BeadCalculus.Sweep SlicedTangle

namespace Link

namespace HeightEvents

variable {K : Link} {N : Fin K.numComponents → ℕ} (E : K.HeightEvents N)

/-- Different events are not congruent. -/
lemma not_congr_of_ne {e e' : Ev N} (hne : e' ≠ e) :
    ¬(e'.1 = e.1 ∧ ∃ z : ℤ, E.time e = E.time e' + z) := fun ⟨h, hz⟩ =>
  hne (E.time_inj e e' h.symm hz).symm

/-- Another event over the point of an event makes both of them double points. -/
lemma isDoublePoint_of_point_eq {e e' : Ev N} (hne : e' ≠ e) (h : E.point e' = E.point e) :
    K.IsDoublePoint (e.1, E.time e) :=
  isDoublePoint_of_shadow_eq_of_not_congr h.symm (E.not_congr_of_ne hne)

/-- An event is a double point exactly if another event has its point. -/
lemma isDoublePoint_iff (e : Ev N) :
    K.IsDoublePoint (e.1, E.time e) ↔ ∃ e', e' ≠ e ∧ E.point e' = E.point e := by
  refine ⟨?_, fun ⟨e', hne, h⟩ => E.isDoublePoint_of_point_eq hne h⟩
  rintro ⟨⟨j, u⟩, -, hne, hs⟩
  have hd : K.IsDoublePoint (j, u) := isDoublePoint_of_shadow_eq_of_not_congr hs fun ⟨hij, z, hz⟩ =>
    hne ⟨hij.symm, -z, by simp only [Int.cast_neg] at hz ⊢; linarith⟩
  obtain ⟨e', rfl, z, rfl⟩ := E.exists_time j u (.inl hd)
  refine ⟨e', fun h => hne ?_, ?_⟩
  · subst h
    exact ⟨rfl, -z, by simp⟩
  · show K.shadow e'.1 (E.time e') = K.shadow e.1 (E.time e)
    rw [← hs, K.shadow_add_int]

/-- The parameter of an event modulo one. -/
def fractEvent (e : Ev N) : Fin K.numComponents × ℝ := (e.1, Int.fract (E.time e))

lemma shadow_fractEvent (e : Ev N) :
    K.shadow (E.fractEvent e).1 (E.fractEvent e).2 = E.point e := by
  show K.shadow e.1 (Int.fract (E.time e)) = K.shadow e.1 (E.time e)
  conv_rhs => rw [← Int.fract_add_floor (E.time e)]
  rw [K.shadow_add_int]

lemma fractEvent_injective : Function.Injective E.fractEvent := fun e e' h =>
  E.time_inj e e' (congrArg Prod.fst h) <| (Int.fract_eq_fract.1 (congrArg Prod.snd h)).imp
    fun _ hz => eq_add_of_sub_eq' hz

/-- No point has three events. -/
lemma eq_or_eq_of_point_eq (hK : K.IsHeightGeneric) {e e' f : Ev N} (hne : e' ≠ e)
    (h : E.point e' = E.point e) (hf : E.point f = E.point e) : f = e ∨ f = e' := by
  have hI : ∀ g : Ev N, (E.fractEvent g).2 ∈ Ico (0 : ℝ) 1 := fun g =>
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rcases hK.isGeneric.double _ _ _ (hI e) (hI e') (hI f)
    (by rw [E.shadow_fractEvent, E.shadow_fractEvent, h])
    (by rw [E.shadow_fractEvent, E.shadow_fractEvent, hf]) with h' | h' | h'
  · exact absurd (E.fractEvent_injective h') hne.symm
  · exact .inl (E.fractEvent_injective h').symm
  · exact .inr (E.fractEvent_injective h').symm

/-- The two branches over a point have different heights. -/
lemma height_ne {e e' : Ev N} (hne : e' ≠ e) (h : E.point e' = E.point e) :
    K.curve e'.1 (E.time e') 2 ≠ K.curve e.1 (E.time e) 2 := by
  intro hz
  have hc : K.curve e'.1 (E.time e') = K.curve e.1 (E.time e) := by
    ext j
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
    · exact hz
  obtain ⟨h1, z, hz'⟩ := K.eq_imp _ _ _ _ hc
  exact E.not_congr_of_ne hne ⟨h1, z, hz'⟩

/-- Of two branches over one point exactly the higher one is over. -/
lemma over_eq (hK : K.IsHeightGeneric) {e e' : Ev N} (hne : e' ≠ e)
    (h : E.point e' = E.point e) :
    (E.over e = true ↔ K.curve e'.1 (E.time e') 2 < K.curve e.1 (E.time e) 2) ∧
      E.over e' = !E.over e := by
  classical
  have key : ∀ e e' : Ev N, e' ≠ e → E.point e' = E.point e →
      (E.over e = true ↔ K.curve e'.1 (E.time e') 2 < K.curve e.1 (E.time e) 2) := by
    intro e e' hne h
    simp only [over, decide_eq_true_iff]
    refine ⟨fun H => H e' hne h, fun H f hf hp => ?_⟩
    rcases E.eq_or_eq_of_point_eq hK hne h hp with rfl | rfl
    · exact absurd rfl hf
    · exact H
  have h1 := key e e' hne h
  have h2 := key e' e hne.symm h.symm
  have := E.height_ne hne h
  refine ⟨h1, ?_⟩
  rcases lt_or_gt_of_ne this with hlt | hlt
  · have : E.over e' ≠ true := fun h' => lt_asymm hlt (h2.1 h')
    simp [h1.2 hlt, this]
  · have : E.over e ≠ true := fun h' => lt_asymm hlt (h1.1 h')
    simp [h2.2 hlt, this]

variable {m : ℕ} {cr : Fin m → ℝ × ℝ}

/-- The shadow at the upper end of an edge. -/
lemma exists_upper (e : Ev N) :
    ∃ s, (s = E.time e ∨ s = E.next e) ∧ K.ordinate e.1 s = E.hi e ∧
      K.shadow e.1 s = E.point ((E.picture cr).upper e) ∧
      deriv (K.ordinate e.1) s =
        deriv (K.ordinate ((E.picture cr).upper e).1) (E.time ((E.picture cr).upper e)) ∧
      K.slopeAt e.1 s =
        K.slopeAt ((E.picture cr).upper e).1 (E.time ((E.picture cr).upper e)) := by
  cases hu : E.up e <;> simp only [Picture.upper, picture_up, hu, hi, if_true, if_false,
    Bool.false_eq_true]
  · exact ⟨_, .inl rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨z, hz⟩ := E.next_eq e
    exact ⟨_, .inr rfl, rfl, E.shadow_next e, by rw [hz, K.deriv_ordinate_add_int]; rfl,
      by rw [hz, slopeAt_add_int]; rfl⟩

/-- The shadow at the lower end of an edge. -/
lemma exists_lower (e : Ev N) :
    ∃ s, (s = E.time e ∨ s = E.next e) ∧ K.ordinate e.1 s = E.lo e ∧
      K.shadow e.1 s = E.point ((E.picture cr).lower e) ∧
      deriv (K.ordinate e.1) s =
        deriv (K.ordinate ((E.picture cr).lower e).1) (E.time ((E.picture cr).lower e)) ∧
      K.slopeAt e.1 s =
        K.slopeAt ((E.picture cr).lower e).1 (E.time ((E.picture cr).lower e)) := by
  cases hu : E.up e <;> simp only [Picture.lower, picture_up, hu, lo, if_true, if_false,
    Bool.false_eq_true]
  · obtain ⟨z, hz⟩ := E.next_eq e
    exact ⟨_, .inr rfl, rfl, E.shadow_next e, by rw [hz, K.deriv_ordinate_add_int]; rfl,
      by rw [hz, slopeAt_add_int]; rfl⟩
  · exact ⟨_, .inl rfl, rfl, rfl, rfl, rfl⟩

/-- A double point has a partner of another slope. -/
lemma slope_ne (hK : K.IsHeightGeneric) {p q : Ev N} (hne : q ≠ p)
    (h : E.point q = E.point p) :
    K.slopeAt q.1 (E.time q) ≠ K.slopeAt p.1 (E.time p) := by
  intro hs
  have hdp := E.isDoublePoint_of_point_eq hne h
  have hdq := E.isDoublePoint_of_point_eq hne.symm h.symm
  have h0p : deriv (K.ordinate p.1) (E.time p) ≠ 0 := fun h' => hK.not_double _ _ h' hdp
  have h0q : deriv (K.ordinate q.1) (E.time q) ≠ 0 := fun h' => hK.not_double _ _ h' hdq
  rw [slopeAt, slopeAt, div_eq_div_iff h0q h0p] at hs
  refine hK.isGeneric.transverse (E.fractEvent q) (E.fractEvent p)
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    (fun h' => hne (E.fractEvent_injective h'))
    (by rw [E.shadow_fractEvent, E.shadow_fractEvent, h]) ?_
  have e : ∀ g : Ev N, deriv (K.shadow g.1) (Int.fract (E.time g)) =
      (deriv (K.abscissa g.1) (E.time g), deriv (K.ordinate g.1) (E.time g)) := fun g => by
    rw [← K.deriv_shadow_eq]
    conv_rhs => rw [← Int.fract_add_floor (E.time g)]
    rw [K.deriv_shadow_add_int]
  show planeCross (deriv (K.shadow q.1) (Int.fract (E.time q)))
    (deriv (K.shadow p.1) (Int.fract (E.time p))) = 0
  rw [e, e, planeCross]
  linarith

variable (hK : K.IsHeightGeneric) (hinj : Function.Injective cr)
  (hcr : ∀ p, (∃ c, cr c = p) ↔ ∃ e, E.point e = p ∧ K.IsDoublePoint (e.1, E.time e))

include hK hinj hcr

omit hK hinj in
/-- The extrema carry no crossing. -/
lemma kind_eq_none_iff (e : Ev N) :
    (E.picture cr).kind e = none ↔ ¬ K.IsDoublePoint (e.1, E.time e) := by
  show (if h : ∃ c, cr c = E.point e then some (h.choose, E.over e) else none) = none ↔ _
  by_cases hc : ∃ c, cr c = E.point e
  · rw [dif_pos hc]
    obtain ⟨e', he', hd⟩ := (hcr _).1 hc
    refine iff_of_false (by simp) fun h => h ?_
    by_cases h' : e' = e
    · exact h' ▸ hd
    · exact E.isDoublePoint_of_point_eq h' he'
  · rw [dif_neg hc]
    exact iff_of_true rfl fun h => hc ((hcr _).2 ⟨e, rfl, h⟩)

omit hK hcr in
/-- The crossing of a passage is the one at its point. -/
lemma kind_eq {e : Ev N} {c : Fin m} (hc : cr c = E.point e) :
    (E.picture cr).kind e = some (c, E.over e) := by
  show (if h : ∃ c, cr c = E.point e then some (h.choose, E.over e) else none) = _
  have h : ∃ c, cr c = E.point e := ⟨c, hc⟩
  rw [dif_pos h, hinj (h.choose_spec.trans hc.symm)]

omit hK hinj hcr in
/-- A passage records the crossing at its point and whether it is over. -/
lemma point_of_kind {e : Ev N} {c : Fin m} {o : Bool}
    (h : (E.picture cr).kind e = some (c, o)) : cr c = E.point e ∧ o = E.over e := by
  change (if h : ∃ c, cr c = E.point e then some (h.choose, E.over e) else none) = _ at h
  split at h
  · next hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hc.choose_spec, h.2.symm⟩
  · cases h

omit hinj hcr in
/-- The strand from the lower left is the one of greater slope; it is over exactly if the crossing
says so. -/
lemma leftOver_eq {p q : Ev N} {c : Fin m} (hc : cr c = E.point p) (hne : q ≠ p)
    (h : E.point q = E.point p)
    (hs : K.slopeAt q.1 (E.time q) < K.slopeAt p.1 (E.time p)) :
    (E.picture cr).leftOver c = E.over p := by
  classical
  obtain ⟨-, hov⟩ := E.over_eq hK hne h
  show decide _ = _
  cases ho : E.over p
  · rw [ho] at hov
    refine decide_eq_false ?_
    rintro ⟨o, u, ho', hu', hoo, huu, hlt⟩
    rcases E.eq_or_eq_of_point_eq hK hne h (ho'.trans hc) with rfl | rfl
    · rw [ho] at hoo; cases hoo
    rcases E.eq_or_eq_of_point_eq hK hne h (hu'.trans hc) with rfl | rfl
    · exact lt_asymm hs hlt
    · exact lt_irrefl _ hlt
  · rw [ho] at hov
    exact decide_eq_true ⟨p, q, hc.symm, h.trans hc.symm, ho, by rw [hov]; rfl, hs⟩

/-- The events of a link in general position are swept. -/
theorem exists_steps :
    ∃ w, Steps (E.picture cr) w [] Finset.univ Finset.univ := by
  -- the passages of a crossing, the one from the lower left first
  have h0 (c : Fin m) : ∃ p : Ev N × Ev N, cr c = E.point p.1 ∧ p.2 ≠ p.1 ∧
      E.point p.2 = E.point p.1 ∧
        K.slopeAt p.2.1 (E.time p.2) < K.slopeAt p.1.1 (E.time p.1) := by
    obtain ⟨e, he, hd⟩ := (hcr _).1 ⟨c, rfl⟩
    obtain ⟨e', hne, h⟩ := (E.isDoublePoint_iff e).1 hd
    rcases lt_or_gt_of_ne (E.slope_ne hK hne h) with hs | hs
    · exact ⟨(e, e'), he.symm, hne, h, hs⟩
    · exact ⟨(e', e), he.symm.trans h.symm, hne.symm, h.symm, hs⟩
  choose p hp hne hpt hs using h0
  have hlo (c) : (E.picture cr).leftOver c = E.over (p c).1 :=
    E.leftOver_eq hK (hp c) (hne c) (hpt c) (hs c)
  have hreg {e e' : Ev N} (hne : e' ≠ e) (h : E.point e' = E.point e) :
      deriv (K.ordinate e.1) (E.time e) ≠ 0 := fun h0 =>
    hK.not_double _ _ h0 (E.isDoublePoint_of_point_eq hne h)
  refine E.contour.exists_steps (l := fun c => (p c).1) (r := fun c => (p c).2) rfl
    (fun c => (hne c).symm) (fun c => by rw [hlo, E.kind_eq hinj (hp c)]) (fun c => ?_)
    (fun c => (hpt c).symm) (fun e e' hee h => ?_) (fun e c o h => ?_) (fun e h => ?_)
    (fun c a b ha hb => ?_) (fun c a b ha hb => ?_) fun e h => ?_
  · rw [hlo, E.kind_eq hinj ((hp c).trans (hpt c).symm), (E.over_eq hK (hne c) (hpt c)).2]
  · obtain ⟨c, hc⟩ := (hcr _).2 ⟨e, rfl, E.isDoublePoint_of_point_eq hee.symm h.symm⟩
    have h1 := E.eq_or_eq_of_point_eq hK (hne c) (hpt c) (hc.symm.trans (hp c))
    have h2 := E.eq_or_eq_of_point_eq hK (hne c) (hpt c) (h.symm.trans (hc.symm.trans (hp c)))
    exact ⟨c, by grind⟩
  · exact E.eq_or_eq_of_point_eq hK (hne c) (hpt c) ((E.point_of_kind h).1.symm.trans (hp c))
  · rw [Ne, E.kind_eq_none_iff hcr, not_not] at h
    exact (E.up_double hK h).2.symm.trans (congrArg E.up (predEv_succEv e))
  · obtain ⟨s, h1, h2, h3, h4, h5⟩ := E.exists_upper (cr := cr) a
    obtain ⟨u, h1', h2', h3', h4', h5'⟩ := E.exists_upper (cr := cr) b
    rw [ha] at h3 h4 h5
    rw [hb] at h3' h4' h5'
    exact E.left_of_slope_lt_below h1 h1' h2 h2' (h4 ▸ hreg (hne c) (hpt c))
      (h4' ▸ hreg (hne c).symm (hpt c).symm) (h3.trans ((hpt c).symm.trans h3'.symm))
      (by rw [h5, h5']; exact hs c)
  · obtain ⟨s, h1, h2, h3, h4, h5⟩ := E.exists_lower (cr := cr) a
    obtain ⟨u, h1', h2', h3', h4', h5'⟩ := E.exists_lower (cr := cr) b
    rw [ha] at h3 h4 h5
    rw [hb] at h3' h4' h5'
    exact E.left_of_slope_lt_above h1' h1 h2' h2 (h4' ▸ hreg (hne c).symm (hpt c).symm)
      (h4 ▸ hreg (hne c) (hpt c)) (h3'.trans ((hpt c).trans h3.symm))
      (by rw [h5, h5']; exact hs c)
  · have hy := (E.isEvent (succEv e)).resolve_left ((E.kind_eq_none_iff hcr _).1 h)
    obtain ⟨hup, hpred⟩ := E.up_critical hK hy
    obtain ⟨h1, h2⟩ := E.left_at_critical hK hy
    rw [predEv_succEv] at hpred h1 h2
    have hx : deriv (K.abscissa (succEv e).1) (E.time (succEv e)) ≠ 0 := fun hx =>
      hK.isGeneric.immersed _ _ (by rw [K.deriv_shadow_eq, hx, hy]; rfl)
    refine ⟨by rw [show E.contour.up e = _ from hpred, Bool.not_not]; rfl, ?_⟩
    rcases lt_or_gt_of_ne hx with h | h
    · exact .inr ⟨h2 h, if_neg h.not_gt⟩
    · exact .inl ⟨h1 h, (if_pos h).trans (if_congr hup.symm rfl rfl)⟩

end HeightEvents

end Link

end Canon

end
