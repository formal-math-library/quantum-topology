import Canon.Lemmas.HigherFusion.Ribbon.EndedSimplex
import Canon.Lemmas.HigherFusion.Ribbon.EndsClass
import Canon.Lemmas.Tangle.FramedStacking

/-!
# Long tangles

A framed tangle in the unit box whose arcs leave the faces in straight vertical segments continues
by vertical lines to the heights between `-1` and `2`.  The long curves and their framing are a
family in the box that does not depend on the parameter, presented by the tangle.

## Main definitions

* `HigherFusion.Ribbon.longArc`: an arc with its end segments continued.

## Main results

* `HigherFusion.Ribbon.IsCurveSystem.exists_field`: fields given along moving curves.
* `HigherFusion.Ribbon.exists_isRawFamily_long`: the long tangle as a family in the box.
-/

open Set Filter Topology Function HigherBord
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

/-- Values along moving curves that agree where the curves meet are those of a continuous
function on their points. -/
theorem IsCurveSystem.exists_field {l N : ℕ} {k : Fin 3 → ℕ} {I : ∀ i, IntSimplex (k i) l}
    {γ : Fin N → ℝ × (Fin (l + 1) → ℝ) → Fin 3 → ℝ} (hγ : IsCurveSystem I γ)
    {Y : Type*} [TopologicalSpace Y] [Nonempty Y] (η : Fin N → ℝ × ExtSimplex l → Y)
    (hη : ∀ j, Continuous (η j))
    (heq : ∀ j j' p p', (curvePoint (γ j) p).2 ∈ boxFamily I →
      curvePoint (γ j) p = curvePoint (γ j') p' → η j p = η j' p') :
    ∃ f : Total 0 3 l → Y, ContinuousOn f (curveSet I γ) ∧
      ∀ j p, (curvePoint (γ j) p).2 ∈ boxFamily I → f (curvePoint (γ j) p) = η j p := by
  classical
  let f : Total 0 3 l → Y := fun x =>
    if h : ∃ j p, curvePoint (γ j) p = x then η h.choose h.choose_spec.choose
    else Classical.arbitrary Y
  have hf : ∀ j p, (curvePoint (γ j) p).2 ∈ boxFamily I → f (curvePoint (γ j) p) = η j p := by
    intro j p hp
    have h : ∃ j' p', curvePoint (γ j') p' = curvePoint (γ j) p := ⟨j, p, rfl⟩
    simp only [f, dif_pos h]
    exact (heq _ _ p _ hp h.choose_spec.choose_spec.symm).symm
  exact ⟨f, hγ.continuousOn_of_comp fun j => (hη j).continuousOn.congr fun p hp => hf j p hp, hf⟩

section Long

variable {a c : ℕ}

/-- An arc with its end segments continued. -/
def longArc (T : TangleB a c) (i : Fin a) (t : ℝ) : ℝ × ℝ × ℝ :=
  if t ≤ 0 then T.arc i 0 + t • deriv (T.arc i) 0
  else if t ≤ 1 then T.arc i t else T.arc i 1 + (t - 1) • deriv (T.arc i) 1

/-- The curves of a long tangle. -/
def longCurve (T : TangleB a c) : Fin (a + c) → ℝ → ℝ × ℝ × ℝ :=
  Fin.append (longArc T) T.circle

/-- On the interval the long arc is the arc. -/
theorem longArc_of_mem (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    longArc T i t = T.arc i t := by
  rw [longArc]
  split_ifs with h h'
  · obtain rfl : t = 0 := le_antisymm h ht.1
    simp
  · rfl
  · exact absurd ht.2 h'

variable {T : TangleB a c} (hs : T.HasStraightEnds)
include hs

/-- Near every parameter the long arc is a segment or the arc. -/
theorem eventually_longArc (i : Fin a) (t₀ : ℝ) :
    (t₀ ≤ 0 ∧ longArc T i =ᶠ[𝓝 t₀] fun t => T.arc i 0 + t • deriv (T.arc i) 0) ∨
    (t₀ ∈ Ioo (0 : ℝ) 1 ∧ longArc T i =ᶠ[𝓝 t₀] T.arc i) ∨
    (1 ≤ t₀ ∧ longArc T i =ᶠ[𝓝 t₀] fun t => T.arc i 1 + (t - 1) • deriv (T.arc i) 1) := by
  obtain ⟨⟨ε, hε, hc⟩, -⟩ := hs i
  rcases le_or_gt t₀ 0 with h | h
  · refine .inl ⟨h, ?_⟩
    filter_upwards [Iio_mem_nhds (show t₀ < min ε 1 by linarith [lt_min hε one_pos])] with t ht
    rw [longArc]
    split_ifs with h1 h2
    · rfl
    · exact (hc t (by rw [abs_of_pos (not_le.1 h1)]; exact lt_of_lt_of_le ht (min_le_left _ _))).1
    · exact absurd (lt_of_lt_of_le ht (min_le_right _ _)).le h2
  rcases lt_or_ge t₀ 1 with h' | h'
  · refine .inr (.inl ⟨⟨h, h'⟩, ?_⟩)
    filter_upwards [Ioo_mem_nhds h h'] with t ht
    exact longArc_of_mem T i (Ioo_subset_Icc_self ht)
  · refine .inr (.inr ⟨h', ?_⟩)
    filter_upwards [Ioi_mem_nhds (show max (1 - ε) 0 < t₀ from
      lt_of_lt_of_le (max_lt (by linarith) one_pos) h')] with t ht
    have h0 : 0 < t := lt_of_le_of_lt (le_max_right _ _) ht
    rw [longArc, if_neg (not_le.2 h0)]
    split_ifs with h1
    · have he := (hc (t - 1) (abs_lt.2 ⟨by linarith [lt_of_le_of_lt (le_max_left (1 - ε) 0) ht],
        by linarith⟩)).2
      rwa [show 1 + (t - 1) = t by ring] at he
    · rfl

/-- Long arcs are smooth. -/
theorem contDiff_longArc (i : Fin a) : ContDiff ℝ ∞ (longArc T i) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  rcases eventually_longArc hs i t₀ with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact ((contDiff_const.add
      (contDiff_id.smul contDiff_const)).contDiffAt).congr_of_eventuallyEq h
  · exact (T.arc_contDiff i).contDiffAt.congr_of_eventuallyEq h
  · exact ((contDiff_const.add
      ((contDiff_id.sub contDiff_const).smul contDiff_const)).contDiffAt).congr_of_eventuallyEq h

/-- Below the interval the velocity is that of the start, above it that of the end. -/
theorem deriv_longArc (i : Fin a) (t : ℝ) :
    (t ≤ 0 → deriv (longArc T i) t = deriv (T.arc i) 0) ∧
      (t ∈ Icc (0 : ℝ) 1 → deriv (longArc T i) t = deriv (T.arc i) t) ∧
      (1 ≤ t → deriv (longArc T i) t = deriv (T.arc i) 1) := by
  have hseg : ∀ (p d : ℝ × ℝ × ℝ) (s : ℝ), deriv (fun u : ℝ => p + (u - s) • d) t = d := by
    intro p d s
    simpa using ((((hasDerivAt_id t).sub_const s).smul_const d).const_add p).deriv
  rcases eventually_longArc hs i t with ⟨ht, h⟩ | ⟨ht, h⟩ | ⟨ht, h⟩
  · have e : deriv (longArc T i) t = deriv (T.arc i) 0 :=
      h.deriv_eq.trans (by simpa using hseg (T.arc i 0) (deriv (T.arc i) 0) 0)
    refine ⟨fun _ => e, fun h1 => ?_, fun h1 => absurd h1 (by linarith)⟩
    rw [e, le_antisymm ht h1.1]
  · exact ⟨fun h1 => absurd h1 (not_le.2 ht.1), fun _ => h.deriv_eq,
      fun h1 => absurd h1 (not_le.2 ht.2)⟩
  · have e : deriv (longArc T i) t = deriv (T.arc i) 1 := h.deriv_eq.trans (hseg _ _ 1)
    refine ⟨fun h1 => absurd h1 (by linarith), fun h1 => ?_, fun _ => e⟩
    rw [e, le_antisymm h1.2 ht]

variable (hh : T.height = 1) (hv : T.HasVerticalEnds)
include hh hv

/-- Outside the interval a long arc runs on the vertical line through its end point, outside the
box on the side of that end point, with a speed that leads away from it. -/
theorem longArc_outside (i : Fin a) {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    ∃ b : Bool, (b = false ↔ t < 0) ∧ (longArc T i t).1 = (T.endPoint (i, b)).1 ∧
      (longArc T i t).2.1 = 0 ∧
      (((T.endPoint (i, b)).2.2 = 0 ∧ (longArc T i t).2.2 < 0) ∨
        ((T.endPoint (i, b)).2.2 = 1 ∧ 1 < (longArc T i t).2.2)) := by
  obtain ⟨d00, d01, d10, d11⟩ := hs.deriv_snd_snd i
  obtain ⟨⟨v0, v0'⟩, v1, v1'⟩ := hv.deriv_ends i
  obtain ⟨-, -, y0, z0⟩ := T.arc_zero_mem i
  obtain ⟨-, -, y1, z1⟩ := T.arc_one_mem i
  rw [hh] at z0 z1 d01 d11
  rcases not_and_or.1 ht with h | h
  · rw [not_le] at h
    refine ⟨false, by simp [h], ?_⟩
    rw [longArc, if_pos h.le]
    refine ⟨by simp [TangleB.endPoint, v0], by simp [v0', y0], ?_⟩
    rcases z0 with z | z
    · exact .inl ⟨z, by simpa [z] using mul_neg_of_neg_of_pos h (d00 z)⟩
    · exact .inr ⟨z, by simpa [z] using mul_pos_of_neg_of_neg h (d01 z)⟩
  · rw [not_le] at h
    refine ⟨true, by simp [(zero_le_one.trans h.le)], ?_⟩
    rw [longArc, if_neg (by linarith), if_neg (not_le.2 h)]
    refine ⟨by simp [TangleB.endPoint, v1], by simp [v1', y1], ?_⟩
    rcases z1 with z | z
    · exact .inl ⟨z, by simpa [z] using mul_neg_of_pos_of_neg (sub_pos.2 h) (d10 z)⟩
    · exact .inr ⟨z, by simpa [z] using mul_pos (sub_pos.2 h) (d11 z)⟩

/-- The height of a long arc is in the box exactly on the interval. -/
theorem height_longArc_mem (i : Fin a) (t : ℝ) :
    (longArc T i t).2.2 ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra ht
    obtain ⟨b, -, -, -, ⟨-, hz⟩ | ⟨-, hz⟩⟩ := longArc_outside hs hh hv i ht
    exacts [absurd h.1 (not_le.2 hz), absurd h.2 (not_le.2 hz)]
  · rw [longArc_of_mem T i h]
    rcases h.1.eq_or_lt with rfl | h0
    · obtain ⟨-, -, -, hz⟩ := T.arc_zero_mem i
      rcases hz with hz | hz <;> simp [hz, hh]
    rcases h.2.eq_or_lt with rfl | h1
    · obtain ⟨-, -, -, hz⟩ := T.arc_one_mem i
      rcases hz with hz | hz <;> simp [hz, hh]
    · obtain ⟨-, -, -, -, ha, hb⟩ := T.arc_mem_openBox i t ⟨h0, h1⟩
      exact ⟨ha.le, hh ▸ hb.le⟩

/-- Long arcs are injective and meet each other nowhere. -/
theorem longArc_injective {i i' : Fin a} {t t' : ℝ} (e : longArc T i t = longArc T i' t') :
    i = i' ∧ t = t' := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have ht' := (height_longArc_mem hs hh hv i' t').1
      (e ▸ (height_longArc_mem hs hh hv i t).2 ht)
    rw [longArc_of_mem T i ht, longArc_of_mem T i' ht'] at e
    exact T.arc_injective i i' t ht t' ht' e
  have ht' : t' ∉ Icc (0 : ℝ) 1 := fun h => ht
    ((height_longArc_mem hs hh hv i t).1 (e.symm ▸ (height_longArc_mem hs hh hv i' t').2 h))
  obtain ⟨b, hb, hx, -, hz⟩ := longArc_outside hs hh hv i ht
  obtain ⟨b', hb', hx', -, hz'⟩ := longArc_outside hs hh hv i' ht'
  have hzz : (T.endPoint (i, b)).2.2 = (T.endPoint (i', b')).2.2 := by
    rw [e] at hz
    rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hz' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h1, h3]
    · linarith
    · linarith
    · rw [h1, h3]
  have hee : T.endPoint (i, b) = T.endPoint (i', b') := by
    refine Prod.ext (hx.symm.trans (e ▸ hx')) (Prod.ext ?_ hzz)
    rw [(T.endPoint_mem_endLines _).2.2.1, (T.endPoint_mem_endLines _).2.2.1]
  obtain ⟨rfl, hbb⟩ := T.arc_injective i i' _ (by cases b <;> simp) _ (by cases b' <;> simp) hee
  refine ⟨rfl, ?_⟩
  obtain ⟨d00, d01, d10, d11⟩ := hs.deriv_snd_snd i
  obtain ⟨-, -, -, z0⟩ := T.arc_zero_mem i
  obtain ⟨-, -, -, z1⟩ := T.arc_one_mem i
  rcases not_and_or.1 ht with h | h <;> rcases not_and_or.1 ht' with h' | h' <;>
    rw [not_le] at h h'
  · have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp [longArc, h.le, h'.le] at e3
    refine e3.resolve_right ?_
    rcases z0 with z | z
    exacts [(d00 z).ne', (d01 z).ne]
  · obtain rfl := hb.2 h
    exact absurd (hb'.1 (by cases b' <;> simp_all)) (by linarith)
  · obtain rfl := hb'.2 h'
    exact absurd (hb.1 (by cases b <;> simp_all)) (by linarith)
  · have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    simp [longArc, not_le.2 h, not_le.2 h', not_le.2 (zero_lt_one.trans h),
      not_le.2 (zero_lt_one.trans h')] at e3
    refine e3.resolve_right ?_
    rcases z1 with z | z
    exacts [(d10 z).ne, (d11 z).ne']

/-- Where two long curves meet they are translates of each other. -/
theorem longCurve_eq {j j' : Fin (a + c)} {t t' : ℝ} (e : longCurve T j t = longCurve T j' t') :
    j = j' ∧ ((∃ i, j = Fin.castAdd c i ∧ t = t') ∨
      ∃ (k : Fin c) (n : ℤ), j = Fin.natAdd a k ∧ t' = t + n) := by
  have hne : ∀ i k s s', longArc T i s ≠ T.circle k s' := by
    intro i k s s' h
    obtain ⟨-, -, -, -, h5, h6⟩ := T.circle_mem_openBox k s'
    have hm := (height_longArc_mem hs hh hv i s).1
      (by rw [h]; exact ⟨h5.le, hh ▸ h6.le⟩)
    exact T.arc_ne_circle i k s hm s' (by rwa [longArc_of_mem T i hm] at h)
  induction j using Fin.addCases with
  | left i =>
    induction j' using Fin.addCases with
    | left i' =>
      simp only [longCurve, Fin.append_left] at e
      obtain ⟨rfl, rfl⟩ := longArc_injective hs hh hv e
      exact ⟨rfl, .inl ⟨i, rfl, rfl⟩⟩
    | right k' =>
      simp only [longCurve, Fin.append_left, Fin.append_right] at e
      exact absurd e (hne i k' t t')
  | right k =>
    induction j' using Fin.addCases with
    | left i' =>
      simp only [longCurve, Fin.append_left, Fin.append_right] at e
      exact absurd e.symm (hne i' k t' t)
    | right k' =>
      simp only [longCurve, Fin.append_right] at e
      obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp e
      exact ⟨rfl, .inr ⟨k, -n, rfl, by push_cast; linarith⟩⟩

end Long

/-- The curves of a long tangle as moving curves. -/
def longMoving {a c : ℕ} (T : TangleB a c) (j : Fin (a + c)) (p : ℝ × (Fin 2 → ℝ)) :
    Fin 3 → ℝ :=
  (toBox.symm (longCurve T j p.1)).ofLp

/-- The velocities and framing of a long tangle read on its curves. -/
def longFrame {a c : ℕ} (T : FramedTangleB a c) : Fin (a + c) → ℝ → ℝ × ℝ × ℝ :=
  Fin.append (fun i t => T.arcFrame i (max 0 (min 1 t))) T.circleFrame

section System

variable {a c : ℕ} {T : TangleB a c} (hs : T.HasStraightEnds) (hv : T.HasVerticalEnds)
  (hh : T.height = 1) (hw : T.width = 1)

include hs in
/-- The long curves are smooth. -/
theorem contDiff_longCurve (j : Fin (a + c)) : ContDiff ℝ ∞ (longCurve T j) := by
  induction j using Fin.addCases with
  | left i => simpa [longCurve] using contDiff_longArc hs i
  | right k => simpa [longCurve] using T.circle_contDiff k

include hs in
/-- Their velocities vanish nowhere. -/
theorem deriv_longCurve_ne (j : Fin (a + c)) (t : ℝ) : deriv (longCurve T j) t ≠ 0 := by
  induction j using Fin.addCases with
  | left i =>
    simp only [longCurve, Fin.append_left]
    obtain ⟨hl, hm, hr⟩ := deriv_longArc hs i t
    rcases le_or_gt t 0 with h | h
    · exact hl h ▸ T.arc_deriv_ne_zero i 0 (by simp)
    rcases le_or_gt 1 t with h' | h'
    · exact hr h' ▸ T.arc_deriv_ne_zero i 1 (by simp)
    · exact hm ⟨h.le, h'.le⟩ ▸ T.arc_deriv_ne_zero i t ⟨h.le, h'.le⟩
  | right k => simpa [longCurve] using T.circle_deriv_ne_zero k t

include hs in
/-- The velocity of a moving curve of a long tangle. -/
theorem curveVelocity_longMoving (j : Fin (a + c)) (p : ℝ × ExtSimplex 1) :
    curveVelocity (longMoving T j) p = (toBox.symm (deriv (longCurve T j) p.1)).ofLp := by
  have h := (((EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap.comp
      (toBox.symm : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanThree)).hasFDerivAt.comp_hasDerivAt p.1
    ((contDiff_longCurve hs j).differentiable (by simp) p.1).hasDerivAt).hasFDerivAt.comp
      (p.1, p.2.1) (hasFDerivAt_fst (𝕜 := ℝ) (p := (p.1, p.2.1)))
  rw [curveVelocity, show fderiv ℝ (longMoving T j) (p.1, p.2.1) = _ from h.fderiv]
  simp
  rfl

include hs hv hh hw

/-- The long curves are inside the strip. -/
theorem longCurve_inside (j : Fin (a + c)) (t : ℝ) :
    (longCurve T j t).1 ∈ Ioo (0 : ℝ) 1 ∧ (longCurve T j t).2.1 ∈ Ioo (-1 : ℝ) 1 := by
  induction j using Fin.addCases with
  | left i =>
    simp only [longCurve, Fin.append_left]
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · rw [longArc_of_mem T i ht]
      rcases ht.1.eq_or_lt with rfl | h0
      · obtain ⟨x0, x1, y, -⟩ := T.arc_zero_mem i
        exact ⟨⟨x0, hw ▸ x1⟩, by simp [y]⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · obtain ⟨x0, x1, y, -⟩ := T.arc_one_mem i
        exact ⟨⟨x0, hw ▸ x1⟩, by simp [y]⟩
      · obtain ⟨x0, x1, y0, y1, -⟩ := T.arc_mem_openBox i t ⟨h0, h1⟩
        exact ⟨⟨x0, hw ▸ x1⟩, y0, y1⟩
    · obtain ⟨b, -, hx, hy, -⟩ := longArc_outside hs hh hv i ht
      obtain ⟨x0, x1, -⟩ := T.endPoint_mem_endLines (i, b)
      exact ⟨⟨hx ▸ x0, by rw [hx, ← hw]; exact x1⟩, by simp [hy]⟩
  | right k =>
    simp only [longCurve, Fin.append_right]
    obtain ⟨x0, x1, y0, y1, -⟩ := T.circle_mem_openBox k t
    exact ⟨⟨x0, hw ▸ x1⟩, y0, y1⟩

omit hv hw in
/-- At heights outside the open interval the long curves move vertically. -/
theorem deriv_longCurve_height (j : Fin (a + c)) {t : ℝ}
    (ht : (longCurve T j t).2.2 ∉ Ioo (0 : ℝ) 1) : (deriv (longCurve T j) t).2.2 ≠ 0 := by
  induction j using Fin.addCases with
  | left i =>
    simp only [longCurve, Fin.append_left] at ht ⊢
    obtain ⟨d00, d01, d10, d11⟩ := hs.deriv_snd_snd i
    obtain ⟨-, -, -, z0⟩ := T.arc_zero_mem i
    obtain ⟨-, -, -, z1⟩ := T.arc_one_mem i
    obtain ⟨hl, -, hr⟩ := deriv_longArc hs i t
    rcases le_or_gt t 0 with h | h
    · rw [hl h]
      rcases z0 with z | z
      exacts [(d00 z).ne', (d01 z).ne]
    rcases le_or_gt 1 t with h' | h'
    · rw [hr h']
      rcases z1 with z | z
      exacts [(d10 z).ne, (d11 z).ne']
    · obtain ⟨-, -, -, -, ha, hb⟩ := T.arc_mem_openBox i t ⟨h, h'⟩
      rw [longArc_of_mem T i ⟨h.le, h'.le⟩] at ht
      exact absurd ⟨ha, hh ▸ hb⟩ ht
  | right k =>
    simp only [longCurve, Fin.append_right] at ht
    obtain ⟨-, -, -, -, ha, hb⟩ := T.circle_mem_openBox k t
    exact absurd ⟨ha, hh ▸ hb⟩ ht

/-- **The long curves are a curve system in the standard boxes.** -/
theorem isCurveSystem_longMoving : IsCurveSystem (constGrid endedGrid 1) (longMoving T) where
  smooth j := ((EuclideanSpace.equiv (Fin 3) ℝ).contDiff.comp
    (toBox.symm.contDiff.comp ((contDiff_longCurve hs j).comp contDiff_fst)))
  velocity_ne j p _ h := by
    rw [curveVelocity_longMoving hs] at h
    exact deriv_longCurve_ne hs j p.1 (toBox.symm.injective
      (by rw [map_zero]; exact PiLp.ext (congrFun h)))
  unique j j' t t' s _ e := by
    have e' : longCurve T j t = longCurve T j' t' :=
      toBox.symm.injective (PiLp.ext (congrFun e))
    obtain ⟨rfl, ⟨i, -, rfl⟩ | ⟨k, n, rfl, rfl⟩⟩ := longCurve_eq hs hh hv e'
    · exact ⟨rfl, fun u x => by simp [longMoving]⟩
    · refine ⟨rfl, fun u x => ?_⟩
      have h : T.circle k (u + n) = T.circle k u := by
        simpa using (T.circle_periodic k).int_mul n u
      simp [longMoving, longCurve, h]
  proper j K hK hKc := by
    induction j using Fin.addCases with
    | left i =>
      obtain ⟨C, hC⟩ :=
        (hKc.image ((continuous_apply 2).comp continuous_fst)).isBounded.exists_norm_le
      obtain ⟨d00, d01, d10, d11⟩ := hs.deriv_snd_snd i
      set d₀ := (deriv (T.arc i) 0).2.2
      set d₁ := (deriv (T.arc i) 1).2.2
      have hd₀ : d₀ ≠ 0 := by
        rcases (T.arc_zero_mem i).2.2.2 with z | z
        exacts [(d00 z).ne', (d01 z).ne]
      have hd₁ : d₁ ≠ 0 := by
        rcases (T.arc_one_mem i).2.2.2 with z | z
        exacts [(d10 z).ne, (d11 z).ne']
      refine ⟨1 + (|C| + 1) / |d₀| + (|C| + 1) / |d₁|, fun t s ht => ⟨t, ?_, rfl⟩⟩
      have hC' := hC _ ⟨_, ht, rfl⟩
      simp only [longMoving, longCurve, Fin.append_left, Function.comp_apply,
        Real.norm_eq_abs] at hC'
      change |(longArc T i t).2.2| ≤ C at hC'
      have p₀ : 0 ≤ (|C| + 1) / |d₀| := by positivity
      have p₁ : 0 ≤ (|C| + 1) / |d₁| := by positivity
      have key : ∀ z r : ℝ, ∀ d ≠ (0 : ℝ), |z + r * d| ≤ C → z ∈ Icc (0 : ℝ) 1 →
          |r| ≤ (|C| + 1) / |d| := by
        intro z r d hd h hz
        rw [le_div_iff₀ (abs_pos.2 hd), ← abs_mul]
        have := abs_sub_abs_le_abs_sub (r * d) (-z)
        rw [sub_neg_eq_add, abs_neg, add_comm] at this
        linarith [le_abs_self C, show |z| ≤ 1 from abs_le.2 ⟨by linarith [hz.1], hz.2⟩]
      rcases le_or_gt t 0 with h | h
      · rw [longArc, if_pos h] at hC'
        have := key (T.arc i 0).2.2 t d₀ hd₀ (by simpa [d₀] using hC') (by
          rcases (T.arc_zero_mem i).2.2.2 with z | z <;> simp [z, hh])
        linarith
      rcases le_or_gt t 1 with h' | h'
      · rw [abs_of_pos h]
        linarith
      · rw [longArc, if_neg (not_le.2 h), if_neg (not_le.2 h')] at hC'
        have := key (T.arc i 1).2.2 (t - 1) d₁ hd₁ (by simpa [d₁] using hC') (by
          rcases (T.arc_one_mem i).2.2.2 with z | z <;> simp [z, hh])
        rw [abs_of_pos h]
        linarith [le_abs_self (t - 1)]
    | right k =>
      refine ⟨1, fun t s _ => ⟨Int.fract t, ?_, ?_⟩⟩
      · rw [abs_of_nonneg (Int.fract_nonneg t)]
        exact (Int.fract_lt_one t).le
      · have h : T.circle k (Int.fract t) = T.circle k t := by
          rw [Int.fract]
          simpa using (T.circle_periodic k).sub_int_mul_eq (x := t) ⌊t⌋
        simp [longMoving, longCurve, h]
  avoid i hi m j p hp := by
    obtain ⟨hx, hy⟩ := longCurve_inside hs hv hh hw j p.1
    rintro ⟨h1, h2⟩
    rw [constGrid_a] at h1
    rw [constGrid_b] at h2
    obtain rfl | rfl | rfl := (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i
    · fin_cases m <;> simp [endedGrid, curvePoint, longMoving, toBox] at h1 h2 <;>
        linarith [hx.1, hx.2]
    · fin_cases m <;> simp [endedGrid, curvePoint, longMoving, toBox] at h1 h2 <;>
        linarith [hy.1, hy.2]
    · exact absurd rfl hi
  cut m j p _ h1 h2 := by
    rw [constGrid_a] at h1
    rw [constGrid_b] at h2
    rw [curveVelocity_longMoving hs]
    refine deriv_longCurve_height hs hh j (t := p.1) ?_
    rintro ⟨h, h'⟩
    fin_cases m <;> simp [endedGrid, curvePoint, longMoving, toBox] at h1 h2 <;> linarith

end System

variable {a c : ℕ} {T : FramedTangleB a c}

/-- **Long tangles.**  A framed tangle in the unit box with straight vertical ends is presented by
a family in the box that does not depend on the parameter and consists of its long curves, with
their unit velocities and their framing continued. -/
theorem exists_isRawFamily_long (hs : T.toTangleB.HasStraightEnds)
    (hv : T.toTangleB.HasVerticalEnds) (hw : T.width = 1) (hh : T.height = 1) :
    ∃ (M : Set (EuclideanThree × ℝ)) (v ν : EuclideanThree × ℝ → EuclideanThree),
      IsRawFamily M v ν ∧ IsStill M v ν ∧
      (∀ x u, (x, u) ∈ M ↔ height x ∈ Ioo (-1 : ℝ) 2 ∧
        ∃ j t, toBox x = longCurve T.toTangleB j t) ∧
      ∀ j t x u, toBox x = longCurve T.toTangleB j t → height x ∈ Ioo (-1 : ℝ) 2 →
        v (x, u) = ‖toBox.symm (deriv (longCurve T.toTangleB j) t)‖⁻¹ •
            toBox.symm (deriv (longCurve T.toTangleB j) t) ∧
          ν (x, u) = toBox.symm (longFrame T j t) := by
  set γ := longMoving T.toTangleB with hγdef
  have hγ := isCurveSystem_longMoving hs hv hh hw
  have hframe : ∀ j, Continuous (longFrame T j) := fun j => by
    induction j using Fin.addCases with
    | left i =>
      simp only [longFrame, Fin.append_left]
      exact (T.arcFrame_contDiff i).continuous.comp
        ((continuous_const (y := (0 : ℝ))).max
          ((continuous_const (y := (1 : ℝ))).min continuous_id))
    | right k => simpa [longFrame] using (T.circleFrame_contDiff k).continuous
  have hagree : ∀ j j' (p p' : ℝ × ExtSimplex 1),
      curvePoint (γ j) p = curvePoint (γ j') p' →
      deriv (longCurve T.toTangleB j) p.1 = deriv (longCurve T.toTangleB j') p'.1 ∧
        longFrame T j p.1 = longFrame T j' p'.1 := by
    intro j j' p p' e
    have e' : longCurve T.toTangleB j p.1 = longCurve T.toTangleB j' p'.1 :=
      toBox.symm.injective (PiLp.ext (congrFun (congrArg (fun z : Total 0 3 1 => z.2.1) e)))
    obtain ⟨rfl, ⟨i, -, h⟩ | ⟨k, n, rfl, h⟩⟩ := longCurve_eq hs hh hv e'
    · rw [h]
      exact ⟨rfl, rfl⟩
    · rw [h]
      have hd : Periodic (deriv (T.circle k)) 1 := fun t => by
        conv_rhs => rw [← funext (T.circle_periodic k)]
        exact (deriv_comp_add_const ..).symm
      constructor
      · simpa [longCurve] using ((hd.int_mul n) p.1).symm
      · simpa [longFrame] using (((T.circleFrame_periodic k).int_mul n) p.1).symm
  let w : Fin (a + c) → ℝ × ExtSimplex 1 → EuclideanThree := fun j p =>
    ‖toBox.symm (deriv (longCurve T.toTangleB j) p.1)‖⁻¹ •
      toBox.symm (deriv (longCurve T.toTangleB j) p.1)
  have hw' : ∀ j, Continuous (w j) := fun j => by
    have h : Continuous fun p : ℝ × ExtSimplex 1 =>
        toBox.symm (deriv (longCurve T.toTangleB j) p.1) :=
      toBox.symm.continuous.comp
        (((contDiff_longCurve hs j).continuous_deriv (by simp)).comp continuous_fst)
    exact (h.norm.inv₀ fun p e => deriv_longCurve_ne hs j p.1
      (toBox.symm.injective (by rw [map_zero]; exact norm_eq_zero.1 e))).smul h
  obtain ⟨fv, hfv, hfv'⟩ := hγ.exists_field w hw' fun j j' p p' _ e => by
    simp only [w, (hagree j j' p p' e).1]
  obtain ⟨fn, hfn, hfn'⟩ := hγ.exists_field
    (fun j p => toBox.symm (longFrame T j p.1))
    (fun j => toBox.symm.continuous.comp ((hframe j).comp continuous_fst))
    fun j j' p p' _ e => by simp only [(hagree j j' p p' e).2]
  set σ := hγ.toPBordSimplex with hσ
  have hM : chartFamily boxChart σ.M = boxPoint ⁻¹' σ.M := chartFamily_boxChart σ rfl
  have hmem : ∀ x u, (x, u) ∈ chartFamily boxChart σ.M ↔ height x ∈ Ioo (-1 : ℝ) 2 ∧
      ∃ j t, toBox x = longCurve T.toTangleB j t := by
    intro x u
    rw [hM]
    show (boxPoint (x, u)).2 ∈ boxFamily _ ∧ (∃ j t, _) ↔ _
    rw [mem_boxFamily_endedGrid]
    constructor
    · rintro ⟨⟨-, -, h⟩, j, t, e⟩
      exact ⟨h, j, t, toBox.symm.injective (by
        rw [toBox.symm_apply_apply]; exact PiLp.ext (congrFun e))⟩
    · rintro ⟨h, j, t, e⟩
      obtain ⟨hx, hy⟩ := longCurve_inside hs hv hh hw j t
      rw [← e] at hx hy
      refine ⟨⟨⟨by linarith [show 0 < (boxPoint (x, u)).2.1 0 from hx.1],
          by linarith [show (boxPoint (x, u)).2.1 0 < 1 from hx.2]⟩,
        ⟨by linarith [show -1 < (boxPoint (x, u)).2.1 1 from hy.1],
          by linarith [show (boxPoint (x, u)).2.1 1 < 1 from hy.2]⟩, h⟩,
        j, t, ?_⟩
      show x.ofLp = (toBox.symm (longCurve T.toTangleB j t)).ofLp
      rw [← e, toBox.symm_apply_apply]
  have hpt : ∀ j t x u, toBox x = longCurve T.toTangleB j t → height x ∈ Ioo (-1 : ℝ) 2 →
      boxPoint (x, u) = curvePoint (γ j) (t, intervalPoint u) ∧
        (curvePoint (γ j) (t, intervalPoint u)).2 ∈ boxFamily (constGrid endedGrid 1) := by
    intro j t x u e h
    have e1 : boxPoint (x, u) = curvePoint (γ j) (t, intervalPoint u) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show x.ofLp = (toBox.symm (longCurve T.toTangleB j t)).ofLp
      rw [← e, toBox.symm_apply_apply]
    refine ⟨e1, e1 ▸ ?_⟩
    have := (hmem x u).2 ⟨h, j, t, e⟩
    rw [hM] at this
    exact this.1
  have hval : ∀ j t x u, toBox x = longCurve T.toTangleB j t → height x ∈ Ioo (-1 : ℝ) 2 →
      fv (boxPoint (x, u)) = w j (t, intervalPoint u) ∧
        fn (boxPoint (x, u)) = toBox.symm (longFrame T j t) := fun j t x u e h => by
    obtain ⟨e1, hb⟩ := hpt j t x u e h
    rw [e1]
    exact ⟨hfv' _ _ hb, hfn' _ _ hb⟩
  refine ⟨chartFamily boxChart σ.M, fun y => fv (boxPoint y), fun y => fn (boxPoint y),
    ⟨isPathChart_boxChart.isCurveFamily (σ := σ) rfl,
      fun y hy => isPathChart_boxChart.inside (σ := σ) rfl hy,
      ⟨(hfv.comp continuous_boxPoint.continuousOn fun y hy => hy).mono hM.subset, fun y hy => ?_⟩,
      (hfn.comp continuous_boxPoint.continuousOn fun y hy => hy).mono hM.subset,
      fun y hy r => ?_⟩,
    ⟨fun x u u' => (hmem x u).trans (hmem x u').symm, fun x u u' hx => ?_, fun x u u' hx => ?_⟩,
    hmem, fun j t x u e h => hval j t x u e h⟩
  · obtain ⟨h, j, t, e⟩ := (hmem y.1 y.2).1 hy
    dsimp only
    rw [show fv (boxPoint y) = w j (t, intervalPoint y.2) from (hval j t y.1 y.2 e h).1]
    set d := deriv (longCurve T.toTangleB j) t with hd
    have hd0 : toBox.symm d ≠ 0 := fun h0 =>
      deriv_longCurve_ne hs j t (toBox.symm.injective (by rw [map_zero]; exact h0))
    refine ⟨smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hd0)) hd0, fun n G hG => ?_⟩
    rw [show ((‖toBox.symm d‖⁻¹ • toBox.symm d, 0) : EuclideanThree × ℝ) =
      ‖toBox.symm d‖⁻¹ • (toBox.symm d, 0) by simp, map_smul, smul_eq_zero]
    refine .inr ?_
    obtain ⟨hGc, -, U, hU, hyU, hMU⟩ := hG
    have hy' : y = (toBox.symm (longCurve T.toTangleB j t), y.2) :=
      Prod.ext (by rw [← e, toBox.symm_apply_apply]) rfl
    have hline : HasDerivAt (fun r => ((toBox.symm (longCurve T.toTangleB j r), y.2) :
        EuclideanThree × ℝ)) (toBox.symm d, 0) t :=
      (toBox.symm.hasFDerivAt.comp_hasDerivAt t
        ((contDiff_longCurve hs j).differentiable (by simp) t).hasDerivAt).prodMk
          (hasDerivAt_const t y.2)
    refine ((hGc.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq t hline
      hy').unique ((hasDerivAt_const t (0 : Fin n → ℝ)).congr_of_eventuallyEq ?_)
    have ho : IsOpen (U ∩ {z : EuclideanThree × ℝ | height z.1 ∈ Ioo (-1 : ℝ) 2}) :=
      hU.inter (isOpen_height _ isOpen_Ioo)
    filter_upwards [hline.continuousAt (ho.mem_nhds (by rw [← hy']; exact ⟨hyU, h⟩))] with r hr
    exact ((Set.ext_iff.1 hMU _).1 ⟨(hmem _ _).2 ⟨hr.2, j, r, toBox.apply_symm_apply _⟩, hr.1⟩).1
  · obtain ⟨h, j, t, e⟩ := (hmem y.1 y.2).1 hy
    obtain ⟨hv', hn'⟩ := hval j t y.1 y.2 e h
    intro he
    rw [show fv (boxPoint y) = _ from hv', show fn (boxPoint y) = _ from hn'] at he
    have he' : longFrame T j t =
        (r * ‖toBox.symm (deriv (longCurve T.toTangleB j) t)‖⁻¹) •
          deriv (longCurve T.toTangleB j) t := toBox.symm.injective (by
      rw [he, map_smul, smul_smul])
    induction j using Fin.addCases with
    | right k =>
      simp only [longFrame, longCurve, Fin.append_right] at he'
      exact T.circleFrame_not_tangent k t _ he'
    | left i =>
      simp only [longFrame, longCurve, Fin.append_left] at he'
      obtain ⟨hl, hm, hr⟩ := deriv_longArc hs i t
      rcases le_or_gt t 0 with h0 | h0
      · rw [max_eq_left ((min_le_right 1 t).trans h0), hl h0] at he'
        exact T.arcFrame_not_tangent i 0 (by simp) _ he'
      rcases le_or_gt 1 t with h1 | h1
      · rw [min_eq_left h1, max_eq_right zero_le_one, hr h1] at he'
        exact T.arcFrame_not_tangent i 1 (by simp) _ he'
      · rw [min_eq_right h1.le, max_eq_right h0.le, hm ⟨h0.le, h1.le⟩] at he'
        exact T.arcFrame_not_tangent i t ⟨h0.le, h1.le⟩ _ he'
  · obtain ⟨h, j, t, e⟩ := (hmem x u).1 hx
    exact (hval j t x u e h).1.trans (hval j t x u' e h).1.symm
  · obtain ⟨h, j, t, e⟩ := (hmem x u).1 hx
    exact (hval j t x u e h).2.trans (hval j t x u' e h).2.symm

end HigherFusion.Ribbon

end
