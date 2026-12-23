import Canon.Lemmas.FiniteTypeFoundations.QTangle.Invariance.Geometry.Places

/-!
# A component of a tangle at a node follows the row of its slab

Just before and just after the parameter at which a component of a tangle is on the level of a
node, the side of the level and the place are constant, and the row of the slab of the node leads
from the first end to the second.

## Main results

* `FiniteTypeFoundations.DrawnTangle.eventually_through`: the passage of a node.
-/

noncomputable section

namespace FiniteTypeFoundations.DrawnTangle

open Set Filter TangleB
open Autonomous.WordCat (Slab Gen)
open Kontsevich.CutWalk (slabRow piece)
open scoped Topology ContDiff

variable {a c : ℕ} {T : TangleB a c} {κ : Fin a ⊕ Fin c} {t ζ : ℝ}

/-- The side of the level `ζ` on which the point at a parameter is, `true` for above, and the
place of the point. -/
def sideEnd (T : TangleB a c) (κ : Fin a ⊕ Fin c) (ζ τ : ℝ) : Bool × ℕ :=
  (decide (ζ < (T.comp κ τ).2.2), place T κ τ)

theorem continuous_vert (T : TangleB a c) (κ : Fin a ⊕ Fin c) :
    Continuous fun τ => (deriv (T.comp κ) τ).2.2 := by
  have h := (contDiff_infty_iff_deriv.1 (T.contDiff_comp_height κ)).2.continuous
  simpa only [funext (T.deriv_comp_height κ)] using h

/-- The vertical velocity keeps its sign where it does not vanish. -/
theorem vert_neg_iff {S : Set ℝ} (hS : IsPreconnected S)
    (h : ∀ τ ∈ S, (deriv (T.comp κ) τ).2.2 ≠ 0) {σ σ' : ℝ} (hσ : σ ∈ S) (hσ' : σ' ∈ S) :
    (deriv (T.comp κ) σ).2.2 < 0 ↔ (deriv (T.comp κ) σ').2.2 < 0 := by
  have key : ∀ σ σ', σ ∈ S → σ' ∈ S → (deriv (T.comp κ) σ).2.2 < 0 →
      (deriv (T.comp κ) σ').2.2 < 0 := fun σ σ' hσ hσ' hlt => by
    by_contra hge
    obtain ⟨r, hr, hr0⟩ := hS.intermediate_value hσ hσ' (continuous_vert T κ).continuousOn
      ⟨hlt.le, not_lt.1 hge⟩
    exact h r hr hr0
  exact ⟨key σ σ' hσ hσ', key σ' σ hσ' hσ⟩

/-- Downwards where the vertical velocity is negative: the heights on an interval. -/
theorem height_gt_iff {σ σ' : ℝ} (hlt : σ < σ')
    (h : ∀ τ ∈ Ioo σ σ', (deriv (T.comp κ) τ).2.2 ≠ 0) {r : ℝ} (hr : r ∈ Ioo σ σ') :
    (T.comp κ σ').2.2 < (T.comp κ σ).2.2 ↔ (deriv (T.comp κ) r).2.2 < 0 := by
  have hc := (T.contDiff_comp_height κ).continuous.continuousOn (s := Icc σ σ')
  by_cases hneg : (deriv (T.comp κ) r).2.2 < 0
  · refine iff_of_true (strictAntiOn_of_deriv_neg (convex_Icc σ σ') hc (fun τ hτ => ?_)
      (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt) hneg
    rw [interior_Icc] at hτ
    rw [T.deriv_comp_height]
    exact (vert_neg_iff isPreconnected_Ioo h hr hτ).1 hneg
  · refine iff_of_false (lt_asymm (strictMonoOn_of_deriv_pos (convex_Icc σ σ') hc (fun τ hτ => ?_)
      (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt)) hneg
    rw [interior_Icc] at hτ
    rw [T.deriv_comp_height]
    exact lt_of_le_of_ne (not_lt.1 fun h' => hneg ((vert_neg_iff isPreconnected_Ioo h hr hτ).2 h'))
      (h τ hτ).symm

/-- The place is constant along an interval of regular levels. -/
theorem place_eq_of_regular {S : Set ℝ} (hS : IsPreconnected S)
    (hdom : S ⊆ interior (familyDomain (a := a) (c := c) κ))
    (h : ∀ τ ∈ S, ∃ l, T.IsLevelWord 0 T.width (T.comp κ τ).2.2 l) {σ σ' : ℝ} (hσ : σ ∈ S)
    (hσ' : σ' ∈ S) : place T κ σ = place T κ σ' := by
  refine hS.constant (fun τ hτ => ?_) hσ hσ'
  obtain ⟨l, hl⟩ := h τ hτ
  have hev : place T κ =ᶠ[𝓝 τ] fun _ => place T κ τ := (eventually_place hl (hdom hτ)).1
  exact (continuousAt_const.congr hev.symm).continuousWithinAt

variable {s : Slab RibbonCat.sig}

/-- At a point over a node which is not a turn, the height is not critical, and at a turn it has
a nonzero second derivative. -/
theorem vert_ne_zero_or_turn (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (hz : (T.comp κ t).2.2 = ζ) (hlay : T.IsLayerAt 0 T.width ζ s) :
    (deriv (T.comp κ) t).2.2 ≠ 0 ∨
      iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0 := by
  obtain ⟨x, u, v, -, -, -, -, hn, hL, hR, -, -, -, -, -, -⟩ := hlay.exists_windows
  have hj := jet_mem_levelJets (T := T) (interior_subset ht)
  rw [hz] at hj
  rcases lt_trichotomy (T.comp κ t).1 x with hlt | heq | hgt
  · obtain ⟨js, hm, -, hr, -⟩ := hL
    exact Or.inl (hr _ ((hm _).2 ⟨hj.1, hj.2.1, hj.2.2.1, hlt⟩))
  · have hq : proj (T.comp κ t) = (x, ζ) := Prod.ext heq hz
    cases hg : s.gen with
    | box b =>
      rw [hg] at hn
      obtain ⟨J, hJ, J', hJ', -, -, -, hall, hw, hw', -, -⟩ := hn
      rcases hall _ hj.1 hq with e | e
      · exact Or.inl (by rw [← T.jets_ext hj.1 hJ e] at hw; exact hw)
      · exact Or.inl (by rw [← T.jets_ext hj.1 hJ' e] at hw'; exact hw')
    | cup b =>
      rw [hg] at hn
      obtain ⟨κ', σ, hσ, -, -, h2, -, -, hall⟩ := hn
      simp only [Bool.false_eq_true, if_false] at h2
      exact Or.inr (by
        rw [T.iteratedDeriv_two_comp_eq_of_comp_eq (interior_subset ht) hσ (hall _ hj.1 hq)]
        exact h2.ne')
    | cap b =>
      rw [hg] at hn
      obtain ⟨κ', σ, hσ, -, -, h2, -, -, hall⟩ := hn
      simp only [if_true] at h2
      exact Or.inr (by
        rw [T.iteratedDeriv_two_comp_eq_of_comp_eq (interior_subset ht) hσ (hall _ hj.1 hq)]
        exact h2.ne)
  · obtain ⟨js, hm, -, hr, -⟩ := hR
    exact Or.inl (hr _ ((hm _).2 ⟨hj.1, hj.2.1, hgt, hj.2.2.2⟩))

/-- Near a parameter on the level of a node the other parameters are on regular levels, with the
word of the source of the slab below and of its target above. -/
theorem eventually_off_node (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (hz : (T.comp κ t).2.2 = ζ) (hlay : T.IsLayerAt 0 T.width ζ s) :
    ∀ᶠ τ in 𝓝[≠] t, (T.comp κ τ).2.2 ≠ ζ ∧ (deriv (T.comp κ) τ).2.2 ≠ 0 ∧
      τ ∈ interior (familyDomain (a := a) (c := c) κ) ∧
      ∃ l, T.IsLevelWord 0 T.width (T.comp κ τ).2.2 l := by
  have hh := T.contDiff_comp_height κ
  have hne : ∀ᶠ τ in 𝓝[≠] t, (T.comp κ τ).2.2 ≠ ζ := by
    rcases vert_ne_zero_or_turn ht hz hlay with h | h
    · exact eventually_ne_of_iteratedDeriv_ne_zero hh (n := 0)
        (by rwa [zero_add, iteratedDeriv_one, T.deriv_comp_height]) ζ
    · exact eventually_ne_of_iteratedDeriv_ne_zero hh (n := 1) h ζ
  have hnb := (isOpen_interior.mem_nhds ht : _ ∈ 𝓝 t)
  subst hz
  filter_upwards [hne, mem_nhdsWithin_of_mem_nhds hnb,
    ((hh.continuous.tendsto t).eventually
      (hlay.eventually_nhds (height_mem_Ioo ht))).filter_mono nhdsWithin_le_nhds]
    with τ h1 h2 h3
  obtain ⟨l, hl⟩ : ∃ l, T.IsLevelWord 0 T.width (T.comp κ τ).2.2 l := by
    rcases lt_or_gt_of_ne h1 with h | h
    · exact ⟨_, h3.1 h⟩
    · exact ⟨_, h3.2 h⟩
  exact ⟨h1, (eventually_place hl h2).2.2.2, h2, l, hl⟩

/-- Before and after a parameter on the level of a node the side and the place are constant, and
the component runs towards the level before and away from it after. -/
theorem exists_ends (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (hz : (T.comp κ t).2.2 = ζ) (hlay : T.IsLayerAt 0 T.width ζ s) :
    ∃ e e' : Bool × ℕ,
      (∀ᶠ τ in 𝓝[<] t, sideEnd T κ ζ τ = e ∧
        decide ((deriv (T.comp κ) τ).2.2 < 0) = e.1) ∧
      ∀ᶠ τ in 𝓝[>] t, sideEnd T κ ζ τ = e' ∧
        decide ((deriv (T.comp κ) τ).2.2 < 0) = !e'.1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_off_node ht hz hlay))
  have hin : ∀ τ, |τ - t| < δ → τ ≠ t → (T.comp κ τ).2.2 ≠ ζ ∧
      (deriv (T.comp κ) τ).2.2 ≠ 0 ∧ τ ∈ interior (familyDomain (a := a) (c := c) κ) ∧
      ∃ l, T.IsLevelWord 0 T.width (T.comp κ τ).2.2 l :=
    fun τ h hne => hball (by rwa [Real.dist_eq]) hne
  have hbefore : ∀ τ ∈ Ioo (t - δ) t, |τ - t| < δ ∧ τ ≠ t := fun τ hτ =>
    ⟨abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hτ.2.ne⟩
  have hafter : ∀ τ ∈ Ioo t (t + δ), |τ - t| < δ ∧ τ ≠ t := fun τ hτ =>
    ⟨abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hτ.1.ne'⟩
  have hdown : ∀ τ ∈ Ioo (t - δ) t,
      decide ((deriv (T.comp κ) τ).2.2 < 0) = decide (ζ < (T.comp κ τ).2.2) := by
    intro τ hτ
    have hsub : ∀ r ∈ Ioo τ t, r ∈ Ioo (t - δ) t := fun r hr => ⟨hτ.1.trans hr.1, hr.2⟩
    have hmid : (τ + t) / 2 ∈ Ioo τ t := ⟨by linarith [hτ.2], by linarith [hτ.2]⟩
    have hv : ∀ r ∈ Ioo (t - δ) t, (deriv (T.comp κ) r).2.2 ≠ 0 := fun r hr =>
      (hin r (hbefore r hr).1 (hbefore r hr).2).2.1
    rw [decide_eq_decide, vert_neg_iff isPreconnected_Ioo hv hτ (hsub _ hmid),
      ← height_gt_iff hτ.2 (fun r hr => hv r (hsub r hr)) hmid, hz]
  have hup : ∀ τ ∈ Ioo t (t + δ),
      decide ((deriv (T.comp κ) τ).2.2 < 0) = !decide (ζ < (T.comp κ τ).2.2) := by
    intro τ hτ
    have hsub : ∀ r ∈ Ioo t τ, r ∈ Ioo t (t + δ) := fun r hr => ⟨hr.1, hr.2.trans hτ.2⟩
    have hmid : (t + τ) / 2 ∈ Ioo t τ := ⟨by linarith [hτ.1], by linarith [hτ.1]⟩
    have hv : ∀ r ∈ Ioo t (t + δ), (deriv (T.comp κ) r).2.2 ≠ 0 := fun r hr =>
      (hin r (hafter r hr).1 (hafter r hr).2).2.1
    have hne := (hin τ (hafter τ hτ).1 (hafter τ hτ).2).1
    rw [← decide_not, decide_eq_decide, vert_neg_iff isPreconnected_Ioo hv hτ (hsub _ hmid),
      ← height_gt_iff hτ.1 (fun r hr => hv r (hsub r hr)) hmid, hz, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
  have hsame : ∀ {S : Set ℝ}, IsPreconnected S → (∀ τ ∈ S, |τ - t| < δ ∧ τ ≠ t) →
      ∀ σ ∈ S, ∀ τ ∈ S, sideEnd T κ ζ τ = sideEnd T κ ζ σ := by
    intro S hS hS' σ hσ τ hτ
    have hin' : ∀ r ∈ S, _ := fun r hr => hin r (hS' r hr).1 (hS' r hr).2
    refine Prod.ext (decide_eq_decide.2 ?_) (place_eq_of_regular hS (fun r hr => (hin' r hr).2.2.1)
      (fun r hr => (hin' r hr).2.2.2) hτ hσ)
    have key : ∀ σ τ, σ ∈ S → τ ∈ S → ζ < (T.comp κ σ).2.2 → ζ < (T.comp κ τ).2.2 := by
      intro σ τ hσ hτ hlt
      by_contra hge
      obtain ⟨r, hr, hr0⟩ := hS.intermediate_value hτ hσ
        (T.contDiff_comp_height κ).continuous.continuousOn ⟨not_lt.1 hge, hlt.le⟩
      exact (hin' r hr).1 hr0
    exact ⟨key τ σ hτ hσ, key σ τ hσ hτ⟩
  have hσ : t - δ / 2 ∈ Ioo (t - δ) t := ⟨by linarith, by linarith⟩
  have hσ' : t + δ / 2 ∈ Ioo t (t + δ) := ⟨by linarith, by linarith⟩
  refine ⟨_, _, mem_of_superset (Ioo_mem_nhdsLT (show t - δ < t by linarith)) fun τ hτ =>
    ⟨hsame isPreconnected_Ioo hbefore _ hσ τ hτ, ?_⟩,
    mem_of_superset (Ioo_mem_nhdsGT (show t < t + δ by linarith)) fun τ hτ =>
      ⟨hsame isPreconnected_Ioo hafter _ hσ' τ hτ, ?_⟩⟩
  · rw [hdown τ hτ]
    exact congrArg Prod.fst (hsame isPreconnected_Ioo hbefore _ hσ τ hτ)
  · rw [hup τ hτ]
    exact congrArg (fun e => !e.1) (hsame isPreconnected_Ioo hafter _ hσ' τ hτ)

variable {κ' : Fin a ⊕ Fin c} {t' x u v : ℝ} {L : List Bool}

/-- The slope `dx / dz` of a component. -/
def slope (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) : ℝ :=
  (deriv (T.comp κ) t).1 / (deriv (T.comp κ) t).2.2

/-- **The two branches of a crossing.** The branch with the larger slope is on the right above
the crossing and on the left below it. -/
theorem eventually_place_cross {b : Bool × Bool × Bool}
    (hLu : T.IsLevelWord 0 u ζ L) (hmid : T.IsLayerAt u v ζ ⟨[], .box b, []⟩) (hu : 0 ≤ u)
    (hxu : u < x) (hxv : x < v) (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (ht' : t' ∈ interior (familyDomain (a := a) (c := c) κ'))
    (hp : proj (T.comp κ t) = (x, ζ)) (hp' : proj (T.comp κ' t') = (x, ζ))
    (hw : (deriv (T.comp κ) t).2.2 ≠ 0) (hw' : (deriv (T.comp κ') t').2.2 ≠ 0)
    (hm : slope T κ t ≠ slope T κ' t') :
    ∀ᶠ τ in 𝓝 t, (T.comp κ τ).2.2 ≠ ζ → place T κ τ =
      L.length + if 0 < (slope T κ t - slope T κ' t') * ((T.comp κ τ).2.2 - ζ) then 1 else 0 := by
  set m := slope T κ t with hmdef
  set m' := slope T κ' t' with hmdef'
  -- the distance to the line of the mean slope has a sign on each branch
  let g : Fin a ⊕ Fin c → ℝ → ℝ := fun k r =>
    (T.comp k r).1 - x - (m + m') / 2 * ((T.comp k r).2.2 - ζ)
  have hsign : ∀ (k : Fin a ⊕ Fin c) (r d : ℝ), proj (T.comp k r) = (x, ζ) →
      (deriv (T.comp k) r).2.2 ≠ 0 → 0 < d * (slope T k r - (m + m') / 2) →
      ∀ᶠ τ in 𝓝 r, τ ≠ r → 0 < d * g k τ * ((T.comp k τ).2.2 - ζ) := by
    intro k r d hq hne hpos
    have hx : (T.comp k r).1 = x := congrArg Prod.fst hq
    have hh : (T.comp k r).2.2 = ζ := congrArg Prod.snd hq
    have h2 : HasDerivAt (fun τ => (T.comp k τ).2.2 - ζ) (deriv (T.comp k) r).2.2 r := by
      have := ((T.contDiff_comp_height k).differentiable (by simp) r).hasDerivAt
      rw [T.deriv_comp_height] at this
      exact this.sub_const ζ
    refine Kontsevich.CutWalk.eventually_mul_pos
      ((((T.hasDerivAt_comp_fst k r).sub_const x).sub (h2.const_mul _)).const_mul d) h2
      (by simp [g, hx, hh]) (by simp [hh]) ?_
    have e : (deriv (T.comp k) r).1 = slope T k r * (deriv (T.comp k) r).2.2 :=
      (div_mul_cancel₀ _ hne).symm
    rw [e]
    have := mul_pos hpos (mul_self_pos.2 hne)
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  have hd : m - m' ≠ 0 := sub_ne_zero.2 hm
  have hs := hsign κ t (m - m') hp hw (by rw [← hmdef]; nlinarith [mul_self_pos.2 hd])
  have hs' := hsign κ' t' (m' - m) hp' hw' (by rw [← hmdef']; nlinarith [mul_self_pos.2 hd])
  have hh : (T.comp κ t).2.2 = ζ := congrArg Prod.snd hp
  have hh' : (T.comp κ' t').2.2 = ζ := congrArg Prod.snd hp'
  have hx : (T.comp κ t).1 = x := congrArg Prod.fst hp
  have hx' : (T.comp κ' t').1 = x := congrArg Prod.fst hp'
  have hstrict : HasStrictDerivAt (fun r => (T.comp κ' r).2.2) (deriv (T.comp κ') t').2.2 t' := by
    have h := (T.contDiff_comp_height κ').contDiffAt.hasStrictDerivAt (x := t') (by simp)
    rwa [T.deriv_comp_height] at h
  have hbranch : ∀ᶠ y in 𝓝 ζ, ∃ r, (T.comp κ' r).2.2 = y ∧
      (r ≠ t' → 0 < (m' - m) * g κ' r * ((T.comp κ' r).2.2 - ζ)) ∧
      (T.comp κ' r, deriv (T.comp κ') r) ∈ T.levelJets u v (T.comp κ' r).2.2 := by
    have h := hs'.and (eventually_jet ht' (hxu.trans_eq hx'.symm) (hx'.trans_lt hxv))
    rw [← hh', ← hstrict.map_nhds_eq hw']
    exact Filter.mem_map.2 (h.mono fun r hr => ⟨r, rfl, hh'.symm ▸ hr.1, hr.2.1⟩)
  filter_upwards [eventually_place_node ht hh hLu hmid hu (hxu.trans_eq hx.symm)
      (hx.trans_lt hxv), hs,
    ((T.contDiff_comp_height κ).continuous.tendsto' t ζ hh).eventually hbranch,
    eventually_jet ht (hxu.trans_eq hx.symm) (hx.trans_lt hxv)]
    with τ h₁ h₂ ⟨r, hr, h₂', hB⟩ ⟨hA, _⟩ hne
  obtain ⟨w, hL, hW, hlen⟩ : ∃ w, T.IsLevelWord 0 u (T.comp κ τ).2.2 L ∧
      T.IsLevelWord u v (T.comp κ τ).2.2 w ∧ w.length = 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨_, (h₁.1 h).2.1, (h₁.1 h).2.2, by simp [Gen.dom]⟩
    · exact ⟨_, (h₁.2 h).2.1, (h₁.2 h).2.2, by simp [Gen.cod]⟩
  have hA' := h₂ fun e => hne (e ▸ hh)
  have hB' := h₂' fun e => hne (by rw [← hr, e, hh'])
  rw [hr] at hB' hB
  set A := (T.comp κ τ, deriv (T.comp κ) τ)
  set B := (T.comp κ' r, deriv (T.comp κ') r)
  set y := (T.comp κ τ).2.2
  have hdiff : 0 < (m - m') * (y - ζ) * ((T.comp κ τ).1 - (T.comp κ' r).1) := by
    have := add_pos hA' hB'
    simp only [g, hr] at this
    calc (0 : ℝ) < _ := this
      _ = _ := by ring
  have hAB : A ≠ B := fun e => by
    have : (T.comp κ τ).1 = (T.comp κ' r).1 :=
      congrArg (fun j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => j.1.1) e
    rw [this, sub_self, mul_zero] at hdiff
    exact lt_irrefl _ hdiff
  have hS : ({A, B} : Set _) = T.levelJets u v y :=
    eq_of_subset_of_ncard_le (insert_subset hA (singleton_subset_iff.2 hB))
      (by rw [hW.2.ncard_levelJets, hlen, ncard_pair hAB]) hW.2.finite_levelJets
  rw [place_eq_add hL hW.2 hu hA.2.2.1 hA.2.2.2.le]
  congr 1
  have hmem : ∀ q ∈ T.levelJets u (T.comp κ τ).1 y, q = B := fun q hq => by
    have hqm : q ∈ ({A, B} : Set _) := by
      rw [hS]; exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.trans hA.2.2.2⟩
    rcases hqm with rfl | rfl
    · exact absurd hq.2.2.2 (lt_irrefl _)
    · rfl
  split_ifs with hpos
  · refine ncard_eq_one.2 ⟨B, eq_singleton_iff_unique_mem.2 ⟨⟨hB.1, hr, hB.2.2.1, ?_⟩, hmem⟩⟩
    exact sub_pos.1 ((mul_pos_iff_of_pos_left hpos).1 hdiff)
  · suffices h : T.levelJets u (T.comp κ τ).1 y = ∅ by rw [h, ncard_empty]
    refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
    have hqlt : B.1.1 < (T.comp κ τ).1 := hmem q hq ▸ hq.2.2.2
    exact absurd hdiff (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hpos)
      (sub_nonneg.2 hqlt.le)))

/-- The two points of a turn near the turn have different places. -/
theorem place_ne_of_turn (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (hz : (T.comp κ t).2.2 = ζ) (hlay : T.IsLayerAt 0 T.width ζ s) {e e' : Bool × ℕ}
    (he : ∀ᶠ τ in 𝓝[<] t, sideEnd T κ ζ τ = e) (he' : ∀ᶠ τ in 𝓝[>] t, sideEnd T κ ζ τ = e')
    (hb : e.1 = e'.1) : e.2 ≠ e'.2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (eventually_off_node ht hz hlay))
  obtain ⟨σ, hσ, hσ'⟩ := (nhdsLT_basis t).mem_iff.1 he
  obtain ⟨σ₂, hσ₂, hσ₂'⟩ := (nhdsGT_basis t).mem_iff.1 he'
  -- parameters on the two sides within reach
  obtain ⟨p, hp₁, hp₂⟩ : ∃ p, max (max σ (t - δ)) (t - 1 / 4) < p ∧ p < t :=
    exists_between (max_lt (max_lt hσ (by linarith)) (by linarith))
  obtain ⟨q, hq₁, hq₂⟩ : ∃ q, t < q ∧ q < min (min σ₂ (t + δ)) (t + 1 / 4) :=
    exists_between (lt_min (lt_min hσ₂ (by linarith)) (by linarith))
  simp only [max_lt_iff] at hp₁
  simp only [lt_min_iff] at hq₂
  have hleft : ∀ r ∈ Ico p t, sideEnd T κ ζ r = e := fun r hr =>
    hσ' ⟨hp₁.1.1.trans_le hr.1, hr.2⟩
  have hright : ∀ r ∈ Ioc t q, sideEnd T κ ζ r = e' := fun r hr =>
    hσ₂' ⟨hr.1, hr.2.trans_lt hq₂.1.1⟩
  have hc := (T.contDiff_comp_height κ).continuous
  have hside : ∀ {r r'}, sideEnd T κ ζ r = e → sideEnd T κ ζ r' = e' →
      (ζ < (T.comp κ r).2.2 ↔ ζ < (T.comp κ r').2.2) := fun {r r'} h h' =>
    decide_eq_decide.1 (((congrArg Prod.fst h).trans hb).trans (congrArg Prod.fst h').symm)
  -- two parameters of one height
  obtain ⟨r, hr, r', hr', hrr⟩ : ∃ r ∈ Ico p t, ∃ r' ∈ Ioc t q,
      (T.comp κ r).2.2 = (T.comp κ r').2.2 := by
    have hpne := (hball (y := p) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) hp₂.ne).1
    have hqne := (hball (y := q) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      hq₁.ne').1
    have hpq := hside (hleft p (left_mem_Ico.2 hp₂)) (hright q (right_mem_Ioc.2 hq₁))
    rcases le_total ((T.comp κ p).2.2 - ζ) 0 with hp0 | hp0
    · have hp' : (T.comp κ p).2.2 < ζ := lt_of_le_of_ne (by linarith) hpne
      have hq' : (T.comp κ q).2.2 < ζ :=
        lt_of_le_of_ne (not_lt.1 fun h => lt_asymm hp' (hpq.2 h)) hqne
      rcases le_total (T.comp κ p).2.2 (T.comp κ q).2.2 with h | h
      · obtain ⟨r, hr, e⟩ := intermediate_value_Ico hp₂.le hc.continuousOn
          (show (T.comp κ q).2.2 ∈ Ico (T.comp κ p).2.2 (T.comp κ t).2.2 from ⟨h, hz.symm ▸ hq'⟩)
        exact ⟨r, hr, q, right_mem_Ioc.2 hq₁, e⟩
      · obtain ⟨r, hr, e⟩ := intermediate_value_Ioc' hq₁.le hc.continuousOn
          (show (T.comp κ p).2.2 ∈ Ico (T.comp κ q).2.2 (T.comp κ t).2.2 from ⟨h, hz.symm ▸ hp'⟩)
        exact ⟨p, left_mem_Ico.2 hp₂, r, hr, e.symm⟩
    · have hp' : ζ < (T.comp κ p).2.2 := lt_of_le_of_ne (by linarith) hpne.symm
      have hq' := hpq.1 hp'
      rcases le_total (T.comp κ q).2.2 (T.comp κ p).2.2 with h | h
      · obtain ⟨r, hr, e⟩ := intermediate_value_Ico' hp₂.le hc.continuousOn
          (show (T.comp κ q).2.2 ∈ Ioc (T.comp κ t).2.2 (T.comp κ p).2.2 from ⟨hz.symm ▸ hq', h⟩)
        exact ⟨r, hr, q, right_mem_Ioc.2 hq₁, e⟩
      · obtain ⟨r, hr, e⟩ := intermediate_value_Ioc hq₁.le hc.continuousOn
          (show (T.comp κ p).2.2 ∈ Ioc (T.comp κ t).2.2 (T.comp κ q).2.2 from ⟨hz.symm ▸ hp', h⟩)
        exact ⟨p, left_mem_Ico.2 hp₂, r, hr, e.symm⟩
  intro heq
  have h1 := congrArg Prod.snd (hleft r hr)
  have h2 := congrArg Prod.snd (hright r' hr')
  simp only [sideEnd] at h1 h2
  obtain ⟨-, -, hdom, l, hl⟩ := hball (y := r)
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2]) hr.2.ne
  obtain ⟨-, -, hdom', -⟩ := hball (y := r')
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr'.1, hr'.2]) hr'.1.ne'
  have hj' := jet_mem_levelJets (T := T) (interior_subset hdom')
  rw [← hrr] at hj'
  have e := congrArg Prod.fst (hl.2.eq_of_place_eq (jet_mem_levelJets (interior_subset hdom)) hj'
    (by
      simp only [place] at h1 h2
      rw [← hrr] at h2
      rw [h1, h2, heq]))
  obtain ⟨-, n, hn, -⟩ := T.exists_period_of_comp_eq (interior_subset hdom)
    (interior_subset hdom') e
  have h3 : (n : ℝ) < 0 := by linarith [hr.2, hr'.1]
  have h4 : (-1 : ℝ) < n := by linarith [hr.1, hr'.2]
  have h3' : n < 0 := by exact_mod_cast h3
  have h4' : -1 < n := by exact_mod_cast h4
  omega

/-- **The passage of a node.** The row of the slab of a node leads from the end just before the
parameter of the node to the end just after it. -/
theorem eventually_through (ht : t ∈ interior (familyDomain (a := a) (c := c) κ))
    (hz : (T.comp κ t).2.2 = ζ) (hlay : T.IsLayerAt 0 T.width ζ s) :
    ∃ e, (∀ᶠ τ in 𝓝[<] t, sideEnd T κ ζ τ = e ∧
        decide ((deriv (T.comp κ) τ).2.2 < 0) = e.1) ∧
      ∀ᶠ τ in 𝓝[>] t, sideEnd T κ ζ τ = Diagram.simpleThrough (slabRow s) e ∧
        decide ((deriv (T.comp κ) τ).2.2 < 0) = !(Diagram.simpleThrough (slabRow s) e).1 := by
  obtain ⟨e, e', hbef, haft⟩ := exists_ends ht hz hlay
  refine ⟨e, hbef, ?_⟩
  suffices h : Diagram.simpleThrough (slabRow s) e = e' by rwa [h]
  -- what holds below and above the level near `t` holds at the two ends
  have ends : ∀ {P : Bool → ℕ → Prop},
      (∀ᶠ τ in 𝓝 t, (T.comp κ τ).2.2 ≠ ζ →
        P (decide (ζ < (T.comp κ τ).2.2)) (place T κ τ)) → P e.1 e.2 ∧ P e'.1 e'.2 := by
    intro P hP
    have hne := eventually_nhdsWithin_iff.1 (eventually_off_node ht hz hlay)
    constructor
    · obtain ⟨τ, ⟨h1, -⟩, h2, h3, h4⟩ := (hbef.and ((eventually_mem_nhdsWithin (s := Iio t)).and
        ((hP.and hne).filter_mono nhdsWithin_le_nhds))).exists
      exact h1 ▸ h3 (h4 (ne_of_lt h2)).1
    · obtain ⟨τ, ⟨h1, -⟩, h2, h3, h4⟩ := (haft.and ((eventually_mem_nhdsWithin (s := Ioi t)).and
        ((hP.and hne).filter_mono nhdsWithin_le_nhds))).exists
      exact h1 ▸ h3 (h4 (ne_of_gt h2)).1
  have hflip : (deriv (T.comp κ) t).2.2 ≠ 0 → e'.1 = !e.1 := fun hw => by
    have hev : ∀ᶠ τ in 𝓝 t, decide ((deriv (T.comp κ) τ).2.2 < 0) =
        decide ((deriv (T.comp κ) t).2.2 < 0) := by
      rcases lt_or_gt_of_ne hw with h | h
      · filter_upwards [(continuous_vert T κ).continuousAt.eventually_lt continuousAt_const h]
          with τ hτ using by simp [hτ, h]
      · filter_upwards [continuousAt_const.eventually_lt (continuous_vert T κ).continuousAt h]
          with τ hτ using by simp [lt_asymm hτ, lt_asymm h]
    obtain ⟨τ, ⟨-, h1⟩, h2⟩ := (hbef.and (hev.filter_mono nhdsWithin_le_nhds)).exists
    obtain ⟨τ', ⟨-, h1'⟩, h2'⟩ := (haft.and (hev.filter_mono nhdsWithin_le_nhds)).exists
    rw [← h1, h2, ← h2', h1', Bool.not_not]
  have through_of : ∀ {P : Bool → ℕ}, (deriv (T.comp κ) t).2.2 ≠ 0 →
      (e.2 = P e.1 ∧ e'.2 = P e'.1) →
      (∀ b, Diagram.simpleThrough (slabRow s) (b, P b) = (!b, P (!b))) →
      Diagram.simpleThrough (slabRow s) e = e' := fun {P} hw hP hth => by
    rw [show e = (e.1, P e.1) from Prod.ext rfl hP.1, hth, ← hflip hw]
    exact Prod.ext rfl hP.2.symm
  obtain ⟨x, u, v, hu₀, hux, hxv, hvW, hn, hL, hR, hLu, hRv, hmid, hlayv, hltu, hgtv⟩ :=
    hlay.exists_windows
  have hj := jet_mem_levelJets (T := T) (interior_subset ht)
  rw [hz] at hj
  rcases lt_trichotomy (T.comp κ t).1 x with hlt | heq | hgt
  · -- at the left of the node
    have hxu : (T.comp κ t).1 < u := hltu _ hj.1 hj.2.1 hj.2.2.1 hlt
    obtain ⟨L₁, R₁, he, hev⟩ := eventually_ncard_left (x₀ := 0) (x₁ := u)
      (hz.symm ▸ hLu : T.IsLevelWord 0 u (T.comp κ t).2.2 s.left) ht hj.2.2.1 hxu
    have hw : (deriv (T.comp κ) t).2.2 ≠ 0 := by
      obtain ⟨js, hm, -, hr, -⟩ := hLu.2
      exact hr _ ((hm _).2 ⟨hj.1, hj.2.1, hj.2.2.1, hxu⟩)
    exact through_of (P := fun _ => L₁.length) hw
      (ends (P := fun _ n => n = L₁.length) (hev.mono fun τ hτ _ => hτ))
      fun b => Kontsevich.CutWalk.simpleThrough_slabRow_left s b (by rw [he]; simp)
  · -- at the node
    have hq : proj (T.comp κ t) = (x, ζ) := Prod.ext heq hz
    have hnode := eventually_place_node (g := s.gen) ht hz hLu hmid hu₀.le
      (hux.trans_eq heq.symm) (heq.trans_lt hxv)
    cases hg : s.gen with
    | box b =>
      rw [hg] at hn hmid
      obtain ⟨J, hJ, J', hJ', hJq, hJq', hy, hall, hw, hw', hslope, -⟩ := hn
      obtain ⟨κ', t', ht', hp', hwt, hwt', hm⟩ : ∃ κ' t',
          t' ∈ interior (familyDomain (a := a) (c := c) κ') ∧
          proj (T.comp κ' t') = (x, ζ) ∧ (deriv (T.comp κ) t).2.2 ≠ 0 ∧
          (deriv (T.comp κ') t').2.2 ≠ 0 ∧ slope T κ t ≠ slope T κ' t' := by
        have hdom : ∀ {k r}, r ∈ Icc (0 : ℝ) 1 → proj (T.comp k r) = (x, ζ) →
            r ∈ interior (familyDomain (a := a) (c := c) k) := fun {k r} hr hp => by
          refine T.mem_interior_familyDomain ?_ ?_
          · rcases k with i | j
            · exact hr
            · exact mem_univ _
          · rw [show (T.comp k r).2.2 = ζ from congrArg Prod.snd hp, ← hz]
            exact height_mem_Ioo ht
        obtain ⟨k₁, r₁, hr₁, rfl⟩ := T.mem_jets_iff_comp.1 hJ
        obtain ⟨k₂, r₂, hr₂, rfl⟩ := T.mem_jets_iff_comp.1 hJ'
        rcases hall _ hj.1 hq with h | h
        · have h' : deriv (T.comp κ) t = deriv (T.comp k₁) r₁ :=
            congrArg Prod.snd (T.jets_ext hj.1 hJ h)
          refine ⟨k₂, r₂, hdom hr₂ hJq', hJq', ?_, hw', ?_⟩
          · simpa [h'] using hw
          · simpa [slope, h'] using hslope.ne'
        · have h' : deriv (T.comp κ) t = deriv (T.comp k₂) r₂ :=
            congrArg Prod.snd (T.jets_ext hj.1 hJ' h)
          refine ⟨k₁, r₁, hdom hr₁ hJq, hJq, ?_, hw, ?_⟩
          · simpa [h'] using hw'
          · simpa [slope, h'] using hslope.ne
      set D := slope T κ t - slope T κ' t'
      have hD : D ≠ 0 := sub_ne_zero.2 hm
      refine through_of (P := fun side => s.left.length +
          if (decide (0 < D) == side) then 1 else 0) hwt
        (ends (P := fun side n => n = s.left.length +
          if (decide (0 < D) == side) then 1 else 0)
          ((eventually_place_cross hLu hmid hu₀.le hux hxv ht ht' hq hp' hwt hwt' hm).mono
            fun τ hτ hne => ?_)) fun side => ?_
      · rw [hτ hne]
        rcases lt_or_gt_of_ne hne with h | h <;> rcases lt_or_gt_of_ne hD with h' | h'
        · rw [if_pos (mul_pos_of_neg_of_neg h' (sub_neg.2 h))]
          simp [lt_asymm h, lt_asymm h']
        · rw [if_neg (not_lt.2 (mul_neg_of_pos_of_neg h' (sub_neg.2 h)).le)]
          simp [lt_asymm h, h']
        · rw [if_neg (not_lt.2 (mul_neg_of_neg_of_pos h' (sub_pos.2 h)).le)]
          simp [h, lt_asymm h']
        · rw [if_pos (mul_pos h' (sub_pos.2 h))]
          simp [h, h']
      · obtain ⟨p, b₁, b₂⟩ := b
        rw [Kontsevich.CutWalk.simpleThrough_slabRow_mid s side (by
          rw [hg]; cases side <;> cases p <;> by_cases h' : 0 < D <;>
            simp [h', piece, Diagram.Elementary.ends]), hg]
        cases side <;> cases p <;> by_cases h' : 0 < D <;>
          simp [h', piece, Diagram.Elementary.through]
    | cup b =>
      rw [hg] at hnode
      obtain ⟨⟨h1, i, hi, hi'⟩, h2, i', hi₂, hi₂'⟩ :=
        ends (P := fun side n => side = true ∧ ∃ i < 2, n = s.left.length + i)
          (hnode.mono fun τ hτ hne => by
            rcases lt_or_gt_of_ne hne with h | h
            · exact absurd (hτ.1 h).1 (by simp [Gen.dom])
            · exact ⟨decide_eq_true h, by simpa [Gen.cod] using (hτ.2 h).1⟩)
      have hne := place_ne_of_turn ht hz hlay (hbef.mono fun _ h => h.1)
        (haft.mono fun _ h => h.1) (h1.trans h2.symm)
      rw [show e = (true, s.left.length + i) from Prod.ext h1 hi',
        show e' = (true, s.left.length + i') from Prod.ext h2 hi₂',
        Kontsevich.CutWalk.simpleThrough_slabRow_mid s true
          (by rw [hg]; simp [piece, Diagram.Elementary.ends]; omega), hg]
      simp only [piece, Diagram.Elementary.through, Prod.mk.injEq, true_and]
      omega
    | cap b =>
      rw [hg] at hnode
      obtain ⟨⟨h1, i, hi, hi'⟩, h2, i', hi₂, hi₂'⟩ :=
        ends (P := fun side n => side = false ∧ ∃ i < 2, n = s.left.length + i)
          (hnode.mono fun τ hτ hne => by
            rcases lt_or_gt_of_ne hne with h | h
            · exact ⟨decide_eq_false (lt_asymm h), by simpa [Gen.dom] using (hτ.1 h).1⟩
            · exact absurd (hτ.2 h).1 (by simp [Gen.cod]))
      have hne := place_ne_of_turn ht hz hlay (hbef.mono fun _ h => h.1)
        (haft.mono fun _ h => h.1) (h1.trans h2.symm)
      rw [show e = (false, s.left.length + i) from Prod.ext h1 hi',
        show e' = (false, s.left.length + i') from Prod.ext h2 hi₂',
        Kontsevich.CutWalk.simpleThrough_slabRow_mid s false
          (by rw [hg]; simp [piece, Diagram.Elementary.ends]; omega), hg]
      simp only [piece, Diagram.Elementary.through, Prod.mk.injEq, true_and]
      omega
  · -- at the right of the node
    have hxv' : v < (T.comp κ t).1 := hgtv _ hj.1 hj.2.1 hgt hj.2.2.2
    obtain ⟨r, hr, hev⟩ := eventually_place_right ht hz hlayv hRv
      (hu₀.trans (hux.trans hxv)).le hxv'
    have hw : (deriv (T.comp κ) t).2.2 ≠ 0 := by
      obtain ⟨js, hm, -, hrg, -⟩ := hRv.2
      exact hrg _ ((hm _).2 ⟨hj.1, hj.2.1, hxv', hj.2.2.2⟩)
    refine through_of (P := fun side => s.left.length + (piece s.gen).ends side + r) hw
      (ends (P := fun side n => n = s.left.length + (piece s.gen).ends side + r)
        (hev.mono fun τ hτ hne => ?_))
      fun side => Kontsevich.CutWalk.simpleThrough_slabRow_right s side hr
    rcases lt_or_gt_of_ne hne with h | h
    · rw [hτ.1 h, decide_eq_false (lt_asymm h), Kontsevich.CutWalk.ends_piece_false]
    · rw [hτ.2 h, decide_eq_true h, Kontsevich.CutWalk.ends_piece_true]

end FiniteTypeFoundations.DrawnTangle
