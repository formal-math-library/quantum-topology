/-
Labels on a circle that change only at a few points.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Labels of arcs

A label on a circle may change at a few special points.  Just before and just after every other
point it is the same.  So just after a special point it is the same as just before the next one.

## Main results

* `Before`, `After`: the label just before and just after a point.
* `eq_of_after_of_before`: the label of an arc between two special points.
* `exists_after`, `exists_before`: there are labels on the two sides of an isolated special point.
-/

open Filter Set Topology

noncomputable section

namespace ComplementaryLemmas.GluingStage

variable {L : Type*}

/-- The label is `l` just before the point `ζ`, in the positive direction of the circle. -/
def Before (F : Circle → L) (ζ : Circle) (l : L) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), F (ζ * Circle.exp (-t)) = l

/-- The label is `l` just after the point `ζ`, in the positive direction of the circle. -/
def After (F : Circle → L) (ζ : Circle) (l : L) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), F (ζ * Circle.exp t) = l

variable {F : Circle → L} {ζ q x : Circle} {l l' : L}

theorem Before.unique (h : Before F ζ l) (h' : Before F ζ l') : l = l' := by
  obtain ⟨t, ht, ht'⟩ := (h.and h').exists
  exact ht.symm.trans ht'

theorem After.unique (h : After F ζ l) (h' : After F ζ l') : l = l' := by
  obtain ⟨t, ht, ht'⟩ := (h.and h').exists
  exact ht.symm.trans ht'

/-- A label that is constant near a point is the same just before and just after it. -/
theorem before_and_after (h : ∀ᶠ η in 𝓝 ζ, F η = l) : Before F ζ l ∧ After F ζ l := by
  have h1 : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      F (ζ * Circle.exp (f t)) = l := fun f hf h0 =>
    (((continuous_const.mul (Circle.exp.continuous.comp hf)).tendsto' 0 ζ
      (by simp [h0])).mono_left nhdsWithin_le_nhds).eventually h
  exact ⟨h1 _ continuous_neg neg_zero, h1 _ continuous_id rfl⟩

/-- If `f` is constant near a point except perhaps there, it is so around every other point near
it. -/
theorem eventually_eventually_of_nhdsWithin {f : ℝ → L} {t : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h : ∀ᶠ s in 𝓝[S] t, f s = l) : ∀ᶠ s in 𝓝[S] t, ∀ᶠ u in 𝓝 s, f u = l := by
  have h1 := (eventually_nhdsWithin_iff.1 h).eventually_nhds
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hsS
  filter_upwards [hs, hS.mem_nhds hsS] with u hu huS using hu huS

/-- A label that is the same on both sides of every point of an interval, except perhaps at the
point itself, is the same near the two ends. -/
theorem eq_of_sides {f : ℝ → L} {θ : ℝ} (hθ : 0 < θ)
    (h : ∀ t ∈ Ioo 0 θ, ∃ l, ∀ᶠ s in 𝓝[≠] t, f s = l) (h0 : ∀ᶠ t in 𝓝[>] 0, f t = l)
    (h1 : ∀ᶠ t in 𝓝[<] θ, f t = l') : l = l' := by
  have : Nonempty L := ⟨l⟩
  choose! g hg using h
  have heq : ∀ s ∈ Ioo 0 θ, ∀ l, (∀ᶠ u in 𝓝 s, f u = l) → g s = l := fun s hs l hl => by
    obtain ⟨u, hu, hu'⟩ := ((hg s hs).and (hl.filter_mono nhdsWithin_le_nhds)).exists
    exact hu.symm.trans hu'
  have hconst : IsLocallyConstant fun t : Ioo (0 : ℝ) θ => g t := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
    have h3 := eventually_nhdsWithin_iff.1
      (eventually_eventually_of_nhdsWithin isOpen_compl_singleton (hg t t.2))
    filter_upwards [continuousAt_subtype_val.eventually h3] with s hs
    by_cases hst : (s : ℝ) = t
    · exact congrArg g hst
    · exact heq s s.2 _ (hs hst)
  have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := θ))
  obtain ⟨s, hs, hs'⟩ := ((eventually_eventually_of_nhdsWithin isOpen_Ioi h0).and
    (Ioo_mem_nhdsGT hθ)).exists
  obtain ⟨u, hu, hu'⟩ := ((eventually_eventually_of_nhdsWithin isOpen_Iio h1).and
    (Ioo_mem_nhdsLT hθ)).exists
  exact (heq s hs' l hs).symm.trans
    ((hconst.apply_eq_of_preconnectedSpace ⟨s, hs'⟩ ⟨u, hu'⟩).trans (heq u hu' l' hu))

/-- The label just before a point of an arc that starts at `q`. -/
theorem Before.eventually {t : ℝ} (h : Before F (q * Circle.exp t) l) :
    ∀ᶠ u in 𝓝[<] t, F (q * Circle.exp u) = l := by
  have ht : Tendsto (fun u => t - u) (𝓝[<] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun u hu => mem_Ioi.2 (sub_pos.2 (mem_Iio.1 hu))⟩
    have := (continuous_const.sub continuous_id).tendsto' (f := fun u : ℝ => t - u) t 0 (sub_self t)
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h] with u hu
  rwa [mul_assoc, ← Circle.exp_add, show t + -(t - u) = u by ring] at hu

/-- The label just after a point of an arc that starts at `q`. -/
theorem After.eventually {t : ℝ} (h : After F (q * Circle.exp t) l) :
    ∀ᶠ u in 𝓝[>] t, F (q * Circle.exp u) = l := by
  have ht : Tendsto (fun u => u - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,
      eventually_nhdsWithin_of_forall fun u hu => mem_Ioi.2 (sub_pos.2 (mem_Ioi.1 hu))⟩
    have := (continuous_id.sub continuous_const).tendsto' (f := fun u : ℝ => u - t) t 0 (sub_self t)
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [ht.eventually h] with u hu
  rwa [mul_assoc, ← Circle.exp_add, show t + (u - t) = u by ring] at hu

theorem exp_ne_one {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) : Circle.exp t ≠ 1 := fun h =>
  ht.1.ne' (Circle.exp_injOn_Ico (a := 0) (by rw [sub_zero]) ⟨ht.1.le, ht.2⟩
    ⟨le_rfl, Real.two_pi_pos⟩ (h.trans Circle.exp_zero.symm))

/-- **The label of an arc**: just after a special point `q` of a circle it is the same as just
before the next special point `x`, which may be `q` itself, if it is the same on both sides of every
other point. -/
theorem eq_of_after_of_before (h : ∀ ζ, ζ ≠ q → ζ ≠ x → ∃ l, Before F ζ l ∧ After F ζ l)
    (hq : After F q l) (hx : Before F x l') : l = l' := by
  obtain ⟨θ, h0, h2, rfl⟩ : ∃ θ, 0 < θ ∧ θ ≤ 2 * Real.pi ∧ q * Circle.exp θ = x := by
    by_cases hqx : q = x
    · exact ⟨2 * Real.pi, Real.two_pi_pos, le_rfl, by rw [Circle.exp_two_pi, mul_one, hqx]⟩
    · exact ⟨_, Circle.angleDiff_pos hqx, (Circle.angleDiff_lt_two_pi q x).le, by
        rw [mul_comm, Circle.exp_angleDiff_mul]⟩
  refine eq_of_sides (f := fun t => F (q * Circle.exp t)) h0 (fun t ht => ?_) hq hx.eventually
  obtain ⟨l, hb, ha⟩ := h (q * Circle.exp t)
    (fun h => exp_ne_one ⟨ht.1, ht.2.trans_le h2⟩ (mul_eq_left.1 h)) fun h => by
      refine exp_ne_one (t := θ - t) ⟨sub_pos.2 ht.2, by linarith [ht.1]⟩ ?_
      rw [Circle.exp_sub, ← mul_left_cancel h, div_self']
  refine ⟨l, ?_⟩
  rw [← Iio_union_Ioi, nhdsWithin_union, eventually_sup]
  exact ⟨hb.eventually, ha.eventually⟩

/-- A label that is locally constant near a point, except at the point itself, has a value just
after it. -/
theorem exists_after (h : ∀ᶠ η in 𝓝[≠] ζ, ∀ᶠ η' in 𝓝 η, F η' = F η) : ∃ l, After F ζ l := by
  have hc : Continuous fun t => ζ * Circle.exp t := continuous_const.mul Circle.exp.continuous
  have h1 : Tendsto (fun t => ζ * Circle.exp t) (𝓝[>] 0) (𝓝[≠] ζ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto' 0 ζ (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT Real.two_pi_pos] with t ht h
    exact exp_ne_one ht (mul_eq_left.1 h)
  obtain ⟨θ, hθ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.eventually h)
  have hconst : IsLocallyConstant fun t : Ioo (0 : ℝ) θ => F (ζ * Circle.exp t) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (hc.comp continuous_subtype_val).continuousAt.eventually (h2 t.2)
  have := Subtype.preconnectedSpace (isPreconnected_Ioo (a := (0 : ℝ)) (b := θ))
  refine ⟨F (ζ * Circle.exp (θ / 2)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hθ] with t ht
  exact hconst.apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨θ / 2, half_pos hθ, half_lt_self hθ⟩

/-- A label that is locally constant near a point, except at the point itself, has a value just
before it. -/
theorem exists_before (h : ∀ᶠ η in 𝓝[≠] ζ, ∀ᶠ η' in 𝓝 η, F η' = F η) : ∃ l, Before F ζ l := by
  have h1 : Tendsto (fun η : Circle => η⁻¹) (𝓝[≠] ζ⁻¹) (𝓝[≠] ζ) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_inv.tendsto' _ _ (inv_inv ζ)).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun η hη h => hη (inv_eq_iff_eq_inv.1 h)⟩
  obtain ⟨l, hl⟩ := exists_after (F := fun η => F η⁻¹) (ζ := ζ⁻¹) <| by
    filter_upwards [h1.eventually h] with η hη using continuous_inv.continuousAt.eventually hη
  refine ⟨l, hl.mono fun t ht => ?_⟩
  simpa only [mul_inv, inv_inv, ← Circle.exp_neg] using ht

end ComplementaryLemmas.GluingStage
