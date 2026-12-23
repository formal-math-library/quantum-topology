import Canon.Bridge.Proofs.Knot.Movie.SaddleZeros

/-!
# The directions in which the time of a saddle grows

At each critical point over the parallelogram the time grows or falls strictly with the distance
from the middle line at a fixed coordinate along it, with the same sign at the mirror image. At a
critical point on the middle line, at a time other than that of the change, it grows or falls
strictly along that line too.

## Main definitions

* `Canon.LinkCobordism.HasRadialSign`, `Canon.LinkCobordism.HasAxialSign`.

## Main results

* `Canon.LinkCobordism.IsSaddleShape.exists_radialSign`,
  `Canon.LinkCobordism.IsSaddleShape.exists_axialSign`;
* `Canon.LinkCobordism.IsSaddleShape.hasRadialSign_mirror`;
* `Canon.LinkCobordism.IsSaddleShape.hasRadialSign_of_zero`.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Canon.LinkCobordism

variable {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ} {h : ℝ} {L₀ L₁ : Link} {S : LinkCobordism L₀ L₁} {τ σ : ℝ}
  {γ : ℝ → ℝ → ℝ} {p : SpaceTime} {U : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}

/-- Near `p` the time changes with the sign `s` as the distance from the middle line grows at a
fixed second coordinate. -/
def HasRadialSign (S : LinkCobordism L₀ L₁) (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (p : SpaceTime) (s : ℝ) :
    Prop :=
  ∀ᶠ x in 𝓝[S.carrier] p ×ˢ 𝓝[S.carrier] p, (squareCoords e x.1).2 = (squareCoords e x.2).2 →
    (squareCoords e x.1).1 ^ 2 < (squareCoords e x.2).1 ^ 2 → 0 < s * (x.2.2 - x.1.2)

/-- Near `p` the time changes with the sign `s` along the middle line. -/
def HasAxialSign (S : LinkCobordism L₀ L₁) (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (p : SpaceTime) (s : ℝ) :
    Prop :=
  ∀ᶠ x in 𝓝[S.carrier] p ×ˢ 𝓝[S.carrier] p, (squareCoords e x.1).1 = 0 →
    (squareCoords e x.2).1 = 0 → (squareCoords e x.1).2 < (squareCoords e x.2).2 →
      0 < s * (x.2.2 - x.1.2)

namespace IsSquareGraph

variable (hG : S.IsSquareGraph e h p U f)
include hG

theorem eq_squarePoint : p = squarePoint e h (squareCoords e p) (f (squareCoords e p)) := by
  rw [hG.apply_coords]
  exact Canon.eq_squarePoint hG.height

/-- The lift of nearby coordinates to the graph tends to the point. -/
theorem tendsto_lift : Tendsto (fun z => squarePoint e h z (f z)) (𝓝 (squareCoords e p))
    (𝓝[S.carrier] p) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, (hG.isOpen.eventually_mem hG.mem).mono hG.mem_carrier⟩
  have hf : ContinuousAt f (squareCoords e p) :=
    hG.contDiffOn.continuousOn.continuousAt (hG.isOpen.mem_nhds hG.mem)
  have := ((continuous_squarePoint e h).continuousAt
    (x := (squareCoords e p, f (squareCoords e p)))).tendsto.comp
    (tendsto_id.prodMk_nhds hf.tendsto)
  rwa [← hG.eq_squarePoint] at this

end IsSquareGraph

/-- Only one nought-free sign is the radial one of a point with a graph. -/
theorem HasRadialSign.unique (hG : S.IsSquareGraph e h p U f) {s s' : ℝ}
    (hs : S.HasRadialSign e p s) (hs' : S.HasRadialSign e p s') : 0 < s * s' := by
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ 0 ≤ ρ * (squareCoords e p).1 := by
    rcases le_total 0 (squareCoords e p).1 with h0 | h0
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  have hz : ∀ k : ℝ, Tendsto (fun r : ℝ => squareCoords e p + ((ρ * (k * r), 0) : ℝ × ℝ))
      (𝓝[>] 0) (𝓝 (squareCoords e p)) := fun k =>
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have ht := (hG.tendsto_lift.comp (hz 1)).prodMk (hG.tendsto_lift.comp (hz 2))
  obtain ⟨r, ⟨h₁, h₂⟩, hr : 0 < r⟩ := ((ht.eventually (hs.and hs')).and self_mem_nhdsWithin).exists
  simp only [Function.comp_apply, squareCoords_squarePoint, squarePoint_snd, Prod.snd_add,
    Prod.fst_add, add_zero, forall_const] at h₁ h₂
  have hlt : ((squareCoords e p).1 + ρ * (1 * r)) ^ 2 < ((squareCoords e p).1 + ρ * (2 *
      r)) ^ 2 := by
    have hρ2 : ρ ^ 2 = 1 := by rcases hρ with rfl | rfl <;> norm_num
    nlinarith [mul_nonneg hρp hr.le, mul_pos hr hr]
  have a₁ := h₁ hlt
  have a₂ := h₂ hlt
  nlinarith [mul_pos a₁ a₂, sq_nonneg (f (squareCoords e p + (ρ * (2 * r), 0)) -
    f (squareCoords e p + (ρ * (1 * r), 0)))]

/-- Only one sign is the axial one of a point on the middle line with a graph. -/
theorem HasAxialSign.unique (hG : S.IsSquareGraph e h p U f) (h0 : (squareCoords e p).1 = 0)
    {s s' : ℝ} (hs : S.HasAxialSign e p s) (hs' : S.HasAxialSign e p s') : 0 < s * s' := by
  have hz : ∀ k : ℝ, Tendsto (fun r : ℝ => squareCoords e p + ((0, k * r) : ℝ × ℝ))
      (𝓝[>] 0) (𝓝 (squareCoords e p)) := fun k =>
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have ht := (hG.tendsto_lift.comp (hz 1)).prodMk (hG.tendsto_lift.comp (hz 2))
  obtain ⟨r, ⟨h₁, h₂⟩, hr : 0 < r⟩ := ((ht.eventually (hs.and hs')).and self_mem_nhdsWithin).exists
  simp only [Function.comp_apply, squareCoords_squarePoint, squarePoint_snd, Prod.snd_add,
    Prod.fst_add, h0, add_zero, forall_const] at h₁ h₂
  have a₁ := h₁ (by linarith)
  have a₂ := h₂ (by linarith)
  nlinarith [mul_pos a₁ a₂, sq_nonneg (f (squareCoords e p + (0, 2 * r)) -
    f (squareCoords e p + (0, 1 * r)))]

namespace IsSaddleShape

/-- The mirror image in the middle line takes nearby points of the surface to points of it. -/
theorem tendsto_mirror (hS : S.IsSaddleShape e h τ σ γ)
    (hi : squareCoords e p ∈ interior profileSquare) :
    Tendsto (fun w => squarePoint e h (-(squareCoords e w).1, (squareCoords e w).2) w.2)
      (𝓝[S.carrier] p)
      (𝓝[S.carrier] squarePoint e h (-(squareCoords e p).1, (squareCoords e p).2) p.2) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(((continuous_squarePoint e h).comp
    ((((continuous_squareCoords e).fst.neg).prodMk (continuous_squareCoords e).snd).prodMk
      continuous_snd)).tendsto p).mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [hS.eventually_flat hi, self_mem_nhdsWithin] with w ⟨hwi, _, hwsq⟩ hwS
  have hz : (-(squareCoords e w).1, (squareCoords e w).2) ∈ profileSquare :=
    ⟨⟨by linarith [(interior_subset hwi).1.2], by linarith [(interior_subset hwi).1.1]⟩,
      (interior_subset hwi).2⟩
  exact (hS.squarePoint_mem_iff hz (S.mem_slab w hwS)).2 (by simpa using hwsq)

/-- Mirror images have the same radial signs. -/
theorem hasRadialSign_mirror (hS : S.IsSaddleShape e h τ σ γ) {z : ℝ × ℝ} {t s : ℝ}
    (hz : z ∈ interior profileSquare)
    (hs : S.HasRadialSign e (squarePoint e h z t) s) :
    S.HasRadialSign e (squarePoint e h (-z.1, z.2) t) s := by
  have hz' : squareCoords e (squarePoint e h (-z.1, z.2) t) ∈ interior profileSquare := by
    rw [squareCoords_squarePoint, interior_profileSquare] at *
    exact ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
  have ht := hS.tendsto_mirror hz'
  simp only [squareCoords_squarePoint, squarePoint_snd, neg_neg, Prod.mk.eta] at ht
  refine (((ht.comp tendsto_fst).prodMk (ht.comp tendsto_snd)).eventually hs).mono
    fun x hx e₁ e₂ => ?_
  simpa [e₁, e₂] using hx

/-- On the middle line a graph is even in the distance from it. -/
theorem eventually_even (hS : S.IsSaddleShape e h τ σ γ) (hG : S.IsSquareGraph e h p U f)
    (h0 : (squareCoords e p).1 = 0) :
    ∀ᶠ z in 𝓝 (squareCoords e p), f (-z.1, z.2) = f z := by
  have hmir := hS.tendsto_mirror (hG.subset hG.mem)
  rw [h0, neg_zero, show ((0 : ℝ), (squareCoords e p).2) = squareCoords e p from Prod.ext h0.symm
      rfl,
    ← Canon.eq_squarePoint hG.height] at hmir
  filter_upwards [(hmir.comp hG.tendsto_lift).eventually hG.eventually_mem] with z hz
  simp only [Function.comp_apply, squareCoords_squarePoint, squarePoint_snd] at hz
  exact (congrArg Prod.snd hz.2).symm

/-- A critical point over the open parallelogram has a radial sign. -/
theorem exists_radialSign (hS : S.IsSaddleShape e h τ σ γ) (hp : S.IsCriticalPoint p)
    (hi : squareCoords e p ∈ interior profileSquare) (hint : p.2 ∈ Ioo (0 : ℝ) 1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ S.HasRadialSign e p s := by
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph hp hi hint
  set z₀ := squareCoords e p with hz₀
  obtain ⟨ρ, hρ, hρp⟩ : ∃ ρ : ℝ, (ρ = 1 ∨ ρ = -1) ∧ 0 ≤ ρ * z₀.1 := by
    rcases le_total 0 z₀.1 with h0 | h0
    · exact ⟨1, .inl rfl, by linarith⟩
    · exact ⟨-1, .inr rfl, by linarith⟩
  set r₀ := ρ * z₀.1
  have hρr : ρ * r₀ = z₀.1 := by rcases hρ with rfl | rfl <;> simp [r₀]
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hG.isOpen.mem_nhds hG.mem)
  obtain ⟨ζ, hζ, hζη⟩ : ∃ ζ : ℝ, 0 < ζ ∧ ζ < η := ⟨η / 2, by linarith, by linarith⟩
  set a := max (r₀ - ζ) 0
  set b := r₀ + ζ
  have hab : a < b := max_lt (by linarith) (by linarith)
  have ha0 : 0 ≤ a := le_max_right _ _
  have hmem : ∀ r ∈ Icc a b, ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ), (ρ * r, q) ∈ U := fun r hr q hq => by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq,
      ← hρr, ← mul_sub, abs_mul, abs_lt (a := q - z₀.2)]
    have : |ρ| = 1 := by rcases hρ with rfl | rfl <;> simp
    rw [this, one_mul, abs_lt]
    exact ⟨⟨by linarith [hr.1, le_max_left (r₀ - ζ) 0], by linarith [hr.2]⟩,
      by linarith [hq.1], by linarith [hq.2]⟩
  have hinj : ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ), InjOn (fun r => f (ρ * r, q)) (Icc a b) := by
    intro q hq r hr u hu (he : f (ρ * r, q) = f (ρ * u, q))
    have h₁ := (hU _ (hmem r hr q hq)).2.2
    rw [he, ← (hU _ (hmem u hu q hq)).2.2] at h₁
    have h₂ : r ^ 2 = u ^ 2 := by rcases hρ with rfl | rfl <;> simpa using h₁
    exact (pow_left_inj₀ (ha0.trans hr.1) (ha0.trans hu.1) two_ne_zero).1 h₂
  have hcont : ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ), ContinuousOn (fun r => f (ρ * r, q)) (Icc a b) :=
    fun q hq => hG.contDiffOn.continuousOn.comp (by fun_prop) fun r hr => hmem r hr q hq
  -- the sign is the same for all the second coordinates
  set F : ℝ → ℝ := fun q => f (ρ * b, q) - f (ρ * a, q)
  have hFc : ContinuousOn F (Icc (z₀.2 - ζ) (z₀.2 + ζ)) :=
    (hG.contDiffOn.continuousOn.comp (by fun_prop)
      fun q hq => hmem b (right_mem_Icc.2 hab.le) q hq).sub
      (hG.contDiffOn.continuousOn.comp (by fun_prop)
        fun q hq => hmem a (left_mem_Icc.2 hab.le) q hq)
  have hFne : ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ), F q ≠ 0 := fun q hq h0 =>
    hab.ne' (hinj q hq (right_mem_Icc.2 hab.le) (left_mem_Icc.2 hab.le) (sub_eq_zero.1 h0))
  obtain ⟨s, hs, hsF⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 +
      ζ), 0 < s * F q := by
    have hconst : (∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ), 0 < F q) ∨
        ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ), F q < 0 := by
      by_contra hn
      push Not at hn
      obtain ⟨⟨q, hq, hq0⟩, u, hu, hu0⟩ := hn
      obtain ⟨w, hw, hw0⟩ := (isPreconnected_Icc.image _ hFc).Icc_subset (mem_image_of_mem F hq)
        (mem_image_of_mem F hu) (⟨hq0, hu0⟩ : (0 : ℝ) ∈ Icc (F q) (F u))
      exact hFne w hw hw0
    rcases hconst with hc | hc
    · exact ⟨1, .inl rfl, fun q hq => by linarith [hc q hq]⟩
    · exact ⟨-1, .inr rfl, fun q hq => by linarith [hc q hq]⟩
  have hmono : ∀ q ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ),
      StrictMonoOn (fun r => s * f (ρ * r, q)) (Icc a b) := fun q hq => by
    have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    rcases ((continuousOn_const (c := s)).mul (hcont q hq)).strictMonoOn_of_injOn_Icc' hab.le
      (fun r hr u hu he => hinj q hq hr hu (mul_left_cancel₀ hs0 he)) with hm | hm
    · exact hm
    · have h1 := hm (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
      have h2 := hsF q hq
      simp only [F, Pi.mul_apply] at h1 h2
      linarith
  refine ⟨s, hs, ?_⟩
  have hev : ∀ᶠ w in 𝓝[S.carrier] p, (squareCoords e w).2 ∈ Icc (z₀.2 - ζ) (z₀.2 + ζ) ∧
      ∃ r ∈ Icc a b, (squareCoords e w).1 ^ 2 = r ^ 2 ∧ w.2 = f (ρ * r, (squareCoords e w).2) := by
    have hsym : ∀ᶠ z in 𝓝 z₀, ρ * z.1 < 0 → f (-z.1, z.2) = f z := by
      by_cases h0 : z₀.1 = 0
      · exact (hS.eventually_even hG h0).mono fun z hz _ => hz
      · have hpos : 0 < ρ * z₀.1 := hρp.lt_of_ne fun e' => by
          rcases mul_eq_zero.1 e'.symm with e'' | e''
          · rcases hρ with rfl | rfl <;> norm_num at e''
          · exact h0 e''
        exact ((continuous_fst.const_mul ρ).continuousAt.eventually_const_lt
          (show 0 < ρ * z₀.1 from hpos)).mono fun z hz hlt => absurd hlt hz.le.not_gt
    have hc := (continuous_squareCoords e).continuousAt (x := p)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hc.eventually hsym),
      eventually_nhdsWithin_of_eventually_nhds (hc.eventually (Metric.ball_mem_nhds z₀ hζ)),
      hG.eventually_mem] with w hwsym hwball hwG
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hwball
    have ht : w.2 = f (squareCoords e w) := congrArg Prod.snd hwG.2
    refine ⟨⟨by linarith [hwball.2.1], by linarith [hwball.2.2]⟩, |(squareCoords e w).1|, ?_,
      (sq_abs _).symm, ?_⟩
    · refine ⟨max_le ?_ (abs_nonneg _), ?_⟩
      · rcases hρ with rfl | rfl <;> simp only [r₀] <;>
          linarith [le_abs_self (squareCoords e w).1, neg_abs_le (squareCoords e w).1, hwball.1.1,
            hwball.1.2]
      · show _ ≤ r₀ + ζ
        rw [abs_le]
        rcases hρ with rfl | rfl <;> simp only [r₀] at hρp ⊢ <;>
          constructor <;> linarith [hwball.1.1, hwball.1.2]
    · rw [ht]
      rcases lt_or_ge (ρ * (squareCoords e w).1) 0 with hneg | hnn
      · have : ρ * |(squareCoords e w).1| = -(squareCoords e w).1 := by
          rcases hρ with rfl | rfl
          · rw [abs_of_neg (by linarith)]; ring
          · rw [abs_of_pos (by linarith)]; ring
        rw [this, hwsym hneg]
      · have : ρ * |(squareCoords e w).1| = (squareCoords e w).1 := by
          rcases hρ with rfl | rfl
          · rw [abs_of_nonneg (by linarith)]; ring
          · rw [abs_of_nonpos (by linarith)]; ring
        rw [this]
  filter_upwards [hev.prod_mk hev] with x ⟨⟨hq₁, r₁, hr₁, hs₁, ht₁⟩, _, r₂, hr₂, hs₂, ht₂⟩ heq hlt
  rw [hs₁, hs₂] at hlt
  have hr : r₁ < r₂ := lt_of_pow_lt_pow_left₀ 2 (ha0.trans hr₂.1) hlt
  have := hmono _ hq₁ hr₁ hr₂ hr
  rw [ht₁, ht₂, ← heq]
  linarith

/-- A critical point on the middle line at a time other than that of the change has an axial
sign. -/
theorem exists_axialSign (hS : S.IsSaddleShape e h τ σ γ) (hp : S.IsCriticalPoint p)
    (hi : squareCoords e p ∈ interior profileSquare) (hint : p.2 ∈ Ioo (0 : ℝ) 1)
    (h0 : (squareCoords e p).1 = 0) (hne : p.2 ≠ τ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ S.HasAxialSign e p s := by
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph hp hi hint
  set q₀ := (squareCoords e p).2
  have hz₀ : squareCoords e p = ((0 : ℝ), q₀) := Prod.ext h0 rfl
  have hfq : f (0, q₀) = p.2 := hz₀ ▸ hG.apply_coords
  have hsq := (hS.height_and_sq hp.1 (interior_subset hi)).2
  rw [h0] at hsq
  have hzero : γ q₀ p.2 = 0 := by simpa using hsq.symm
  have hside : 0 < σ * (p.2 - τ) :=
    (hS.side_nonneg_of_zero (interior_subset hi).2 (S.mem_slab p hp.1) hzero).lt_of_ne fun e' =>
      hne (by rcases hS.sign with rfl | rfl <;> linarith)
  -- a negative place
  obtain ⟨q₁, q₂, h₁, h₁₂, h₂, hiff⟩ := hS.cut p.2 (S.mem_slab p hp.1) hside
  obtain ⟨c, hcdef⟩ : ∃ c, c = (q₁ + q₂) / 2 := ⟨_, rfl⟩
  have hcI : c ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hc : (c, p.2) ∉ profileDomain γ := fun hm =>
    absurd hm.2.2 (not_le.2 ((hiff c hcI).1.2 ⟨by linarith, by linarith⟩))
  have hcq : c ≠ q₀ := fun e' => by
    rcases (hiff q₀ (interior_subset hi).2).2.1 hzero with u | u <;> linarith
  have hd : 0 < |c - q₀| := abs_pos.2 (sub_ne_zero.2 hcq)
  have hline : Continuous fun u : ℝ => ((0 : ℝ), u) := Continuous.prodMk_right 0
  have hgc : ContinuousAt (fun u => f (0, u)) q₀ :=
    (hG.contDiffOn.continuousOn.continuousAt (hG.isOpen.mem_nhds (hz₀ ▸ hG.mem))).comp
      hline.continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hline.continuousAt.eventually (hG.isOpen.mem_nhds (show ((0 : ℝ), q₀) ∈ U from hz₀ ▸
        hG.mem))).and
      (((continuous_abs.comp (continuous_sub_right q₀)).continuousAt.eventually_lt
          continuousAt_const
          (show |q₀ - q₀| < |c - q₀| by simpa using hd)).and
        ((hgc.eventually_ne (y := τ) (by simpa [hfq] using hne)).and
          ((continuousAt_const.prodMk hgc).eventually
            (hS.continuousOn_profile.1.isOpen_compl.mem_nhds
              (show ((c, f (0, q₀)) : ℝ × ℝ) ∈ (profileDomain γ)ᶜ by rwa [hfq]))))))
  have hinj : InjOn (fun u => f (0, u)) (Icc (q₀ - η / 2) (q₀ + η / 2)) := by
    have hI : ∀ u ∈ Icc (q₀ - η / 2) (q₀ + η / 2), u ∈ Metric.ball q₀ η := fun u hu => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    intro u hu v hv (he : f (0, u) = f (0, v))
    by_contra huv
    wlog hlt : u < v generalizing u v
    · exact this hv hu he.symm (Ne.symm huv) ((not_lt.1 hlt).lt_of_ne (Ne.symm huv))
    obtain ⟨huU, hud, huτ, huc⟩ := hball u (hI u hu)
    obtain ⟨hvU, hvd, -, -⟩ := hball v (hI v hv)
    obtain ⟨hus, hut, hue⟩ := hU _ huU
    obtain ⟨hvs, -, hve⟩ := hU _ hvU
    have hu0 : γ u (f (0, u)) = 0 := by simpa using hue.symm
    have hv0 : γ v (f (0, u)) = 0 := by rw [he]; simpa using hve.symm
    refine huc ⟨hcI, hut, ?_⟩
    -- outside the two zeros the profile is not negative
    show 0 ≤ γ c (f (0, u))
    by_contra hneg
    have hcut : 0 < σ * (f (0, u) - τ) :=
      (hS.side_nonneg_of_zero hus.2 hut hu0).lt_of_ne fun e' =>
        huτ (by rcases hS.sign with rfl | rfl <;> linarith)
    obtain ⟨w₁, w₂, -, hw, -, hw'⟩ := hS.cut _ hut hcut
    obtain ⟨hc₁, hc₂⟩ := (hw' c hcI).1.1 (not_le.1 hneg)
    have hud' := abs_lt.1 hud
    have hvd' := abs_lt.1 hvd
    rcases (hw' u hus.2).2.1 hu0 with rfl | rfl <;>
      rcases (hw' v hvs.2).2.1 hv0 with rfl | rfl <;>
      rcases le_or_gt q₀ c with e' | e' <;>
      first
        | linarith
        | (rw [abs_of_nonneg (sub_nonneg.2 e')] at hud' hvd'; linarith)
        | (rw [abs_of_neg (sub_neg.2 e')] at hud' hvd'; linarith)
  have hcI' : ContinuousOn (fun u => f (0, u)) (Icc (q₀ - η / 2) (q₀ + η / 2)) :=
    hG.contDiffOn.continuousOn.comp hline.continuousOn fun u hu => (hball u (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2])).1
  have hev : ∀ᶠ w in 𝓝[S.carrier] p, (squareCoords e w).1 = 0 →
      (squareCoords e w).2 ∈ Icc (q₀ - η / 2) (q₀ + η / 2) ∧
        w.2 = f (0, (squareCoords e w).2) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((continuous_squareCoords e).snd.continuousAt.eventually
        (Metric.ball_mem_nhds q₀ (half_pos hη))), hG.eventually_mem] with w hw hwG h0'
    rw [Real.dist_eq, abs_lt] at hw
    refine ⟨⟨by linarith, by linarith⟩, (congrArg Prod.snd hwG.2).trans (congrArg f ?_)⟩
    exact Prod.ext h0' rfl
  rcases hcI'.strictMonoOn_of_injOn_Icc' (by linarith) hinj with hm | hm
  · refine ⟨1, .inl rfl, (hev.prod_mk hev).mono fun x hx e₁ e₂ hlt => ?_⟩
    rw [(hx.1 e₁).2, (hx.2 e₂).2, one_mul]
    exact sub_pos.2 (hm (hx.1 e₁).1 (hx.2 e₂).1 hlt)
  · refine ⟨-1, .inr rfl, (hev.prod_mk hev).mono fun x hx e₁ e₂ hlt => ?_⟩
    rw [(hx.1 e₁).2, (hx.2 e₂).2]
    linarith [hm (hx.1 e₁).1 (hx.2 e₂).1 hlt]

/-- At a zero at the time of the change the time falls, seen from the side of the cut, away from the
middle line. -/
theorem hasRadialSign_of_zero (hS : S.IsSaddleShape e h τ σ γ) {a b q : ℝ}
    (hiff : ∀ u ∈ Icc (-1 : ℝ) 1, γ u τ = 0 ↔ u ∈ Icc a b) (ha : -1 < a) (hb : b < 1)
    (hq : q ∈ Icc (-1 : ℝ) 1) (hz : γ q τ = 0) :
    S.HasRadialSign e (squarePoint e h (0, q) τ) (-σ) := by
  obtain ⟨hi, -⟩ := hS.squarePoint_zero_mem hq hz
  set P := squarePoint e h ((0 : ℝ), q) τ
  have hcP : squareCoords e P = (0, q) := squareCoords_squarePoint _ _
  have hcrit := hS.isCriticalPoint_of_zero hq hz
  obtain ⟨s, hs, hrad⟩ := hS.exists_radialSign hcrit (by rw [hcP]; exact hi) hS.time_mem
  rcases eq_or_ne s (-σ) with rfl | hne
  · exact hrad
  exfalso
  have hsσ : s = σ := by
    rcases hs with rfl | rfl <;> rcases hS.sign with rfl | rfl <;> first | rfl | norm_num at hne
  obtain ⟨hqa, hqb⟩ := (hiff q hq).1 hz
  have hbI : b ∈ Icc (-1 : ℝ) 1 := ⟨hq.1.trans hqb, hb.le⟩
  have haI : a ∈ Icc (-1 : ℝ) 1 := ⟨ha.le, hqa.trans hq.2⟩
  obtain ⟨ε₂, hε₂, hev₂⟩ := hS.exists_zero_right hbI ((hiff b hbI).2 ⟨hqa.trans hqb, le_rfl⟩)
    (fun ζ hζ => ⟨b + min ζ (1 - b) / 2, ⟨by linarith [lt_min hζ (sub_pos.2 hb)],
      by linarith [min_le_left ζ (1 - b)]⟩, fun h0 => by
        have := (hiff _ ⟨by linarith [hbI.1, lt_min hζ (sub_pos.2 hb)],
          by linarith [min_le_right ζ (1 - b)]⟩).1 h0
        linarith [this.2, lt_min hζ (sub_pos.2 hb)]⟩) one_pos
  obtain ⟨ε₁, hε₁, hev₁⟩ := hS.exists_zero_left haI ((hiff a haI).2 ⟨le_rfl, hqa.trans hqb⟩)
    (fun ζ hζ => ⟨a - min ζ (a + 1) / 2, ⟨by linarith [min_le_left ζ (a + 1)],
      by linarith [lt_min hζ (show 0 < a + 1 by linarith)]⟩, fun h0 => by
        have := (hiff _ ⟨by linarith [min_le_right ζ (a + 1)],
          by linarith [haI.2, lt_min hζ (show 0 < a + 1 by linarith)]⟩).1 h0
        linarith [this.1, lt_min hζ (show 0 < a + 1 by linarith)]⟩) one_pos
  obtain ⟨U, f, hG, -, hU⟩ := hS.exists_squareGraph hcrit (by rw [hcP]; exact hi) hS.time_mem
  have hfq : f (0, q) = τ := by simpa [P] using hG.apply_coords
  have hr : Tendsto (fun r : ℝ => ((r, q) : ℝ × ℝ)) (𝓝[>] 0) (𝓝 (squareCoords e P)) := by
    rw [hcP]
    exact (Continuous.tendsto' (by fun_prop) 0 _ rfl).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ z in 𝓝 (squareCoords e P), σ * (f z - τ) < min ε₁ ε₂ :=
    (continuousAt_const.mul ((hG.contDiffOn.continuousOn.continuousAt
      (hG.isOpen.mem_nhds hG.mem)).sub continuousAt_const)).eventually_lt continuousAt_const
      (by simp [hfq, hε₁, hε₂])
  have hpair := (((hG.tendsto_lift.mono_left le_rfl).comp
    (tendsto_const_nhds (x := squareCoords e P))).prodMk (hG.tendsto_lift.comp hr)).eventually hrad
  obtain ⟨r, ⟨⟨hrp, hrU⟩, hrs⟩, hr0 : 0 < r⟩ := (((hpair.and
    (hr.eventually (hG.isOpen.mem_nhds hG.mem))).and (hr.eventually hsmall)).and
    self_mem_nhdsWithin).exists
  simp only [Function.comp_apply, squareCoords_squarePoint, squarePoint_snd, hcP, hfq] at hrp
  have hside : 0 < σ * (f (r, q) - τ) := hsσ ▸ hrp trivial (by nlinarith)
  obtain ⟨-, hft, hfe⟩ := hU _ hrU
  obtain ⟨z₁, hz₁, hz₁I, hz₁0⟩ := hev₁ _ hside (hrs.trans_le (min_le_left _ _))
  obtain ⟨z₂, hz₂, hz₂I, hz₂0⟩ := hev₂ _ hside (hrs.trans_le (min_le_right _ _))
  have := hS.neg_between hft (fun e' => by simp [e'] at hside) hz₁I hz₂I hz₁0 hz₂0 (c := q)
    (hz₁.2.trans_le hqa) (hqb.trans_lt hz₂.1)
  simp only at hfe
  nlinarith

end IsSaddleShape

end Canon.LinkCobordism

end
