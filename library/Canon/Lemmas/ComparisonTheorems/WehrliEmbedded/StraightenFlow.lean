/-
The flow that climbs along a surface in the solid cylinder near the two discs.
-/
import Canon.Lemmas.Analysis.BoundedFlow
import Canon.Lemmas.Analysis.FlowInvariance
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.StraightenField
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The flow of a climbing field

The flow of a field with vertical component `1` raises every point at unit speed.  If the field is
tangent to a surface in the solid cylinder near the two discs, and vertical on the side wall, then
the flow carries the curves in which the surface meets the horizontal discs to each other there.

## Main results

* `ComparisonTheorems.WehrliEmbedded.exists_climbing_flow`: the flow.
-/

open Set Metric Filter Topology Function BarNatan.CylinderCobordism
open scoped ContDiff NNReal

namespace ComparisonTheorems.WehrliEmbedded

variable {C : Set (ℂ × ℝ)}

/-- **Invariance between two levels.**  The height `σ * x.2`, for `σ = 1` or `σ = -1`, grows at unit
speed along the solutions of the field `W`.  If through every point of the closed set `S` between
the heights `a` and `b` a curve in `S` starts in the direction of `W`, then a solution that starts
there in `S` stays in `S` up to the height `b`. -/
theorem mem_of_startsIn {W : ℂ × ℝ → ℂ × ℝ} {K : ℝ≥0} (hK : LipschitzWith K W) {σ : ℝ}
    (hσ : ∀ x, σ * (W x).2 = 1) {S : Set (ℂ × ℝ)} (hS : IsClosed S) {a b : ℝ}
    (h : ∀ x ∈ S, a ≤ σ * x.2 → σ * x.2 < b → StartsIn S x (W x)) {γ : ℝ → ℂ × ℝ}
    (hγ : ∀ t, HasDerivAt γ (W (γ t)) t) (h0 : γ 0 ∈ S) (ha : a ≤ σ * (γ 0).2) {T : ℝ} (hT : 0 ≤ T)
    (hb : σ * (γ 0).2 + T ≤ b) : γ T ∈ S := by
  have hlev : ∀ t, σ * (γ t).2 = σ * (γ 0).2 + t := fun t => by
    have hd : ∀ s, HasDerivAt (fun s => σ * (γ s).2 - s) 0 s := fun s => by
      have h1 : HasDerivAt (fun s => (γ s).2) (W (γ s)).2 s := (hγ s).snd
      refine ((h1.const_mul σ).sub (hasDerivAt_id s)).congr_deriv ?_
      rw [hσ, sub_self]
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp only [sub_zero] at h
    linarith
  -- the part of the set above the height `a`, and all points from the height `b` on
  let R : Set (ℂ × ℝ) := S ∩ {x | a ≤ σ * x.2} ∪ {x | b ≤ σ * x.2}
  have hR : IsClosed R := (hS.inter (isClosed_le continuous_const (by fun_prop))).union
    (isClosed_le continuous_const (by fun_prop))
  have htan : ∀ x ∈ R, StartsIn R x (W x) := fun x hx => by
    by_cases hxb : b ≤ σ * x.2
    · refine ⟨fun s => x + s • W x, by simp, ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with s hs
        refine Or.inr ?_
        have h1 : σ * (x + s • W x).2 = σ * x.2 + s * (σ * (W x).2) := by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          ring
        show b ≤ σ * (x + s • W x).2
        rw [h1, hσ]
        linarith [mem_Ioi.1 hs]
      · simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (W x)).const_add x).hasDerivWithinAt
    · obtain ⟨hxS, hxa⟩ := hx.resolve_right hxb
      obtain ⟨δ, rfl, hδ, hδ'⟩ := h x hxS hxa (not_le.1 hxb)
      refine ⟨δ, rfl, ?_, hδ'⟩
      have h1 : HasDerivWithinAt (fun s => (δ s).2) (W (δ 0)).2 (Ici 0) 0 := hδ'.snd
      have h2 : HasDerivWithinAt (fun s => σ * (δ s).2) 1 (Ici 0) 0 :=
        (h1.const_mul σ).congr_deriv (hσ _)
      filter_upwards [hδ, eventually_lt_of_hasDerivWithinAt h2 one_pos] with s hs hs'
      exact Or.inl ⟨hs, le_trans hxa (le_of_lt hs')⟩
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun t => (hγ t).continuousAt
  have hmem : ∀ t ∈ Icc (0 : ℝ) T, γ t ∈ R := fun t ht =>
    FlowInvariance.mem_of_subtangent hK hR htan hc.continuousOn
      (fun s _ => (hγ s).hasDerivWithinAt) (Or.inl ⟨h0, ha⟩) t ht
  have hlt : ∀ t, 0 ≤ t → t < T → γ t ∈ S := fun t h1 h2 =>
    ((hmem t ⟨h1, h2.le⟩).resolve_right fun h3 => by
      have h4 : b ≤ σ * (γ t).2 := h3
      rw [hlev] at h4
      linarith).1
  rcases hT.eq_or_lt with rfl | hT'
  · exact h0
  · refine hS.mem_of_tendsto (b := 𝓝[<] T) (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ico_mem_nhdsLT hT'] with t ht
    exact hlt t ht.1 ht.2

/-- A flow raises every point at unit speed and moves the points of a closed set only inside this
set, as long as they stay in one of the two layers of height `ε` at the ends of the cylinder. -/
def KeepsNearEnds (Θ : ℝ → ℂ × ℝ → ℂ × ℝ) (ε : ℝ) (S : Set (ℂ × ℝ)) : Prop :=
  ∀ x ∈ S, ∀ t, x.2 ∈ Icc (0 : ℝ) 1 → x.2 + t ∈ Icc (0 : ℝ) 1 →
    (x.2 ≤ ε ∧ x.2 + t ≤ ε) ∨ (1 - ε ≤ x.2 ∧ 1 - ε ≤ x.2 + t) → Θ t x ∈ S

/-- The flow keeps a closed set near the ends if curves in the set start upwards and downwards in
the direction of the field. -/
theorem keepsNearEnds {V : ℂ × ℝ → ℂ × ℝ} {K : ℝ≥0} (hK : LipschitzWith K V) (hV : ∀ x, (V x).2 = 1)
    {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (h0 : ∀ x, Θ 0 x = x)
    (hΘ : ∀ t x, HasDerivAt (fun s => Θ s x) (V (Θ t x)) t) {ε : ℝ} {S : Set (ℂ × ℝ)}
    (hS : IsClosed S) (h : ∀ x ∈ S, x.2 ≤ ε ∨ 1 - ε ≤ x.2 →
      (x.2 < 1 → StartsIn S x (V x)) ∧ (0 < x.2 → StartsIn S x (-V x))) : KeepsNearEnds Θ ε S := by
  intro x hx t h1 h2 h3
  obtain ⟨a, b, ha, hb, hab, hxa, hxb, hta, htb⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧
      (b ≤ ε ∨ 1 - ε ≤ a) ∧ a ≤ x.2 ∧ x.2 ≤ b ∧ a ≤ x.2 + t ∧ x.2 + t ≤ b :=
    ⟨min x.2 (x.2 + t), max x.2 (x.2 + t), le_min h1.1 h2.1, max_le h1.2 h2.2,
      h3.imp (fun h => max_le h.1 h.2) fun h => le_min h.1 h.2, min_le_left _ _, le_max_left _ _,
      min_le_right _ _, le_max_right _ _⟩
  have hlay : ∀ u, a ≤ u → u ≤ b → u ≤ ε ∨ 1 - ε ≤ u := fun u hu hu' =>
    hab.imp (fun h => hu'.trans h) fun h => h.trans hu
  rcases le_total 0 t with ht | ht
  · refine mem_of_startsIn (γ := fun s => Θ s x) hK (σ := 1) (fun x => by rw [one_mul, hV]) hS
      (a := a) (b := b) (fun y hy hya hyb => ?_) (fun s => hΘ s x) (by rwa [h0]) ?_ ht ?_
    · rw [one_mul] at hya hyb
      exact (h y hy (hlay _ hya hyb.le)).1 (hyb.trans_le hb)
    · rwa [h0, one_mul]
    · rwa [h0, one_mul]
  · have hK' : LipschitzWith K fun x => -V x := hK.neg
    have h4 : ∀ s, HasDerivAt (fun s => Θ (-s) x) (-V (Θ (-s) x)) s := fun s => by
      simpa [Function.comp_def] using (hΘ (-s) x).scomp s (hasDerivAt_neg s)
    have h5 := mem_of_startsIn (γ := fun s => Θ (-s) x) hK' (σ := -1)
      (fun x => by simp [hV]) hS (a := -b) (b := -a) (fun y hy hya hyb => ?_) h4
      (by rwa [neg_zero, h0]) (by rw [neg_zero, h0]; linarith) (neg_nonneg.2 ht)
      (by rw [neg_zero, h0]; linarith)
    · rwa [neg_neg] at h5
    · exact (h y hy (hlay _ (by linarith) (by linarith))).2 (by linarith)

/-- The straight line from a point in the direction of a vector. -/
theorem hasDerivWithinAt_line (x v : ℂ × ℝ) :
    HasDerivWithinAt (fun s : ℝ => x + s • v) v (Ici 0) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x).hasDerivWithinAt

/-- A vertical segment starts upwards and downwards. -/
theorem startsIn_vertical {S : Set (ℂ × ℝ)} {x : ℂ × ℝ} (hx : x.2 ∈ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (x.1, t) ∈ S) :
    (x.2 < 1 → StartsIn S x (0, 1)) ∧ (0 < x.2 → StartsIn S x (-(0, 1))) := by
  refine ⟨fun h1 => ⟨_, ?_, ?_, hasDerivWithinAt_line x _⟩,
    fun h0 => ⟨_, ?_, ?_, hasDerivWithinAt_line x _⟩⟩
  · simp
  · filter_upwards [Ioc_mem_nhdsGT (sub_pos.2 h1)] with s hs
    have e : x + s • ((0 : ℂ), (1 : ℝ)) = (x.1, x.2 + s) := by ext1 <;> simp
    rw [e]
    exact h _ ⟨by linarith [hx.1, hs.1], by linarith [hs.2]⟩
  · simp
  · filter_upwards [Ioc_mem_nhdsGT h0] with s hs
    have e : x + s • -((0 : ℂ), (1 : ℝ)) = (x.1, x.2 - s) := by ext1 <;> simp [sub_eq_add_neg]
    rw [e]
    exact h _ ⟨by linarith [hs.2], by linarith [hx.2, hs.1]⟩

/-- **The climbing flow.**  A smooth flow raises every point at unit speed; near the two discs it
keeps the cylinder, the surface `C` and each vertical line of the side wall. -/
theorem exists_climbing_flow {B T₀ T₁ : Set ℂ} (hC : IsCobordism B T₀ T₁ C) :
    ∃ (ε : ℝ) (Θ : ℝ → ℂ × ℝ → ℂ × ℝ), 0 < ε ∧ ε < 1 / 2 ∧
      (∀ x ∈ C, x.2 ≤ ε ∨ 1 - ε ≤ x.2 → IsHorizontallyRegular C x) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ × ℝ => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t x, (Θ t x).2 = x.2 + t) ∧
      KeepsNearEnds Θ ε solidCylinder ∧ KeepsNearEnds Θ ε C ∧
      ∀ w : ℂ, ‖w‖ = 1 → KeepsNearEnds Θ ε ({w} ×ˢ Icc 0 1) := by
  obtain ⟨ε, ν, hε, hε', hν, h⟩ := exists_climbing_field hC
  obtain ⟨-, -, hCc, hCs, hCn, -, -, hw⟩ := id hC
  let χ : ContDiffBump (0 : ℂ × ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hχ : ∀ x ∈ solidCylinder, χ x = 1 := fun x hx => χ.one_of_mem_closedBall <| by
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    refine max_le ((mem_closedBall_zero_iff.1 hx.1).trans (by norm_num [χ])) ?_
    rw [Real.norm_eq_abs, abs_of_nonneg hx.2.1]
    exact hx.2.2.trans (by norm_num [χ])
  let Y : ℂ × ℝ → ℂ × ℝ := fun x => (χ x • ν x, 0)
  have hY : ContDiff ℝ ∞ Y := (χ.contDiff.smul hν).prodMk contDiff_const
  have hYc : HasCompactSupport Y := χ.hasCompactSupport.mono fun x hx => by
    rw [mem_support] at hx ⊢
    exact fun h0 => hx (by simp [Y, h0])
  obtain ⟨K, M, hK, hM⟩ := SmoothFlow.exists_lipschitzWith_bound (hY.of_le (by simp)) hYc
  let V : ℂ × ℝ → ℂ × ℝ := fun x => (0, 1) + Y x
  have hVK : LipschitzWith K V := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [V, dist_add_left] using hK.dist_le_mul x y
  have hVM : ∀ x, ‖V x‖ ≤ ((‖((0, 1) : ℂ × ℝ)‖₊ + M : ℝ≥0) : ℝ) := fun x => by
    push_cast
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hM x))
  obtain ⟨Θ, hΘs, h0, hΘ, hadd⟩ :=
    SmoothFlow.exists_contDiff_flow_of_bounded (contDiff_const.add hY) hVK hVM
  have hV2 : ∀ x, (V x).2 = 1 := fun x => by simp [V, Y]
  have hVν : ∀ x ∈ solidCylinder, V x = (ν x, 1) := fun x hx => by
    ext1 <;> simp [V, Y, hχ x hx]
  have hsnd : ∀ t x, (Θ t x).2 = x.2 + t := fun t x => by
    have hd : ∀ s, HasDerivAt (fun s => (Θ s x).2 - s) 0 s := fun s => by
      have h1 : HasDerivAt (fun s => (Θ s x).2) (V (Θ s x)).2 s := (hΘ s x).snd
      exact (h1.sub (hasDerivAt_id s)).congr_deriv (by rw [hV2, sub_self])
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    simp only [h0, sub_zero] at h
    linarith
  have hwall : ∀ x ∈ solidCylinder, x.2 ≤ ε ∨ 1 - ε ≤ x.2 → ‖x.1‖ = 1 → V x = (0, 1) :=
    fun x hx hl h1 => by rw [hVν x hx, (h x hx hl).2.2 h1]
  refine ⟨ε, Θ, hε, hε', fun x hx hl => (h x (hCs hx) hl).1 hx, hΘs, h0, hadd, hsnd,
    keepsNearEnds hVK hV2 h0 hΘ ((isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).isClosed
      fun x hx hl => ?_,
    keepsNearEnds hVK hV2 h0 hΘ hCc.isClosed fun x hx hl => ?_,
    fun w hw1 => keepsNearEnds hVK hV2 h0 hΘ (isClosed_singleton.prod isClosed_Icc)
      fun x hx hl => ?_⟩
  · rcases (mem_closedBall_zero_iff.1 hx.1).eq_or_lt with h1 | h1
    · rw [hwall x hx hl h1]
      exact startsIn_vertical hx.2 fun t ht => ⟨hx.1, ht⟩
    · refine ⟨fun h2 => ⟨_, by simp, eventually_mem_solidCylinder (hasDerivWithinAt_line x (V x))
        (by simpa using h1) (by simpa using hx.2) (fun _ => ?_) (fun h3 => ?_),
          hasDerivWithinAt_line x _⟩,
        fun h2 => ⟨_, by simp, eventually_mem_solidCylinder (hasDerivWithinAt_line x (-V x))
        (by simpa using h1) (by simpa using hx.2) (fun h3 => ?_) (fun _ => ?_),
          hasDerivWithinAt_line x _⟩⟩
      · rw [hV2]
        exact one_pos
      · simp only [zero_smul, add_zero] at h3
        exact absurd h3 h2.ne
      · simp only [zero_smul, add_zero] at h3
        exact absurd h3 h2.ne'
      · show -(V x).2 < 0
        rw [hV2]
        norm_num
  · have hxc := hCs hx
    rcases (mem_closedBall_zero_iff.1 hxc.1).eq_or_lt with h1 | h1
    · rw [hwall x hxc hl h1]
      exact startsIn_vertical hxc.2 fun t ht => (hw x.1 t h1).2 ⟨((hw x.1 x.2 h1).1 hx).1, ht⟩
    · obtain ⟨hr, ht, -⟩ := h x hxc hl
      obtain ⟨U, g, hU, hxU, hg, hv, heq⟩ := hr hx
      obtain ⟨v, -, hne⟩ := hv x hxU
      have hE : IsEquation C x g := ⟨hg, by
        filter_upwards [hU.mem_nhds hxU] with y hy
        have h1 : y ∈ C ∩ U ↔ y ∈ {x | x ∈ U ∧ x ∈ solidCylinder ∧ g x = 0} := by rw [heq]
        exact ⟨fun h => (h1.1 ⟨h, hy⟩).2, fun h => (h1.2 ⟨hy, h⟩).1⟩⟩
      have hne' : fderiv ℝ g x ≠ 0 := fun h => hne (by rw [h]; rfl)
      have hv0 : fderiv ℝ g x (V x) = 0 := by
        rw [hVν x hxc]
        refine ht hx g hg ?_
        filter_upwards [nhdsWithin_le_nhds hE.2, self_mem_nhdsWithin] with y hy hyC
        exact (hy.1 hyC).2
      refine ⟨fun h2 => startsIn_of_isEquation hE hx hne' hv0 h1 (fun _ => ?_)
        fun h3 => absurd h3 h2.ne,
        fun h2 => startsIn_of_isEquation hE hx hne' (by rw [map_neg, hv0, neg_zero]) h1
          (fun h3 => absurd h3 h2.ne') fun _ => ?_⟩
      · rw [hV2]
        exact one_pos
      · show -(V x).2 < 0
        rw [hV2]
        norm_num
  · obtain ⟨hx1, hx2⟩ := hx
    rw [mem_singleton_iff] at hx1
    rw [hwall x ⟨mem_closedBall_zero_iff.2 (by rw [hx1, hw1]), hx2⟩ hl (by rw [hx1, hw1])]
    exact startsIn_vertical hx2 fun t ht => ⟨hx1, ht⟩

end ComparisonTheorems.WehrliEmbedded
