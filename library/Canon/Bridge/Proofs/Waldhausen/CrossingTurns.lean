/-
Turns of loops crossing the core of a band.
-/
import Canon.Bridge.Proofs.Waldhausen.BandMoves
import Canon.Other.Proofs.Lemmas.Manifold.Circle.Turns

/-!
# Turns of loops crossing the core of a band

A band of a compact regular zero set gives a map of the zero set to the circle that takes the
value `exp π` on the core only.  A loop that leaves the core to one side, comes back from the
other and does not meet it in between turns non-trivially; a loop that lies in the core or off it
does not turn.

## Main results

* `WaldhausenSphere.Band.exists_circleMap`: the map of a band.
* `WaldhausenSphere.exists_class_turns`: the classes at a base point with the turns of a loop.
* `WaldhausenSphere.turns_ne_zero_of_crossing`, `WaldhausenSphere.turns_eq_zero_of_avoid`.
-/

open Set Metric Filter Function Topology Canon
open scoped Manifold ContDiff Real unitInterval

noncomputable section

namespace WaldhausenSphere

variable {X : Type*} [TopologicalSpace X]

/-- Angles less than one turn apart with one image on the circle are equal. -/
theorem eq_of_exp_eq {u v : ℝ} (h : Circle.exp u = Circle.exp v) (huv : |u - v| < 2 * π) :
    u = v := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| < 1 := by
    have h2 : |(m : ℝ) * (2 * π)| < 2 * π := by
      rw [show (m : ℝ) * (2 * π) = u - v by linarith]
      exact huv
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
    exact lt_of_mul_lt_mul_right (h2.trans_eq (one_mul _).symm) Real.two_pi_pos.le
  have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [h3] using hm

/-- For every loop there is a class at a given base point which turns like it under every map to
the circle: the change of angle along a lift of its image. -/
theorem exists_class_turns [PathConnectedSpace X] (x₀ : X) {x : X} (q : Path x x) :
    ∃ z : AbelianizedFundamentalGroup X x₀, ∀ (f : C(X, Circle)) (a : ℝ)
      (ha : Circle.exp a = f x₀) (L : C(I, ℝ)), (∀ t, Circle.exp (L t) = f (q t)) →
        circleTurns f x₀ a ha z = L 1 - L 0 := by
  let β := PathConnectedSpace.somePath x₀ x
  refine ⟨abelianizedClass (FundamentalGroup.fromPath ⟦β.trans (q.trans β.symm)⟧),
    fun f a ha L hL => ?_⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : C(I, ℝ), M 0 = a ∧ ∀ t, Circle.exp (M t) = f (β t) := by
    obtain ⟨M, hM1, hM2⟩ := Circle.isCoveringMap_exp.exists_path_lifts
      (γ := (f.comp β.toContinuousMap)) (e := a) (by simp [ha])
    exact ⟨M, hM2, fun t => congrFun hM1 t⟩
  have hend : Circle.exp (M 1) = Circle.exp (L 0) := by
    rw [hM, hL, β.target, q.source]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hend
  set d : ℝ := L 1 - L 0
  -- the lift along the conjugated loop
  let P₁ : Path a (M 1) := ⟨M, hM0, rfl⟩
  let P₂ : Path (M 1) (M 1 + d) :=
    ⟨⟨fun t => L t + (m : ℝ) * (2 * π), by fun_prop⟩, by simp [hm], by simp [hm, d]; ring⟩
  let P₃ : Path (M 1 + d) (a + d) :=
    ⟨⟨fun t => M (σ t) + d, by fun_prop⟩, by simp, by simp [hM0]⟩
  have hd : Circle.exp d = 1 := by
    rw [show d = L 1 - L 0 from rfl, Circle.exp_sub, hL, hL, q.source, q.target, div_self']
  have hshift : ∀ (u : ℝ) (k : ℤ), Circle.exp (u + (k : ℝ) * (2 * π)) = Circle.exp u :=
    fun u k => Circle.exp_eq_exp.2 ⟨k, rfl⟩
  rw [circleTurns_abelianizedClass f x₀ a ha _ (P₁.trans (P₂.trans P₃)).toContinuousMap
    (by simp) fun t => ?_]
  · simp
  show Circle.exp ((P₁.trans (P₂.trans P₃)) t) = f ((β.trans (q.trans β.symm)) t)
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hM _
  · rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact (hshift _ _).trans (hL _)
    · show Circle.exp (M (σ _) + d) = f (β (σ _))
      rw [Circle.exp_add, hd, mul_one, hM]

/-- A loop which never has the value `exp π`, or only that value, has no turns. -/
theorem turns_eq_zero_of_avoid {x : X} {f : C(X, Circle)} (q : Path x x) (L : C(I, ℝ))
    (hL : ∀ t, Circle.exp (L t) = f (q t))
    (h : (∀ t, f (q t) ≠ Circle.exp π) ∨ ∀ t, f (q t) = Circle.exp π) : L 1 = L 0 := by
  have h01 : Circle.exp (L 1) = Circle.exp (L 0) := by rw [hL, hL, q.source, q.target]
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h01
  by_contra hne
  have hm0 : m ≠ 0 := fun h0 => hne (by simpa [h0] using hm)
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
  have hsub : uIcc (L 0) (L 1) ⊆ range L := isPreconnected_range L.continuous |>.ordConnected
    |>.uIcc_subset (mem_range_self 0) (mem_range_self 1)
  have hval : ∀ (k : ℤ) (c : ℝ), c = π + (k : ℝ) * (2 * π) → Circle.exp c = Circle.exp π :=
    fun k c hc => Circle.exp_eq_exp.2 ⟨k, hc⟩
  rcases h with h | h
  · -- a whole turn passes through the value
    set k : ℤ := ⌈(min (L 0) (L 1) - π) / (2 * π)⌉ with hk
    have h2 : (min (L 0) (L 1) - π) / (2 * π) ≤ k := Int.le_ceil _
    have h3 : (k : ℝ) < (min (L 0) (L 1) - π) / (2 * π) + 1 := Int.ceil_lt_add_one _
    rw [div_le_iff₀ Real.two_pi_pos] at h2
    have h4 : (k : ℝ) * (2 * π) < min (L 0) (L 1) - π + 2 * π := by
      have := mul_lt_mul_of_pos_right h3 Real.two_pi_pos
      rwa [add_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne', one_mul] at this
    have h5 : min (L 0) (L 1) + 2 * π ≤ max (L 0) (L 1) := by
      have h6 : 2 * π ≤ |L 1 - L 0| := by
        rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos]
        nlinarith [Real.two_pi_pos]
      rw [← max_sub_min_eq_abs'] at h6
      rw [min_comm, max_comm]
      linarith
    obtain ⟨t, ht⟩ := hsub (show π + (k : ℝ) * (2 * π) ∈ uIcc (L 0) (L 1) from
      ⟨by linarith, by linarith⟩)
    exact h t (by rw [← hL, ht]; exact hval k _ rfl)
  · -- the lift would take a value off the points over the one value
    obtain ⟨t, ht⟩ := hsub (show L 0 + (if 0 < m then π else -π) ∈ uIcc (L 0) (L 1) by
      have hπ := Real.pi_pos
      rw [hm, mem_uIcc]
      split_ifs with hpos
      · left
        have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
        constructor <;> nlinarith
      · right
        have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        constructor <;> nlinarith)
    have h2 : Circle.exp (L 0 + (if 0 < m then π else -π)) = Circle.exp π := by rw [← ht, hL, h]
    have h3 : Circle.exp (L 0) = Circle.exp π := by rw [hL, h]
    rw [Circle.exp_add, h3] at h2
    have h4 : Circle.exp (if 0 < m then π else -π) = 1 := mul_eq_left.1 h2
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 h4
    have hπ := Real.pi_pos
    split_ifs at hk
    · have : (1 : ℝ) = 2 * k := mul_right_cancel₀ hπ.ne' (by linarith)
      have : (1 : ℤ) = 2 * k := by exact_mod_cast this
      omega
    · have : (-1 : ℝ) = 2 * k := mul_right_cancel₀ hπ.ne' (by linarith)
      have : (-1 : ℤ) = 2 * k := by exact_mod_cast this
      omega

/-- A loop which has the value `exp π` only at its base point, leaves it upwards and comes back
from below turns. -/
theorem turns_ne_zero_of_crossing {x : X} {f : C(X, Circle)} (q : Path x x) (L : C(I, ℝ))
    (hL : ∀ t, Circle.exp (L t) = f (q t)) (hx : f x = Circle.exp π)
    (hne : ∀ t : I, t ≠ 0 → t ≠ 1 → f (q t) ≠ Circle.exp π)
    (hup : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ u ∈ Ioo π (2 * π), Circle.exp u = f (q.extend t))
    (hdown : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∃ u ∈ Ioo 0 π, Circle.exp u = f (q.extend t)) :
    L 1 ≠ L 0 := by
  intro h01
  have hπ := Real.pi_pos
  -- shift the lift to start at `π`
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (L 0) = Circle.exp π by
    rw [hL, q.source, hx])
  let K : ℝ → ℝ := fun t => L (projIcc 0 1 zero_le_one t) - (m : ℝ) * (2 * π)
  have hKc : Continuous K := (L.continuous.comp continuous_projIcc).sub continuous_const
  have hK0 : K 0 = π := by simp [K, hm]
  have hK1 : K 1 = π := by simp [K, h01, hm]
  have hKexp : ∀ t, Circle.exp (K t) = f (q.extend t) := fun t => by
    simp only [K, Circle.exp_sub, hL, Circle.exp_int_mul_two_pi, div_one]
    rfl
  have hnear : ∀ (s : ℝ) (l : Filter ℝ), l ≤ 𝓝 s → K s = π → ∀ (A : Set ℝ),
      A ⊆ Ioo 0 (2 * π) → (∀ᶠ t in l, ∃ u ∈ A, Circle.exp u = f (q.extend t)) →
      ∀ᶠ t in l, K t ∈ A := by
    intro s l hl hs A hA hev
    have hlim : ∀ᶠ t in l, K t ∈ Ioo 0 (2 * π) := ((hKc.tendsto s).mono_left hl).eventually_mem
      (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hev, hlim] with t ⟨u, hu, hut⟩ hKt
    have h2 : K t = u := eq_of_exp_eq ((hKexp t).trans hut.symm) (by
      rw [abs_lt]
      constructor <;> linarith [hKt.1, hKt.2, (hA hu).1, (hA hu).2])
    exact h2 ▸ hu
  obtain ⟨s, hs, hs0⟩ := ((hnear 0 _ nhdsWithin_le_nhds hK0 _
    (Ioo_subset_Ioo_left hπ.le) hup).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨r, hr, hr1⟩ := ((hnear 1 _ nhdsWithin_le_nhds hK1 _
    (Ioo_subset_Ioo_right (by linarith)) hdown).and
    (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num))).exists
  obtain ⟨t, ht, htv⟩ := intermediate_value_Icc' (show s ≤ r by linarith [hs0.2, hr1.1])
    hKc.continuousOn (show π ∈ Icc (K r) (K s) from ⟨hr.2.le, hs.1.le⟩)
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨hs0.1.le.trans ht.1, ht.2.trans hr1.2.le⟩
  refine hne ⟨t, htI⟩ (fun h => ?_) (fun h => ?_) ?_
  · have : t = 0 := congrArg Subtype.val h
    linarith [ht.1, hs0.1]
  · have : t = 1 := congrArg Subtype.val h
    linarith [ht.2, hr1.2]
  · rw [← q.extend_apply htI, ← hKexp, htv]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h : N → ℝ}

/-- The share of a turn at the radius `r` of a band. -/
def profile (r : ℝ) : ℝ := max 0 (min 1 ((3 * r - 2) / 2))

/-- The share is a half at radius one only, more beyond it and less before it. -/
theorem profile_spec (r : ℝ) : (profile r = 1 / 2 ↔ r = 1) ∧
    (1 < r → r < 4 / 3 → profile r ∈ Ioo (1 / 2 : ℝ) 1) ∧
    (2 / 3 < r → r < 1 → profile r ∈ Ioo (0 : ℝ) (1 / 2)) := by
  refine ⟨⟨fun h => ?_, fun h => by subst h; norm_num [profile]⟩, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · unfold profile at h
    rcases le_total ((3 * r - 2) / 2) 1 with h1 | h1
    · rw [min_eq_right h1] at h
      rcases le_total 0 ((3 * r - 2) / 2) with h2 | h2
      · rw [max_eq_right h2] at h
        linarith
      · rw [max_eq_left h2] at h
        norm_num at h
    · rw [min_eq_left h1, max_eq_right zero_le_one] at h
      norm_num at h
  · rw [profile, min_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith
  · rw [profile, min_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith

/-- A band gives a map of the zero set to the circle, read from the radius in the band, with the
value `exp π` on the core only. -/
theorem Band.exists_circleMap (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0})
    (a : Band h) :
    ∃ θ : C({x // h x = 0}, Circle), (∀ x, θ x = Circle.exp π ↔ (x : N) ∈ a.core) ∧
      ∀ (z : ℂ) (hz : ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2),
        θ ⟨a.toFun z, a.map_eq_zero z hz⟩ = Circle.exp (2 * π * profile ‖z‖) := by
  classical
  set E : {z : ℂ // ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} → {x // h x = 0} :=
    fun z => ⟨a.toFun z, a.map_eq_zero z z.2⟩
  have hE : IsOpenEmbedding E := a.isOpenEmbedding_restrict hh hreg hS
  let F : {x // h x = 0} → Circle :=
    extend E (fun z => Circle.exp (2 * π * profile ‖(z : ℂ)‖)) fun _ => 1
  have hin : ∀ z, F (E z) = Circle.exp (2 * π * profile ‖(z : ℂ)‖) :=
    fun z => hE.injective.extend_apply _ _ z
  have hout : ∀ x ∉ range E, F x = 1 := fun x hx => extend_apply' _ _ _ fun ⟨z, hz⟩ => hx ⟨z, hz⟩
  -- outside a compact part of the band the map is constant
  set K : Set {x // h x = 0} := E '' {z | ‖(z : ℂ)‖ ∈ Icc (2 / 3 : ℝ) (4 / 3)}
  have hK : IsClosed K := by
    refine (IsCompact.image ?_ hE.continuous).isClosed
    refine IsEmbedding.subtypeVal.isCompact_iff.2 ?_
    convert (isCompact_closedBall (0 : ℂ) (4 / 3)).inter_right
      (isClosed_le continuous_const continuous_norm :
        IsClosed {z : ℂ | (2 / 3 : ℝ) ≤ ‖z‖}) using 1
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨mem_closedBall_zero_iff.2 hw.2, hw.1⟩
    · rintro ⟨h1, h2⟩
      have h1' := mem_closedBall_zero_iff.1 h1
      have h2' : (2 / 3 : ℝ) ≤ ‖z‖ := h2
      exact ⟨⟨z, ⟨by linarith, by linarith⟩⟩, ⟨h2', h1'⟩, rfl⟩
  have hconst : ∀ x ∉ K, F x = 1 := fun x hx => by
    by_cases hxr : x ∈ range E
    · obtain ⟨z, rfl⟩ := hxr
      rw [hin]
      have hp : profile ‖(z : ℂ)‖ = 0 ∨ profile ‖(z : ℂ)‖ = 1 := by
        rcases not_and_or.1 (show ¬ (2 / 3 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 4 / 3) from
          fun hz => hx ⟨z, hz, rfl⟩) with h1 | h1
        · left
          rw [profile, max_eq_left]
          exact (min_le_right _ _).trans (by linarith [not_le.1 h1])
        · right
          rw [profile, min_eq_left (by linarith [not_le.1 h1]), max_eq_right zero_le_one]
      rcases hp with h1 | h1 <;> rw [h1]
      · simp
      · rw [mul_one, Circle.exp_two_pi]
    · exact hout x hxr
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ K
    · obtain ⟨z, -, rfl⟩ := hx
      refine hE.continuousAt_iff.1 ?_
      refine ContinuousAt.congr ?_ (Eventually.of_forall fun w => (hin w).symm)
      exact (by unfold profile; fun_prop : Continuous fun w : {z : ℂ // ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2} =>
        Circle.exp (2 * π * profile ‖(w : ℂ)‖)).continuousAt
    · exact continuousAt_const.congr (eventually_of_mem (hK.isOpen_compl.mem_nhds hx)
        fun y hy => (hconst y hy).symm)
  refine ⟨⟨F, hFc⟩, fun x => ⟨fun hx => ?_, ?_⟩, fun z hz => hin ⟨z, hz⟩⟩
  · change F x = Circle.exp π at hx
    by_cases hxr : x ∈ range E
    · obtain ⟨z, rfl⟩ := hxr
      rw [hin] at hx
      have hb : profile ‖(z : ℂ)‖ ∈ Icc (0 : ℝ) 1 :=
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      have := eq_of_exp_eq hx (by
        rw [abs_lt]
        constructor <;> nlinarith [hb.1, hb.2, Real.pi_pos])
      have h2 : profile ‖(z : ℂ)‖ = 1 / 2 := by
        field_simp at this ⊢
        nlinarith [Real.pi_pos]
      exact ⟨z, mem_sphere_zero_iff_norm.2 ((profile_spec _).1.1 h2), rfl⟩
    · rw [hout x hxr] at hx
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hx.symm
      have : (1 : ℝ) = 2 * k := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have : (1 : ℤ) = 2 * k := by exact_mod_cast this
      omega
  · rintro ⟨z, hz, hzx⟩
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    have : x = E ⟨z, Band.norm_mem hz1⟩ := Subtype.ext hzx.symm
    show F x = Circle.exp π
    rw [this, hin, (profile_spec _).1.2 hz1]
    congr 1
    ring

end WaldhausenSphere
