import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingGerms

/-!
# Strands at a turning point of the height

Two paths over the heights in the ribbons of a picture with arcs that meet at their ends, one to
the left of the other, are near the common end one smooth graph over the horizontal coordinate,
whose height turns there.

## Main results

* `RibbonSkein.OtherBridge.exists_turning_graph`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd exists_increasing_of_germ exists_increasing_inverse)
open Canon.Skein (SpacePicture coord)

universe u v

/-- Near a point where the derivative of a smooth function does not vanish the function is
inverted by a smooth monotone or antitone function of the line. -/
theorem exists_smooth_inverse {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {s₀ : ℝ}
    (hd : deriv f s₀ ≠ 0) :
    ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ (StrictMono k ∨ StrictAnti k) ∧ k (f s₀) = s₀ ∧
      (∀ᶠ s in 𝓝 s₀, k (f s) = s) ∧ ∀ᶠ x in 𝓝 (f s₀), f (k x) = x := by
  have key : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → 0 < deriv f s₀ →
      ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧ StrictMono k ∧ k (f s₀) = s₀ ∧
        (∀ᶠ s in 𝓝 s₀, k (f s) = s) ∧ ∀ᶠ x in 𝓝 (f s₀), f (k x) = x := by
    intro f hf hd
    obtain ⟨F, hF, hF', hFf⟩ :=
      exists_increasing_of_germ (Eventually.of_forall fun _ => hf.contDiffAt) hd
    obtain ⟨g, hg, hg', hgs, hgF, hFg⟩ := exists_increasing_inverse hF hF' s₀
    rw [hFf.self_of_nhds] at hgs hFg
    refine ⟨g, hg, strictMono_of_deriv_pos hg', hgs, ?_, ?_⟩
    · filter_upwards [hgF, hFf] with s h1 h2
      rwa [← h2]
    · filter_upwards [hFg, (hg.continuous.tendsto' _ _ hgs).eventually hFf] with x h1 h2
      rwa [← h2]
  rcases hd.lt_or_gt with h | h
  · obtain ⟨k, hk, hmono, hks, hl, hr⟩ := key (f := fun s => -f s) hf.neg
      (by rw [deriv.fun_neg]; exact neg_pos.2 h)
    refine ⟨fun x => k (-x), hk.comp contDiff_neg, .inr fun x y hxy => hmono (neg_lt_neg hxy), hks,
      hl, ?_⟩
    filter_upwards [(continuous_neg.tendsto (f s₀)).eventually hr] with x hx
    exact neg_inj.1 hx
  · obtain ⟨k, hk, hmono, hks, hl, hr⟩ := key hf h
    exact ⟨k, hk, .inl hmono, hks, hl, hr⟩

/-- Where the derivative does not vanish between two points it has the sign of the slope. -/
theorem mul_deriv_pos {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) {c x₀ x : ℝ}
    (hne : ∀ z ∈ uIcc x₀ x, z ≠ x₀ → deriv H z ≠ 0) (hpos : 0 < c * (H x - H x₀)) :
    0 < c * (x - x₀) * deriv H x := by
  have hd := hH.differentiable (by simp)
  have hx : x ≠ x₀ := fun h => by simp [h] at hpos
  obtain ⟨ξ, hξ, hξe⟩ : ∃ ξ ∈ uIoo x₀ x, H x - H x₀ = deriv H ξ * (x - x₀) := by
    rcases hx.lt_or_gt with h | h
    · obtain ⟨ξ, hξ, he⟩ :=
        exists_deriv_eq_slope H h hH.continuous.continuousOn hd.differentiableOn
      refine ⟨ξ, by rwa [uIoo_of_ge h.le], ?_⟩
      rw [he]; field_simp [sub_ne_zero.2 h.ne']; ring
    · obtain ⟨ξ, hξ, he⟩ :=
        exists_deriv_eq_slope H h hH.continuous.continuousOn hd.differentiableOn
      refine ⟨ξ, by rwa [uIoo_of_le h.le], ?_⟩
      rw [he, div_mul_cancel₀ _ (sub_ne_zero.2 h.ne')]
  rw [hξe] at hpos
  have hξ' : ξ ∈ uIcc x₀ x := uIoo_subset_uIcc_self hξ
  by_contra hle
  obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc
    (f := fun z => c * (x - x₀) * deriv H z) (a := x) (b := ξ)
    (continuous_const.mul (hH.continuous_deriv (by simp))).continuousOn
    (mem_uIcc_of_le (not_lt.1 hle) (by nlinarith : (0 : ℝ) ≤ c * (x - x₀) * deriv H ξ))
  have hzm : z ∈ uIcc x₀ x := uIcc_subset_uIcc right_mem_uIcc hξ' hz
  have hzne : z ≠ x₀ := fun h => by
    rcases hx.lt_or_gt with hlt | hlt
    · rw [uIoo_of_ge hlt.le] at hξ
      exact absurd (uIcc_subset_Icc ⟨le_rfl, hlt.le⟩ ⟨hξ.1.le, hξ.2.le⟩ hz) fun _ =>
        lt_irrefl x₀ <| lt_of_le_of_lt (h ▸ (uIcc_subset_Icc ⟨le_rfl, hξ.1.le⟩
          ⟨hξ.1.le, le_rfl⟩ hz).2) hξ.2
    · rw [uIoo_of_le hlt.le] at hξ
      exact lt_irrefl x₀ <| lt_of_lt_of_le hξ.1
        (h ▸ (uIcc_subset_Icc ⟨hξ.2.le, le_rfl⟩ ⟨le_rfl, hξ.2.le⟩ hz).1)
  refine (mul_ne_zero ?_ (hne z hzm hzne)) hz0
  exact fun h0 => hpos.ne' (by linear_combination deriv H ξ * h0)

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **Turning points.** Near a common end of two paths over the heights in the ribbons, the one
left of the other, these are one graph over the horizontal coordinate, with a height that turns. -/
theorem exists_turning_graph {Q : SpacePicture κ Coupon} (hQ : HasArcs Q univ) {m e : ℝ}
    (he : e ≠ m) {γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ∀ i, ContinuousOn (γ i)
        (uIcc m e))
    (hy : ∀ i, ∀ y ∈ uIcc m e, γ i y 1 = y) (hmem : ∀ i, ∀ y ∈ uIcc m e, γ i y ∈ Q.ribbonSet)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ∀ i, γ i m = q) (hlt : ∀ y ∈ uIcc m e, y ≠ m →
        γ 0 y 0 < γ 1 y 0)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hqU : q ∈ U)
        (hUsub : Q.ribbonSet ∩ U ⊆ ⋃ i, γ i '' uIcc m e)
    (hplane : ∀ d ∈ Q.ribbons, d.framed.proj = q → planeDet d ≠ 0)
    (hne : ∀ d ∈ Q.ribbons, ∀ i, ∀ y ∈ uIoo m e, d.framed.proj = γ i y →
      coord 1 d.direction ≠ 0) :
    ∃ (H Z : ℝ → ℝ) (ε : ℝ), ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ Z ∧ 0 < ε ∧ H (q 0) = m ∧
      Z (q 0) = q 2 ∧
      (∀ x ∈ Icc (q 0 - ε) (q 0 + ε), x ≠ q 0 →
        0 < (e - m) * (x - q 0) * deriv H x ∧ H x ∈ uIoo m e ∧
          γ (if x < q 0 then 0 else 1) (H x) = !₂[x, H x, Z x]) ∧
      ∀ d ∈ Q.ribbons, ∀ x ∈ Icc (q 0 - ε) (q 0 + ε), d.framed.proj = !₂[x, H x, Z x] →
        ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3))
            = r • !₂[1, deriv H x, deriv Z x] := by
  have hqm : q 1 = m := hq 0 ▸ hy 0 m left_mem_uIcc
  obtain ⟨d₀, hd₀, hd₀q⟩ := hq 0 ▸ hmem 0 m left_mem_uIcc
  obtain ⟨c, J, N, hc, hc0, -, hJc, hJ, h0J, -, hN, hqN, hinj, hset, hdir⟩ :=
    hQ q ⟨d₀, hd₀, hd₀q⟩ (mem_univ q)
  set p : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hp
  have hpd : ∀ (i : Fin 3) {g : ℝ → EuclideanSpace ℝ (Fin 3)} {v : EuclideanSpace ℝ (Fin 3)}
      {s : ℝ}, HasDerivAt g v s →
      HasDerivAt (fun s => g s i) (v i) s := fun i g v s h =>
    (p i).hasFDerivAt.comp_hasDerivAt s h
  have hcd : ∀ s, HasDerivAt c (deriv c s) s := fun s =>
    ((hc.differentiable (by simp)) s).hasDerivAt
  have hps : ∀ i : Fin 3, ContDiff ℝ ∞ fun s => c s i := fun i => (p i).contDiff.comp hc
  set L : Filter ℝ := 𝓝[uIoo m e] m
  have hLne : L.NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [uIoo, closure_Ioo (min_lt_max.2 he.symm).ne]
    exact left_mem_uIcc)
  have hLle : L ≤ 𝓝[uIcc m e] m := nhdsWithin_mono _ uIoo_subset_uIcc_self
  have hneI : ∀ y ∈ uIoo m e, y ≠ m := by
    rintro y hy' rfl
    rcases le_total y e with h | h
    · rw [uIoo_of_le h] at hy'; exact lt_irrefl y hy'.1
    · rw [uIoo_of_ge h] at hy'; exact lt_irrefl y hy'.2
  have hpar : ∀ (k : ℝ → ℝ) (i : Fin 3), (∀ᶠ s in 𝓝 0, k (c s i) = s) → ∀ j,
      ∀ᶠ y in L, k (γ j y i) ∈ J ∧ c (k (γ j y i)) = γ j y := by
    intro k i hk j
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hk
    have hfar : IsClosed (c '' (J \ Metric.ball 0 r)) :=
      ((hJ.diff Metric.isOpen_ball).image hc.continuous).isClosed
    have hfar' : q ∉ c '' (J \ Metric.ball 0 r) := by
      rintro ⟨s, ⟨hs, hsr⟩, he⟩
      exact hsr (hinj hs h0J (he.trans hc0.symm) ▸ Metric.mem_ball_self hr)
    have ht := (hγ j m left_mem_uIcc).preimage_mem_nhdsWithin
      ((hN.inter hfar.isOpen_compl).mem_nhds (by rw [hq j]; exact ⟨hqN, hfar'⟩))
    filter_upwards [hLle ht, hLle self_mem_nhdsWithin] with y hyN hyI
    obtain ⟨⟨s, hs, hsy⟩, -⟩ := hset.subset ⟨hmem j y hyI, hyN.1⟩
    rw [← hsy, hball (by_contra fun hn => hyN.2 ⟨s, ⟨hs, hn⟩, hsy⟩)]
    exact ⟨hs, rfl⟩
  -- the arc is horizontal at the common end
  have hv1 : deriv c 0 1 = 0 := by
    by_contra hv
    obtain ⟨k, -, -, -, hl, -⟩ :=
      exists_smooth_inverse (hps 1) (s₀ := 0) (by rwa [(hpd 1 (hcd 0)).deriv])
    obtain ⟨y, ⟨⟨-, h0⟩, -, h1⟩, hyI⟩ :=
      (((hpar k 1 hl 0).and (hpar k 1 hl 1)).and (self_mem_nhdsWithin : uIoo m e ∈ L)).exists
    have hyI' := uIoo_subset_uIcc_self hyI
    rw [hy 0 y hyI'] at h0
    rw [hy 1 y hyI'] at h1
    exact (hlt y hyI' (hneI y hyI)).ne (congrArg (· 0) (h0.symm.trans h1))
  -- hence the horizontal coordinate is a parameter
  have hv0 : deriv c 0 0 ≠ 0 := by
    intro hv
    obtain ⟨r, -, hr⟩ := hdir d₀ hd₀ 0 h0J (hd₀q.trans hc0.symm)
    have hz : ∀ i : Fin 3, deriv c 0 i = 0 → coord i d₀.direction = 0 := fun i hi => by
      show p i d₀.direction.2 = 0
      rw [hr, map_smul]
      simp [p, hi]
    exact hplane d₀ hd₀ hd₀q (by simp [planeDet, hz 0 hv, hz 1 hv1])
  obtain ⟨k, hk, hmono, hk0, hl, hrinv⟩ :=
    exists_smooth_inverse (hps 0) (s₀ := 0) (by rwa [(hpd 0 (hcd 0)).deriv])
  simp only [hc0] at hk0 hrinv
  set G : ℝ → EuclideanSpace ℝ (Fin 3) := fun x => c (k x) with hG_def
  have hG : ContDiff ℝ ∞ G := hc.comp hk
  set H : ℝ → ℝ := fun x => G x 1 with hH_def
  set Z : ℝ → ℝ := fun x => G x 2
  have hH : ContDiff ℝ ∞ H := (p 1).contDiff.comp hG
  have hGq : G (q 0) = q := by simp only [hG_def, hk0, hc0]
  have hHq : H (q 0) = m := (congrArg (· 1) hGq).trans hqm
  obtain ⟨δ, hδ, hW⟩ := Metric.eventually_nhds_iff.1 (hrinv.and
    (((hG.continuous.tendsto' _ _ hGq).eventually ((hN.inter hU).mem_nhds ⟨hqN, hqU⟩)).and
      ((hH.continuous.tendsto' _ _ hHq).eventually
        (eventually_ne_nhds he.symm))))
  set W := Metric.ball (q 0) δ
  have hGx : ∀ x ∈ W, G x = !₂[x, H x, Z x] := fun x hx => by
    have := (hW hx).1
    ext i
    fin_cases i <;> simp_all [H, Z, G]
  have hGd : ∀ x ∈ W, deriv k x • deriv c (k x) = !₂[1, deriv H x, deriv Z x] ∧
      deriv k x ≠ 0 := fun x hx => by
    have hd : HasDerivAt G (deriv k x • deriv c (k x)) x :=
      (hcd (k x)).scomp x ((hk.differentiable (by simp)) x).hasDerivAt
    have h0 : HasDerivAt (fun x => G x 0) 1 x :=
      (hasDerivAt_id x).congr_of_eventuallyEq (by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with z hz using (hW hz).1)
    have h00 := (hpd 0 hd).unique h0
    refine ⟨?_, fun hz => by simp [hz] at h00⟩
    ext i
    fin_cases i
    · simpa using h00
    · simpa [H] using (hpd 1 hd).deriv.symm
    · simpa [Z] using (hpd 2 hd).deriv.symm
  -- on either side the height is strictly between and has no critical point
  have hside : ∀ x ∈ W, k x ∈ J → x ≠ q 0 →
      H x ∈ uIoo m e ∧ (∃ i, γ i (H x) = G x) ∧ deriv H x ≠ 0 := by
    intro x hx hkJ hxq
    obtain ⟨hx0, ⟨hxN, hxU⟩, hxe⟩ := hW hx
    have hxQ : G x ∈ Q.ribbonSet := (hset.symm.subset ⟨⟨_, hkJ, rfl⟩, hxN⟩).1
    obtain ⟨i, y, hyI, hyx⟩ := mem_iUnion.1 (hUsub ⟨hxQ, hxU⟩)
    have hyH : H x = y := by rw [hH_def, ← hy i y hyI, hyx]
    have hym : y ≠ m := fun h => hxq (by
      have hGqx : G x = q := by rw [← hyx, h, hq i]
      rw [← hGqx]; exact hx0.symm)
    have hIoo : H x ∈ uIoo m e := by
      rw [hyH]
      rw [hyH] at hxe
      rcases he.lt_or_gt with h | h
      · rw [uIcc_of_ge h.le] at hyI; rw [uIoo_of_ge h.le]
        exact ⟨lt_of_le_of_ne hyI.1 (Ne.symm hxe), lt_of_le_of_ne hyI.2 hym⟩
      · rw [uIcc_of_le h.le] at hyI; rw [uIoo_of_le h.le]
        exact ⟨lt_of_le_of_ne hyI.1 (Ne.symm hym), lt_of_le_of_ne hyI.2 hxe⟩
    refine ⟨hIoo, ⟨i, hyH ▸ hyx⟩, fun hd => ?_⟩
    obtain ⟨d, hd', hdx⟩ := hxQ
    obtain ⟨r, -, hr⟩ := hdir d hd' (k x) hkJ hdx
    refine hne d hd' i y (hyH ▸ hIoo) (hdx.trans hyx.symm) ?_
    obtain ⟨h1, hk'⟩ := hGd x hx
    have h1' : deriv k x * deriv c (k x) 1 = deriv H x := by
      simpa using congrArg (· 1) h1
    show p 1 d.direction.2 = 0
    rw [hd, mul_eq_zero, or_iff_right hk'] at h1'
    rw [hr, map_smul]
    simp [p, h1']
  have hJk : ∀ a b z, k a ∈ J → k b ∈ J → z ∈ Icc a b → k z ∈ J := fun a b z ha hb hz => by
    rcases hmono with h | h
    · exact hJc.ordConnected.out ha hb ⟨h.monotone hz.1, h.monotone hz.2⟩
    · exact hJc.ordConnected.out hb ha ⟨h.antitone hz.2, h.antitone hz.1⟩
  -- the two paths arrive from the two sides
  have hboth : ∀ᶠ y in L, γ 0 y 0 < q 0 ∧ q 0 < γ 1 y 0 ∧
      ∀ i, γ i y 0 ∈ W ∧ k (γ i y 0) ∈ J := by
    have hi : ∀ i, ∀ᶠ y in L, γ i y 0 ∈ W ∧ k (γ i y 0) ∈ J ∧ H (γ i y 0) = y ∧ γ i y 0 ≠ q 0 := by
      intro i
      have ht : Tendsto (fun y => γ i y 0) L (𝓝 (q 0)) := by
        have ht : Tendsto (γ i) L (𝓝 q) := hq i ▸ (hγ i m left_mem_uIcc).tendsto.mono_left hLle
        exact ((p 0).continuous.tendsto q).comp ht
      filter_upwards [hpar k 0 hl i, ht.eventually (Metric.ball_mem_nhds (q 0) hδ),
        self_mem_nhdsWithin] with y hyk hyW hyI
      have hyI' := uIoo_subset_uIcc_self hyI
      have hH' : H (γ i y 0) = y := by simp only [hH_def, hG_def, hyk.2]; exact hy i y hyI'
      refine ⟨hyW, hyk.1, hH', fun h => ?_⟩
      rw [h, hHq] at hH'
      exact hneI y hyI hH'.symm
    filter_upwards [hi 0, hi 1, self_mem_nhdsWithin] with y h0 h1 hyI
    have hlt' : γ 0 y 0 < γ 1 y 0 := hlt y (uIoo_subset_uIcc_self hyI)
      (hneI y hyI)
    have hbetween : q 0 ∈ Icc (γ 0 y 0) (γ 1 y 0) := by
      by_contra hnot
      obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero hlt' hH.continuous.continuousOn
        (h0.2.2.1.trans h1.2.2.1.symm)
      have hzI := Ioo_subset_Icc_self hz
      exact (hside z ((convex_ball (q 0) δ).ordConnected.out h0.1 h1.1 hzI)
        (hJk _ _ z h0.2.1 h1.2.1 hzI) (fun h => hnot (h ▸ hzI))).2.2 hz0
    exact ⟨lt_of_le_of_ne hbetween.1 h0.2.2.2, lt_of_le_of_ne hbetween.2 h1.2.2.2.symm,
      Fin.forall_fin_two.2 ⟨⟨h0.1, h0.2.1⟩, h1.1, h1.2.1⟩⟩
  obtain ⟨y₁, ha, hb, hab⟩ := hboth.exists
  have hW' : ∀ᶠ x in 𝓝 (q 0), x ∈ Ioo (γ 0 y₁ 0) (γ 1 y₁ 0) ∧ x ∈ W :=
    (eventually_mem_set.2 (Ioo_mem_nhds ha hb)).and
      (eventually_mem_set.2 (Metric.ball_mem_nhds (q 0) hδ))
  obtain ⟨ε, hε, hεI⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (hW'.and ((hH.continuous.tendsto' _ _ hHq).eventually (eventually_nhdsWithin_iff.1 hboth)))
  simp only [Real.closedBall_eq_Icc] at hεI
  have hJI : ∀ x ∈ Icc (q 0 - ε) (q 0 + ε), x ∈ W ∧ k x ∈ J := fun x hx =>
    ⟨(hεI hx).1.2, hJk _ _ x (hab 0).2 (hab 1).2 (Ioo_subset_Icc_self (hεI hx).1.1)⟩
  refine ⟨H, Z, ε, hH, (p 2).contDiff.comp hG, hε, hHq,
    by simp only [Z, hGq], fun x hx hxq => ?_, fun d hd x hx hdx => ?_⟩
  · obtain ⟨hI, ⟨i, hi⟩, -⟩ := hside x (hJI x hx).1 (hJI x hx).2 hxq
    obtain ⟨h0, h1, -⟩ := (hεI hx).2 hI
    have hix : γ i (H x) 0 = x := by rw [hi]; exact (hW (hJI x hx).1).1
    refine ⟨mul_deriv_pos hH (fun z hz hzq => ?_) ?_, hI, ?_⟩
    · have hzI : z ∈ Icc (q 0 - ε) (q 0 + ε) :=
        uIcc_subset_Icc ⟨by linarith, by linarith⟩ hx hz
      exact (hside z (hJI z hzI).1 (hJI z hzI).2 hzq).2.2
    · rw [hHq]
      rcases he.lt_or_gt with h | h
      · rw [uIoo_of_ge h.le] at hI; nlinarith [hI.2]
      · rw [uIoo_of_le h.le] at hI; nlinarith [hI.1]
    · rw [← hGx x (hJI x hx).1, ← hi]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [if_pos (hix ▸ h0)]
      · rw [if_neg (by rw [← hix]; exact h1.not_gt)]
  · obtain ⟨hxW, hkJ⟩ := hJI x hx
    obtain ⟨r, hr, hd'⟩ := hdir d hd (k x) hkJ (hdx.trans (hGx x hxW).symm)
    obtain ⟨h1, hk'⟩ := hGd x hxW
    exact ⟨r / deriv k x, div_ne_zero hr hk', by
      rw [← h1, smul_smul, div_mul_cancel₀ _ hk', hd']⟩

end RibbonSkein.OtherBridge
