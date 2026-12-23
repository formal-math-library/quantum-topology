/-
Slab charts: the band chart of a raw cylinder, the island chart of a raw disc.
-/
import Canon.Lemmas.Bordism.SlabChartPieces

/-!
# Slab charts: the band chart of a raw cylinder, the island chart of a raw disc

A raw cylinder of a two-dimensional bordism whose lower edge lies below the thick slab of a
function and whose upper edge lies above it is a band chart of its image, and a raw disc whose
edge lies above (below) the thick slab is an island chart of its image: the height is the
function composed with a plateau function, continued by the two constants.

## Main results

* `BordismB.exists_plateau_height`: the plateau trick.
* `BordismB.IsRawCylinder.exists_isBandChart`: the band chart of a raw cylinder.
* `BordismB.IsRawDisc.exists_isIslandChart_high`, `BordismB.IsRawDisc.exists_isIslandChart_low`:
  the island charts of a raw disc.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-! ## The plateau trick -/

/-- **The plateau trick.**  Let `h` be a function on a normed space, continuous on a closed set
`S` and smooth off two disjoint closed sets `L` and `H` whose complement lies in `S`, with
`h ≤ a'` on `L ∩ S` and `b' ≤ h` on `H ∩ S`.  For `a' < c₀ < a < b < c₁ < b'` there is a smooth
function `g` with values between `c₀` and `c₁`, equal to `c₀` on `L` and to `c₁` on `H`, which
takes a value in `(a, b)` only off `L` and `H` and is equal to `h` there, is equal to `h` where
`h` takes a value in `(a, b)` on `S`, and depends on a point only through `h` and the sets `L`
and `H`. -/
theorem exists_plateau_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a' a b b' c₀ c₁ : ℝ} (h₀ : a' < c₀) (h₀' : c₀ < a) (hab : a < b) (h₁ : b < c₁)
    (h₁' : c₁ < b') {h : E → ℝ} {S L H : Set E} (hS : IsClosed S) (hL : IsClosed L)
    (hH : IsClosed H) (hLH : Disjoint L H) (hsub : ∀ x, x ∉ L → x ∉ H → x ∈ S)
    (hc : ContinuousOn h S) (hsm : ∀ x, x ∉ L → x ∉ H → ContDiffAt ℝ ∞ h x)
    (hlo : ∀ x ∈ L, x ∈ S → h x ≤ a') (hhi : ∀ x ∈ H, x ∈ S → b' ≤ h x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ x ∈ L, g x = c₀) ∧ (∀ x ∈ H, g x = c₁) ∧
      (∀ x, g x ∈ Icc c₀ c₁) ∧ (∀ x, g x ∈ Ioo a b → x ∉ L ∧ x ∉ H ∧ g x = h x) ∧
      (∀ x ∈ S, h x ∈ Ioo a b → g x = h x) ∧
      ∀ x y, (x ∈ L ↔ y ∈ L) → (x ∈ H ↔ y ∈ H) → h x = h y → g x = g y := by
  classical
  obtain ⟨μ, δ, hδ, hμ, hlow, hhigh, hid, hIcc, hwin⟩ := exists_plateau h₀ h₀' hab h₁ h₁'
  have hc01 : c₀ ≤ c₁ := by linarith
  obtain ⟨g, hgL, hgH, hgm⟩ : ∃ g : E → ℝ, (∀ x ∈ L, g x = c₀) ∧ (∀ x ∈ H, g x = c₁) ∧
      ∀ x, x ∉ L → x ∉ H → g x = μ (h x) :=
    ⟨fun x => if x ∈ L then c₀ else if x ∈ H then c₁ else μ (h x), fun x hx => if_pos hx,
      fun x hx => (if_neg (Set.disjoint_right.1 hLH hx)).trans (if_pos hx),
      fun x hx hx' => (if_neg hx).trans (if_neg hx')⟩
  have hevlo : ∀ x ∈ L, ∀ᶠ y in 𝓝 x, y ∈ S → h y < a' + δ := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact eventually_nhdsWithin_iff.1
        ((hc x hxS).eventually_lt_const (by linarith [hlo x hx hxS]))
    · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy hyS
      exact absurd hyS hy
  have hevhi : ∀ x ∈ H, ∀ᶠ y in 𝓝 x, y ∈ S → b' - δ < h y := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact eventually_nhdsWithin_iff.1
        ((hc x hxS).eventually_const_lt (by linarith [hhi x hx hxS]))
    · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy hyS
      exact absurd hyS hy
  refine ⟨g, ?_, hgL, hgH, ?_, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxL : x ∈ L
    · have hxH : x ∉ H := Set.disjoint_left.1 hLH hxL
      have hev : g =ᶠ[𝓝 x] fun _ => c₀ := by
        filter_upwards [hevlo x hxL, hH.isOpen_compl.mem_nhds hxH] with y hy hyH
        by_cases hyL : y ∈ L
        · exact hgL y hyL
        · rw [hgm y hyL hyH]
          exact hlow _ (hy (hsub y hyL hyH)).le
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · by_cases hxH : x ∈ H
      · have hev : g =ᶠ[𝓝 x] fun _ => c₁ := by
          filter_upwards [hevhi x hxH, hL.isOpen_compl.mem_nhds hxL] with y hy hyL
          by_cases hyH : y ∈ H
          · exact hgH y hyH
          · rw [hgm y hyL hyH]
            exact hhigh _ (hy (hsub y hyL hyH)).le
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hev : g =ᶠ[𝓝 x] fun y => μ (h y) := by
          filter_upwards [hL.isOpen_compl.mem_nhds hxL, hH.isOpen_compl.mem_nhds hxH]
            with y hyL hyH
          exact hgm y hyL hyH
        exact (hμ.contDiffAt.comp x (hsm x hxL hxH)).congr_of_eventuallyEq hev
  · intro x
    by_cases hxL : x ∈ L
    · rw [hgL x hxL]
      exact left_mem_Icc.2 hc01
    · by_cases hxH : x ∈ H
      · rw [hgH x hxH]
        exact right_mem_Icc.2 hc01
      · rw [hgm x hxL hxH]
        exact hIcc _
  · intro x hx
    have hxL : x ∉ L := fun hxL => by
      rw [hgL x hxL] at hx
      exact absurd hx.1 (not_lt.2 h₀'.le)
    have hxH : x ∉ H := fun hxH => by
      rw [hgH x hxH] at hx
      exact absurd hx.2 (not_lt.2 h₁.le)
    rw [hgm x hxL hxH] at hx ⊢
    have hx' := hwin _ hx
    exact ⟨hxL, hxH, hid _ ⟨hx'.1.le, hx'.2.le⟩⟩
  · intro x hxS hx
    have hxL : x ∉ L := fun hxL => by
      have := hlo x hxL hxS
      linarith [hx.1]
    have hxH : x ∉ H := fun hxH => by
      have := hhi x hxH hxS
      linarith [hx.2]
    rw [hgm x hxL hxH]
    exact hid _ ⟨hx.1.le, hx.2.le⟩
  · intro x y hL' hH' hxy
    by_cases hxL : x ∈ L
    · rw [hgL x hxL, hgL y (hL'.1 hxL)]
    · by_cases hxH : x ∈ H
      · rw [hgH x hxH, hgH y (hH'.1 hxH)]
      · rw [hgm x hxL hxH, hgm y (fun hy => hxL (hL'.2 hy)) (fun hy => hxH (hH'.2 hy)), hxy]

/-- A smooth function on `W` is smooth along an oriented local diffeomorphism of the strip into
`W`, in the parameters `(t, u)`. -/
theorem IsStripDiffeoAt.contDiffAt_comp {W : BordismB M N}
    {o : Manifold.Orientation (𝓡∂ 2) W.carrier} {q : ℝ × ℝ → W.carrier} {p : ℝ × ℝ}
    (hq : IsStripDiffeoAt o q p) {f : W.carrier → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffAt ℝ ∞ (fun r => f (q r)) p := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => f (q (z.im, z.re))) (p.2 + p.1 * Complex.I) :=
    contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp _ hq.1.contMDiffAt)
  have h2 : ContDiff ℝ ∞ (fun r : ℝ × ℝ => (r.2 : ℂ) + r.1 * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  refine (h1.comp p h2.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r => ?_)
  simp

/-- A smooth function on `W` is smooth along an oriented local diffeomorphism of the plane into
`W`. -/
theorem IsPlaneDiffeoAt.contDiffAt_comp {W : BordismB M N}
    {o : Manifold.Orientation (𝓡∂ 2) W.carrier} {d : ℂ → W.carrier} {z : ℂ}
    (hd : IsPlaneDiffeoAt o d z) {f : W.carrier → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffAt ℝ ∞ (fun w => f (d w)) z :=
  contMDiffAt_iff_contDiffAt.1 (hf.contMDiffAt.comp _ hd.1.contMDiffAt)

/-- **The band chart of a raw cylinder.** -/
theorem IsRawCylinder.exists_isBandChart {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' c₀ c₁ : ℝ} (h0 : 0 < a') (h₀ : a' < c₀)
    (h₀' : c₀ < a) (hab : a < b) (h₁ : b < c₁) (h₁' : c₁ < b') (h1 : b' < 1)
    {C : ℝ × ℝ → W.carrier} (hC : IsRawCylinder W f a' b' C) :
    ∃ g : ℝ × ℝ → ℝ, IsBandChart W f a b c₀ c₁ (C '' {p | p.2 ∈ Icc (0 : ℝ) 1}) g C := by
  have hband : ∀ p : ℝ × ℝ, p ∉ {p : ℝ × ℝ | p.2 ≤ 0} → p ∉ {p : ℝ × ℝ | 1 ≤ p.2} →
      p.2 ∈ Ioo (0 : ℝ) 1 := fun p hp hp' => ⟨not_le.1 hp, not_le.1 hp'⟩
  obtain ⟨g, hg, hgL, hgH, hgI, hgw, hgS, hgsym⟩ :=
    exists_plateau_height (h := fun p => f (C p)) (S := {p : ℝ × ℝ | p.2 ∈ Icc (0 : ℝ) 1})
      (L := {p : ℝ × ℝ | p.2 ≤ 0}) (H := {p : ℝ × ℝ | 1 ≤ p.2}) h₀ h₀' hab h₁ h₁'
      (isClosed_Icc.preimage continuous_snd) (isClosed_Iic.preimage continuous_snd)
      (isClosed_Ici.preimage continuous_snd)
      (Set.disjoint_left.2 fun p (hp : p.2 ≤ 0) (hp' : 1 ≤ p.2) => by linarith)
      (fun p hp hp' => Ioo_subset_Icc_self (hband p hp hp'))
      (hf.continuous.comp_continuousOn hC.continuousOn)
      (fun p hp hp' => (hC.isStripDiffeoAt p (hband p hp hp')).contDiffAt_comp hf)
      (fun p (hp : p.2 ≤ 0) (hpS : p.2 ∈ Icc (0 : ℝ) 1) => by
        have h := hC.apply_zero p.1
        rwa [show (p.1, (0 : ℝ)) = p from Prod.ext rfl (le_antisymm hpS.1 hp)] at h)
      (fun p (hp : 1 ≤ p.2) (hpS : p.2 ∈ Icc (0 : ℝ) 1) => by
        have h := hC.apply_one p.1
        rwa [show (p.1, (1 : ℝ)) = p from Prod.ext rfl (le_antisymm hp hpS.2)] at h)
  refine ⟨g, hg, fun p k => ?_, hgL, hgH, fun p => ?_, hC.apply_add_deck,
    fun p hp => ((hgw p hp).2.2).symm, fun p p' hp hp' hpp' => ?_, ?_, fun p hp => ?_⟩
  · have hsnd : (p + Knot.deck k).2 = p.2 := by
      rw [Prod.snd_add, Knot.deck_snd, add_zero]
    refine hgsym _ _ ?_ ?_ (congrArg f (hC.apply_add_deck p k))
    · change (p + Knot.deck k).2 ≤ 0 ↔ p.2 ≤ 0
      rw [hsnd]
    · change 1 ≤ (p + Knot.deck k).2 ↔ 1 ≤ p.2
      rw [hsnd]
  · exact ⟨by linarith [(hgI p).1], by linarith [(hgI p).2]⟩
  · exact hC.exists_eq_add_deck p p'
      (Ioo_subset_Icc_self (hband p (hgw p hp).1 (hgw p hp).2.1))
      (Ioo_subset_Icc_self (hband p' (hgw p' hp').1 (hgw p' hp').2.1)) hpp'
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨hpL, hpH, hpe⟩ := hgw p hp
      refine ⟨⟨p, Ioo_subset_Icc_self (hband p hpL hpH), rfl⟩, ?_⟩
      change f (C p) ∈ Ioo a b
      rw [← hpe]
      exact hp
    · rintro ⟨⟨p, hp, rfl⟩, hx⟩
      refine ⟨p, ?_, rfl⟩
      change g p ∈ Ioo a b
      rw [hgS p hp hx]
      exact hx
  · exact hC.isStripDiffeoAt p (hband p (hgw p hp).1 (hgw p hp).2.1)

/-- **The island chart of a raw disc whose edge lies above the level `b'`**: the
height is `c₁` outside the disc. -/
theorem IsRawDisc.exists_isIslandChart_high {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' c₀ c₁ : ℝ} (h0 : 0 < a') (h₀ : a' < c₀)
    (h₀' : c₀ < a) (hab : a < b) (h₁ : b < c₁) (h₁' : c₁ < b') (h1 : b' < 1)
    {d : ℂ → W.carrier} (hd : IsRawDisc W d) (hedge : ∀ z : ℂ, ‖z‖ = 1 → b' ≤ f (d z)) :
    ∃ G : ℂ → ℝ, IsIslandChart W f a b c₁ (d '' Metric.closedBall 0 1) G d := by
  have hball : ∀ z : ℂ, z ∉ {z : ℂ | 1 ≤ ‖z‖} → z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (not_le.1 hz)
  obtain ⟨G, hG, -, hGH, hGI, hGw, hGS, -⟩ :=
    exists_plateau_height (h := fun z => f (d z)) (S := Metric.closedBall (0 : ℂ) 1)
      (L := ∅) (H := {z : ℂ | 1 ≤ ‖z‖}) h₀ h₀' hab h₁ h₁' Metric.isClosed_closedBall
      isClosed_empty (isClosed_le continuous_const continuous_norm) (Set.empty_disjoint _)
      (fun z _ hz => Metric.ball_subset_closedBall (hball z hz))
      (hf.continuous.comp_continuousOn hd.continuousOn)
      (fun z _ hz => (hd.isPlaneDiffeoAt z (hball z hz)).contDiffAt_comp hf)
      (fun z hz _ => absurd hz (Set.notMem_empty z))
      (fun z (hz : 1 ≤ ‖z‖) hzS => hedge z (le_antisymm (mem_closedBall_zero_iff.1 hzS) hz))
  refine ⟨G, hG, hGH, fun z => ?_, fun z hz => ((hGw z hz).2.2).symm, fun z hz w hw hzw => ?_,
    ?_, fun z hz => hd.isPlaneDiffeoAt z (hball z (hGw z hz).2.1)⟩
  · exact ⟨by linarith [(hGI z).1], by linarith [(hGI z).2]⟩
  · exact hd.injOn (Metric.ball_subset_closedBall (hball z (hGw z hz).2.1))
      (Metric.ball_subset_closedBall (hball w (hGw w hw).2.1)) hzw
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨-, hzH, hze⟩ := hGw z hz
      refine ⟨⟨z, Metric.ball_subset_closedBall (hball z hzH), rfl⟩, ?_⟩
      change f (d z) ∈ Ioo a b
      rw [← hze]
      exact hz
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      refine ⟨z, ?_, rfl⟩
      change G z ∈ Ioo a b
      rw [hGS z hz hx]
      exact hx

/-- **The island chart of a raw disc whose edge lies below the level `a'`**: the
height is `c₀` outside the disc. -/
theorem IsRawDisc.exists_isIslandChart_low {W : BordismB M N} {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {a' a b b' c₀ c₁ : ℝ} (h0 : 0 < a') (h₀ : a' < c₀)
    (h₀' : c₀ < a) (hab : a < b) (h₁ : b < c₁) (h₁' : c₁ < b') (h1 : b' < 1)
    {d : ℂ → W.carrier} (hd : IsRawDisc W d) (hedge : ∀ z : ℂ, ‖z‖ = 1 → f (d z) ≤ a') :
    ∃ G : ℂ → ℝ, IsIslandChart W f a b c₀ (d '' Metric.closedBall 0 1) G d := by
  have hball : ∀ z : ℂ, z ∉ {z : ℂ | 1 ≤ ‖z‖} → z ∈ Metric.ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 (not_le.1 hz)
  obtain ⟨G, hG, hGL, -, hGI, hGw, hGS, -⟩ :=
    exists_plateau_height (h := fun z => f (d z)) (S := Metric.closedBall (0 : ℂ) 1)
      (L := {z : ℂ | 1 ≤ ‖z‖}) (H := ∅) h₀ h₀' hab h₁ h₁' Metric.isClosed_closedBall
      (isClosed_le continuous_const continuous_norm) isClosed_empty (Set.disjoint_empty _)
      (fun z hz _ => Metric.ball_subset_closedBall (hball z hz))
      (hf.continuous.comp_continuousOn hd.continuousOn)
      (fun z hz _ => (hd.isPlaneDiffeoAt z (hball z hz)).contDiffAt_comp hf)
      (fun z (hz : 1 ≤ ‖z‖) hzS => hedge z (le_antisymm (mem_closedBall_zero_iff.1 hzS) hz))
      (fun z hz _ => absurd hz (Set.notMem_empty z))
  refine ⟨G, hG, hGL, fun z => ?_, fun z hz => ((hGw z hz).2.2).symm, fun z hz w hw hzw => ?_,
    ?_, fun z hz => hd.isPlaneDiffeoAt z (hball z (hGw z hz).1)⟩
  · exact ⟨by linarith [(hGI z).1], by linarith [(hGI z).2]⟩
  · exact hd.injOn (Metric.ball_subset_closedBall (hball z (hGw z hz).1))
      (Metric.ball_subset_closedBall (hball w (hGw w hw).1)) hzw
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzL, -, hze⟩ := hGw z hz
      refine ⟨⟨z, Metric.ball_subset_closedBall (hball z hzL), rfl⟩, ?_⟩
      change f (d z) ∈ Ioo a b
      rw [← hze]
      exact hz
    · rintro ⟨⟨z, hz, rfl⟩, hx⟩
      refine ⟨z, ?_, rfl⟩
      change G z ∈ Ioo a b
      rw [hGS z hz hx]
      exact hx

end BordismB

