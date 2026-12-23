/-
The first motion of the squash and what it does.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.BandMap
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingScreens
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SquashStraighten

/-!
# The straightening motion

One motion of the cube rests off the two bands of the runs, moves depth and place only within the
width about the centres of the crossings, and at a time given by the screen is the linearising map
of the screen, then the stagger, then the straightened time of the sheet.

## Main definitions

* `FurtherProofs.Orbifold.straightLevel`: the time of a sheet at a time of the screen.
* `FurtherProofs.Orbifold.sheetPlace`: the point of the cube over a point of the screen.
* `FurtherProofs.Orbifold.IsStraightening`: what the motion does.

## Main results

* `FurtherProofs.Orbifold.eventually_exists_straightening`: the motion exists.
-/

open Set Filter Function Topology Metric RibbonGraphB DefectTQFT FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- The time of a sheet at a time of the screen. -/
def straightLevel (time : Bool → ℝ → ℝ) (γ : ℝ → ℝ) (c : Bool) (W : ℝ) : ℝ :=
  sheetTime c (γ (time c W))

/-- The point over a point of the screen, the time being read by `τ`. -/
def sheetPlace (τ : ℝ → ℝ) (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (y.1, y.2.1, τ y.2.2)

/-- **What the straightening does**: `G` is the map near the centres, `S` the stagger, `γ` the
change of the times. -/
structure IsStraightening (g : ℕ) (K w p q : ℝ) (time : Bool → ℝ → ℝ) (Q : Set (ℝ × ℝ))
    (G S M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (γ : ℝ → ℝ) : Prop where
  pos : 0 < p
  lt : p < q
  smooth : ContDiff ℝ ∞ M
  injective : Injective M
  rest : ∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc p q → M =ᶠ[𝓝 y] id
  gamma_smooth : ContDiff ℝ ∞ γ
  gamma_pos : ∀ T, 0 < deriv γ T
  gamma_rest : ∀ T, |T - 1 / 2| ∉ Icc p q → γ T = T
  gamma_band : ∀ c, ∀ W ∈ Icc (-(1 / 24) : ℝ) (1 / 24), γ (time c W) = bandAffine p q c W
  germ_smooth : ContDiff ℝ ∞ G
  germ_rest : ∀ y, (y ∉ ⋃ x : RegionIndex g, ball (crossingCentre x) w) ∨
    (G y ∉ ⋃ x : RegionIndex g, ball (crossingCentre x) w) → G =ᶠ[𝓝 y] id
  germ_small : ∀ y, ‖G y - y‖ ≤ 1 / 32
  stagger_smooth : ContDiff ℝ ∞ S
  stagger_keeps : ∀ y, (S y).1 = y.1 ∧ (S y).2.1 = y.2.1 ∧
    (|y.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ S y))
  stagger_rest : ∀ y : ℝ × ℝ × ℝ, (∀ x : RegionIndex g, 4 * w < |y.2.1 - rayPlace (.inl x)|) ∨
    1 / 25 < |y.2.2| → S =ᶠ[𝓝 y] id
  stagger_range : ∀ y : ℝ × ℝ × ℝ, y.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) →
    (S y).2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12)
  stagger_centre : ∀ y : ℝ × ℝ × ℝ, (∃ x : RegionIndex g, y.2.1 = rayPlace (.inl x)) → S y = y
  stagger_eq : ∀ (x : RegionIndex g) (y : ℝ × ℝ × ℝ), |y.1 - 1 / 2| ≤ 1 / 4 →
    |y.2.1 - rayPlace (.inl x)| ≤ 3 * w → |y.2.2| ≤ 1 / 48 →
      S y = (y.1, y.2.1, y.2.2 - staggerSlope x K * (y.2.1 - rayPlace (.inl x)))
  screen : ∀ (c : Bool) (z : ℝ × ℝ × ℝ), (z.1, z.2.1) ∈ interior Q →
    z.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) → 0 < sheetTime c (time c z.2.2) →
    (fun y => M (sheetPlace (time c) y)) =ᶠ[𝓝 z] fun y =>
      sheetPlace (fun W => γ (time c W)) (S (G y))
  free : ∀ y : ℝ × ℝ × ℝ, (y.1, y.2.1) ∈ interior Q →
    (∀ x : RegionIndex g, w < |y.1 - (crossingCentre x).1| ∨ w < |y.2.1 - rayPlace (.inl x)|) ∨
      (∀ c v, γ y.2.2 = bandAffine p q c v → 1 / 25 < |v|) →
    (M y).1 = y.1 ∧ (M y).2.1 = y.2.1 ∧
      (|y.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ M y)) ∧
      ((∀ x : RegionIndex g, 4 * w < |y.2.1 - rayPlace (.inl x)|) ∨
        (∀ c v, γ y.2.2 = bandAffine p q c v → 1 / 25 < |v|) →
        M =ᶠ[𝓝 y] sheetPlace γ)

namespace IsStraightening

variable {g : ℕ} {K w p q : ℝ} {time : Bool → ℝ → ℝ} {Q : Set (ℝ × ℝ)}
  {G S M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ}
  (H : IsStraightening g K w p q time Q G S M γ)
include H

/-- The ends of the bands and what is outside are fixed. -/
theorem fixed {y : ℝ × ℝ × ℝ} (hy : |y.2.2 - 1 / 2| ∉ Ioo p q) : M y = y :=
  bandMap_fixed H.smooth.continuous H.lt H.pos (fun z hz => (H.rest z hz).self_of_nhds) hy

/-- A point inside a band stays in it. -/
theorem band_mem {c : Bool} {y : ℝ × ℝ × ℝ} (hy : sheetTime c y.2.2 ∈ Ioo p q) :
    sheetTime c (M y).2.2 ∈ Ioo p q :=
  bandMap_mem H.smooth.continuous H.injective H.lt H.pos
    (fun z hz => (H.rest z hz).self_of_nhds) hy

/-- A point in a closed band stays in it. -/
theorem band_mem_Icc {c : Bool} {y : ℝ × ℝ × ℝ} (hy : sheetTime c y.2.2 ∈ Icc p q) :
    sheetTime c (M y).2.2 ∈ Icc p q := by
  by_cases h : sheetTime c y.2.2 ∈ Ioo p q
  · exact Ioo_subset_Icc_self (H.band_mem h)
  · rw [H.fixed fun h' => h ?_]
    · exact hy
    · rwa [show sheetTime c y.2.2 = |y.2.2 - 1 / 2| from ?_]
      rw [← abs_of_nonneg (H.pos.le.trans hy.1)]
      cases c <;> simp [sheetTime, outward, abs_sub_comm]

/-- Nothing else comes into a band. -/
theorem band_iff (y : ℝ × ℝ × ℝ) :
    |(M y).2.2 - 1 / 2| ∈ Ioo p q ↔ |y.2.2 - 1 / 2| ∈ Ioo p q :=
  bandMap_mem_iff H.smooth.continuous H.injective H.lt H.pos
    (fun z hz => (H.rest z hz).self_of_nhds) y

/-- The change of the times is a map of the same kind. -/
theorem gamma_fixed {T : ℝ} (hT : |T - 1 / 2| ∉ Ioo p q) : γ T = T := by
  have := bandMap_fixed (M := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, γ y.2.2))
    (continuous_fst.prodMk (continuous_snd.fst.prodMk
      (H.gamma_smooth.continuous.comp continuous_snd.snd))) H.lt H.pos
    (fun y hy => by rw [H.gamma_rest _ hy]) (y := (0, 0, T)) hT
  exact congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) this

theorem gamma_strictMono : StrictMono γ :=
  strictMono_of_deriv_pos H.gamma_pos

/-- The change of the times keeps the order on each sheet. -/
theorem sheet_gamma_lt {c : Bool} {T T' : ℝ} :
    sheetTime c (γ T) < sheetTime c (γ T') ↔ sheetTime c T < sheetTime c T' := by
  cases c <;> simp only [sheetTime, outward, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> intro h
  · by_contra h'
    linarith [H.gamma_strictMono.monotone (show T ≤ T' by linarith)]
  · linarith [H.gamma_strictMono (show T' < T by linarith)]
  · by_contra h'
    linarith [H.gamma_strictMono.monotone (show T' ≤ T by linarith)]
  · linarith [H.gamma_strictMono (show T < T' by linarith)]

theorem sheet_gamma_le {c : Bool} {T T' : ℝ} :
    sheetTime c (γ T) ≤ sheetTime c (γ T') ↔ sheetTime c T ≤ sheetTime c T' := by
  simpa only [not_lt] using not_congr (H.sheet_gamma_lt (c := c) (T := T') (T' := T))

/-- The middle time is fixed, so the sides are kept. -/
theorem sheet_gamma_pos {c : Bool} {T : ℝ} (h : 0 < sheetTime c T) :
    0 < sheetTime c (γ T) := by
  have e : γ (1 / 2) = 1 / 2 := H.gamma_fixed fun h => by
    simp only [sub_self, abs_zero] at h
    linarith [h.1, H.pos]
  have := (H.sheet_gamma_lt (c := c) (T := 1 / 2) (T' := T)).2 (by simpa [sheetTime] using h)
  rw [e] at this
  simpa [sheetTime] using this

/-- The inverse of the change of the times. -/
theorem exists_gammaInverse : ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ T, 0 < deriv ψ T) ∧
    (∀ T, ψ (γ T) = T) ∧ ∀ T, γ (ψ T) = T := by
  have hb : ∀ᶠ T in atBot, γ T = T := (eventually_lt_atBot (1 / 2 - q)).mono fun T hT =>
    H.gamma_rest T fun h => by
      rw [abs_of_nonpos (by linarith [H.lt, H.pos])] at h
      linarith [h.2]
  have ht : ∀ᶠ T in atTop, γ T = T := (eventually_gt_atTop (1 / 2 + q)).mono fun T hT =>
    H.gamma_rest T fun h => by
      rw [abs_of_nonneg (by linarith [H.lt, H.pos])] at h
      linarith [h.2]
  exact RescalingAdjust.exists_inverse H.gamma_smooth H.gamma_pos
    (tendsto_id.congr' (hb.mono fun T e => e.symm)) (tendsto_id.congr' (ht.mono fun T e => e.symm))

/-- **Off the middle of the band of a sheet the times are far from the zero of the screen.** -/
theorem far_of_sheet {c : Bool} {T : ℝ} (h0 : 0 < sheetTime c T)
    (h : sheetTime c (γ T) < (p + q) / 2 - (q - p) / 24 ∨
      (p + q) / 2 + (q - p) / 24 < sheetTime c (γ T)) (c' : Bool) (v : ℝ)
    (e : γ T = bandAffine p q c' v) : 1 / 25 < |v| := by
  have hs := H.sheet_gamma_pos h0
  have hp := H.pos
  have hpq := H.lt
  rw [e] at hs h
  cases c <;> cases c' <;>
    simp only [sheetTime, bandAffine, outward, Bool.false_eq_true, if_false, if_true] at hs h <;>
    rw [lt_abs] <;> rcases h with h | h <;>
      first | (left; nlinarith) | (right; nlinarith)

/-- A point of a layer moved near the centres is still at the depth of the layer. -/
theorem germ_depth (hw : w ≤ 1 / 50) {i : Fin 2} {y : ℝ × ℝ × ℝ}
    (hy : layerSide i * (1 / 2 - y.1) ∈ Icc (1 / 32 : ℝ) (1 / 10)) :
    layerSide i * (1 / 2 - (G y).1) ∈ Icc (1 / 32 : ℝ) (1 / 10) := by
  by_cases hm : G y ∈ ⋃ x : RegionIndex g, ball (crossingCentre x) w
  swap
  · rwa [(H.germ_rest y (.inr hm)).self_of_nhds]
  obtain ⟨x, hx⟩ := mem_iUnion.1 hm
  have h₁ := (norm_fst_le _).trans_lt (mem_ball_iff_norm.1 hx)
  have h₂ := (norm_fst_le _).trans (H.germ_small y)
  simp only [Prod.fst_sub, crossingCentre, Real.norm_eq_abs] at h₁ h₂
  obtain ⟨a₁, b₁⟩ := abs_lt.1 h₁
  obtain ⟨a₂, b₂⟩ := abs_le.1 h₂
  obtain ⟨a₀, b₀⟩ := hy
  generalize regionAbove x = b at a₁ b₁
  fin_cases i <;> cases b <;>
    simp only [layerSide, outward, Bool.false_eq_true, if_false, if_true, Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mem_Icc] at a₀ b₀ a₁ b₁ ⊢ <;>
    constructor <;> linarith

/-- A time of the screen stays in its range near the centres. -/
theorem germ_range (hw : w ≤ 1 / 50) {y : ℝ × ℝ × ℝ}
    (hy : y.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12)) : (G y).2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := by
  by_cases hm : G y ∈ ⋃ x : RegionIndex g, ball (crossingCentre x) w
  swap
  · rwa [(H.germ_rest y (.inr hm)).self_of_nhds]
  obtain ⟨x, hx⟩ := mem_iUnion.1 hm
  have h := ((norm_snd_le _).trans (norm_snd_le _)).trans_lt (mem_ball_iff_norm.1 hx)
  simp only [Prod.snd_sub, crossingCentre, sub_zero, Real.norm_eq_abs] at h
  obtain ⟨a, b⟩ := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

end IsStraightening

/-- **The straightening exists**: for each small width one map near the centres gives every small
turning its shape, and for any bands and times there is the motion. -/
theorem eventually_exists_straightening (g : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), ∃ m : ℝ, 0 < m ∧ m ≤ w ∧ ∃ G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      (∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (x : RegionIndex g) (lam : ℝ) (R : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
        IsUprightTwist (regionAbove x) x.isLeft K r lam R → IsCrossingShape x K w m lam G R) ∧
      ∀ {p q : ℝ} {time : Bool → ℝ → ℝ}, 0 < p → p < q → q < 1 / 2 →
        (∀ c, ∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), ContDiffAt ℝ ∞ (time c) W) →
        (∀ c, ∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), outward c * deriv (time c) W < 0) →
        (∀ c, p < sheetTime c (time c (1 / 24)) ∧ sheetTime c (time c (-(1 / 24))) < q) →
        ∀ {Q : Set (ℝ × ℝ)}, IsCompact Q → Q ⊆ openSquare → Q.Nonempty →
        ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Kc : Set (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ)
            (S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
          ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact Kc ∧ Kc ⊆ openCube ∧
          (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ Kc, M t y = y) ∧ (∀ t, Injective (M t)) ∧
          (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
            (fderiv ℝ (M t) y (0, 0, 1))) ∧
          IsStraightening g K w p q time Q G S (M 1) γ := by
  have h50 : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ≤ 1 / 50 :=
    (eventually_le_nhds (by norm_num)).filter_mono nhdsWithin_le_nhds
  filter_upwards [eventually_exists_crossingScreens g hK, eventually_exists_staggerMotion g K, h50,
    self_mem_nhdsWithin] with w ⟨m, hm, hmw, G₁, S₁, s₁, hS₁, hS₁w, z₁, o₁, i₁, d₁, n₁, hsh⟩
      ⟨G₂, S₂, s₂, hS₂, hS₂box, z₂, o₂, i₂, d₂, k₂, r₂, c₂, e₂⟩ hw50 (hw : 0 < w)
  refine ⟨m, hm, hmw, G₁ 1, hsh,
    fun {p q time} hp hpq hq hts htd htb {Q} hQc hQ hne => ?_⟩
  obtain ⟨M, Kc, γ, sM, cM, kM, zM, oM, iM, dM, sγ, dγ, rγ, bγ, hoff, hon, hfree⟩ :=
    exists_squashStraightened hw hw50 s₁ hS₁ hS₁w z₁ o₁ i₁ d₁ s₂ hS₂ hS₂box z₂ o₂ i₂ d₂ k₂ r₂
      hp hpq hq hts htd htb hQc hQ hne
  refine ⟨M, Kc, γ, G₂ 1, sM, cM, kM, zM, oM, iM, dM,
    { pos := hp
      lt := hpq
      smooth := sM.comp (contDiff_const.prodMk contDiff_id)
      injective := iM 1
      rest := hoff
      gamma_smooth := sγ
      gamma_pos := dγ
      gamma_rest := rγ
      gamma_band := bγ
      germ_smooth := s₁.comp (contDiff_const.prodMk contDiff_id)
      germ_rest := fun y hy => by
        have hn : y ∉ S₁ := by
          rcases hy with h | h
          · exact fun hm => h (hS₁w hm)
          · have hG : G₁ 1 y ∉ S₁ := fun hm => h (hS₁w hm)
            rwa [i₁ 1 (o₁ 1 _ hG)] at hG
        exact eventually_of_mem (hS₁.isClosed.isOpen_compl.mem_nhds hn) fun z hz => o₁ 1 z hz
      germ_small := n₁ 1
      stagger_smooth := s₂.comp (contDiff_const.prodMk contDiff_id)
      stagger_keeps := k₂ 1
      stagger_rest := fun y hy => by
        rcases hy with h | h
        · have ho : IsOpen (⋂ x : RegionIndex g,
              {z : ℝ × ℝ × ℝ | 4 * w < |z.2.1 - rayPlace (.inl x)|}) :=
            isOpen_iInter_of_finite fun x =>
              isOpen_lt continuous_const (continuous_snd.fst.sub continuous_const).abs
          refine eventually_of_mem (ho.mem_nhds (mem_iInter.2 h)) fun z hz => r₂ 1 z (.inl ?_)
          exact fun x => (mem_ofPred_eq ▸ mem_iInter.1 hz x : _).le
        · exact (continuous_snd.snd.abs.continuousAt.eventually
            (eventually_gt_nhds h)).mono fun z hz => r₂ 1 z (.inr hz.le)
      stagger_range := fun y hy => by
        by_cases hn : G₂ 1 y ∈ S₂
        · obtain ⟨a, b⟩ := (hS₂box hn).2.2
          exact ⟨by linarith, by linarith⟩
        · rwa [i₂ 1 (o₂ 1 _ hn)]
      stagger_centre := c₂ 1
      stagger_eq := e₂
      screen := hon
      free := hfree }⟩

end FurtherProofs.Orbifold

end
