/-
The first motion of the squash: straight times and straightened crossings in both bands.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.CrossingStagger
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.DepthCentre
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.SheetCopies

/-!
# The crossings straightened in both bands

In the band of the runs on each sheet the time of the screen is made affine about its zero, and
then the motion near the centres and the stagger of the screen are copied into the band.  So a
point given by the time of its sheet is moved as its screen says, at the affine time.

## Main definitions

* `FurtherProofs.Orbifold.bandAffine`: the affine time of a sheet in its band.

## Main results

* `FurtherProofs.Orbifold.exists_squashStraightened`: the motion.
-/

open Set Filter Function Topology Metric RibbonGraphB DefectTQFT
open FieldTheoryResults.Orbifold
open scoped ContDiff

noncomputable section

namespace FurtherProofs.Orbifold

/-- The affine time of the screen in the band `[p, q]` of a sheet: the middle of the band at the
time zero of the screen, falling towards the middle time as the time of the screen grows. -/
def bandAffine (p q : ℝ) (c : Bool) (v : ℝ) : ℝ :=
  1 / 2 + outward c * ((p + q) / 2) + -(outward c * (q - p)) * v

/-- The affine time is inside the band. -/
theorem sheetTime_bandAffine (p q : ℝ) (c : Bool) (v : ℝ) :
    sheetTime c (bandAffine p q c v) = (p + q) / 2 - (q - p) * v := by
  cases c <;> simp [sheetTime, bandAffine, outward] <;> ring

/-- **The crossings straightened in both bands.** -/
theorem exists_squashStraightened {g : ℕ} {w p q : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / 50)
    {G₁ G₂ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S₁ S₂ : Set (ℝ × ℝ × ℝ)}
    (h₁ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G₁ z.1 z.2) (hS₁ : IsCompact S₁)
    (hS₁w : S₁ ⊆ ⋃ x : RegionIndex g, ball (crossingCentre x) w)
    (h₁0 : ∀ y, G₁ 0 y = y) (h₁id : ∀ t, ∀ y ∉ S₁, G₁ t y = y) (h₁i : ∀ t, Injective (G₁ t))
    (h₁d : ∀ t y, 0 < det3 (fderiv ℝ (G₁ t) y (1, 0, 0)) (fderiv ℝ (G₁ t) y (0, 1, 0))
      (fderiv ℝ (G₁ t) y (0, 0, 1)))
    (h₂ : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G₂ z.1 z.2) (hS₂ : IsCompact S₂)
    (hS₂box : S₂ ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Icc (-(1 / 25)) (1 / 25))
    (h₂0 : ∀ y, G₂ 0 y = y) (h₂id : ∀ t, ∀ y ∉ S₂, G₂ t y = y) (h₂i : ∀ t, Injective (G₂ t))
    (h₂d : ∀ t y, 0 < det3 (fderiv ℝ (G₂ t) y (1, 0, 0)) (fderiv ℝ (G₂ t) y (0, 1, 0))
      (fderiv ℝ (G₂ t) y (0, 0, 1)))
    (h₂k : ∀ t y, (G₂ t y).1 = y.1 ∧ (G₂ t y).2.1 = y.2.1 ∧
      (|y.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ (G₂ t) y)))
    (h₂r : ∀ t (y : ℝ × ℝ × ℝ), (∀ x : RegionIndex g, 4 * w ≤ |y.2.1 - rayPlace (.inl x)|) ∨
      1 / 25 ≤ |y.2.2| → G₂ t y = y)
    (hp : 0 < p) (hpq : p < q) (hq : q < 1 / 2) {time : Bool → ℝ → ℝ}
    (hts : ∀ c, ∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), ContDiffAt ℝ ∞ (time c) W)
    (htd : ∀ c, ∀ W ∈ Icc (-(1 / 4) : ℝ) (1 / 12), outward c * deriv (time c) W < 0)
    (htb : ∀ c, p < sheetTime c (time c (1 / 24)) ∧ sheetTime c (time c (-(1 / 24))) < q)
    {Q : Set (ℝ × ℝ)} (hQc : IsCompact Q) (hQ : Q ⊆ openSquare) (hne : Q.Nonempty) :
    ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (K : Set (ℝ × ℝ × ℝ)) (γ : ℝ → ℝ),
      ContDiff ℝ ∞ (fun z : ℝ × ℝ × ℝ × ℝ => M z.1 z.2) ∧ IsCompact K ∧ K ⊆ openCube ∧
      (∀ y, M 0 y = y) ∧ (∀ t, ∀ y ∉ K, M t y = y) ∧ (∀ t, Injective (M t)) ∧
      (∀ t y, 0 < det3 (fderiv ℝ (M t) y (1, 0, 0)) (fderiv ℝ (M t) y (0, 1, 0))
        (fderiv ℝ (M t) y (0, 0, 1))) ∧
      ContDiff ℝ ∞ γ ∧ (∀ T, 0 < deriv γ T) ∧
      (∀ T, |T - 1 / 2| ∉ Icc p q → γ T = T) ∧
      (∀ c, ∀ W ∈ Icc (-(1 / 24) : ℝ) (1 / 24), γ (time c W) = bandAffine p q c W) ∧
      (∀ y : ℝ × ℝ × ℝ, |y.2.2 - 1 / 2| ∉ Icc p q → M 1 =ᶠ[𝓝 y] id) ∧
      (∀ (c : Bool) (z : ℝ × ℝ × ℝ), (z.1, z.2.1) ∈ interior Q →
        z.2.2 ∈ Icc (-(1 / 4) : ℝ) (1 / 12) → 0 < sheetTime c (time c z.2.2) →
        (fun y => M 1 (y.1, y.2.1, time c y.2.2)) =ᶠ[𝓝 z] fun y =>
          ((G₂ 1 (G₁ 1 y)).1, (G₂ 1 (G₁ 1 y)).2.1, γ (time c (G₂ 1 (G₁ 1 y)).2.2))) ∧
      ∀ y : ℝ × ℝ × ℝ, (y.1, y.2.1) ∈ interior Q →
        (∀ x : RegionIndex g, w < |y.1 - (crossingCentre x).1| ∨
          w < |y.2.1 - rayPlace (.inl x)|) ∨
          (∀ c v, γ y.2.2 = bandAffine p q c v → 1 / 25 < |v|) →
        (M 1 y).1 = y.1 ∧ (M 1 y).2.1 = y.2.1 ∧
          (|y.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ (M 1) y)) ∧
          ((∀ x : RegionIndex g, 4 * w < |y.2.1 - rayPlace (.inl x)|) ∨
            (∀ c v, γ y.2.2 = bandAffine p q c v → 1 / 25 < |v|) →
            M 1 =ᶠ[𝓝 y] fun z => (z.1, z.2.1, γ z.2.2)) := by
  set α : Bool → ℝ := fun c => 1 / 2 + outward c * ((p + q) / 2)
  set β : Bool → ℝ := fun c => -(outward c * (q - p))
  have hβ : ∀ c, β c ≠ 0 := fun c => by cases c <;> simp [β, outward] <;> linarith
  have hβa : ∀ c, |β c| = q - p := fun c => by
    cases c <;> simp only [β, outward, Bool.false_eq_true, if_false, if_true, abs_neg, abs_mul,
      abs_one, one_mul, abs_of_pos (sub_pos.2 hpq)]
  have hmid : ∀ c, (1 / 25 : ℝ) < |(1 / 2 - α c) / β c| := fun c => by
    rw [abs_div, lt_div_iff₀ (abs_pos.2 (hβ c)), hβa c]
    cases c <;> simp only [α, outward, Bool.false_eq_true, if_false, if_true] <;>
      rw [lt_abs] <;> first | (left; linarith) | (right; linarith)
  have hBA : ∀ c v, bandAffine p q c v = α c + β c * v := fun c v => rfl
  have hrange : ∀ c, ∀ v ∈ Icc (-(1 / 25) : ℝ) (1 / 25), α c + β c * v ∈ Ioo 0 1 ∧
      0 < outward c * (α c + β c * v - 1 / 2) := fun c v hv => by
    obtain ⟨hv₀, hv₁⟩ := hv
    cases c <;> simp only [α, β, outward, Bool.false_eq_true, if_false, if_true, mem_Ioo] <;>
      refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith
  -- the linearising change of the times
  set σ : Bool → ℝ := fun c => -outward c
  have hσ : ∀ c, σ c * σ c = 1 := fun c => by cases c <;> simp [σ, outward]
  have hσI : ∀ c, ∀ s ∈ Icc (-(1 / 20) : ℝ) (1 / 20),
      σ c * s ∈ Icc (-(1 / 4) : ℝ) (1 / 12) := fun c s hs => by
    cases c <;> simp only [σ, outward, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
      constructor <;> linarith [hs.1, hs.2]
  obtain ⟨H, KH, sH, cH, kH, zH, iH, jH, dH, oH, vH, gl, hgl, hgl', hlin, hform⟩ :=
    exists_linearisedHeights hQc hQ (F := fun c s => time c (σ c * s))
      (a₀ := fun _ => -(1 / 20)) (a := fun _ => -(1 / 24)) (b := fun _ => 1 / 24)
      (b₀ := fun _ => 1 / 20)
      (p := fun c => if c then 1 / 2 + p else 1 / 2 - q)
      (q := fun c => if c then 1 / 2 + q else 1 / 2 - p)
      (α := α) (β := fun _ => q - p) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun c s hs => ((hts c _ (hσI c s (Ioo_subset_Icc_self hs))).comp s
        (contDiffAt_const.mul contDiffAt_id)).contDiffWithinAt)
      (fun c s hs => by
        have hd := ((hts c _ (hσI c s (Ioo_subset_Icc_self hs))).differentiableAt
          (by simp)).hasDerivAt.comp s ((hasDerivAt_id' s).const_mul (σ c))
        rw [show deriv (fun s => time c (σ c * s)) s = _ from hd.deriv]
        have h := htd c _ (hσI c s (Ioo_subset_Icc_self hs))
        simp only [σ] at h ⊢
        linarith)
      (fun _ => sub_pos.2 hpq)
      (fun c => by
        obtain ⟨h₁, h₂⟩ := htb c
        cases c <;> norm_num [σ, sheetTime, outward] at h₁ h₂ ⊢ <;> linarith)
      (fun c => by
        obtain ⟨h₁, h₂⟩ := htb c
        cases c <;> norm_num [σ, sheetTime, outward] at h₁ h₂ ⊢ <;> linarith)
      (fun c => by cases c <;> norm_num [α, outward] <;> linarith)
      (fun c => by cases c <;> norm_num [α, outward] <;> linarith)
      (by simp; linarith) (by simp; linarith) (by simp; linarith)
  -- the change of the times as one function
  have hband : ∀ T : ℝ, |T - 1 / 2| ∉ Icc p q →
      ∀ c : Bool, T ∉ Icc (if c then 1 / 2 + p else 1 / 2 - q)
        (if c then 1 / 2 + q else 1 / 2 - p) := fun T hT c hc => hT (by
    cases c <;> simp only [mem_Icc, Bool.false_eq_true, if_false, if_true] at hc ⊢
    · rw [abs_of_nonpos (by linarith [hc.2])]; constructor <;> linarith [hc.1, hc.2]
    · rw [abs_of_nonneg (by linarith [hc.1])]; constructor <;> linarith [hc.1, hc.2])
  obtain ⟨⟨d₀, u₀⟩, hmem⟩ := hne
  have hHs : ContDiff ℝ ∞ (H 1) := sH.comp (contDiff_const.prodMk contDiff_id)
  set γ : ℝ → ℝ := fun T => (H 1 (d₀, u₀, T)).2.2
  have hline : ContDiff ℝ ∞ fun T : ℝ => (d₀, u₀, T) :=
    contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have hγs : ContDiff ℝ ∞ γ := contDiff_snd.comp (contDiff_snd.comp (hHs.comp hline))
  have hcases : ∀ T : ℝ, (∀ c : Bool, T ∉ Icc (if c then 1 / 2 + p else 1 / 2 - q)
        (if c then 1 / 2 + q else 1 / 2 - p)) ∨
      ∃ c : Bool, T ∈ Icc (if c then 1 / 2 + p else 1 / 2 - q)
        (if c then 1 / 2 + q else 1 / 2 - p) := fun T => by
    by_contra h
    push Not at h
    exact h.1.elim fun c hc => h.2 c hc
  have hγid : ∀ T, (∀ c : Bool, T ∉ Icc (if c then 1 / 2 + p else 1 / 2 - q)
      (if c then 1 / 2 + q else 1 / 2 - p)) → γ =ᶠ[𝓝 T] id := fun T hT => by
    filter_upwards [(hline.continuous.tendsto T).eventually (oH (d₀, u₀, T) hT)] with s hs
    simp only [γ, hs, id]
  have hγband : ∀ (c : Bool) T, T ∈ Icc (if c then 1 / 2 + p else 1 / 2 - q)
      (if c then 1 / 2 + q else 1 / 2 - p) → γ =ᶠ[𝓝 T] gl c := fun c T hT => by
    filter_upwards [(hline.continuous.tendsto T).eventually (hform c (d₀, u₀, T) hmem hT)] with s hs
    simp only [γ, hs]
  have hH : ∀ y : ℝ × ℝ × ℝ, (y.1, y.2.1) ∈ Q → H 1 y = (y.1, y.2.1, γ y.2.2) := fun y hy => by
    rcases hcases y.2.2 with h | ⟨c, hc⟩
    · rw [(oH y h).self_of_nhds, (hγid _ h).self_of_nhds]
      rfl
    · rw [(hform c y hy hc).self_of_nhds, (hγband c _ hc).self_of_nhds]
  have hγ' : ∀ T, 0 < deriv γ T := fun T => by
    rcases hcases T with h | ⟨c, hc⟩
    · rw [(hγid T h).deriv_eq, deriv_id]
      exact one_pos
    · rw [(hγband c T hc).deriv_eq]
      exact hgl' c T
  have hγmono : StrictMono γ := strictMono_of_deriv_pos hγ'
  have hhalf : γ (1 / 2) = 1 / 2 := (hγid _ (hband _ (by simp; intro h; linarith))).self_of_nhds
  have hside : ∀ c T, 0 < sheetTime c T → 0 < sheetTime c (γ T) := fun c T h => by
    cases c <;> simp only [sheetTime, outward, Bool.false_eq_true, if_false, if_true] at h ⊢
    · linarith [hγmono (show T < 1 / 2 by linarith), hhalf]
    · linarith [hγmono (show 1 / 2 < T by linarith), hhalf]
  have hγW : ∀ c, ∀ W ∈ Icc (-(1 / 24) : ℝ) (1 / 24), γ (time c W) = bandAffine p q c W := by
    intro c W hW
    have hs : σ c * W ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := by
      cases c <;> simp only [σ, outward, Bool.false_eq_true, if_false, if_true, mem_Icc] <;>
        constructor <;> linarith [hW.1, hW.2]
    have hT := hlin c _ hs
    rw [← mul_assoc, hσ, one_mul] at hT
    have hmemT : time c W ∈ Icc (if c then 1 / 2 + p else 1 / 2 - q)
        (if c then 1 / 2 + q else 1 / 2 - p) := by
      have hanti : StrictAntiOn (fun W => outward c * time c W) (Icc (-(1 / 4)) (1 / 12)) :=
        strictAntiOn_of_deriv_neg (convex_Icc _ _)
          (fun W hW => ((hts c W hW).continuousAt.const_mul _).continuousWithinAt) fun W hW => by
            rw [interior_Icc] at hW
            rw [deriv_const_mul _ ((hts c W (Ioo_subset_Icc_self hW)).differentiableAt (by simp))]
            exact htd c W (Ioo_subset_Icc_self hW)
      have l₁ := hanti.antitoneOn (show W ∈ Icc (-(1 / 4) : ℝ) (1 / 12) from
        ⟨by linarith [hW.1], by linarith [hW.2]⟩) (show (1 / 24 : ℝ) ∈ Icc (-(1 / 4)) (1 / 12) by
          constructor <;> norm_num) hW.2
      have l₂ := hanti.antitoneOn (show (-(1 / 24) : ℝ) ∈ Icc (-(1 / 4)) (1 / 12) by
          constructor <;> norm_num) (show W ∈ Icc (-(1 / 4) : ℝ) (1 / 12) from
        ⟨by linarith [hW.1], by linarith [hW.2]⟩) hW.1
      obtain ⟨b₁, b₂⟩ := htb c
      cases c <;> norm_num [sheetTime, outward] at l₁ l₂ b₁ b₂ ⊢ <;> constructor <;> linarith
    rw [(hγband c _ hmemT).self_of_nhds, hT, hBA]
    simp only [σ, β]
    ring
  -- the copies of the two motions
  have hS₁box : S₁ ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Icc (-(1 / 25)) (1 / 25) := fun y hy => by
    obtain ⟨x, hx⟩ := mem_iUnion.1 (hS₁w hy)
    obtain ⟨c₁, c₂⟩ := abs_lt.1 (abs_rayPlace_sub_half_lt x)
    rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at hx
    obtain ⟨hd, hu, hv⟩ := hx
    simp only [Prod.fst_sub, Prod.snd_sub, crossingCentre, Real.norm_eq_abs, sub_zero,
      abs_lt] at hd hu hv
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> try linarith
    all_goals
      rcases Bool.eq_false_or_eq_true (regionAbove x) with hb | hb <;>
        simp only [hb, outward, Bool.false_eq_true, if_false, if_true] at hd <;> linarith
  obtain ⟨C₁, K₁, sC₁, cC₁, kC₁, zC₁, iC₁, jC₁, dC₁, offC₁, onC₁⟩ :=
    exists_sheetCopies h₁ hS₁ hS₁box h₁0 h₁id h₁i h₁d hβ hrange
  obtain ⟨C₂, K₂, sC₂, cC₂, kC₂, zC₂, iC₂, jC₂, dC₂, offC₂, onC₂⟩ :=
    exists_sheetCopies h₂ hS₂ hS₂box h₂0 h₂id h₂i h₂d hβ hrange
  obtain ⟨C, KC, sC, cC, kC, zC, iC, jC, dC, eC, -⟩ :=
    exists_motion_comp sC₁ sC₂ ⟨cC₁, kC₁⟩ ⟨cC₂, kC₂⟩ zC₁ zC₂ iC₁ iC₂ jC₁ jC₂ dC₁ dC₂
  obtain ⟨M, K, sM, cM, kM, zM, iM, jM, dM, eM, -⟩ :=
    exists_motion_comp sH sC ⟨cH, kH⟩ ⟨cC, kC⟩ zH zC iH iC jH jC dH dC
  refine ⟨M, K, γ, sM, cM, kM, zM, iM, jM, dM, hγs, hγ',
    fun T hT => (hγid T (hband T hT)).self_of_nhds, hγW, fun y hT => ?_,
    fun c z hzQ hzW hzs => ?_, fun y hyQ hfree => ?_⟩
  · have hH1 : H 1 =ᶠ[𝓝 y] id := oH y (hband _ hT)
    have hb : ∀ c, (1 / 25 : ℝ) < |(y.2.2 - α c) / β c| := fun c => by
      by_contra hle
      rw [not_lt, abs_div, div_le_iff₀ (abs_pos.2 (hβ c))] at hle
      have hβa : |β c| = q - p := by
        simp only [β, abs_neg, abs_mul]
        rw [abs_of_pos (sub_pos.2 hpq)]
        cases c <;> simp [outward]
      rw [hβa, abs_le] at hle
      refine hT ?_
      cases c <;> simp only [α, outward, Bool.false_eq_true, if_false, if_true] at hle
      · rw [abs_of_nonpos (by linarith [hle.2])]; constructor <;> linarith [hle.1, hle.2]
      · rw [abs_of_nonneg (by linarith [hle.1])]; constructor <;> linarith [hle.1, hle.2]
    have hc := hH1.self_of_nhds
    filter_upwards [hH1, offC₁ y hb, (offC₂ y hb)] with z a₁ a₂ a₃
    rw [eM, eC, a₁]
    simp only [id] at a₂ a₃ ⊢
    rw [a₂, a₃]
  · have htc : ContinuousAt (fun y : ℝ × ℝ × ℝ => time c y.2.2) z :=
      (hts c _ hzW).continuousAt.comp (f := fun y : ℝ × ℝ × ℝ => y.2.2)
        (continuous_snd.snd).continuousAt
    have hnQ : ∀ᶠ y in 𝓝 z, (y.1, y.2.1) ∈ Q :=
      ((continuous_fst.prodMk (continuous_snd.fst)).tendsto z).eventually
        (mem_of_superset (isOpen_interior.mem_nhds hzQ) interior_subset)
    have hnS : ∀ᶠ y : ℝ × ℝ × ℝ in 𝓝 z, 0 < sheetTime c (time c y.2.2) := by
      simp only [sheetTime] at hzs ⊢
      exact (htc.sub continuousAt_const).const_mul _ |>.eventually (eventually_gt_nhds hzs)
    rcases lt_or_ge |z.2.2| (1 / 24) with hsm | hbig
    · filter_upwards [hnQ, hnS, ((continuous_snd.snd).abs.tendsto z).eventually
        (eventually_lt_nhds hsm)] with y hyQ hys hy
      have hyI : y.2.2 ∈ Icc (-(1 / 24) : ℝ) (1 / 24) := abs_le.1 hy.le
      set T := bandAffine p q c y.2.2
      have hT : γ (time c y.2.2) = T := hγW c _ hyI
      have hTs : 0 < outward c * (T - 1 / 2) := hT ▸ hside c _ hys
      have hinS : ∀ {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S : Set (ℝ × ℝ × ℝ)},
          (∀ t, ∀ y ∉ S, G t y = y) → (∀ t, Injective (G t)) →
          S ⊆ Ioo 0 1 ×ˢ Ioo 0 1 ×ˢ Icc (-(1 / 25)) (1 / 25) → ∀ y : ℝ × ℝ × ℝ,
          |y.2.2| ≤ 1 / 24 → |(G 1 y).2.2| ≤ 1 / 24 := fun {G S} hid hi hS y hy => by
        by_cases hm : G 1 y ∈ S
        · obtain ⟨a₁, a₂⟩ := (hS hm).2.2
          exact abs_le.2 ⟨by linarith, by linarith⟩
        · rwa [hi 1 (hid 1 _ hm)]
      have hz₁ := hinS h₁id h₁i hS₁box y hy.le
      rw [eM, hH (y.1, y.2.1, time c y.2.2) hyQ, eC, (onC₁ c
        (y.1, y.2.1, γ (time c y.2.2)) (by simpa [hT] using hTs)).self_of_nhds, hT]
      have e₁ : sheetPoint (-α c / β c) (β c)⁻¹ (y.1, y.2.1, T) = y :=
        (sheetPoint_symm (hβ c) y).2
      simp only [e₁]
      have hTs' : 0 < outward c * ((sheetPoint (α c) (β c) (G₁ 1 y)).2.2 - 1 / 2) := by
        show 0 < sheetTime c (bandAffine p q c (G₁ 1 y).2.2)
        rw [sheetTime_bandAffine]
        nlinarith [(abs_le.1 hz₁).2]
      rw [(onC₂ c _ hTs').self_of_nhds]
      dsimp only
      rw [(sheetPoint_symm (hβ c) _).2,
        hγW c _ (abs_le.1 (hinS h₂id h₂i hS₂box _ hz₁))]
      rfl
    · have h25 : (1 / 25 : ℝ) < |z.2.2| := by linarith
      have hout : ∀ c', (1 / 25 : ℝ) < |(γ (time c z.2.2) - α c') / β c'| := by
        intro c'
        have hβa : |β c'| = q - p := by
          simp only [β, abs_neg, abs_mul]
          rw [abs_of_pos (sub_pos.2 hpq)]
          cases c' <;> simp [outward]
        rw [abs_div, lt_div_iff₀ (abs_pos.2 (hβ c')), hβa]
        rcases eq_or_ne c' c with rfl | hne
        · have hanti : StrictAntiOn (fun W => outward c' * γ (time c' W))
              (Icc (-(1 / 4)) (1 / 12)) := fun W₁ hW₁ W₂ hW₂ hlt => by
            have h12 : outward c' * time c' W₂ < outward c' * time c' W₁ :=
              strictAntiOn_of_deriv_neg (convex_Icc _ _)
                (fun W hW => ((hts c' W hW).continuousAt.const_mul _).continuousWithinAt)
                (fun W hW => by
                  rw [interior_Icc] at hW
                  rw [deriv_const_mul _
                    ((hts c' W (Ioo_subset_Icc_self hW)).differentiableAt (by simp))]
                  exact htd c' W (Ioo_subset_Icc_self hW)) hW₁ hW₂ hlt
            cases c' <;> simp only [outward, Bool.false_eq_true, if_false, if_true] at h12 ⊢
            · linarith [hγmono (show time false W₁ < time false W₂ by linarith)]
            · linarith [hγmono (show time true W₂ < time true W₁ by linarith)]
          rcases le_abs.1 hbig with h | h
          · have := hanti.antitoneOn (show (1 / 24 : ℝ) ∈ Icc (-(1 / 4)) (1 / 12) by
              constructor <;> norm_num) hzW h
            simp only [hγW c' (1 / 24) (by constructor <;> norm_num)] at this
            cases c' <;> simp only [α, bandAffine, outward, Bool.false_eq_true, if_false,
              if_true] at this ⊢ <;> rw [lt_abs] <;>
              first | (left; linarith) | (right; linarith)
          · have := hanti.antitoneOn hzW (show (-(1 / 24) : ℝ) ∈ Icc (-(1 / 4)) (1 / 12) by
              constructor <;> norm_num) (by linarith : z.2.2 ≤ -(1 / 24))
            simp only [hγW c' (-(1 / 24)) (by constructor <;> norm_num)] at this
            cases c' <;> simp only [α, bandAffine, outward, Bool.false_eq_true, if_false,
              if_true] at this ⊢ <;> rw [lt_abs] <;>
              first | (left; linarith) | (right; linarith)
        · have := hside c _ hzs
          cases c <;> cases c' <;> first | exact absurd rfl hne |
            (simp only [α, sheetTime, outward, Bool.false_eq_true, if_false, if_true] at this ⊢
             rw [lt_abs]
             first | (left; linarith) | (right; linarith))
      have hc : ContinuousAt (fun y : ℝ × ℝ × ℝ => (y.1, y.2.1, γ (time c y.2.2))) z :=
        continuousAt_fst.prodMk (continuous_snd.fst.continuousAt.prodMk
          (hγs.continuous.continuousAt.comp htc))
      have ev : ∀ {C : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
          (∀ y : ℝ × ℝ × ℝ, (∀ c, 1 / 25 < |(y.2.2 - α c) / β c|) → C 1 =ᶠ[𝓝 y] id) →
          ∀ᶠ y in 𝓝 z, C 1 (y.1, y.2.1, γ (time c y.2.2)) =
            (y.1, y.2.1, γ (time c y.2.2)) := fun {C} hC =>
        (hc.tendsto.eventually (hC (z.1, z.2.1, γ (time c z.2.2)) hout)).mono fun y hy => hy
      filter_upwards [hnQ, ev offC₁, ev offC₂, ((continuous_snd.snd).abs.tendsto z).eventually
        (eventually_gt_nhds h25)] with y hyQ a₁ a₂ hy
      have g₁ : G₁ 1 y = y := h₁id 1 y fun hm =>
        (abs_le.2 (hS₁box hm).2.2).not_gt hy
      rw [eM, hH (y.1, y.2.1, time c y.2.2) hyQ, eC, a₁, a₂, g₁, h₂r 1 y (.inr hy.le)]
  · have hnQ : ∀ᶠ z in 𝓝 y, (z.1, z.2.1) ∈ Q :=
      ((continuous_fst.prodMk (continuous_snd.fst)).tendsto y).eventually
        (mem_of_superset (isOpen_interior.mem_nhds hyQ) interior_subset)
    set Hf : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, z.2.1, γ z.2.2)
    have hHf : Continuous Hf :=
      continuous_fst.prodMk (continuous_snd.fst.prodMk (hγs.continuous.comp continuous_snd.snd))
    have hfar : (∀ c v, γ y.2.2 = bandAffine p q c v → 1 / 25 < |v|) →
        ∀ c, (1 / 25 : ℝ) < |((Hf y).2.2 - α c) / β c| := fun h c => h c _ (by
      rw [hBA]
      have := hβ c
      simp only [Hf]
      field_simp
      ring)
    have hHy : H 1 =ᶠ[𝓝 y] Hf := hnQ.mono fun z hz => hH z hz
    -- where a motion of the screen rests so does its copy
    have hrest : ∀ {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {C : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ},
        (∀ y : ℝ × ℝ × ℝ, (∀ c, 1 / 25 < |(y.2.2 - α c) / β c|) → C 1 =ᶠ[𝓝 y] id) →
        (∀ (c : Bool) (y : ℝ × ℝ × ℝ), 0 < outward c * (y.2.2 - 1 / 2) → C 1 =ᶠ[𝓝 y] fun z =>
          sheetPoint (α c) (β c) (G 1 (sheetPoint (-α c / β c) (β c)⁻¹ z))) →
        (∀ c, G 1 =ᶠ[𝓝 (sheetPoint (-α c / β c) (β c)⁻¹ (Hf y))] id) ∨
          (∀ c v, γ y.2.2 = bandAffine p q c v → 1 / 25 < |v|) →
        C 1 =ᶠ[𝓝 (Hf y)] id := fun {G C} hoff hon h => by
      rcases h with h | h
      swap
      · exact hoff _ (hfar h)
      rcases lt_trichotomy (Hf y).2.2 (1 / 2) with hlt | heq | hgt
      rotate_left
      · exact hoff _ fun c => heq ▸ hmid c
      all_goals
        first
        | (refine (hon false _ (by simp [outward]; linarith)).trans ?_
           filter_upwards [((contDiff_sheetPoint _ _).continuous.tendsto _).eventually (h false)]
             with z hz
           simp only [id] at hz ⊢
           rw [hz, (sheetPoint_symm (hβ false) z).1])
        | (refine (hon true _ (by simp [outward]; linarith)).trans ?_
           filter_upwards [((contDiff_sheetPoint _ _).continuous.tendsto _).eventually (h true)]
             with z hz
           simp only [id] at hz ⊢
           rw [hz, (sheetPoint_symm (hβ true) z).1])
    have hC₁ : C₁ 1 =ᶠ[𝓝 (Hf y)] id := hrest offC₁ onC₁ (hfree.imp (fun h c => by
      refine eventually_of_mem (hS₁.isClosed.isOpen_compl.mem_nhds fun hm => ?_)
        fun z hz => h₁id 1 z hz
      obtain ⟨x, hx⟩ := mem_iUnion.1 (hS₁w hm)
      rw [mem_ball_iff_norm, Prod.norm_def, max_lt_iff, Prod.norm_def, max_lt_iff] at hx
      obtain ⟨hd, hu, -⟩ := hx
      simp only [sheetPoint, Hf, Prod.fst_sub, Prod.snd_sub, crossingCentre,
        Real.norm_eq_abs] at hd hu
      rcases h x with h | h
      · exact (h.trans hd).false
      · exact (h.trans hu).false) id)
    have hM : M 1 =ᶠ[𝓝 y] fun z => C₂ 1 (Hf z) := by
      filter_upwards [hHy, (hHf.tendsto y).eventually hC₁] with z a₁ a₂
      rw [eM, eC, a₁]
      simp only [id] at a₂
      rw [a₂]
    have hk : ∀ z : ℝ × ℝ × ℝ, (C₂ 1 z).1 = z.1 ∧ (C₂ 1 z).2.1 = z.2.1 ∧
        (|z.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ (C₂ 1) z)) := fun z => by
      have hon : ∀ c, C₂ 1 =ᶠ[𝓝 z] (fun z =>
            sheetPoint (α c) (β c) (G₂ 1 (sheetPoint (-α c / β c) (β c)⁻¹ z))) →
          (C₂ 1 z).1 = z.1 ∧ (C₂ 1 z).2.1 = z.2.1 ∧
            (|z.1 - 1 / 2| < 1 / 4 → KeepsViewer (fderiv ℝ (C₂ 1) z)) := fun c hc => by
        obtain ⟨e₁, e₂, hkv⟩ := h₂k 1 (sheetPoint (-α c / β c) (β c)⁻¹ z)
        rw [hc.self_of_nhds]
        refine ⟨e₁, e₂, fun hz => ?_⟩
        have hsp : ∀ {a b : ℝ} {v : ℝ × ℝ × ℝ}, b ≠ 0 →
            KeepsViewer (fderiv ℝ (sheetPoint a b) v) := fun {a b v} hb => by
          refine ⟨by simp [fderiv_sheetPoint], by simp [fderiv_sheetPoint],
            (injective_iff_map_eq_zero _).2 fun u hu => ?_⟩
          simp only [fderiv_sheetPoint, Prod.mk_eq_zero, mul_eq_zero, hb, false_or] at hu
          exact Prod.ext hu.1 (Prod.ext hu.2.1 hu.2.2)
        have hG : DifferentiableAt ℝ (G₂ 1) (sheetPoint (-α c / β c) (β c)⁻¹ z) :=
          (h₂.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
        have hf := ((contDiff_sheetPoint (α c) (β c)).differentiable (by simp)
          (G₂ 1 (sheetPoint (-α c / β c) (β c)⁻¹ z))).hasFDerivAt.comp z
            (hG.hasFDerivAt.comp z ((contDiff_sheetPoint (-α c / β c) (β c)⁻¹).differentiable
              (by simp) z).hasFDerivAt)
        rw [(hf.congr_of_eventuallyEq hc).fderiv]
        exact keepsViewer_comp (keepsViewer_comp (hsp (inv_ne_zero (hβ c))) (hkv hz)) (hsp (hβ c))
      rcases lt_trichotomy z.2.2 (1 / 2) with hlt | heq | hgt
      · exact hon false (onC₂ false z (by simp [outward]; linarith))
      · have hc := offC₂ z fun c => heq ▸ hmid c
        rw [hc.self_of_nhds, hc.fderiv_eq, fderiv_id]
        exact ⟨rfl, rfl, fun _ => ⟨by simp, by simp, injective_id⟩⟩
      · exact hon true (onC₂ true z (by simp [outward]; linarith))
    obtain ⟨k₁, k₂, k₃⟩ := hk (Hf y)
    refine ⟨by rw [hM.self_of_nhds]; exact k₁, by rw [hM.self_of_nhds]; exact k₂, fun hd => ?_,
      fun hG => ?_⟩
    · have hkH : KeepsViewer (fderiv ℝ Hf y) := by
        have hd : HasFDerivAt (fun z : ℝ × ℝ × ℝ => γ z.2.2) _ y :=
          (hγs.differentiable (by simp) y.2.2).hasFDerivAt.comp (g := γ) y
            ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).snd)
        refine keepsViewer_heightMap hd.differentiableAt (by simp [hd.fderiv]) ?_
        simp [hd.fderiv, (hγ' y.2.2).ne']
      have hdH : DifferentiableAt ℝ Hf y :=
        differentiableAt_fst.prodMk ((differentiableAt_fst.comp y differentiableAt_snd).prodMk
          ((hγs.differentiable (by simp) _).comp y
            (differentiableAt_snd.comp y differentiableAt_snd)))
      rw [((((sC₂.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        (Hf y)).hasFDerivAt.comp (g := C₂ 1) y hdH.hasFDerivAt).congr_of_eventuallyEq hM).fderiv]
      exact keepsViewer_comp hkH (k₃ hd)
    · have hC₂ : C₂ 1 =ᶠ[𝓝 (Hf y)] id := hrest offC₂ onC₂ (hG.imp (fun h c => by
        have ho : IsOpen (⋂ x : RegionIndex g,
            {z : ℝ × ℝ × ℝ | 4 * w < |z.2.1 - rayPlace (.inl x)|}) :=
          isOpen_iInter_of_finite fun x =>
            isOpen_lt continuous_const (continuous_snd.fst.sub continuous_const).abs
        exact eventually_of_mem (ho.mem_nhds (mem_iInter.2 h))
          fun z hz => h₂r 1 z (.inl fun x => (mem_ofPred_eq ▸ mem_iInter.1 hz x : _).le)) id)
      filter_upwards [hM, (hHf.tendsto y).eventually hC₂] with z a₁ a₂
      rw [a₁]
      exact a₂

end FurtherProofs.Orbifold

end
