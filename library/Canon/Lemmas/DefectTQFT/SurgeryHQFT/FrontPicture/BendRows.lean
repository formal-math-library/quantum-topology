/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.LayeredExpand
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendTransfer
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Branches
import Mathlib.Data.Prod.Lex
import Mathlib.Topology.Compactness.Compact

/-!
# A band of heights beside a bend

In a band of heights the branches of a front picture show points that move on the page.  Then
their order across gives the rows at both ends, and who is in front where two are seen at one
place is read from the page, so a word of crossings that is layered for depths of the points is
the value of the band.

Beside a spider with a bend the legs go near the straight segments from the mean of their ends to
the ends and the spectators stand still.  For paths near enough the rows at both ends are in the
orders of the mean and of the ends, the legs that stay meet nothing, two legs do not meet, and
the leg that leaves is in front as for the straight segment.

## Main definitions

* `DefectTQFT.SurgeryHQFT.BendTransfer.PageScreen`: the page seen on a screen.
* `DefectTQFT.SurgeryHQFT.BendTransfer.bendRow`: the points of a band beside a bend.

## Main results

* `RibbonGraphB.Diagram.IsCoveredBy.isRowOf_of_page`,
  `RibbonGraphB.Diagram.IsCoveredBy.deriv_height_ne_zero_of_span`: the rows of a band.
* `RibbonGraphB.Diagram.hasSlabValue_braid_of_page`: the value of a band.
* `DefectTQFT.SurgeryHQFT.BendTransfer.exists_pos_bendRow`: the orders and depths beside a bend.
-/

open Set Filter Autonomous
open scoped Topology

noncomputable section

namespace DefectTQFT.SurgeryHQFT.BendTransfer

/-- The page seen on a screen: across runs `BendTransfer.across`, the lower point is nearer to
the viewer, both up to scales and shifts, the shift in depth depending on the place on the
screen. -/
structure PageScreen where
  /-- The scale across. -/
  width : ℝ
  /-- The scale in depth. -/
  depth : ℝ
  /-- The shift across. -/
  shift : ℝ
  /-- The shift in depth at a place of the screen. -/
  warp : ℝ × ℝ → ℝ
  width_pos : 0 < width
  depth_pos : 0 < depth

namespace PageScreen

variable (S : PageScreen) {z z' : ℂ} {t : ℝ}

/-- The picture of a point of the page at a height. -/
def point (z : ℂ) (t : ℝ) : ℝ × ℝ × ℝ :=
  (S.warp (S.shift + S.width * across z, t) - S.depth * z.im, S.shift + S.width * across z, t)

theorem point_across_lt_iff : (S.point z t).2.1 < (S.point z' t).2.1 ↔ across z < across z' := by
  simp [point, mul_lt_mul_iff_of_pos_left S.width_pos]

theorem point_snd_eq_iff {t' : ℝ} :
    (S.point z t).2 = (S.point z' t').2 ↔ across z = across z' ∧ t = t' := by
  simp [point, S.width_pos.ne']

theorem point_fst_lt_iff (h : across z = across z') :
    (S.point z t).1 < (S.point z' t).1 ↔ z'.im < z.im := by
  simp [point, h, mul_lt_mul_iff_of_pos_left S.depth_pos]

end PageScreen

/-- The point of a leg with the bend: the straight leg from `O` to `E`, and `q` times the
translation of `O` to `O'`. -/
def bendPath (O O' E : ℂ) (τ q : ℝ) : ℂ :=
  O + τ • (E - O) + q • (O' - O)

theorem bendPath_eq (O O' E : ℂ) (τ e : ℝ) :
    bendPath O O' E τ (1 - τ + e) = ((1 - τ) • O' + τ • E) + e • (O' - O) := by
  unfold bendPath
  module

/-- Two legs at one time differ as their ends do. -/
theorem across_bendPath_sub (O O' E E' : ℂ) (τ q : ℝ) :
    across (bendPath O O' E τ q) - across (bendPath O O' E' τ q) =
      τ * (across E - across E') := by
  simp only [bendPath, across, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    Complex.sub_re, Complex.sub_im, smul_eq_mul]
  ring

variable {J κ : Type*}

/-- The points of a band: the legs with the bend, each at its time, and the spectators. -/
def bendRow (O O' : ℂ) (E : J → ℂ) (p : κ → ℂ) (τ : J → ℝ) (q : ℝ) : J ⊕ κ → ℂ :=
  Sum.elim (fun j => bendPath O O' (E j) (τ j) q) p

/-- The order of a band near the mean: the legs stand at the mean, among themselves in the order
of their ends. -/
def innerPlace (O' : ℂ) (E : J → ℂ) (p : κ → ℂ) : J ⊕ κ → ℝ ×ₗ ℝ :=
  Sum.elim (fun j => toLex (across O', across (E j))) fun c => toLex (across (p c), 0)

variable {ι : Type*} [Fintype ι] {m H : ℝ} {μ : ι → ℝ} {L : ι → ℤ} {ℓ : ℤ}

namespace IsBend

variable {E : ι → ℂ} {p : ℂ} {k : ℤ}

/-- The mean is never seen at the place of a spectator. -/
theorem across_mean_ne (h : IsBend m H μ E L ℓ p k) : across p ≠ across (∑ i, μ i • E i) := by
  by_cases hj : ∃ j, L j = ℓ
  · obtain ⟨j, hj⟩ := hj
    exact (h.across_lt_iff hj).2.1
  · push Not at hj
    have := h.small
    rw [Finset.filter_true_of_mem fun j _ => hj j, h.total] at this
    linarith [h.high]

/-- **For paths near a segment who is in front stays the same.** -/
theorem eventually_meet (h : IsBend m H μ E L ℓ p k) (O : ℂ) {j : ι}
    (hnext : L j = ℓ ∨ |L j - ℓ| = 1) :
    ∀ᶠ e in 𝓝 (0 : ℝ), ∀ τ ∈ Icc (0 : ℝ) 1,
      across (bendPath O (∑ i, μ i • E i) (E j) τ (1 - τ + e)) = across p →
        L j ≠ ℓ ∧ ((ℓ + L j < 2 * k →
          (bendPath O (∑ i, μ i • E i) (E j) τ (1 - τ + e)).im < p.im) ∧
        (2 * k ≤ ℓ + L j →
          p.im < (bendPath O (∑ i, μ i • E i) (E j) τ (1 - τ + e)).im)) := by
  set P : ℝ × ℝ → ℂ := fun z => bendPath O (∑ i, μ i • E i) (E j) z.2 (1 - z.2 + z.1)
  have hP : Continuous P := by unfold P bendPath; fun_prop
  have hPa : Continuous fun z => across (P z) := by unfold across; fun_prop
  refine IsCompact.eventually_forall_of_forall_eventually isCompact_Icc fun τ hτ => ?_
  have h0 : P (0, τ) = (1 - τ) • (∑ i, μ i • E i) + τ • E j := by
    simp only [P, bendPath_eq, zero_smul, add_zero]
  by_cases hmeet : across (P (0, τ)) = across p
  · rw [h0] at hmeet
    have hj : L j ≠ ℓ := fun e => h.across_short_ne e hτ hmeet
    obtain ⟨hiff, hne⟩ := h.in_front_iff (hnext.resolve_left hj) hτ hmeet
    rw [← h0] at hiff hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · filter_upwards [(hP.continuousAt (x := (0, τ))).preimage_mem_nhds
        ((isOpen_Iio.preimage Complex.continuous_im).mem_nhds hlt)] with z hz _
      exact ⟨hj, fun _ => hz, fun hk => absurd (hiff.1 hlt) hk.not_gt⟩
    · filter_upwards [(hP.continuousAt (x := (0, τ))).preimage_mem_nhds
        ((isOpen_Ioi.preimage Complex.continuous_im).mem_nhds hlt)] with z hz _
      exact ⟨hj, fun hk => absurd (hiff.2 hk) hlt.le.not_gt, fun _ => hz⟩
  · filter_upwards [hPa.continuousAt.eventually_ne hmeet] with z hz e
    exact absurd e hz

end IsBend

/-- **For paths near a segment a time is beside a point as on the segment.** -/
theorem eventually_sides (O O' E p : ℂ) {τ₀ : ℝ} {A : ℂ}
    (hA : (1 - τ₀) • O' + τ₀ • E = A) (hne : across p ≠ across A) :
    ∀ᶠ z in 𝓝 ((0, τ₀) : ℝ × ℝ),
      (across A < across p → across (bendPath O O' E z.2 (1 - z.2 + z.1)) < across p) ∧
      (across p < across A → across p < across (bendPath O O' E z.2 (1 - z.2 + z.1))) := by
  set P : ℝ × ℝ → ℂ := fun z => bendPath O O' E z.2 (1 - z.2 + z.1)
  have hP : Continuous fun z => across (P z) := by unfold P bendPath across; fun_prop
  have h0 : P (0, τ₀) = A := by simp only [P, bendPath_eq, zero_smul, add_zero, hA]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · filter_upwards [(hP.tendsto _).eventually (lt_mem_nhds (h0 ▸ hlt))] with z hz
    exact ⟨fun h' => absurd h' hlt.not_gt, fun _ => hz⟩
  · filter_upwards [(hP.tendsto _).eventually (gt_mem_nhds (h0 ▸ hlt))] with z hz
    exact ⟨fun _ => hz, fun h' => absurd h' hlt.not_gt⟩

/-- Near their ends two legs stand as the ends do, at whatever times. -/
theorem eventually_ends (O O' E E' : ℂ) (hne : across E ≠ across E') :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ τ' q : ℝ, |τ - 1| ≤ δ → |τ' - 1| ≤ δ → |q| ≤ δ →
      (across (bendPath O O' E τ q) < across (bendPath O O' E' τ' q) ↔ across E < across E') ∧
        across (bendPath O O' E τ q) ≠ across (bendPath O O' E' τ' q) := by
  set G : ℝ × ℝ × ℝ → ℝ := fun z =>
    across (bendPath O O' E z.1 z.2.2) - across (bendPath O O' E' z.2.1 z.2.2)
  have hG : Continuous G := by unfold G bendPath across; fun_prop
  have h0 : G (1, 1, 0) = across E - across E' := by simp [G, bendPath]
  have key : ∀ᶠ z in 𝓝 ((1, 1, 0) : ℝ × ℝ × ℝ),
      (G z < 0 ↔ across E < across E') ∧ G z ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · filter_upwards [(hG.tendsto _).eventually (gt_mem_nhds (h0 ▸ sub_neg.2 hlt))] with z hz
      exact ⟨⟨fun _ => hlt, fun _ => hz⟩, hz.ne⟩
    · filter_upwards [(hG.tendsto _).eventually (lt_mem_nhds (h0 ▸ sub_pos.2 hlt))] with z hz
      exact ⟨⟨fun h => absurd h hz.not_gt, fun h => absurd h hlt.not_gt⟩, hz.ne'⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 key
  filter_upwards [Ioo_mem_nhdsGT hr] with δ hδ τ τ' q hτ hτ' hq
  obtain ⟨h₁, h₂⟩ := hball (y := (τ, τ', q)) (by
    simp [Prod.dist_eq, Real.dist_eq, hτ.trans_lt hδ.2, hτ'.trans_lt hδ.2, hq.trans_lt hδ.2])
  exact ⟨sub_neg.symm.trans h₁, sub_ne_zero.1 h₂⟩

/-- **A band beside a bend**, for paths near enough the segments: depths that put the leg that
leaves in front of exactly the bands above the middle of its way say who is in front; near the
mean the order across is that of `innerPlace`, near the ends that of the ends. -/
theorem exists_pos_bendRow {E : ι → ℂ} {p : κ → ℂ} {k : κ → ℤ} [Finite J] [Finite κ] (O : ℂ)
    (leg : J → ι) (hbend : ∀ c, IsBend m H μ E L ℓ (p c) (k c))
    (hnext : ∀ j, L (leg j) = ℓ ∨ |L (leg j) - ℓ| = 1)
    (hinj : Function.Injective fun j => across (E (leg j)))
    (hpinj : Function.Injective fun c => across (p c)) :
    ∃ δ > 0, ∀ (τ : J → ℝ) (q : ℝ), (∀ j, τ j ∈ Ioc (0 : ℝ) 1 ∧ |q - (1 - τ j)| ≤ δ) →
      (∀ j j', τ j = τ j' ∨ 1 - δ ≤ τ j) →
      (∀ d : J ⊕ κ → ℕ,
        (∀ j c, L (leg j) ≠ ℓ → (ℓ + L (leg j) < 2 * k c → d (.inl j) < d (.inr c)) ∧
          (2 * k c ≤ ℓ + L (leg j) → d (.inr c) < d (.inl j))) →
        ∀ x y, across (bendRow O (∑ i, μ i • E i) (E ∘ leg) p τ q x) =
            across (bendRow O (∑ i, μ i • E i) (E ∘ leg) p τ q y) →
          (bendRow O (∑ i, μ i • E i) (E ∘ leg) p τ q x).im <
            (bendRow O (∑ i, μ i • E i) (E ∘ leg) p τ q y).im → d x < d y) ∧
      ((∀ j, τ j ≤ δ) → ∀ {n : ℕ} (role : Fin n → J ⊕ κ),
        StrictMono (innerPlace (∑ i, μ i • E i) (E ∘ leg) p ∘ role) →
        StrictMono fun i => across (bendRow O (∑ i, μ i • E i) (E ∘ leg) p τ q (role i))) ∧
      ((∀ j, 1 - δ ≤ τ j) → ∀ {n : ℕ} (role : Fin n → J ⊕ κ),
        (StrictMono fun i => across (Sum.elim (E ∘ leg) p (role i))) →
        StrictMono fun i => across (bendRow O (∑ i, μ i • E i) (E ∘ leg) p τ q (role i))) := by
  set O' := ∑ i, μ i • E i with hO'
  have hA : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ jc : J × κ, _ :=
    eventually_all.2 fun jc => (hbend jc.2).eventually_meet O (hnext jc.1)
  have hB : ∀ᶠ z in 𝓝 ((0, 0) : ℝ × ℝ), ∀ jc : J × κ, _ :=
    eventually_all.2 fun jc => eventually_sides O O' (E (leg jc.1)) (p jc.2) (A := O')
      (by simp [hO']) (hbend jc.2).across_mean_ne
  have hC : ∀ᶠ z in 𝓝 ((0, 1) : ℝ × ℝ), ∀ jc : J × κ, _ :=
    eventually_all.2 fun jc => eventually_sides O O' (E (leg jc.1)) (p jc.2) (A := E (leg jc.1))
      (by simp) ((hbend jc.2).across_end_ne _).symm
  have hD : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ jj : {jj : J × J // jj.1 ≠ jj.2}, _ := eventually_all.2
    fun jj => eventually_ends O O' _ _ fun e => jj.2 (hinj e)
  obtain ⟨δ₄, hD, hδ₄, hδ₄'⟩ := (hD.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num))).exists
  rw [Metric.eventually_nhds_iff] at hA hB hC
  obtain ⟨δ₁, hδ₁, hA⟩ := hA
  obtain ⟨δ₂, hδ₂, hB⟩ := hB
  obtain ⟨δ₃, hδ₃, hC⟩ := hC
  refine ⟨min (min δ₁ (min δ₂ δ₃)) δ₄ / 2, by positivity, fun τ q hτq hpair => ?_⟩
  set δ := min (min δ₁ (min δ₂ δ₃)) δ₄ / 2 with hδ
  have hpos : 0 < δ := by positivity
  have h₀ : min (min δ₁ (min δ₂ δ₃)) δ₄ ≤ min δ₁ (min δ₂ δ₃) := min_le_left _ _
  have h₄ : 2 * δ ≤ δ₄ := by
    have := min_le_right (min δ₁ (min δ₂ δ₃)) δ₄
    linarith
  have h₁ : δ < δ₁ := by have := min_le_left δ₁ (min δ₂ δ₃); linarith
  have h₂ : δ < δ₂ := by
    have := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_left δ₂ δ₃); linarith
  have h₃ : δ < δ₃ := by
    have := (min_le_right δ₁ (min δ₂ δ₃)).trans (min_le_right δ₂ δ₃); linarith
  obtain ⟨e, hq⟩ : ∃ e : J → ℝ, ∀ j, q = 1 - τ j + e j ∧ |e j| ≤ δ :=
    ⟨fun j => q - (1 - τ j), fun j => ⟨by ring, (hτq j).2⟩⟩
  have hlegs : ∀ j j', j ≠ j' →
      (across (bendPath O O' (E (leg j)) (τ j) q) < across (bendPath O O' (E (leg j')) (τ j') q) ↔
        across (E (leg j)) < across (E (leg j'))) ∧
      across (bendPath O O' (E (leg j)) (τ j) q) ≠
        across (bendPath O O' (E (leg j')) (τ j') q) := by
    intro j j' hne
    by_cases h' : τ j = τ j'
    · have h0 := across_bendPath_sub O O' (E (leg j)) (E (leg j')) (τ j) q
      rw [← h']
      refine ⟨?_, fun he => ?_⟩
      · rw [← sub_neg, h0]
        constructor <;> intro h'' <;> nlinarith [(hτq j).1.1]
      · rw [he, sub_self, eq_comm, mul_eq_zero] at h0
        exact hne (hinj (sub_eq_zero.1 (h0.resolve_left (hτq j).1.1.ne')))
    · have a := (hpair j j').resolve_left h'
      have a' := (hpair j' j).resolve_left (Ne.symm h')
      have b := (hτq j).1.2
      have b' := (hτq j').1.2
      have c := abs_le.1 (hτq j).2
      exact hD ⟨(j, j'), hne⟩ (τ j) (τ j') q (abs_le.2 ⟨by linarith, by linarith⟩)
        (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
  refine ⟨fun d hd x y hxy him => ?_, fun hsmall n role hrole i i' hii' => ?_,
    fun hlarge n role hrole i i' hii' => ?_⟩
  · have hmeet : ∀ j c, across (bendPath O O' (E (leg j)) (τ j) q) = across (p c) → _ :=
      fun j c => by
        rw [(hq j).1]
        exact hA (y := e j) (by simpa using (hq j).2.trans_lt h₁) (j, c) (τ j)
          (Ioc_subset_Icc_self (hτq j).1)
    rcases x with j | c <;> rcases y with j' | c' <;>
      simp only [bendRow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hxy him
    · rcases eq_or_ne j j' with rfl | hne
      · exact absurd him (lt_irrefl _)
      · exact absurd hxy (hlegs j j' hne).2
    · obtain ⟨hj, hbelow, habove⟩ := hmeet j c' hxy
      rw [← (hq j).1] at hbelow habove
      rcases lt_or_ge (ℓ + L (leg j)) (2 * k c') with hk | hk
      · exact (hd j c' hj).1 hk
      · exact absurd him (habove hk).not_gt
    · obtain ⟨hj, hbelow, habove⟩ := hmeet j' c hxy.symm
      rw [← (hq j').1] at hbelow habove
      rcases lt_or_ge (ℓ + L (leg j')) (2 * k c) with hk | hk
      · exact absurd him (hbelow hk).not_gt
      · exact (hd j' c hj).2 hk
    · obtain rfl := hpinj hxy
      exact absurd him (lt_irrefl _)
  · have hside := fun j c => hB (y := (e j, τ j)) (by
      simp [Prod.dist_eq, abs_of_pos (hτq j).1.1, (hq j).2.trans_lt h₂,
        (hsmall j).trans_lt h₂]) (j, c)
    have hlt := hrole hii'
    simp only [Function.comp_apply] at hlt
    show across (bendRow O O' _ p _ _ (role i)) < across (bendRow O O' _ p _ _ (role i'))
    generalize role i = x, role i' = y at hlt
    rcases x with j | c <;> rcases y with j' | c' <;>
      simp only [innerPlace, bendRow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
        Prod.Lex.toLex_lt_toLex, lt_irrefl, false_or, or_false, true_and, and_false] at hlt ⊢
    · exact (hlegs j j' fun h => by subst h; exact lt_irrefl _ hlt).1.2 hlt
    · rw [(hq j).1]
      exact (hside j c').1 (hlt.resolve_right fun e => (hbend c').across_mean_ne e.1.symm)
    · rw [(hq j').1]
      exact (hside j' c).2 (hlt.resolve_right fun e => (hbend c).across_mean_ne e.1)
    · exact hlt
  · have hside := fun j c => hC (y := (e j, τ j)) (by
      have : |τ j - 1| ≤ δ := by
        rw [abs_le]; constructor <;> linarith [(hτq j).1.2, hlarge j]
      simp [Prod.dist_eq, Real.dist_eq, (hq j).2.trans_lt h₃, this.trans_lt h₃]) (j, c)
    have hlt := hrole hii'
    show across (bendRow O O' _ p _ _ (role i)) < across (bendRow O O' _ p _ _ (role i'))
    beta_reduce at hlt
    generalize role i = x, role i' = y at hlt
    rcases x with j | c <;> rcases y with j' | c' <;>
      simp only [bendRow, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at hlt ⊢
    · exact (hlegs j j' fun h => by subst h; exact lt_irrefl _ hlt).1.2 hlt
    · rw [(hq j).1]
      exact (hside j c').1 hlt
    · rw [(hq j').1]
      exact (hside j' c).2 hlt
    · exact hlt

end DefectTQFT.SurgeryHQFT.BendTransfer

/-! ### A band of moving points -/

namespace RibbonGraphB.Diagram

open CategoryTheory MonoidalCategory
open TangleB.RibbonCat
open DefectTQFT.SurgeryHQFT.BendTransfer (PageScreen across)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {X : Type*} {β : X → Branch D} {a b z : ℝ}

/-- Branches that cross a band strictly have no horizontal point in it. -/
theorem IsCoveredBy.deriv_height_ne_zero_of_span (h : D.IsCoveredBy a b β)
    (hspan : ∀ x, (β x).bottom < a ∧ b < (β x).top) (r : Fin D.graph.ribbons) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hz : (D.strand r s).2.2 ∈ Icc a b) :
    (deriv (D.strand r) s).2.2 ≠ 0 := by
  refine h.deriv_height_ne_zero (fun x t ht hzt => ?_) r s hs hz
  have := hspan x
  simp only [Branch.bottom, Branch.top] at this
  rcases ht with rfl | rfl <;> cases hu : (β x).up <;>
    simp only [hu, Bool.false_eq_true, if_false, if_true] at this <;>
    linarith [hzt.1, hzt.2, this.1, this.2]

variable {S : PageScreen} {path : X → ℝ → ℂ} {n n' : ℕ} {role : Fin n → X} {role' : Fin n' → X}
  (hS : ∀ x, ∀ s ∈ Icc (β x).start (β x).stop, (β x).height s ∈ Icc a b →
    D.strand (β x).ribbon s = S.point (path x ((β x).height s)) ((β x).height s))
include hS

/-- **A row of a band** is in the order of the points across. -/
theorem IsCoveredBy.isRowOf_of_page (h : D.IsCoveredBy a b β)
    (hspan : ∀ x, (β x).bottom < a ∧ b < (β x).top) (hz : z ∈ Icc a b)
    (hrole : Function.Surjective role)
    (hord : StrictMono fun i => across (path (role i) z)) : D.IsRowOf z (β ∘ role) := by
  refine h.isRowOf hz role
    (fun i => (β _).crosses_of_mem ⟨(hspan _).1.trans_le hz.1, hz.2.trans_lt (hspan _).2⟩)
    (fun j hj => absurd (hrole j) hj) fun i j hij s hs s' hs' e e' => ?_
  have p₁ := hS _ s hs (e.symm ▸ hz)
  have p₂ := hS _ s' hs' (e'.symm ▸ hz)
  rw [e] at p₁
  rw [e'] at p₂
  rw [p₁, p₂, S.point_across_lt_iff]
  exact hord hij

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {Lv : Set ℝ}

omit hS [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The words of the rows when a word of crossings reorders their labels. -/
theorem IsRowOf.braidList_word_of_labels {z' : ℝ} (hP : D.IsRowOf z (β ∘ role))
    (hQ : D.IsRowOf z' (β ∘ role')) {w : List (ℕ × Bool)}
    (hw : braidList w (List.ofFn role) = List.ofFn role') :
    braidList w hP.row.word = hQ.row.word := by
  rw [hP.row_word, hQ.row_word]
  have e := congrArg (List.map fun x => (D.colouring.ribbon (β x).ribbon, (β x).sign)) hw
  rw [← braidList_map, List.map_ofFn, List.map_ofFn] at e
  exact e

/-- **The value of a band of moving points**: a word that reorders their labels, layered for
depths of the labels by which of two seen at one place the lower has the smaller. -/
theorem hasSlabValue_braid_of_page (hP : D.IsRowOf a (β ∘ role)) (hQ : D.IsRowOf b (β ∘ role'))
    (hlt : a < b) (hc : ∀ c, ∀ q ∈ unitSquare, (D.plaque c q).2.2 ∉ Icc a b)
    (hmono : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (D.strand r s).2.2 ∈ Icc a b →
      (deriv (D.strand r) s).2.2 ≠ 0)
    {d : X → ℕ} {w : List (ℕ × Bool)} (hw : braidList w (List.ofFn role) = List.ofFn role')
    (hd : IsLayered d w (List.ofFn role) = true)
    (hfront : ∀ t ∈ Icc a b, ∀ x y, across (path x t) = across (path y t) →
      (path x t).im < (path y t).im → d x < d y) :
    HasSlabValue hθ D W Lv hP.row hQ.row
      (braidTo signedObj w (hP.braidList_word_of_labels hQ hw)) := by
  refine hasSlabValue_braid_of_branches hP hQ hlt hc hmono (d := fun i => d (role i)) ?_ _
    (fun i j hij => ?_) fun i i' s hs s' hs' hz e hx => ?_
  · rwa [← isLayered_map, ← List.ofFn_eq_map]
  · have h := congrArg (fun l => l[j.1]?) hw
    simp only [List.ofFn_eq_map, braidList_map, List.getElem?_map, hij, Option.map_some,
      List.getElem?_eq_getElem (show j.1 < (List.finRange n').length by simp),
      List.getElem_finRange, Option.some.injEq] at h
    exact congrArg β h.symm
  · have e₁ := hS _ s hs hz
    have hh : (β (role i)).height s = (β (role i')).height s' := congrArg Prod.snd e
    have e₂ := hS _ s' hs' (hh ▸ hz)
    simp only [Function.comp_apply] at e hx
    rw [e₁, e₂, S.point_snd_eq_iff] at e
    rw [e₁, e₂, ← hh] at hx
    rw [← hh] at e
    rw [S.point_fst_lt_iff e.1] at hx
    exact hfront _ hz _ _ e.1.symm hx

end RibbonGraphB.Diagram

end
