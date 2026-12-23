/-
The surface with two half discs replaced by their double cover.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSplit
import Canon.Lemmas.RiemannSurface.DiscMapParameters
import Canon.Lemmas.RiemannSurface.GluedParameters
import Mathlib.Topology.UrysohnsLemma

/-!
# Replacing two half discs by a double cover

Let a branched cover of the disc have two sheets over a half disc at a point of the circle, in a
coordinate `c` there.  For small `p, q > 0` the part of them near the point may be replaced by the
double cover `(z - p) (z + q) / z`: the result is again a compact space over the disc with branched
parameters, made of the old surface off the inner parts and of a piece of the half-plane, glued
where the two roots are on the two sheets.

## Main definitions

* `BorderedFloer.Strips.East.IsSheetPair`: two sheets over a half disc.
* `BorderedFloer.Strips.East.doublePiece`: the piece of the half-plane.
* `BorderedFloer.Strips.East.sheetIndex`: the sheet of a point of the piece.

## Main results

* `BorderedFloer.Strips.East.exists_doubleSurface`: the surface.
-/

open Set Filter Metric Complex DiscBranchedCover
open scoped Manifold Topology ContDiff


noncomputable section

namespace BorderedFloer.Strips.East

/-- Two disjoint sheets of a map to the disc over the half disc of radius `R` in a coordinate. -/
structure IsSheetPair {X : Type} [TopologicalSpace X] (f : X → ℂ) (R : ℝ) (c : ℂ → ℂ)
    (σ : Bool → ℂ → X) : Prop where
  /-- The coordinate is analytic. -/
  analytic : AnalyticOnNhd ℂ c (ball 0 R)
  /-- It is injective. -/
  injOn_coord : InjOn c (ball 0 R)
  /-- The upper half goes to the closed disc. -/
  norm_le_one_iff : ∀ w ∈ ball (0 : ℂ) R, ‖c w‖ ≤ 1 ↔ 0 ≤ w.im
  /-- The real points go to the circle. -/
  norm_eq_one_iff : ∀ w ∈ ball (0 : ℂ) R, ‖c w‖ = 1 ↔ w.im = 0
  /-- It has no critical points. -/
  deriv_ne_zero : ∀ w ∈ ball (0 : ℂ) R, deriv c w ≠ 0
  /-- The sheets are continuous. -/
  continuousOn : ∀ k, ContinuousOn (σ k) (ball 0 R ∩ {w | 0 ≤ w.im})
  /-- They lie over the coordinate. -/
  map_eq : ∀ k, ∀ w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im}, f (σ k w) = c w
  /-- They are open. -/
  isOpen_image : ∀ k, ∀ O, IsOpen O → IsOpen (σ k '' (ball 0 R ∩ {w | 0 ≤ w.im} ∩ O))
  /-- They are apart. -/
  disjoint : Disjoint (σ true '' (ball 0 R ∩ {w | 0 ≤ w.im}))
    (σ false '' (ball 0 R ∩ {w | 0 ≤ w.im}))

/-- The part of the closed half-plane over the half disc of radius `r`. -/
def doublePiece (p q r : ℝ) : Set ℂ :=
  {z | 0 ≤ z.im ∧ z ≠ 0 ∧ ‖doubleCover p q z‖ ≤ r}

/-- It is compact. -/
theorem isCompact_doublePiece {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (r : ℝ) :
    IsCompact (doublePiece p q r) := by
  have heq : doublePiece p q r = {z : ℂ | 0 ≤ z.im ∧ ‖(z - p) * (z + q)‖ ≤ r * ‖z‖} := by
    ext z
    by_cases hz : z = 0
    · subst hz
      simp [doublePiece, hp.ne', hq.ne']
    · simp [doublePiece, hz, doubleCover_eq hz, div_le_iff₀ (norm_pos_iff.2 hz)]
  have hl : Continuous fun z : ℂ => ‖(z - p) * (z + q)‖ := by fun_prop
  have hr : Continuous fun z : ℂ => r * ‖z‖ := by fun_prop
  rw [heq, isCompact_iff_isClosed_bounded]
  refine ⟨(isClosed_le continuous_const continuous_im).inter (isClosed_le hl hr),
    (isBounded_iff_forall_norm_le).2 ⟨|r| + p + q, fun z hz => ?_⟩⟩
  by_contra h
  push Not at h
  have h1 : ‖z‖ - p ≤ ‖z - (p : ℂ)‖ := by
    simpa [abs_of_pos hp] using norm_sub_norm_le z (p : ℂ)
  have h2 : ‖z‖ - q ≤ ‖z + (q : ℂ)‖ := by
    simpa [abs_of_pos hq] using norm_sub_norm_le z (-(q : ℂ))
  have h3 := hz.2
  rw [norm_mul] at h3
  nlinarith [abs_nonneg r, le_abs_self r, mul_le_mul h1 h2 (by linarith [abs_nonneg r])
    (norm_nonneg _), mul_pos hp hq]

/-- The preimage on the sheet of the number `k` of two. -/
def sheetRoot (p q : ℝ) (k : Bool) (w : ℂ) : ℂ :=
  if k then outerRoot p q w else -((p * q : ℝ) : ℂ) / outerRoot p q w

/-- The number of the sheet of a point of the double cover. -/
def sheetIndex (p q : ℝ) (z : ℂ) : Bool :=
  decide (p * q ≤ ‖z‖ ^ 2)

section

variable {p q : ℝ} {w z : ℂ} (hp : 0 < p) (hq : 0 < q)
include hp hq

/-- The preimages on the two sheets. -/
theorem sheetRoot_spec (hpw : p < ‖w‖ / 8) (hqw : q < ‖w‖ / 8) (hw : 0 ≤ w.im) (k : Bool) :
    0 ≤ (sheetRoot p q k w).im ∧ sheetRoot p q k w ≠ 0 ∧
      doubleCover p q (sheetRoot p q k w) = w ∧ sheetIndex p q (sheetRoot p q k w) = k := by
  have hp' : |p| < ‖w‖ / 8 := by rwa [abs_of_pos hp]
  have hq' : |q| < ‖w‖ / 8 := by rwa [abs_of_pos hq]
  have hz := outerRoot_ne_zero hp' hq'
  have hpq : p * q ≠ 0 := (mul_pos hp hq).ne'
  have hbig := le_norm_outerRoot hp' hq'
  have hlt : p * q < ‖outerRoot p q w‖ ^ 2 := by nlinarith
  cases k
  · refine ⟨?_, div_ne_zero (neg_ne_zero.2 (ofReal_ne_zero.2 hpq)) hz,
      (doubleCover_swap hpq hz).trans (doubleCover_outerRoot hp' hq'), ?_⟩
    · simp only [sheetRoot, Bool.false_eq_true, if_false, div_im, neg_im, ofReal_im,
        ofReal_re, zero_mul, zero_div, zero_sub, neg_div, neg_neg]
      exact div_nonneg (mul_nonneg (mul_pos hp hq).le (outerRoot_im_nonneg hp' hq' hw))
        (normSq_nonneg _)
    · simp only [sheetIndex, sheetRoot, Bool.false_eq_true, if_false, norm_div, norm_neg,
        norm_real, Real.norm_of_nonneg (mul_pos hp hq).le, div_pow, decide_eq_false_iff_not, not_le]
      rw [div_lt_iff₀ (by positivity), sq]
      exact mul_lt_mul_of_pos_left hlt (mul_pos hp hq)
  · exact ⟨outerRoot_im_nonneg hp' hq' hw, hz, doubleCover_outerRoot hp' hq',
      decide_eq_true hlt.le⟩

/-- A point over the outer part is the preimage on its sheet. -/
theorem eq_sheetRoot (hzi : 0 ≤ z.im) (hz : z ≠ 0) (hpw : p < ‖doubleCover p q z‖ / 8)
    (hqw : q < ‖doubleCover p q z‖ / 8) :
    z = sheetRoot p q (sheetIndex p q z) (doubleCover p q z) := by
  have hp' : |p| < ‖doubleCover p q z‖ / 8 := by rwa [abs_of_pos hp]
  have hq' : |q| < ‖doubleCover p q z‖ / 8 := by rwa [abs_of_pos hq]
  have hne := outerRoot_ne_zero hp' hq'
  obtain ⟨k, hk⟩ : ∃ k, z = sheetRoot p q k (doubleCover p q z) := by
    rcases (doubleCover_eq_iff hz hne).1 (doubleCover_outerRoot hp' hq').symm with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, (eq_div_iff hne).2 h⟩
  obtain ⟨-, -, -, h4⟩ := sheetRoot_spec hp hq hpw hqw
    (doubleCover_im_nonneg hp.le hq.le hzi) k
  rw [← hk] at h4
  rwa [h4]

/-- The preimage on a sheet is continuous. -/
theorem continuousAt_sheetRoot (hpw : p < ‖w‖ / 8) (hqw : q < ‖w‖ / 8) (k : Bool) :
    ContinuousAt (sheetRoot p q k) w := by
  have hp' : |p| < ‖w‖ / 8 := by rwa [abs_of_pos hp]
  have hq' : |q| < ‖w‖ / 8 := by rwa [abs_of_pos hq]
  have h1 : ContinuousAt (outerRoot p q) w :=
    ((contDiffAt_outerRoot hp' hq' (n := 1)).2.continuousAt).comp
      (f := fun w' : ℂ => ((p, q), w')) (by fun_prop)
  cases k
  · exact continuousAt_const.div h1 (outerRoot_ne_zero hp' hq')
  · exact h1

/-- The sheet is locally constant over the outer part. -/
theorem eventually_sheetIndex_eq (hzi : 0 ≤ z.im) (hz : z ≠ 0)
    (hpw : p < ‖doubleCover p q z‖ / 8) (hqw : q < ‖doubleCover p q z‖ / 8) :
    ∀ᶠ y in 𝓝 z, sheetIndex p q y = sheetIndex p q z := by
  have hbig := le_norm_outerRoot (w := doubleCover p q z) (by rwa [abs_of_pos hp])
    (by rwa [abs_of_pos hq])
  have hne : ‖z‖ ^ 2 ≠ p * q := fun he => by
    have hk := eq_sheetRoot hp hq hzi hz hpw hqw
    have hi : sheetIndex p q z = true := decide_eq_true he.ge
    rw [hi] at hk
    rw [← show z = outerRoot p q (doubleCover p q z) from hk] at hbig
    nlinarith
  have hc : ContinuousAt (fun y : ℂ => ‖y‖ ^ 2) z := by fun_prop
  rcases hne.lt_or_gt with h | h
  · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
    simp [sheetIndex, hy.not_ge, h.not_ge]
  · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
    simp [sheetIndex, hy.le, h.le]

end

private theorem isClosed_sep_not {α : Type*} [TopologicalSpace α] {A : Set α} (hA : IsClosed A)
    {P : α → Prop} (hP : ∀ a ∈ A, P a → ∀ᶠ b in 𝓝[A] a, P b) : IsClosed {a ∈ A | ¬ P a} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun a ha => ?_)
  by_cases haA : a ∈ A
  · filter_upwards [eventually_nhdsWithin_iff.1 (hP a haA (not_not.1 fun h => ha ⟨haA, h⟩))]
      with b hb hb'
    exact hb'.2 (hb hb'.1)
  · filter_upwards [hA.isOpen_compl.mem_nhds haA] with b hb hb' using hb hb'.1

private theorem exists_union {α β Y : Type} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace Y] [T2Space Y] {A : Set α} {B : Set β} (hA : IsCompact A) (hB : IsCompact B)
    (hB₀ : B.Nonempty) {I : α → Y} {J : β → Y} (hI : ContinuousOn I A) (hJ : ContinuousOn J B) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (ι : X' → Y) (i : α → X') (j : β → X'),
      T2Space X' ∧ CompactSpace X' ∧ Continuous ι ∧ Function.Injective ι ∧
      EqOn (ι ∘ i) I A ∧ EqOn (ι ∘ j) J B ∧ ContinuousOn i A ∧ ContinuousOn j B ∧
      (∀ x, (∃ a ∈ A, i a = x) ∨ ∃ z ∈ B, j z = x) ∧
      ∀ S : Set X', IsClosed {a ∈ A | i a ∈ S} → IsClosed {z ∈ B | j z ∈ S} → IsClosed S := by
  classical
  obtain ⟨z₀, hz₀⟩ := hB₀
  let X' := {x : Y // x ∈ I '' A ∪ J '' B}
  let d : X' := ⟨J z₀, mem_union_right _ (mem_image_of_mem _ hz₀)⟩
  let i : α → X' := fun a => if ha : a ∈
    A then ⟨I a, mem_union_left _ (mem_image_of_mem _ ha)⟩ else d
  let j : β → X' := fun z => if hz : z ∈
    B then ⟨J z, mem_union_right _ (mem_image_of_mem _ hz)⟩ else d
  have hiv : EqOn (Subtype.val ∘ i) I A := fun a ha => by simp [i, ha]
  have hjv : EqOn (Subtype.val ∘ j) J B := fun z hz => by simp [j, hz]
  have hic : ContinuousOn i A := Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hI.congr hiv)
  have hjc : ContinuousOn j B := Topology.IsInducing.subtypeVal.continuousOn_iff.2 (hJ.congr hjv)
  have hcov : ∀ x : X', (∃ a ∈ A, i a = x) ∨ ∃ z ∈ B, j z = x := fun x =>
    x.2.imp (fun ⟨a, ha, h⟩ => ⟨a, ha, Subtype.ext ((hiv ha).trans h)⟩)
      fun ⟨z, hz, h⟩ => ⟨z, hz, Subtype.ext ((hjv hz).trans h)⟩
  have hXc : CompactSpace X' := isCompact_iff_compactSpace.1
    ((hA.image_of_continuousOn hI).union (hB.image_of_continuousOn hJ))
  refine ⟨X', inferInstance, Subtype.val, i, j, inferInstance, hXc, continuous_subtype_val,
    Subtype.val_injective, hiv, hjv, hic, hjc, hcov, fun S h1 h2 => ?_⟩
  rw [show S = i '' {a ∈ A | i a ∈ S} ∪ j '' {z ∈ B | j z ∈ S} from ext fun x =>
    ⟨fun hx => (hcov x).imp (fun ⟨a, ha, e⟩ => ⟨a, ⟨ha, e ▸ hx⟩, e⟩)
      fun ⟨z, hz, e⟩ => ⟨z, ⟨hz, e ▸ hx⟩, e⟩,
    fun hx => hx.elim (fun ⟨a, ha, e⟩ => e ▸ ha.2) fun ⟨z, hz, e⟩ => e ▸ hz.2⟩]
  exact ((hA.of_isClosed_subset h1 fun a ha => ha.1).image_of_continuousOn
    (hic.mono fun a ha => ha.1)).isClosed.union
      ((hB.of_isClosed_subset h2 fun z hz => hz.1).image_of_continuousOn
        (hjc.mono fun z hz => hz.1)).isClosed

private def cutOff (r : ℝ) (w : ℂ) : ℝ := max 0 (min 1 (3 - 2 * ‖w‖ / r))

private theorem continuous_cutOff (r : ℝ) : Continuous (cutOff r) := by
  unfold cutOff; fun_prop

private theorem cutOff_eq_one {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : ‖w‖ ≤ r) : cutOff r w = 1 := by
  have : 2 * ‖w‖ / r ≤ 2 := by rw [div_le_iff₀ hr]; linarith
  rw [cutOff, min_eq_left (by linarith), max_eq_right zero_le_one]

private theorem cutOff_eq_zero {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : 3 * r / 2 ≤ ‖w‖) :
    cutOff r w = 0 := by
  have : 3 ≤ 2 * ‖w‖ / r := by rw [le_div_iff₀ hr]; linarith
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

private structure IsSmall (R r p q : ℝ) : Prop where
  radius_pos : 0 < r
  le_radius : 3 * r ≤ R
  left_pos : 0 < p
  right_pos : 0 < q
  left_lt : 8 * p < r
  right_lt : 8 * q < r

variable {X : Type} [TopologicalSpace X]

private def mapB (r p q : ℝ) (c : ℂ → ℂ) (σ : Bool → ℂ → X) (z : ℂ) :
    ℂ × ℂ × (C(X, ℝ) → ℝ) :=
  (c (doubleCover p q z), (cutOff r (doubleCover p q z) : ℂ) * z,
    (1 - cutOff r (doubleCover p q z)) •
      (fun g : C(X, ℝ) => g (σ (sheetIndex p q z) (doubleCover p q z))))

open scoped Classical in
private def mapA (f : X → ℂ) (R r p q : ℝ) (c : ℂ → ℂ) (σ : Bool → ℂ → X) (a : X) :
    ℂ × ℂ × (C(X, ℝ) → ℝ) :=
  if h : ∃ kw : Bool × ℂ, kw.2 ∈ ball 0 R ∩ {w | 0 ≤ w.im} ∧ r ≤ ‖kw.2‖ ∧ σ kw.1 kw.2 = a then
    mapB r p q c σ (sheetRoot p q h.choose.1 h.choose.2)
  else (f a, 0, fun g : C(X, ℝ) => g a)

variable {f : X → ℂ} {R r p q : ℝ} {c : ℂ → ℂ} {σ : Bool → ℂ → X}

namespace IsSheetPair

variable (h : IsSheetPair f R c σ)
include h

/-- A point of the two sheets determines sheet and coordinate. -/
theorem eq_and_eq {k k' : Bool} {w w' : ℂ} (hw : w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im})
    (hw' : w' ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im}) (he : σ k w = σ k' w') : k = k' ∧ w = w' := by
  have hk : k = k' := by
    by_contra hne
    cases k <;> cases k' <;> simp at hne
    · exact disjoint_left.1 h.disjoint ⟨w', hw', rfl⟩ ⟨w, hw, he⟩
    · exact disjoint_left.1 h.disjoint ⟨w, hw, rfl⟩ ⟨w', hw', he.symm⟩
  subst hk
  exact ⟨rfl, h.injOn_coord hw.1 hw'.1 (by rw [← h.map_eq k w hw, ← h.map_eq k w' hw', he])⟩

/-- A closed part of a sheet is closed. -/
theorem isClosed_image [T2Space X] (k : Bool) {s : ℝ} (hs : s < R) :
    IsClosed (σ k '' (closedBall 0 s ∩ {w | 0 ≤ w.im})) :=
  (((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_im)).image_of_continuousOn
      ((h.continuousOn k).mono fun _ hw =>
        ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw.1).trans_lt hs), hw.2⟩)).isClosed

variable (hs : IsSmall R r p q)
include hs

omit [TopologicalSpace X] h in
private theorem mem_halfBall {z : ℂ} (hz : z ∈ doublePiece p q (2 * r)) :
    doubleCover p q z ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} :=
  ⟨mem_ball_zero_iff.2 (hz.2.2.trans_lt (by linarith [hs.radius_pos, hs.le_radius])),
    doubleCover_im_nonneg hs.left_pos.le hs.right_pos.le hz.1⟩

omit [TopologicalSpace X] h in
private theorem root_spec (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im})
    (hwr : r ≤ ‖w‖) :
    0 ≤ (sheetRoot p q k w).im ∧ sheetRoot p q k w ≠ 0 ∧
      doubleCover p q (sheetRoot p q k w) = w ∧ sheetIndex p q (sheetRoot p q k w) = k :=
  sheetRoot_spec hs.left_pos hs.right_pos (by linarith [hs.left_lt]) (by linarith [hs.right_lt])
    hw.2 k

omit hs in
private theorem mapA_sheet (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im})
    (hwr : r ≤ ‖w‖) :
    mapA f R r p q c σ (σ k w) = mapB r p q c σ (sheetRoot p q k w) := by
  classical
  have hex : ∃ kw : Bool × ℂ, kw.2 ∈ ball 0 R ∩ {w | 0 ≤ w.im} ∧ r ≤ ‖kw.2‖ ∧
      σ kw.1 kw.2 = σ k w := ⟨(k, w), hw, hwr, rfl⟩
  simp only [mapA, dif_pos hex]
  obtain ⟨h1, h2⟩ := h.eq_and_eq hex.choose_spec.1 hw hex.choose_spec.2.2
  rw [h1, h2]

private theorem mapA_sheet_eq (k : Bool) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im})
    (hwr : r ≤ ‖w‖) :
    mapA f R r p q c σ (σ k w) = (f (σ k w), (cutOff r w : ℂ) * sheetRoot p q k w,
      (1 - cutOff r w) • fun g : C(X, ℝ) => g (σ k w)) := by
  obtain ⟨-, -, h3, h4⟩ := root_spec hs k hw hwr
  rw [h.mapA_sheet k hw hwr, mapB, h3, h4, h.map_eq k w hw]

private theorem mapA_outside {a : X}
    (ha : ∀ k, a ∉ σ k '' (closedBall 0 (3 * r / 2) ∩ {w | 0 ≤ w.im})) :
    mapA f R r p q c σ a = (f a, 0, fun g : C(X, ℝ) => g a) := by
  classical
  by_cases hex : ∃ kw : Bool × ℂ, kw.2 ∈ ball 0 R ∩ {w | 0 ≤ w.im} ∧ r ≤ ‖kw.2‖ ∧
      σ kw.1 kw.2 = a
  · obtain ⟨⟨k, w⟩, hw, hwr, rfl⟩ := hex
    have hlt : 3 * r / 2 < ‖w‖ := not_le.1 fun hle =>
      ha k ⟨w, ⟨mem_closedBall_zero_iff.2 hle, hw.2⟩, rfl⟩
    rw [h.mapA_sheet_eq hs k hw hwr, cutOff_eq_zero hs.radius_pos hlt.le]
    simp
  · simp only [mapA, dif_neg hex]

private theorem mapA_fst (a : X) : (mapA f R r p q c σ a).1 = f a := by
  classical
  by_cases hex : ∃ kw : Bool × ℂ, kw.2 ∈ ball 0 R ∩ {w | 0 ≤ w.im} ∧ r ≤ ‖kw.2‖ ∧
      σ kw.1 kw.2 = a
  · obtain ⟨⟨k, w⟩, hw, hwr, rfl⟩ := hex
    rw [h.mapA_sheet_eq hs k hw hwr]
  · simp only [mapA, dif_neg hex]

omit [TopologicalSpace X] h in
private theorem cases_of_mem {a : X}
    (ha : ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})) :
    (∀ k, a ∉ σ k '' (closedBall 0 (3 * r / 2) ∩ {w : ℂ | 0 ≤ w.im})) ∨
      ∃ k w, w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} ∧ r ≤ ‖w‖ ∧ ‖w‖ ≤ 3 * r / 2 ∧ a = σ k w := by
  refine or_iff_not_imp_left.2 fun hne => ?_
  simp only [not_forall, not_not] at hne
  obtain ⟨k, w, ⟨hw, hwi⟩, rfl⟩ := hne
  have hws := mem_closedBall_zero_iff.1 hw
  exact ⟨k, w, ⟨mem_ball_zero_iff.2 (hws.trans_lt (by linarith [hs.radius_pos, hs.le_radius])),
    hwi⟩, not_lt.1 fun hlt => ha k ⟨w, ⟨mem_ball_zero_iff.2 hlt, hwi⟩, rfl⟩, hws, rfl⟩

private theorem continuousOn_mapB :
    ContinuousOn (mapB r p q c σ) (doublePiece p q (2 * r)) := by
  have hdc : ContinuousOn (doubleCover p q) (doublePiece p q (2 * r)) := fun z hz =>
    (hasDerivAt_doubleCover hz.2.1).continuousAt.continuousWithinAt
  refine (h.analytic.continuousOn.comp hdc fun z hz => (mem_halfBall hs hz).1).prodMk
    (((continuous_ofReal.comp (continuous_cutOff r)).comp_continuousOn hdc).mul continuousOn_id
      |>.prodMk ?_)
  intro z hz
  have := hs.left_lt
  have := hs.right_lt
  by_cases hlt : ‖doubleCover p q z‖ < r
  · refine (continuousWithinAt_const (b := (0 : C(X, ℝ) → ℝ))).congr_of_eventuallyEq ?_
      (by rw [cutOff_eq_one hs.radius_pos hlt.le]; simp)
    filter_upwards [((hdc z hz).norm.eventually (gt_mem_nhds hlt))] with y hy
    rw [cutOff_eq_one hs.radius_pos hy.le]
    simp
  · push Not at hlt
    have hev := eventually_sheetIndex_eq hs.left_pos hs.right_pos hz.1 hz.2.1
      (by linarith) (by linarith)
    have hec : Continuous fun (a : X) (g : C(X, ℝ)) => g a := continuous_pi fun g => g.continuous
    refine (((continuous_const.sub (continuous_cutOff r)).continuousAt.comp_continuousWithinAt
      (hdc z hz)).smul (hec.continuousAt.comp_continuousWithinAt
        (((h.continuousOn (sheetIndex p q z)) _ (mem_halfBall hs hz)).comp (hdc z hz)
          fun y hy => mem_halfBall hs hy))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds hev] with y hy
    rw [hy]
    rfl

variable [CompactSpace X] [T2Space X]

omit h hs in
private theorem eq_of_eval_eq {a b : X}
    (he : (fun g : C(X, ℝ) => g a) = fun g : C(X, ℝ) => g b) : a = b := by
  by_contra hne
  obtain ⟨g, hga, hgb, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := a))
    (isClosed_singleton (x := b)) (disjoint_singleton.2 hne)
  have := congrFun he g
  simp only [hga rfl, hgb rfl, Pi.zero_apply, Pi.one_apply] at this
  norm_num at this

private theorem injOn_mapB : InjOn (mapB r p q c σ) (doublePiece p q (2 * r)) := by
  intro z hz z' hz' he
  have := hs.left_lt
  have := hs.right_lt
  simp only [mapB, Prod.mk_inj] at he
  obtain ⟨h1, h2, h3⟩ := he
  have hw : doubleCover p q z = doubleCover p q z' :=
    h.injOn_coord (mem_halfBall hs hz).1 (mem_halfBall hs hz').1 h1
  rw [← hw] at h2 h3
  by_cases hχ : cutOff r (doubleCover p q z) = 0
  · have hbig : r ≤ ‖doubleCover p q z‖ := not_lt.1 fun hlt => by
      rw [cutOff_eq_one hs.radius_pos hlt.le] at hχ; exact one_ne_zero hχ
    rw [hχ, sub_zero, one_smul, one_smul] at h3
    have hk := (h.eq_and_eq (mem_halfBall hs hz) (mem_halfBall hs hz) (eq_of_eval_eq h3)).1
    rw [eq_sheetRoot hs.left_pos hs.right_pos hz.1 hz.2.1 (by linarith) (by linarith),
      eq_sheetRoot hs.left_pos hs.right_pos hz'.1 hz'.2.1 (by rw [← hw]; linarith)
        (by rw [← hw]; linarith), ← hw, hk]
  · exact mul_left_cancel₀ (ofReal_ne_zero.2 hχ) h2

omit [CompactSpace X] in
private theorem continuousOn_mapA (hf : Continuous f) :
    ContinuousOn (mapA f R r p q c σ)
      {a : X | ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})} := by
  intro a ha
  have := hs.left_lt
  have := hs.right_lt
  have := hs.radius_pos
  have := hs.le_radius
  rcases cases_of_mem hs ha with hout | ⟨k, w, hw, hwr, hws, rfl⟩
  · have hec : Continuous fun (a : X) (g : C(X, ℝ)) => g a := continuous_pi fun g => g.continuous
    have hev : ∀ᶠ b in 𝓝 a, ∀ k, b ∉ σ k '' (closedBall 0 (3 * r / 2) ∩ {w : ℂ | 0 ≤ w.im}) :=
      eventually_all.2 fun k =>
        (h.isClosed_image k (by linarith : 3 * r / 2 < R)).isOpen_compl.mem_nhds (hout k)
    refine (((hf.prodMk ((continuous_const (y := (0 : ℂ))).prodMk hec)).continuousAt).congr
      ?_).continuousWithinAt
    filter_upwards [hev] with b hb using (h.mapA_outside hs hb).symm
  · set D : Set ℂ := ball 0 R ∩ {w | 0 ≤ w.im}
    have : Nonempty X := ⟨σ k w⟩
    set τ := Function.invFunOn (σ k) D
    have hτ : ∀ w' ∈ D, τ (σ k w') = w' := fun w' hw' =>
      InjOn.leftInvOn_invFunOn (fun x hx y hy e => (h.eq_and_eq hx hy e).2) hw'
    have hτc : ContinuousAt τ (σ k w) := by
      rw [ContinuousAt, hτ w hw, _root_.tendsto_nhds]
      intro O hO hwO
      refine mem_of_superset ((h.isOpen_image k O hO).mem_nhds ⟨w, ⟨hw, hwO⟩, rfl⟩) ?_
      rintro _ ⟨w', ⟨hw', hwO'⟩, rfl⟩
      show τ (σ k w') ∈ O
      rwa [hτ w' hw']
    have hrc : ContinuousAt (fun b => sheetRoot p q k (τ b)) (σ k w) :=
      (continuousAt_sheetRoot hs.left_pos hs.right_pos (by linarith) (by linarith) k).comp_of_eq
        hτc (hτ w hw)
    obtain ⟨him, hne0, hcov, -⟩ := root_spec hs k hw hwr
    have hm : sheetRoot p q k w ∈ doublePiece p q (2 * r) :=
      ⟨him, hne0, by rw [hcov]; linarith⟩
    have hev : ∀ᶠ b in 𝓝[{a : X | ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})}] σ k w,
        sheetRoot p q k (τ b) ∈ doublePiece p q (2 * r) ∧
          mapA f R r p q c σ b = mapB r p q c σ (sheetRoot p q k (τ b)) := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((h.isOpen_image k (ball 0 (2 * r)) isOpen_ball).mem_nhds
          ⟨w, ⟨hw, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩)] with b hb hb'
      obtain ⟨w', ⟨hw', hw'2⟩, rfl⟩ := hb'
      have hw'r : r ≤ ‖w'‖ :=
        not_lt.1 fun hlt => hb k ⟨w', ⟨mem_ball_zero_iff.2 hlt, hw'.2⟩, rfl⟩
      rw [hτ w' hw']
      obtain ⟨h1, h2, h3, -⟩ := root_spec hs k hw' hw'r
      exact ⟨⟨h1, h2, by rw [h3]; exact (mem_ball_zero_iff.1 hw'2).le⟩,
        h.mapA_sheet k hw' hw'r⟩
    have hJ : ContinuousWithinAt (mapB r p q c σ) (doublePiece p q (2 * r))
        (sheetRoot p q k (τ (σ k w))) := by
      rw [hτ w hw]; exact h.continuousOn_mapB hs _ hm
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun b => mapB r p q c σ (sheetRoot p q k (τ b))) ?_ (hev.mono fun b hb => hb.2)
      (by rw [hτ w hw]; exact h.mapA_sheet k hw hwr)
    exact hJ.tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hrc.continuousWithinAt, hev.mono fun b hb => hb.1⟩)

private theorem injOn_mapA :
    InjOn (mapA f R r p q c σ) {a : X | ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})} := by
  intro a ha b hb he
  have := hs.radius_pos
  have hB : ∀ k w, w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} → r ≤ ‖w‖ → ‖w‖ ≤ 3 * r / 2 →
      sheetRoot p q k w ∈ doublePiece p q (2 * r) := fun k w hw hwr hws => by
    obtain ⟨h1, h2, h3, -⟩ := root_spec hs k hw hwr
    exact ⟨h1, h2, by rw [h3]; linarith⟩
  have mixed : ∀ a k w, (∀ k, a ∉ σ k '' (closedBall 0 (3 * r / 2) ∩ {w : ℂ | 0 ≤ w.im})) →
      w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} → r ≤ ‖w‖ →
      mapA f R r p q c σ a = mapA f R r p q c σ (σ k w) → a = σ k w :=
        fun a k w hout hw hwr he => by
    rw [h.mapA_outside hs hout, h.mapA_sheet_eq hs k hw hwr] at he
    simp only [Prod.mk_inj] at he
    have h0 : cutOff r w = 0 := by
      simpa [(root_spec hs k hw hwr).2.1] using he.2.1.symm
    rw [h0, sub_zero, one_smul] at he
    exact eq_of_eval_eq he.2.2
  rcases cases_of_mem hs ha with hao | ⟨k, w, hw, hwr, hws, rfl⟩ <;>
    rcases cases_of_mem hs hb with hbo | ⟨k', w', hw', hwr', hws', rfl⟩
  · rw [h.mapA_outside hs hao, h.mapA_outside hs hbo] at he
    simp only [Prod.mk_inj] at he
    exact eq_of_eval_eq he.2.2
  · exact mixed a k' w' hao hw' hwr' he
  · exact (mixed b k w hbo hw hwr he.symm).symm
  · rw [h.mapA_sheet k hw hwr, h.mapA_sheet k' hw' hwr'] at he
    have heq := h.injOn_mapB hs (hB k w hw hwr hws) (hB k' w' hw' hwr' hws') he
    obtain ⟨-, -, h3, h4⟩ := root_spec hs k hw hwr
    obtain ⟨-, -, h3', h4'⟩ := root_spec hs k' hw' hwr'
    rw [heq] at h3 h4
    rw [← h3, h3', ← h4, h4']

private theorem mapA_eq_mapB_iff {a : X}
    (ha : ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})) {z : ℂ}
    (hz : z ∈ doublePiece p q (2 * r)) :
    mapA f R r p q c σ a = mapB r p q c σ z ↔
      r ≤ ‖doubleCover p q z‖ ∧ a = σ (sheetIndex p q z) (doubleCover p q z) := by
  have := hs.left_lt
  have := hs.right_lt
  have hw := mem_halfBall hs hz
  constructor
  · intro he
    by_cases hlt : ‖doubleCover p q z‖ < r
    · exfalso
      rcases cases_of_mem hs ha with hao | ⟨k, w', hw', hwr, -, rfl⟩
      · rw [h.mapA_outside hs hao] at he
        simp only [mapB, Prod.mk_inj] at he
        have hz0 := he.2.1
        rw [cutOff_eq_one hs.radius_pos hlt.le, ofReal_one, one_mul] at hz0
        exact hz.2.1 hz0.symm
      · rw [h.mapA_sheet_eq hs k hw' hwr, h.map_eq k w' hw'] at he
        simp only [mapB, Prod.mk_inj] at he
        rw [h.injOn_coord hw'.1 hw.1 he.1] at hwr
        exact hwr.not_gt hlt
    · push Not at hlt
      have hk := eq_sheetRoot hs.left_pos hs.right_pos hz.1 hz.2.1 (by linarith) (by linarith)
      refine ⟨hlt, h.injOn_mapA hs ha (fun k hk' => ?_) ?_⟩
      · obtain ⟨w', ⟨hw', hwi⟩, he'⟩ := hk'
        obtain ⟨-, rfl⟩ := h.eq_and_eq
          ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw').trans_le
            (by linarith [hs.radius_pos, hs.le_radius])), hwi⟩ hw he'
        exact hlt.not_gt (mem_ball_zero_iff.1 hw')
      · rw [he, h.mapA_sheet _ hw hlt, ← hk]
  · rintro ⟨hwr, rfl⟩
    rw [h.mapA_sheet _ hw hwr,
      ← eq_sheetRoot hs.left_pos hs.right_pos hz.1 hz.2.1 (by linarith) (by linarith)]

omit [CompactSpace X] [T2Space X] in
private theorem hasBranchedParameters_piece :
    HasBranchedParameters
      fun z : {z : ℂ // z ∈ {z : ℂ | z ≠ 0 ∧ ‖doubleCover p q z‖ < 2 * r} ∧ 0 ≤ z.im} =>
        c (doubleCover p q z) := by
  have hp := hs.left_pos
  have hq := hs.right_pos
  set O : Set ℂ := {z | z ≠ 0 ∧ ‖doubleCover p q z‖ < 2 * r}
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun z hz => inter_mem (isOpen_ne.mem_nhds hz.1)
    ((hasDerivAt_doubleCover hz.1).continuousAt.norm.eventually_lt continuousAt_const hz.2)
  have hin : ∀ y ∈ O, doubleCover p q y ∈ ball (0 : ℂ) R := fun y hy =>
    mem_ball_zero_iff.2 (hy.2.trans_le (by linarith [hs.radius_pos, hs.le_radius]))
  have himiff : ∀ y ∈ O, 0 ≤ y.im ↔ 0 ≤ (doubleCover p q y).im := fun y hy => by
    refine ⟨doubleCover_im_nonneg hp.le hq.le, fun h0 => ?_⟩
    rw [doubleCover_im] at h0
    exact nonneg_of_mul_nonneg_left h0 (add_pos_of_pos_of_nonneg one_pos
      (div_nonneg (mul_pos hp hq).le (normSq_nonneg _)))
  have hd : ∀ y ∈ O, HasDerivAt (fun y => c (doubleCover p q y))
      (deriv c (doubleCover p q y) * (1 + ((p * q : ℝ) : ℂ) / y ^ 2)) y := fun y hy =>
    (h.analytic _ (hin y hy)).differentiableAt.hasDerivAt.comp y (hasDerivAt_doubleCover hy.1)
  refine hasBranchedParameters_of_analytic hOo
    (DifferentiableOn.analyticOnNhd (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
      hOo) (fun y hy => (h.norm_le_one_iff _ (hin y hy)).trans (himiff y hy).symm)
    (fun y hy => (h.norm_eq_one_iff _ (hin y hy)).trans (doubleCover_im_eq_zero_iff hp.le hq.le))
    (fun y hy h0 => ?_) fun y hy hev => ?_
  · rw [(hd y hy).deriv]
    refine mul_ne_zero (h.deriv_ne_zero _ (hin y hy)) ?_
    have hy' : y = ((y.re : ℝ) : ℂ) := Complex.ext rfl (by simp [h0])
    rw [hy', ← ofReal_pow, ← ofReal_div, ← ofReal_one, ← ofReal_add, ofReal_ne_zero]
    positivity
  -- the composite is not locally constant
  have hd0 : ∀ᶠ x in 𝓝 y, deriv (fun y => c (doubleCover p q y)) x = 0 := by
    obtain ⟨U, hUsub, hUo, hyU⟩ := _root_.mem_nhds_iff.1 hev
    filter_upwards [hUo.mem_nhds hyU] with x hx
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => c (doubleCover p q y))
      (eventually_of_mem (hUo.mem_nhds hx) hUsub), deriv_const]
  have hd1 : ∀ᶠ x in 𝓝[≠] y, deriv (fun y => c (doubleCover p q y)) x ≠ 0 := by
    have hcrit : ∀ᶠ x in 𝓝[≠] y, x ^ 2 ≠ -((p * q : ℝ) : ℂ) := by
      rcases eq_or_ne (y ^ 2) (-((p * q : ℝ) : ℂ)) with he | he
      · filter_upwards [nhdsWithin_le_nhds ((continuousAt_id.add (continuousAt_const (y := y))
          ).eventually_ne (show id y + y ≠ 0 by simpa [← two_mul] using hy.1)),
          self_mem_nhdsWithin] with x hx hxy he'
        have : (x - y) * (x + y) = 0 := by linear_combination he' - he
        exact hxy (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hx))
      · exact nhdsWithin_le_nhds
          ((by fun_prop : ContinuousAt (fun x : ℂ => x ^ 2) y).eventually_ne he)
    filter_upwards [hcrit, nhdsWithin_le_nhds (hOo.mem_nhds hy)] with x hx hxO
    rw [(hd x hxO).deriv]
    refine mul_ne_zero (h.deriv_ne_zero _ (hin x hxO)) fun h0 => hx ?_
    have hx0 := hxO.1
    field_simp at h0
    linear_combination h0
  obtain ⟨x, h1, h2⟩ := ((hd0.filter_mono nhdsWithin_le_nhds).and hd1).exists
  exact h2 h1

end IsSheetPair

open IsSheetPair

variable [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X] [CompactSpace X]

/-- **The surface.**  With `A` the old surface off the parts of the two sheets over the half disc
of radius `r` and `B` the piece of the double cover over that of radius `2 r`. -/
theorem exists_doubleSurface (hf : IsDiscMap f) (hnc : IsNowhereConstant f)
    (h : IsSheetPair f R c σ) (hr : 0 < r) (hrR : 3 * r ≤ R) (hp : 0 < p) (hq : 0 < q)
    (hpr : 8 * p < r) (hqr : 8 * q < r) :
    let A := {a : X | ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})}
    let B := doublePiece p q (2 * r)
    ∃ (X' : Type) (_ : TopologicalSpace X') (f' : X' → ℂ) (i : X → X') (j : ℂ → X'),
      T2Space X' ∧ CompactSpace X' ∧ HasBranchedParameters f' ∧
      ContinuousOn i A ∧ ContinuousOn j B ∧ InjOn i A ∧ InjOn j B ∧
      (∀ x, (∃ a ∈ A, i a = x) ∨ ∃ z ∈ B, j z = x) ∧
      (∀ a ∈ A, f' (i a) = f a) ∧ (∀ z ∈ B, f' (j z) = c (doubleCover p q z)) ∧
      (∀ a ∈ A, ∀ z ∈ B, i a = j z ↔
        r ≤ ‖doubleCover p q z‖ ∧ a = σ (sheetIndex p q z) (doubleCover p q z)) ∧
      (∀ V : Set X, IsOpen V →
        (∀ k, Disjoint V (σ k '' (closedBall 0 r ∩ {w | 0 ≤ w.im}))) → IsOpen (i '' V)) ∧
      ∀ O : Set ℂ, IsOpen O →
        IsOpen (j '' {z ∈ B | z ∈ O ∧ ‖doubleCover p q z‖ < 2 * r}) := by
  intro A B
  have hs : IsSmall R r p q := ⟨hr, hrR, hp, hq, hpr, hqr⟩
  have hdc : ContinuousOn (doubleCover p q) B := fun z hz =>
    (hasDerivAt_doubleCover hz.2.1).continuousAt.continuousWithinAt
  have hAc : IsCompact A := by
    rw [show A = (⋃ k, σ k '' (ball 0 r ∩ {w | 0 ≤ w.im}))ᶜ by ext; simp [A]]
    refine ((isOpen_iUnion fun k => ?_).isClosed_compl).isCompact
    have he : ball (0 : ℂ) r ∩ {w | 0 ≤ w.im} = ball 0 R ∩ {w | 0 ≤ w.im} ∩ ball 0 r := by
      ext w
      simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq]
      exact ⟨fun h => ⟨⟨h.1.trans_le (by linarith), h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    rw [he]
    exact h.isOpen_image k _ isOpen_ball
  have hB₀ : B.Nonempty := ⟨(p : ℂ), by simp, ofReal_ne_zero.2 hp.ne', by
    rw [(doubleCover_eq_zero_iff (ofReal_ne_zero.2 hp.ne')).2 (.inl rfl), norm_zero]; linarith⟩
  obtain ⟨X', _, ι, i, j, hT, hC, hι, hιi, hiv, hjv, hic, hjc, hcov, hclosed⟩ :=
    exists_union hAc (isCompact_doublePiece hp hq (2 * r)) hB₀
      (h.continuousOn_mapA hs hf.continuous) (h.continuousOn_mapB hs)
  have hIi : InjOn i A := fun a ha b hb e => h.injOn_mapA hs ha hb
    ((hiv ha).symm.trans ((congrArg ι e).trans (hiv hb)))
  have hJi : InjOn j B := fun a ha b hb e => h.injOn_mapB hs ha hb
    ((hjv ha).symm.trans ((congrArg ι e).trans (hjv hb)))
  have hij : ∀ a ∈ A, ∀ z ∈ B, i a = j z ↔
      r ≤ ‖doubleCover p q z‖ ∧ a = σ (sheetIndex p q z) (doubleCover p q z) :=
    fun a ha z hz => by
      rw [← h.mapA_eq_mapB_iff hs ha hz, ← hiv ha, ← hjv hz]
      exact hιi.eq_iff.symm
  have hfi : ∀ a ∈ A, (ι (i a)).1 = f a := fun a ha => by
    rw [show ι (i a) = _ from hiv ha, h.mapA_fst hs]
  have hfj : ∀ z ∈ B, (ι (j z)).1 = c (doubleCover p q z) := fun z hz => by
    rw [show ι (j z) = _ from hjv hz]
    rfl
  have hioi : ∀ V : Set X, IsOpen V →
      (∀ k, Disjoint V (σ k '' (closedBall 0 r ∩ {w | 0 ≤ w.im}))) → IsOpen (i '' V) := by
    intro V hV hVd
    have hVA : V ⊆ A := fun a ha k hk =>
      disjoint_left.1 (hVd k) ha (image_mono (inter_subset_inter_left _ ball_subset_closedBall) hk)
    rw [← isClosed_compl_iff]
    refine hclosed _ ?_ ?_
    · rw [show {a ∈ A | i a ∈ (i '' V)ᶜ} = A \ V from ext fun a => and_congr_right fun ha =>
        ⟨fun h hV => h ⟨a, hV, rfl⟩, fun h ⟨b, hb, e⟩ => h (hIi (hVA hb) ha e ▸ hb)⟩]
      exact hAc.isClosed.sdiff hV
    · rw [show {z ∈ B | j z ∈ (i '' V)ᶜ} = {z ∈ B | ¬ (r < ‖doubleCover p q z‖ ∧
          σ (sheetIndex p q z) (doubleCover p q z) ∈ V)} from ext fun z => and_congr_right fun hz =>
        not_congr ⟨fun ⟨a, ha, e⟩ => by
          obtain ⟨hwr, rfl⟩ := (hij a (hVA ha) z hz).1 e
          exact ⟨hwr.lt_of_ne fun he => disjoint_left.1 (hVd _) ha
            ⟨_, ⟨mem_closedBall_zero_iff.2 he.ge, (mem_halfBall hs hz).2⟩, rfl⟩, ha⟩,
          fun ⟨hwr, hV'⟩ => ⟨_, hV', (hij _ (hVA hV') z hz).2 ⟨hwr.le, rfl⟩⟩⟩]
      refine isClosed_sep_not (isCompact_doublePiece hp hq _).isClosed fun z hz ⟨hwr, hzV⟩ => ?_
      filter_upwards [self_mem_nhdsWithin, (hdc z hz).norm.eventually (lt_mem_nhds hwr),
        mem_nhdsWithin_of_mem_nhds (eventually_sheetIndex_eq hp hq hz.1 hz.2.1
          (by linarith) (by linarith)),
        (((h.continuousOn (sheetIndex p q z)) _ (mem_halfBall hs hz)).comp (hdc z hz)
          fun y hy => mem_halfBall hs hy).preimage_mem_nhdsWithin (hV.mem_nhds hzV)]
        with y hy hy1 hy2 hy3
      exact ⟨hy1, by rw [hy2]; exact hy3⟩
  have hjoi : ∀ O : Set ℂ, IsOpen O →
      IsOpen (j '' {z ∈ B | z ∈ O ∧ ‖doubleCover p q z‖ < 2 * r}) := by
    intro O hO
    rw [← isClosed_compl_iff]
    refine hclosed _ ?_ ?_
    · set P : X → Prop := fun a => ∃ k w, w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} ∧ r ≤ ‖w‖ ∧
        ‖w‖ < 2 * r ∧ sheetRoot p q k w ∈ O ∧ a = σ k w
      rw [show {a ∈ A | i a ∈ (j '' {z ∈ B | z ∈ O ∧ ‖doubleCover p q z‖ < 2 * r})ᶜ} =
          {a ∈ A | ¬ P a} from ext fun a => and_congr_right fun ha => not_congr
        ⟨fun ⟨z, hz, e⟩ => by
          obtain ⟨hwr, rfl⟩ := (hij a ha z hz.1).1 e.symm
          refine ⟨_, _, mem_halfBall hs hz.1, hwr, hz.2.2, ?_, rfl⟩
          rw [← eq_sheetRoot hp hq hz.1.1 hz.1.2.1 (by linarith) (by linarith)]
          exact hz.2.1,
        fun ⟨k, w, hw, hwr, hw2, hwO, e⟩ => by
          obtain ⟨h1, h2, h3, h4⟩ := root_spec hs k hw hwr
          exact ⟨_, ⟨⟨h1, h2, by rw [h3]; exact hw2.le⟩, hwO, by rw [h3]; exact hw2⟩,
            ((hij a ha _ ⟨h1, h2, by rw [h3]; exact hw2.le⟩).2
              ⟨by rw [h3]; exact hwr, by rw [h3, h4]; exact e⟩).symm⟩⟩]
      refine isClosed_sep_not hAc.isClosed fun a ha ⟨k, w, hw, hwr, hw2, hwO, e⟩ => ?_
      subst e
      have hN : ∀ᶠ w' in 𝓝 w, sheetRoot p q k w' ∈ O ∧ ‖w'‖ < 2 * r :=
        ((continuousAt_sheetRoot hp hq (by linarith) (by linarith) k).eventually
          (hO.mem_nhds hwO)).and (continuous_norm.continuousAt.eventually (gt_mem_nhds hw2))
      obtain ⟨U, hUsub, hUo, hwU⟩ := _root_.mem_nhds_iff.1 hN
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds ((h.isOpen_image k U hUo).mem_nhds ⟨w, ⟨hw, hwU⟩, rfl⟩)]
        with b hbA hb
      obtain ⟨w', ⟨hw', hwU'⟩, rfl⟩ := hb
      exact ⟨k, w', hw', not_lt.1 fun hlt => hbA k ⟨w', ⟨mem_ball_zero_iff.2 hlt, hw'.2⟩, rfl⟩,
        (hUsub hwU').2, (hUsub hwU').1, rfl⟩
    · rw [show {z ∈ B | j z ∈ (j '' {z ∈ B | z ∈ O ∧ ‖doubleCover p q z‖ < 2 * r})ᶜ} =
          {z ∈ B | ¬ (z ∈ O ∧ ‖doubleCover p q z‖ < 2 * r)} from ext fun z =>
        and_congr_right fun hz => not_congr
          ⟨fun ⟨z', hz', e⟩ => hJi hz'.1 hz e ▸ hz'.2, fun h' => ⟨z, ⟨hz, h'⟩, rfl⟩⟩]
      refine isClosed_sep_not (isCompact_doublePiece hp hq _).isClosed fun z hz ⟨hzO, hz2⟩ => ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO),
        (hdc z hz).norm.eventually (gt_mem_nhds hz2)] with y hyO hy
      exact ⟨hyO, hy⟩
  refine ⟨X', inferInstance, fun x => (ι x).1, i, j, hT, hC, ?_, hic, hjc, hIi, hJi, hcov, hfi,
    hfj, hij, hioi, hjoi⟩
  refine hasBranchedParameters_of_pieces (continuous_fst.comp hι) (fun x => ?_) fun x => ?_
  · rcases hcov x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [hfi a ha]; exact hf.norm_le a
    · rw [hfj z hz]
      exact (h.norm_le_one_iff _ (mem_halfBall hs hz).1).2 (mem_halfBall hs hz).2
  have piece : ∀ z ∈ B, ‖doubleCover p q z‖ < 2 * r → ∃ (Z : Type) (_ : TopologicalSpace Z)
      (_ : T2Space Z) (fZ : Z → ℂ) (g : Z → X') (W : Set Z), HasBranchedParameters fZ ∧ IsOpen W ∧
        j z ∈ g '' W ∧ ContinuousOn g W ∧ InjOn g W ∧
        (∀ V ⊆ W, IsOpen V → IsOpen (g '' V)) ∧ EqOn ((fun x : X' => (ι x).1) ∘ g) fZ W := by
    intro z hz hz2
    refine ⟨{y : ℂ // y ∈ {y : ℂ | y ≠ 0 ∧ ‖doubleCover p q y‖ < 2 * r} ∧ 0 ≤ y.im},
      inferInstance, inferInstance, fun y => c (doubleCover p q y), fun y => j y, univ,
      h.hasBranchedParameters_piece hs, isOpen_univ,
      ⟨⟨z, ⟨hz.2.1, hz2⟩, hz.1⟩, trivial, rfl⟩, ?_, fun a _ b _ e => ?_, fun V _ hV => ?_,
      fun y _ => hfj y ⟨y.2.2, y.2.1.1, y.2.1.2.le⟩⟩
    · exact hjc.comp continuous_subtype_val.continuousOn fun y _ => ⟨y.2.2, y.2.1.1, y.2.1.2.le⟩
    · exact Subtype.ext (hJi ⟨a.2.2, a.2.1.1, a.2.1.2.le⟩ ⟨b.2.2, b.2.1.1, b.2.1.2.le⟩ e)
    · obtain ⟨U, hU, rfl⟩ := isOpen_induced_iff.1 hV
      convert hjoi U hU using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, ⟨⟨y.2.2, y.2.1.1, y.2.1.2.le⟩, hy, y.2.1.2⟩, rfl⟩
      · rintro ⟨y, ⟨hyB, hyU, hy2⟩, rfl⟩
        exact ⟨⟨y, ⟨hyB.2.1, hy2⟩, hyB.1⟩, hyU, rfl⟩
  set W₁ : Set X := {a | ∀ k, a ∉ σ k '' (closedBall 0 r ∩ {w | 0 ≤ w.im})}
  have hW₁A : W₁ ⊆ A := fun a ha k hk =>
    ha k (image_mono (inter_subset_inter_left _ ball_subset_closedBall) hk)
  have hW₁o : IsOpen W₁ := by
    rw [show W₁ = ⋂ k, (σ k '' (closedBall 0 r ∩ {w | 0 ≤ w.im}))ᶜ by ext; simp [W₁]]
    exact isOpen_iInter_of_finite fun k =>
      (h.isClosed_image k (by linarith : r < R)).isOpen_compl
  have outer : ∀ a ∈ W₁, ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (fZ : Z → ℂ)
      (g : Z → X') (W : Set Z), HasBranchedParameters fZ ∧ IsOpen W ∧ i a ∈ g '' W ∧
        ContinuousOn g W ∧ InjOn g W ∧ (∀ V ⊆ W, IsOpen V → IsOpen (g '' V)) ∧
        EqOn ((fun x : X' => (ι x).1) ∘ g) fZ W := fun a ha =>
    ⟨X, inferInstance, inferInstance, f, i, W₁, hf.hasBranchedParameters hnc, hW₁o,
      mem_image_of_mem i ha, hic.mono hW₁A, hIi.mono hW₁A,
      fun V hVW hV => hioi V hV fun k => disjoint_left.2 fun b hb hk => hVW hb k hk,
      fun b hb => hfi b (hW₁A hb)⟩
  rcases hcov x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
  · by_cases ha1 : a ∈ W₁
    · exact outer a ha1
    · simp only [W₁, mem_ofPred_eq, not_forall, not_not] at ha1
      obtain ⟨k, w, ⟨hw, hwi⟩, rfl⟩ := ha1
      have hwle := mem_closedBall_zero_iff.1 hw
      have hwD : w ∈ ball (0 : ℂ) R ∩ {w | 0 ≤ w.im} :=
        ⟨mem_ball_zero_iff.2 (hwle.trans_lt (by linarith)), hwi⟩
      have hwr : r ≤ ‖w‖ := not_lt.1 fun hlt => ha k ⟨w, ⟨mem_ball_zero_iff.2 hlt, hwi⟩, rfl⟩
      obtain ⟨h1, h2, h3, h4⟩ := root_spec hs k hwD hwr
      have hzB : sheetRoot p q k w ∈ B := ⟨h1, h2, by rw [h3]; linarith⟩
      rw [(hij _ ha _ hzB).2 ⟨by rw [h3]; exact hwr, by rw [h3, h4]⟩]
      exact piece _ hzB (by rw [h3]; linarith)
  · by_cases hz2 : ‖doubleCover p q z‖ < 2 * r
    · exact piece z hz hz2
    · push Not at hz2
      have haW : σ (sheetIndex p q z) (doubleCover p q z) ∈ W₁ := fun k' ⟨w', ⟨hw', hwi⟩, he⟩ => by
        obtain ⟨-, hww⟩ := h.eq_and_eq
          ⟨mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw').trans_lt (by linarith)), hwi⟩
          (mem_halfBall hs hz) he
        subst hww
        linarith [mem_closedBall_zero_iff.1 hw']
      rw [← (hij _ (hW₁A haW) z hz).2 ⟨by linarith, rfl⟩]
      exact outer _ haW

end BorderedFloer.Strips.East
