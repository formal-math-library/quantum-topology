/-
A height and a field next to the rim of a sheet, for a sign whose zeros cross the rim.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.Basic
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The germ of a flow at the rim

A sign `s` whose zeros cross the rim is saturated to the values from `-1` to `1` and lowered into
the piece.  Along the rim this height rises only near the zeros of `s`, and there a field runs
along the rim; elsewhere the field crosses it, outwards where `s` is positive.  A second field
crosses it everywhere in proportion to `s`.

## Main definitions

* `Canon.Sutured.Piece.IsRimGerm`

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_isRimGerm`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Piece

/-- A height `G` and fields `Y` and `Q` tangent to the sheet: `G` increases along `Y` on the part
in `U`, but at points of the rim at its ends, where it increases along `Q`. -/
structure IsRimGerm (P : Piece N) (φ : N → ℂ) (s G : N → ℝ) (Y Q : N → E3) (U : Set N)
    (μ : N → ℝ) : Prop where
  contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G
  contMDiff_field :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N)
  contMDiff_push :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Q x⟩ : TangentBundle (𝓡 3) N)
  continuous_speed : Continuous μ
  speed_nonneg : ∀ x, 0 ≤ μ x
  isOpen : IsOpen U
  rim_subset : P.rim φ ⊆ U
  abs_le : ∀ x ∈ P.sheet φ, |G x| ≤ 1
  abs_lt : ∀ x ∈ P.sheet φ, 0 < P.height x → |G x| < 1
  tangent : ∀ x ∈ P.sheet φ, rateAlong Y (fun y => (φ y).im) x = 0 ∧
    rateAlong Q (fun y => (φ y).im) x = 0
  field_ne : ∀ x ∈ U ∩ P.sheet φ, Y x ≠ 0
  rate_nonneg : ∀ x ∈ U ∩ P.sheet φ, 0 ≤ rateAlong Y G x
  exceptional : ∀ x ∈ U ∩ P.sheet φ, rateAlong Y G x = 0 →
    P.height x = 0 ∧ |G x| = 1 ∧ 0 < rateAlong Q G x
  rate_rim : ∀ x ∈ P.rim φ, rateAlong Y P.height x = -(μ x * s x) ∧
    rateAlong Q P.height x = -s x ∧ (|G x| < 1 → rateAlong Y P.height x = 0)
  sign_rim : ∀ x ∈ P.rim φ, (0 < G x ↔ 0 < s x) ∧ (G x = 0 ↔ s x = 0)
  rate_suture : ∀ x ∈ P.rim φ, s x = 0 → 0 < rateAlong Y s x ∧ rateAlong Q s x = 0
  ends : ∀ x ∈ P.sheet φ, ∀ r : ℝ, |r| = 1 →
    ∃ b ∈ connectedComponentIn (P.sheet φ) x, P.height b = 0 ∧ G b = r

end Piece

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate along a field is linear in the field. -/
theorem rateAlong_add_smul (a b : N → ℝ) (X Y : N → E3) (u : N → ℝ) (x : N) :
    rateAlong (fun y => a y • X y + b y • Y y) u x =
      a x * rateAlong X u x + b x * rateAlong Y u x := by
  let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show A (a x • X x + b x • Y x) = a x * A (X x) + b x * A (Y x)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

omit [IsManifold (𝓡 3) ∞ N] in
/-- The rate along a multiple of a field. -/
theorem rateAlong_smul (a : N → ℝ) (X : N → E3) (u : N → ℝ) (x : N) :
    rateAlong (fun y => a y • X y) u x = a x * rateAlong X u x := by
  let A : E3 →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x
  show A (a x • X x) = a x * A (X x)
  rw [map_smul, smul_eq_mul]

/-- The rate of a profile of `s` lowered exponentially in `h`. -/
private theorem rateAlong_lowered {T : ℝ → ℝ} (hT : ContDiff ℝ ∞ T) {s h : N → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (X : N → E3) (x : N) :
    rateAlong X (fun y => T (s y) * exp (-h y)) x =
      exp (-h x) * (deriv T (s x) * rateAlong X s x - T (s x) * rateAlong X h x) := by
  obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x (X x)
  have hds := hc s ((hs x).mdifferentiableAt (by simp))
  have hdh := hc h ((hh x).mdifferentiableAt (by simp))
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => T (s y) * exp (-h y) :=
    (hT.contMDiff.comp hs).mul (Real.contDiff_exp.contMDiff.comp hh.neg)
  have h1 := hc _ ((hG x).mdifferentiableAt (by simp))
  have hTd : HasDerivAt T (deriv T (s x)) ((s ∘ c) 0) := by
    rw [Function.comp_apply, hc0]
    exact ((hT.differentiable (by simp)) (s x)).hasDerivAt
  have h2 := (hTd.comp (0 : ℝ) hds).mul hdh.neg.exp
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => rfl))
  refine h3.trans ?_
  simp only [Function.comp_apply, hc0, Pi.neg_apply]
  show deriv T (s x) * rateAlong X s x * exp (-h x) +
    T (s x) * (exp (-h x) * -rateAlong X h x) = _
  ring

/-- Steps from `-1` to `1`, bumps and speeds for a small radius. -/
private theorem exists_profiles {δ : ℝ} (hδ : 0 < δ) :
    ∃ T a μ : ℝ → ℝ, ContDiff ℝ ∞ T ∧ ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ μ ∧
      (∀ t, |T t| ≤ 1 ∧ (|T t| < 1 ↔ |t| < δ) ∧ 0 ≤ deriv T t ∧ (0 < T t ↔ 0 < t) ∧
        (T t = 0 ↔ t = 0)) ∧
      (∀ t, |t| < δ → 0 < deriv T t) ∧
      (∀ t, δ ≤ |t| → deriv T t = 0 ∧ |T t| = 1 ∧ 0 < T t * t) ∧
      (∀ t, δ ≤ t → T t = 1) ∧ (∀ t, t ≤ -δ → T t = -1) ∧
      (∀ t, |t| ≤ δ → a t = 1) ∧ (∀ t, 2 * δ ≤ |t| → a t = 0) ∧
      ∀ t, 0 ≤ μ t ∧ (0 < μ t ↔ δ < |t|) := by
  set T : ℝ → ℝ := fun t => 2 * smoothTransition ((t / δ + 1) / 2) - 1 with hTdef
  have hTs : ContDiff ℝ ∞ T := (contDiff_const.mul (smoothTransition.contDiff.comp
    (((contDiff_id.div_const δ).add contDiff_const).div_const 2))).sub contDiff_const
  have hone : ∀ t, δ ≤ t → T t = 1 := fun t ht => by
    have : 1 ≤ t / δ := (one_le_div hδ).2 ht
    simp only [hTdef]
    rw [smoothTransition.one_of_one_le (by linarith)]
    norm_num
  have hneg : ∀ t, t ≤ -δ → T t = -1 := fun t ht => by
    have : t / δ ≤ -1 := by rw [div_le_iff₀ hδ]; linarith
    simp only [hTdef]
    rw [smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  have hle : ∀ t, |T t| ≤ 1 := fun t => by
    have h0 := smoothTransition.nonneg ((t / δ + 1) / 2)
    have h1 := smoothTransition.le_one ((t / δ + 1) / 2)
    rw [_root_.abs_le]
    constructor <;> simp only [hTdef] <;> linarith
  have hlt : ∀ t, |T t| < 1 ↔ |t| < δ := fun t => by
    refine ⟨fun h => _root_.abs_lt.2 ⟨?_, ?_⟩, fun h => ?_⟩
    · by_contra hn
      rw [hneg t (not_lt.1 hn)] at h
      norm_num at h
    · by_contra hn
      rw [hone t (not_lt.1 hn)] at h
      norm_num at h
    · obtain ⟨h1, h2⟩ := _root_.abs_lt.1 h
      have h3 : t / δ < 1 := (div_lt_one hδ).2 h2
      have h4 : -1 < t / δ := by rw [lt_div_iff₀ hδ]; linarith
      have h5 := smoothTransition.pos_of_pos (x := (t / δ + 1) / 2) (by linarith)
      have h6 := smoothTransition.lt_one_of_lt_one (x := (t / δ + 1) / 2) (by linarith)
      rw [_root_.abs_lt]
      constructor <;> simp only [hTdef] <;> linarith
  have hd : ∀ t, HasDerivAt T (deriv smoothTransition ((t / δ + 1) / 2) / δ) t := fun t => by
    have h := ((((smoothTransition.contDiff (n := 1)).differentiable (by simp)
      ((t / δ + 1) / 2)).hasDerivAt.comp t
        ((((hasDerivAt_id t).div_const δ).add_const (1 : ℝ)).div_const 2)).const_mul 2).sub_const 1
    refine h.congr_deriv ?_
    field_simp
  have hd0 : ∀ t, 0 ≤ deriv T t := fun t => by
    rw [(hd t).deriv]
    exact div_nonneg smoothTransition.monotone.deriv_nonneg hδ.le
  have hsign : ∀ t, (0 < T t ↔ 0 < t) ∧ (T t = 0 ↔ t = 0) := by
    have h0 : T 0 = 0 := by
      simp only [hTdef]
      rw [show ((0 : ℝ) / δ + 1) / 2 = 1 / 2 by norm_num, smoothTransition_half]
      norm_num
    have hstrict : StrictMonoOn T (Icc (-δ) δ) := fun u hu v hv huv => by
      have a1 : -1 ≤ u / δ := by rw [le_div_iff₀ hδ]; linarith [hu.1]
      have a2 : v / δ ≤ 1 := (div_le_one hδ).2 hv.2
      have a3 : u / δ < v / δ := (div_lt_div_iff_of_pos_right hδ).2 huv
      have := smoothTransition_lt_of_lt (x := (u / δ + 1) / 2) (y := (v / δ + 1) / 2)
        (by linarith) (by linarith) (by linarith)
      simp only [hTdef]
      linarith
    have hm : Monotone T := monotone_of_deriv_nonneg (hTs.differentiable (by simp)) hd0
    have hmem : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
    have hp : ∀ t, 0 < t → 0 < T t := fun t ht => by
      have h := hstrict hmem ⟨by linarith [lt_min ht hδ], min_le_right t δ⟩ (lt_min ht hδ)
      rw [h0] at h
      exact h.trans_le (hm (min_le_left _ _))
    have hn : ∀ t, t < 0 → T t < 0 := fun t ht => by
      have h := hstrict ⟨le_max_right t (-δ), by linarith [max_lt ht (neg_lt_zero.2 hδ)]⟩ hmem
        (max_lt ht (neg_lt_zero.2 hδ))
      rw [h0] at h
      exact (hm (le_max_left _ _)).trans_lt h
    intro t
    refine ⟨⟨fun h => ?_, hp t⟩, ⟨fun h => ?_, fun h => h ▸ h0⟩⟩
    · by_contra hle'
      rcases (not_lt.1 hle').lt_or_eq with hl | rfl
      · linarith [hn t hl]
      · linarith [h0]
    · rcases lt_trichotomy t 0 with hl | hl | hl
      · linarith [hn t hl]
      · exact hl
      · linarith [hp t hl]
  refine ⟨T, fun t => smoothTransition ((4 * δ ^ 2 - t ^ 2) / (3 * δ ^ 2)),
    fun t => expNegInvGlue (t ^ 2 - δ ^ 2), hTs,
    smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _),
    expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const),
    fun t => ⟨hle t, hlt t, hd0 t, hsign t⟩, fun t ht => ?_, fun t ht => ?_, hone, hneg,
    fun t ht => ?_, fun t ht => ?_, fun t => ⟨expNegInvGlue.nonneg _, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := _root_.abs_lt.1 ht
    have h3 : t / δ < 1 := (div_lt_one hδ).2 h2
    have h4 : -1 < t / δ := by rw [lt_div_iff₀ hδ]; linarith
    rw [(hd t).deriv]
    refine div_pos ?_ hδ
    have hf := expNegInvGlue_hasDerivAt_of_pos (x := (t / δ + 1) / 2) (by linarith)
    set u := (t / δ + 1) / 2 with hu
    have hu0 : 0 < u := by rw [hu]; linarith
    have hu1 : 0 < 1 - u := by rw [hu]; linarith
    have hg := (expNegInvGlue_hasDerivAt_of_pos hu1).comp u ((hasDerivAt_id u).const_sub 1)
    have hq : HasDerivAt smoothTransition _ u :=
      hf.div (hf.add hg) (smoothTransition.pos_denom u).ne'
    rw [hq.deriv]
    have p0 := expNegInvGlue.pos_of_pos hu0
    have p1 := expNegInvGlue.pos_of_pos hu1
    have b0 : 0 < (u ^ 2)⁻¹ := inv_pos.2 (pow_pos hu0 2)
    have b1 : 0 < ((1 - u) ^ 2)⁻¹ := inv_pos.2 (pow_pos hu1 2)
    refine div_pos ?_ (pow_pos (smoothTransition.pos_denom u) 2)
    simp only [mul_neg, mul_one]
    nlinarith [mul_pos (mul_pos p0 p1) b0, mul_pos (mul_pos p0 p1) b1]
  · rcases le_abs.1 ht with h | h
    · have h1 := hone t h
      refine ⟨IsLocalMax.deriv_eq_zero (.of_forall fun u => ?_), by rw [h1, abs_one],
        by rw [h1, one_mul]; linarith⟩
      rw [h1]
      exact (_root_.abs_le.1 (hle u)).2
    · have h1 := hneg t (by linarith)
      refine ⟨IsLocalMin.deriv_eq_zero (.of_forall fun u => ?_), by rw [h1]; norm_num,
        by rw [h1]; linarith⟩
      rw [h1]
      exact (_root_.abs_le.1 (hle u)).1
  · refine smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
    nlinarith [abs_nonneg t, sq_abs t]
  · refine smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    nlinarith [abs_nonneg t, sq_abs t]
  · rw [(expNegInvGlue.nonneg _).lt_iff_ne, ne_comm, Ne, expNegInvGlue.zero_iff_nonpos, not_le,
      sub_pos, sq_lt_sq, abs_of_pos hδ]

namespace Piece

variable [T2Space N] [CompactSpace N] {P : Piece N} {φ : N → ℂ} {s : N → ℝ}

/-- A sign whose zeros cross the rim and lie on every component of the sheet takes both signs on
the rim of every component, with room. -/
private theorem exists_room (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hst : ∀ x ∈ P.rim φ, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, s y, (φ y).im)) x))
    (hmeet : ∀ x ∈ P.sheet φ,
      ∃ q ∈ connectedComponentIn (P.sheet φ) x, P.height q = 0 ∧ s q = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ P.sheet φ,
      (∃ b ∈ connectedComponentIn (P.sheet φ) x, P.height b = 0 ∧ δ ≤ s b) ∧
      ∃ b ∈ connectedComponentIn (P.sheet φ) x, P.height b = 0 ∧ s b ≤ -δ := by
  have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  have : CompactSpace (P.sheet φ) := isCompact_iff_compactSpace.1 hφ.isCompact_sheet
  have hopen : ∀ x : P.sheet φ, IsOpen (connectedComponent x) := fun _ => isOpen_connectedComponent
  have hboth : ∀ x : P.sheet φ, ∃ b b' : P.sheet φ, b ∈ connectedComponent x ∧
      b' ∈ connectedComponent x ∧ P.height b = 0 ∧ P.height b' = 0 ∧ 0 < s b ∧ s b' < 0 := by
    intro x
    obtain ⟨q, hq, hq0, hqs⟩ := hmeet x x.2
    have hqm : q ∈ P.sheet φ := connectedComponentIn_subset _ _ hq
    have hq' : (⟨q, hqm⟩ : P.sheet φ) ∈ connectedComponent x := by
      rw [connectedComponentIn_eq_image x.2] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      exact hq'
    obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 (hopen x)
    have hqO : q ∈ O := by
      have h : (⟨q, hqm⟩ : P.sheet φ) ∈ Subtype.val ⁻¹' O := by rw [hOc]; exact hq'
      exact h
    let F : N → ℝ × ℝ × ℝ := fun y => (P.height y, s y, (φ y).im)
    have hF : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 F q :=
      ((P.isCompactSide.contMDiff.prodMk_space (hs.prodMk_space hφ.contMDiff_im)) q).of_le
        (by simp)
    have hre : IsOpen {y : N | 0 < (φ y).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)
    have hnhds : F '' (O ∩ {y | 0 < (φ y).re}) ∈ 𝓝 ((0, 0, 0) : ℝ × ℝ × ℝ) := by
      have hFq : F q = (0, 0, 0) := by simp [F, hq0, hqs, hqm.2]
      rw [← hFq, ← Manifold.map_nhds_eq_of_surjective_mfderiv hF
        (hst q ⟨hq0, hqm.2⟩ hqs) BoundarylessManifold.isInteriorPoint]
      exact image_mem_map ((hO.inter hre).mem_nhds ⟨hqO, by simp [hqm.2]⟩)
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1 hnhds
    have key : ∀ t : ℝ, |t| < e → ∃ b : P.sheet φ, b ∈ connectedComponent x ∧
        P.height b = 0 ∧ s b = t := by
      intro t ht
      obtain ⟨y, ⟨hyO, hyre⟩, hy⟩ := hball (show ((0, t, 0) : ℝ × ℝ × ℝ) ∈ Metric.ball _ e by
        simpa [Prod.dist_eq, he] using ht)
      simp only [F, Prod.mk.injEq] at hy
      have hym : y ∈ P.sheet φ :=
        ⟨hy.1.ge, hφ.eq_one_of_im_eq_zero hy.1.ge hy.2.2 (le_of_lt hyre)⟩
      exact ⟨⟨y, hym⟩, hOc.subset hyO, hy.1, hy.2.1⟩
    obtain ⟨b, hb, hb0, hbs⟩ := key (e / 2) (by rw [abs_of_pos (by positivity)]; linarith)
    obtain ⟨b', hb', hb'0, hb's⟩ := key (-(e / 2))
      (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
    exact ⟨b, b', hb, hb', hb0, hb'0, by rw [hbs]; positivity, by rw [hb's]; linarith⟩
  choose b b' hb hb' hb0 hb'0 hbs hb's using hboth
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : P.sheet φ => connectedComponent x)
    hopen fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
  let m : Finset ℝ := insert 1 (t.image (fun x => min (s (b x)) (-s (b' x))))
  have hm : m.Nonempty := Finset.insert_nonempty _ _
  refine ⟨m.min' hm, ?_, fun x hx => ?_⟩
  · rw [Finset.lt_min'_iff]
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact one_pos
    · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hz
      exact lt_min (hbs y) (neg_pos.2 (hb's y))
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨x, hx⟩ : P.sheet φ)))
    have hle : m.min' hm ≤ min (s (b y)) (-s (b' y)) :=
      Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy))
    have hcc : connectedComponentIn (P.sheet φ) x =
        Subtype.val '' connectedComponent y := by
      rw [connectedComponentIn_eq_image hx, connectedComponent_eq hxy]
    rw [hcc]
    exact ⟨⟨_, mem_image_of_mem _ (hb y), hb0 y, hle.trans (min_le_left _ _)⟩,
      _, mem_image_of_mem _ (hb' y), hb'0 y, by linarith [hle.trans (min_le_right _ _)]⟩

/-- **The germ at the rim.** -/
theorem IsSheet.exists_isRimGerm (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hst : ∀ x ∈ P.rim φ, s x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, s y, (φ y).im)) x))
    (hmeet : ∀ x ∈ P.sheet φ,
      ∃ q ∈ connectedComponentIn (P.sheet φ) x, P.height q = 0 ∧ s q = 0) :
    ∃ (G : N → ℝ) (Y Q : N → E3) (U : Set N) (μ : N → ℝ), P.IsRimGerm φ s G Y Q U μ := by
  have hφc := hφ.contMDiff.continuous
  have hh := P.isCompactSide.contMDiff
  have hsheet : IsClosed (P.sheet φ) :=
    (isClosed_le continuous_const hh.continuous).inter (isClosed_eq hφc continuous_const)
  have hrs : P.rim φ ⊆ P.sheet φ := fun x hx => ⟨hx.1.ge, hx.2⟩
  have hrim : IsClosed (P.rim φ) :=
    (isClosed_eq hh.continuous continuous_const).inter (isClosed_eq hφc continuous_const)
  have hrimc : IsCompact (P.rim φ) := hφ.isCompact_sheet.of_isClosed_subset hrim hrs
  have him := hφ.contMDiff_im
  have hdh : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height x :=
    fun x => (hh x).mdifferentiableAt (by simp)
  have hdi : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    fun x => (him x).mdifferentiableAt (by simp)
  have hds : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) s x :=
    fun x => (hs x).mdifferentiableAt (by simp)
  -- along the rim next to the zeros of the sign
  obtain ⟨A, -, VA, hA, -, -, hVA, hCVA, -, hA1⟩ := exists_field_mfderiv_eq isOpen_univ
    (hh.prodMk_space (hs.prodMk_space him)).contMDiffOn
    (hrimc.inter_right (isClosed_eq hs.continuous (continuous_const (y := (0 : ℝ)))))
    (subset_univ _) (fun x hx => hst x hx.1 hx.2) ((0, 1, 0) : ℝ × ℝ × ℝ)
  have hA' : ∀ x ∈ VA, rateAlong A P.height x = 0 ∧ rateAlong A s x = 1 ∧
      rateAlong A (fun y => (φ y).im) x = 0 := fun x hx => by
    have h := Prod.ext_iff.1 ((mfderiv_pair_apply (g := fun y => (s y, (φ y).im)) (hdh x)
      ((hds x).prodMk_space (hdi x)) (A x)).symm.trans (hA1 x hx))
    have h' := Prod.ext_iff.1 ((mfderiv_pair_apply (hds x) (hdi x) (A x)).symm.trans h.2)
    exact ⟨h.1, h'.1, h'.2⟩
  -- across the rim
  obtain ⟨R, -, VR, hR, -, -, hVR, hrVR, -, hR1⟩ := exists_field_mfderiv_eq isOpen_univ
    (hh.prodMk_space him).contMDiffOn hrimc (subset_univ _)
    (fun x hx => hφ.transverse x hx.1 hx.2) ((-1, 0) : ℝ × ℝ)
  have hR' : ∀ x ∈ VR, rateAlong R P.height x = -1 ∧ rateAlong R (fun y => (φ y).im) x = 0 :=
    fun x hx => Prod.ext_iff.1 ((mfderiv_pair_apply (hdh x) (hdi x) (R x)).symm.trans (hR1 x hx))
  -- the radius
  obtain ⟨δ₀, hδ₀, hroom⟩ := exists_room hφ hs hst hmeet
  obtain ⟨η, hη, hηA⟩ : ∃ η > 0, ∀ x ∈ P.rim φ, |s x| ≤ η → x ∈ VA := by
    rcases (P.rim φ \ VA).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun hn =>
        eq_empty_iff_forall_notMem.1 h x ⟨hx, hn⟩⟩
    · obtain ⟨x₀, hx₀, hmin⟩ := (hrimc.diff hVA).exists_isMinOn h hs.continuous.abs.continuousOn
      have hpos : 0 < |s x₀| := abs_pos.2 fun h0 => hx₀.2 (hCVA ⟨hx₀.1, h0⟩)
      refine ⟨|s x₀| / 2, half_pos hpos, fun x hx hle => by_contra fun hn => ?_⟩
      have := hmin ⟨hx, hn⟩
      simp only [mem_ofPred_eq] at this
      linarith
  set δ := min δ₀ (η / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hη)
  obtain ⟨T, a, μ, hT, ha, hμ, hT1, hTpos, hTend, hTone, hTneg, ha1, ha0, hμ1⟩ :=
    exists_profiles hδ
  -- the crossing field kept off the zeros
  let dR : N → ℝ := fun y => a (s y) * rateAlong R s y
  have hdR : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ dR :=
    (ha.contMDiff.comp hs).mul fun y => Manifold.contMDiffAt_mfderiv_apply (hs y) (hR y)
  let R₁ : N → E3 := fun y => (1 : ℝ) • (show E3 from R y) + -dR y • (show E3 from A y)
  set U₀ : Set N := VR ∩ (VA ∪ {y | 2 * δ < |s y|})
  have hU₀ : IsOpen U₀ :=
    hVR.inter (hVA.union (isOpen_lt continuous_const hs.continuous.abs))
  have hrU₀ : P.rim φ ⊆ U₀ := fun x hx => ⟨hrVR hx, by
    rcases le_or_gt |s x| (2 * δ) with h | h
    · exact Or.inl (hηA x hx (h.trans (by linarith [min_le_right δ₀ (η / 2)])))
    · exact Or.inr h⟩
  have haVA : ∀ x ∈ U₀, a (s x) ≠ 0 → x ∈ VA := fun x hx h =>
    hx.2.resolve_right fun (h' : 2 * δ < |s x|) => h (ha0 _ h'.le)
  have hR₁ : ∀ x ∈ U₀, rateAlong R₁ P.height x = -1 ∧
      rateAlong R₁ (fun y => (φ y).im) x = 0 ∧ (|s x| ≤ δ → rateAlong R₁ s x = 0) := by
    intro x hx
    obtain ⟨r1, r2⟩ := hR' x hx.1
    have e : ∀ u : N → ℝ, rateAlong R₁ u x = 1 * rateAlong R u x + -dR x * rateAlong A u x :=
      fun u => rateAlong_add_smul (fun _ => 1) (fun y => -dR y) R A u x
    rw [e, e, e, r1, r2]
    by_cases h : a (s x) = 0
    · exact ⟨by simp [dR, h], by simp [dR, h], fun hsx => by rw [ha1 _ hsx] at h; norm_num at h⟩
    · obtain ⟨a1, a2, a3⟩ := hA' x (haVA x hx h)
      rw [a1, a2, a3]
      exact ⟨by ring, by ring, fun hsx => by simp [dR, ha1 _ hsx]⟩
  -- cut off away from the rim
  obtain ⟨ρ, hρ0, hρ1, hρI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hU₀.isClosed_compl hrim (disjoint_left.2 fun x hx hxr => hx (hrU₀ hxr))
  obtain ⟨U, hU, hrU, hU1⟩ := eventually_nhdsSet_iff_exists.1 hρ1
  have hρU₀ : ∀ x, ρ x ≠ 0 → x ∈ U₀ := fun x hx => by_contra fun hn =>
    hx (hρ0.self_of_nhdsSet x hn)
  let p : N → ℝ := fun y => ρ y * a (s y)
  let q : N → ℝ := fun y => ρ y * (s y * μ (s y) + P.height y * T (s y))
  let Y : N → E3 := fun y => p y • (show E3 from A y) + q y • R₁ y
  let Q : N → E3 := fun y => (ρ y * s y) • R₁ y
  let G : N → ℝ := fun y => T (s y) * exp (-P.height y)
  have hR₁s : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, R₁ y⟩ : TangentBundle (𝓡 3) N) :=
    (contMDiff_const.smul_section hR).add_section (hdR.neg.smul_section hA)
  have hY : ∀ x ∈ U₀, ∀ u : N → ℝ,
      rateAlong Y u x = p x * rateAlong A u x + q x * rateAlong R₁ u x :=
    fun x _ u => rateAlong_add_smul p q A R₁ u x
  have hQ : ∀ x (u : N → ℝ), rateAlong Q u x = ρ x * s x * rateAlong R₁ u x :=
    fun x u => rateAlong_smul (fun y => ρ y * s y) R₁ u x
  have hpA : ∀ x ∈ U₀, p x * rateAlong A P.height x = 0 ∧
      p x * rateAlong A (fun y => (φ y).im) x = 0 := fun x hx => by
    by_cases h : a (s x) = 0
    · simp [p, h]
    · obtain ⟨a1, -, a3⟩ := hA' x (haVA x hx h)
      simp [a1, a3]
  have hUU₀ : ∀ x ∈ U, x ∈ U₀ ∧ ρ x = 1 := fun x hx =>
    ⟨hρU₀ x (by rw [hU1 x hx]; exact one_ne_zero), hU1 x hx⟩
  have hYU : ∀ x ∈ U, rateAlong Y P.height x = -(s x * μ (s x) + P.height x * T (s x)) ∧
      (|s x| ≤ δ → rateAlong Y s x = 1) ∧ rateAlong Q P.height x = -s x := by
    intro x hx
    obtain ⟨h0, h1⟩ := hUU₀ x hx
    obtain ⟨r1, -, r3⟩ := hR₁ x h0
    refine ⟨?_, fun hsx => ?_, ?_⟩
    · rw [hY x h0, (hpA x h0).1, r1]
      simp only [q, h1]
      ring
    · have hx' : x ∈ VA := haVA x h0 (by rw [ha1 _ hsx]; exact one_ne_zero)
      rw [hY x h0, (hA' x hx').2.1, r3 hsx]
      simp [p, h1, ha1 _ hsx]
    · rw [hQ, r1, h1]
      ring
  have hGY : ∀ x ∈ U, rateAlong Y G x = exp (-P.height x) *
      (deriv T (s x) + T (s x) * (s x * μ (s x)) + P.height x * T (s x) ^ 2) := fun x hx => by
    obtain ⟨e1, e2, -⟩ := hYU x hx
    rw [rateAlong_lowered hT hs hh Y x, e1]
    rcases le_total |s x| δ with h | h
    · rw [e2 h]
      ring
    · rw [(hTend _ h).1]
      ring
  have hTm : ∀ t, 0 ≤ T t * (t * μ t) := fun t => by
    rcases le_or_gt δ |t| with h | h
    · rw [← mul_assoc]
      exact mul_nonneg (hTend t h).2.2.le (hμ1 t).1
    · have h' : μ t = 0 := le_antisymm (not_lt.1 fun hc => by linarith [(hμ1 t).2.1 hc]) (hμ1 t).1
      simp [h']
  refine ⟨G, Y, Q, U, fun y => μ (s y), ?_⟩
  refine
    { contMDiff_height := (hT.contMDiff.comp hs).mul (Real.contDiff_exp.contMDiff.comp hh.neg)
      contMDiff_field := ((ρ.contMDiff.mul (ha.contMDiff.comp hs)).smul_section hA).add_section
        ((ρ.contMDiff.mul ((hs.mul (hμ.contMDiff.comp hs)).add
          (hh.mul (hT.contMDiff.comp hs)))).smul_section hR₁s)
      contMDiff_push := (ρ.contMDiff.mul hs).smul_section hR₁s
      continuous_speed := hμ.continuous.comp hs.continuous
      speed_nonneg := fun x => (hμ1 _).1
      isOpen := hU
      rim_subset := hrU
      abs_le := ?_
      abs_lt := ?_
      tangent := ?_
      field_ne := ?_
      rate_nonneg := ?_
      exceptional := ?_
      rate_rim := ?_
      sign_rim := ?_
      rate_suture := ?_
      ends := ?_ }
  · intro x hx
    show |T (s x) * exp (-P.height x)| ≤ 1
    rw [abs_mul, abs_exp]
    exact mul_le_one₀ (hT1 _).1 (exp_pos _).le (exp_le_one_iff.2 (by linarith [hx.1]))
  · intro x hx hpos
    show |T (s x) * exp (-P.height x)| < 1
    rw [abs_mul, abs_exp]
    have h1 : exp (-P.height x) < 1 := exp_lt_one_iff.2 (by linarith)
    exact lt_of_le_of_lt (mul_le_of_le_one_left (exp_pos _).le (hT1 _).1) h1
  · intro x hx
    by_cases h0 : x ∈ U₀
    · refine ⟨?_, ?_⟩
      · rw [hY x h0, (hpA x h0).2, (hR₁ x h0).2.1]
        ring
      · rw [hQ, (hR₁ x h0).2.1]
        ring
    · have hρx : ρ x = 0 := by_contra fun h => h0 (hρU₀ x h)
      refine ⟨?_, ?_⟩
      · show rateAlong (fun y => p y • (show E3 from A y) + q y • R₁ y) _ x = 0
        rw [rateAlong_add_smul]
        simp [p, q, hρx]
      · rw [hQ, hρx]
        ring
  · rintro x ⟨hxU, hx⟩ h0
    obtain ⟨e1, e2, -⟩ := hYU x hxU
    have hz : ∀ u : N → ℝ, rateAlong Y u x = 0 := fun u => by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x (Y x) = (0 : ℝ)
      rw [h0]
      exact (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x).map_zero
    rcases le_or_gt |s x| δ with h | h
    · have := e2 h
      rw [hz] at this
      exact zero_ne_one this
    · have h' := hz P.height
      rw [e1] at h'
      have hμp : 0 < μ (s x) := (hμ1 _).2.2 h
      obtain ⟨-, -, hts⟩ := hTend _ h.le
      have h2 : T (s x) * s x * μ (s x) + P.height x * T (s x) ^ 2 = 0 := by
        linear_combination (-T (s x)) * h'
      linarith [mul_pos hts hμp, mul_nonneg hx.1 (sq_nonneg (T (s x)))]
  · rintro x ⟨hxU, hx⟩
    rw [hGY x hxU]
    exact mul_nonneg (exp_pos _).le (add_nonneg (add_nonneg (hT1 _).2.2.1 (hTm _))
      (mul_nonneg hx.1 (sq_nonneg _)))
  · rintro x ⟨hxU, hx⟩ h0
    rw [hGY x hxU] at h0
    have hz := (mul_eq_zero.1 h0).resolve_left (exp_pos _).ne'
    have n1 := (hT1 (s x)).2.2.1
    have n2 := hTm (s x)
    have n3 := mul_nonneg hx.1 (sq_nonneg (T (s x)))
    have hδs : δ ≤ |s x| := by
      by_contra hlt
      linarith [hTpos _ (not_le.1 hlt)]
    obtain ⟨hd0, hTabs, hts⟩ := hTend _ hδs
    have hh0 : P.height x = 0 := by
      have h3 : P.height x * T (s x) ^ 2 = 0 := by linarith
      rw [← sq_abs, hTabs, one_pow, mul_one] at h3
      exact h3
    refine ⟨hh0, ?_, ?_⟩
    · show |T (s x) * exp (-P.height x)| = 1
      rw [hh0]
      simpa using hTabs
    · show 0 < rateAlong Q (fun y => T (s y) * exp (-P.height y)) x
      rw [rateAlong_lowered hT hs hh Q x, hd0, (hYU x hxU).2.2, hh0]
      simpa using hts
  · intro x hx
    obtain ⟨e1, -, e3⟩ := hYU x (hrU hx)
    rw [hx.1] at e1
    refine ⟨by rw [e1]; ring, e3, fun hlt => ?_⟩
    have hlt' : |T (s x)| < 1 := by simpa [G, hx.1] using hlt
    have hsd := (hT1 _).2.1.1 hlt'
    have h' : μ (s x) = 0 :=
      le_antisymm (not_lt.1 fun hc => by linarith [(hμ1 (s x)).2.1 hc]) (hμ1 _).1
    rw [e1, h']
    ring
  · intro x hx
    simpa [G, hx.1] using (hT1 (s x)).2.2.2
  · intro x hx hs0
    refine ⟨?_, by rw [hQ, hs0]; ring⟩
    rw [(hYU x (hrU hx)).2.1 (by rw [hs0, abs_zero]; exact hδ.le)]
    exact one_pos
  · intro x hx r hr
    obtain ⟨⟨b, hb, hb0, hbs⟩, b', hb', hb'0, hb's⟩ := hroom x hx
    rcases (abs_eq zero_le_one).1 hr with rfl | rfl
    · refine ⟨b, hb, hb0, ?_⟩
      show T (s b) * exp (-P.height b) = 1
      rw [hTone _ ((min_le_left _ _).trans hbs), hb0]
      simp
    · refine ⟨b', hb', hb'0, ?_⟩
      show T (s b') * exp (-P.height b') = -1
      rw [hTneg _ (hb's.trans (neg_le_neg (min_le_left _ _))), hb'0]
      simp

end Piece

end Canon.Sutured

end
