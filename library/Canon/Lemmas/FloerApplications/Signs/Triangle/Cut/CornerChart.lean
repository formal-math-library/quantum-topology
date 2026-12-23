/-
The chart family along a triangle glued with a disc at its middle vertex.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Corner.DeepZone
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# A triangle chart glued with a disc chart at the middle vertex

Where a triangle and a disc are glued at the middle vertex the disc is read in the coordinates of
the strip turned to that end, while a chart family stands still in the coordinate at the puncture.
The glued family reads the disc family at the time of the former and at an abscissa that is the
latter above the disc and below it, and the former on the disc.  The two coordinates differ by the
logarithm of the half plane point plus one, which is smooth near the vertex.

## Main definitions

* `FarFloer.Signs.cornerShift`: the difference of the two coordinates.
* `FarFloer.Signs.deepPoint`, `FarFloer.Signs.glueCornerChart`: the glued functions.
* `FarFloer.Signs.IsJoinedCorner`: the hypotheses on two joined chart families.

## Main results

* `FarFloer.Signs.cornerCoordinate_eq_add_cornerShift`: the difference on the triangle.
* `FarFloer.Signs.IsJoinedCorner.isTriangleChart_glue`: the glued family is a chart family.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Complex FloerAnalysis
open HeegaardFloer (strip realVectors)
open FarFloer.ContactIndependence (cornerPoint cornerCoordinate halfPlanePoint)

noncomputable section

namespace FarFloer.Signs

/-- The coordinates of the turned strip less those at the puncture, near the middle vertex. -/
def cornerShift (p : ℝ × ℝ) : ℝ × ℝ :=
  ((Complex.log (1 + halfPlanePoint p)).im / Real.pi,
    -(Complex.log (1 + halfPlanePoint p)).re / Real.pi)

/-- One on the levels of a disc moved down by `2T` at the middle vertex, zero two steps above them
and below them. -/
def deepWeight (N T u : ℝ) : ℝ :=
  Real.smoothTransition (-u - N - 1) * Real.smoothTransition (u + 2 * T + N + 4)

/-- The point at which the family along the disc is read, for the extension `g` of the coordinate
at the puncture. -/
def deepPoint (N T : ℝ) (g : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((g p).1 + deepWeight N T (g p).2 * (cornerShift p).1, (g p).2 + (cornerShift p).2 + 2 * T)

variable {Z Y : Type*} {N T R : ℝ} {g : ℝ × ℝ → ℝ × ℝ} {O : Set (ℝ × ℝ)}

open Classical in
/-- The first function, and below the level `-N` at the middle vertex the second at the deep
point. -/
def glueCornerChart (N T : ℝ) (g : ℝ × ℝ → ℝ × ℝ) (f₁ f₂ : (ℝ × ℝ) × Z → Y)
    (q : (ℝ × ℝ) × Z) : Y :=
  if |q.1.2| ≤ 1 / 4 ∧ (g q.1).2 < -N then f₂ (deepPoint N T g q.1, q.2) else f₁ q

/-- The points of the second set at the deep point below the level `-R`, and those of the first
above the level `-N - 1`. -/
def glueCornerSet (O : Set (ℝ × ℝ)) (R N T : ℝ) (g : ℝ × ℝ → ℝ × ℝ)
    (S₁ S₂ : Set ((ℝ × ℝ) × Z)) : Set ((ℝ × ℝ) × Z) :=
  {q | (q.1 ∈ O ∧ (g q.1).2 < -R ∧ (deepPoint N T g q.1, q.2) ∈ S₂) ∨
    (q ∈ S₁ ∧ (1 / 4 < |q.1.2| ∨ q.1 ∈ O ∧ -(N + 1) < (g q.1).2))}

/-- Near the middle vertex the half plane point is one. -/
theorem norm_halfPlanePoint_sub_one_lt {p : ℝ × ℝ} (h : (cornerCoord p).2 < -1) :
    ‖halfPlanePoint p - 1‖ < 1 / 2 := by
  set z := equivRealProdCLM.symm p with hz
  have he : cornerExp 0 z = halfPlanePoint p := by
    rw [cornerExp, ContactIndependence.halfPlanePoint]
    congr 1
    simp [hz, equivRealProdCLM_symm_apply]
    ring
  have hlog : Real.log ‖halfPlanePoint p - 1‖ / Real.pi < -1 := by
    rw [← he]
    exact (im_cornerMap (c := 0) z).symm.trans_lt h
  rw [div_lt_iff₀ Real.pi_pos] at hlog
  rcases (norm_nonneg (halfPlanePoint p - 1)).eq_or_lt with h0 | h0
  · rw [← h0]
    norm_num
  refine (Real.log_lt_log_iff h0 (by norm_num)).1 ?_
  rw [one_div, Real.log_inv]
  nlinarith [Real.log_two_lt_d9, Real.pi_gt_three]

/-- Where the half plane point is near one the time is small, the coordinates differ by less than
one, and their difference is smooth. -/
theorem cornerShift_small {p : ℝ × ℝ} (h : ‖halfPlanePoint p - 1‖ < 1 / 2) :
    |p.2| < 1 / 4 ∧ (cornerShift p).2 ≤ 0 ∧ -1 < (cornerShift p).2 ∧
      ContDiffAt ℝ ∞ cornerShift p := by
  set E := halfPlanePoint p with hE
  have hre : 1 / 2 < E.re := by
    have := (Complex.re_le_norm (-(E - 1))).trans_lt (by rwa [norm_neg])
    simp at this
    linarith
  have hup : ‖E‖ < 3 / 2 := by
    have := norm_le_norm_add_norm_sub' E 1
    rw [norm_one, norm_sub_rev] at this
    rw [norm_sub_rev] at h
    linarith
  have hlo : 1 / 2 < ‖E‖ := hre.trans_le (Complex.re_le_norm _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he : ‖E‖ = Real.exp (-(Real.pi * p.2)) := ContactIndependence.norm_halfPlanePoint p
    have hl : -(Real.log 2) < -(Real.pi * p.2) ∧ -(Real.pi * p.2) < Real.log 2 := by
      have h1 := Real.log_lt_log (by norm_num) hlo
      have h2 := Real.log_lt_log (norm_pos_iff.2 fun h0 => by simp [h0] at hre; linarith) hup
      rw [he, Real.log_exp] at h1 h2
      have h3 : Real.log (3 / 2) ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
      rw [one_div, Real.log_inv] at h1
      constructor <;> linarith
    rw [abs_lt]
    constructor <;> nlinarith [Real.log_two_lt_d9, Real.pi_gt_three, hl.1, hl.2]
  · simp only [cornerShift, Complex.log_re, ← hE]
    refine div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.log_nonneg ?_)) Real.pi_pos.le
    have := Complex.re_le_norm (1 + E)
    simp at this
    linarith
  · simp only [cornerShift, Complex.log_re, ← hE]
    rw [lt_div_iff₀ Real.pi_pos, neg_one_mul, neg_lt_neg_iff]
    refine (Real.log_le_sub_one_of_pos ?_).trans_lt ?_
    · exact norm_pos_iff.2 fun h0 => by
        have := congrArg Complex.re h0
        simp at this
        linarith
    · have := norm_add_le (1 : ℂ) E
      rw [norm_one] at this
      linarith [Real.pi_gt_three]
  · have hs : 1 + E ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have hd : ContDiffAt ℝ ∞ (fun a => Complex.log (1 + halfPlanePoint a)) p :=
      ContDiffAt.comp (g := Complex.log) (f := fun a => 1 + halfPlanePoint a) p
        ((contDiffAt_log hs).restrict_scalars ℝ)
        ((contDiff_const (c := (1 : ℂ))).add contDiff_halfPlanePoint).contDiffAt
    exact ((Complex.imCLM.contDiff.contDiffAt.comp p hd).div_const _).prodMk
      ((Complex.reCLM.contDiff.contDiffAt.comp p hd).neg.div_const _)

/-- **The coordinates of the turned strip are those at the puncture, shifted.** -/
theorem cornerCoordinate_eq_add_cornerShift {p : ℝ × ℝ} (hp : p ∈ FloerAnalysis.triangleStrip)
    (h : (cornerCoord p).2 < -1) : cornerCoordinate p = cornerCoord p + cornerShift p := by
  have hs : p.1 < 1 / 2 := (cornerZone_subset le_rfl ⟨hp, h⟩).1
  obtain ⟨hq, hq2⟩ := cornerCoordinate_mem hp hs
  have e := cornerPoint_cornerCoordinate hp hs
  have hc := (cornerCoord_cornerPoint hq hq2).1
  rw [e] at hc
  set E := halfPlanePoint p with hE
  set q := cornerCoordinate p
  have hne := ContactIndependence.add_one_ne_zero hq2
  have h2 : 1 + E ≠ 0 := fun h0 => by
    have h1 := norm_halfPlanePoint_sub_one_lt h
    rw [← hE, show E = -1 by linear_combination h0] at h1
    norm_num at h1
  have hu : 1 + (halfPlanePoint q)⁻¹ = ((2 : ℝ) : ℂ) * (1 + E)⁻¹ := by
    have hEq := ContactIndependence.halfPlanePoint_cornerPoint hq2
    rw [e, ← hE] at hEq
    have hw : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    rw [hEq]
    field_simp
    push_cast
    rw [show halfPlanePoint q + 1 + (halfPlanePoint q - 1) = halfPlanePoint q * 2 by ring,
      div_self (mul_ne_zero hw two_ne_zero)]
  have harg : (1 + E).arg ≠ Real.pi := fun h0 => by
    have h1 := norm_halfPlanePoint_sub_one_lt h
    have := (Complex.re_le_norm (-(E - 1))).trans_lt (by rwa [norm_neg, hE])
    have h3 := (Complex.arg_eq_pi_iff.1 h0).1
    simp at this h3
    linarith
  have hlog : Complex.log (1 + (halfPlanePoint q)⁻¹) =
      ((Real.log 2 : ℝ) : ℂ) - Complex.log (1 + E) := by
    rw [hu, Complex.log_ofReal_mul two_pos (inv_ne_zero h2), Complex.log_inv _ harg]
    ring
  have him := congrArg Complex.im hlog
  have hre := congrArg Complex.re hlog
  rw [Complex.log_re] at hre
  simp only [sub_im, sub_re, ofReal_im, ofReal_re, zero_sub] at him hre
  rw [hc, cornerShift, ← hE]
  ext
  · simp [him]
    ring
  · simp [hre]
    ring

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ Tγ : Set X} {x y' y v : X} {ρ : ℝ}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W₁ W₂ : Set ((ℝ × ℝ) × X)}

/-- A chart family along a triangle with vertices `x`, `y`, `v` and one along a disc from `y'` to
`y` are joined at `y`: both have radius `ρ` and time `R`, and below the level `-R` of the extension
`g` of the coordinate at the puncture to `O`, which stays near the vertex, the first is the second
late at the abscissa of `g`. -/
structure IsJoinedCorner (Tα Tβ Tγ : Set X) (x y' y v : X)
    (Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X) (Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ)
    (V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))) (W₁ W₂ : Set ((ℝ × ℝ) × X)) (O : Set (ℝ × ℝ))
    (g : ℝ × ℝ → ℝ × ℝ) (ρ R : ℝ) : Prop where
  fst : IsTriangleChart Tα Tβ Tγ x y v Φ₁ Ψ₁ V₁ W₁ ρ R
  snd : TR.IsDiscChart Tβ Tγ y' y Φ₂ Ψ₂ V₂ W₂ ρ R
  isOpen_extension : IsOpen O
  subset_extension : FloerAnalysis.triangleStrip ⊆ O
  smooth_extension : ContDiffOn ℝ ∞ g O
  eq_coordinate : EqOn g cornerCoord FloerAnalysis.triangleStrip
  near : ∀ p ∈ O, (g p).2 < -R → ‖halfPlanePoint p - 1‖ < 1 / 2
  agree : ∀ p ∈ O, (g p).2 < -R → ∀ t, R < t → ∀ w : Fin d → ℂ,
    ((p, w) ∈ V₁ ↔ (((g p).1, t), w) ∈ V₂) ∧
      ((p, w) ∈ V₁ → Φ₁ (p, w) = Φ₂ (((g p).1, t), w))

/-- Above the level `-N - 1` the weight is zero, and so it is below the disc. -/
theorem deepWeight_eq_zero {u : ℝ} (h : -(N + 1) ≤ u ∨ u ≤ -(2 * T + N + 4)) :
    deepWeight N T u = 0 := by
  rcases h with h | h <;> rw [deepWeight]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := u + 2 * T + N + 4) (by linarith), mul_zero]

/-- On the disc the weight is one. -/
theorem deepWeight_eq_one {u : ℝ} (h : u ≤ -(N + 2)) (h' : -(2 * T + N + 3) ≤ u) :
    deepWeight N T u = 1 := by
  rw [deepWeight, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

namespace IsJoinedCorner

variable (h : IsJoinedCorner Tα Tβ Tγ x y' y v Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ O g ρ R)
include h

/-- The inverses agree. -/
theorem agree_inverse {p : ℝ × ℝ} (hp : p ∈ O) (hg : (g p).2 < -R) {t : ℝ} (ht : R < t) (z : X) :
    ((p, z) ∈ W₁ ↔ (((g p).1, t), z) ∈ W₂) ∧
      ((p, z) ∈ W₁ → Ψ₁ (p, z) = Ψ₂ (((g p).1, t), z)) := by
  have h12 : (p, z) ∈ W₁ → (((g p).1, t), z) ∈ W₂ ∧ Ψ₁ (p, z) = Ψ₂ (((g p).1, t), z) := fun hz => by
    obtain ⟨hV, he⟩ := h.fst.right_inv _ hz
    obtain ⟨hiff, heq⟩ := h.agree p hp hg t ht (Ψ₁ (p, z))
    obtain ⟨hW, hi⟩ := h.snd.left_inv _ (hiff.1 hV)
    have e : Φ₂ (((g p).1, t), Ψ₁ (p, z)) = z := (heq hV).symm.trans he
    simp only [e] at hW hi
    exact ⟨hW, hi.symm⟩
  refine ⟨⟨fun hz => (h12 hz).1, fun hz => ?_⟩, fun hz => (h12 hz).2⟩
  obtain ⟨hV, he⟩ := h.snd.right_inv _ hz
  obtain ⟨hiff, heq⟩ := h.agree p hp hg t ht (Ψ₂ (((g p).1, t), z))
  obtain ⟨hW, -⟩ := h.fst.left_inv _ (hiff.2 hV)
  have e : Φ₁ (p, Ψ₂ (((g p).1, t), z)) = z := (heq (hiff.2 hV)).trans he
  simpa only [e] using hW

/-- Between the levels `-R` and `-N - 1` the deep point is late at the abscissa of the
extension. -/
theorem deepPoint_overlap {p : ℝ × ℝ} (hp : p ∈ O) (hg : (g p).2 < -R)
    (hN : -(N + 1) < (g p).2) (hT : N + 2 + R ≤ 2 * T) :
    deepPoint N T g p = ((g p).1, (g p).2 + (cornerShift p).2 + 2 * T) ∧
      R < (g p).2 + (cornerShift p).2 + 2 * T := by
  obtain ⟨-, -, hs, -⟩ := cornerShift_small (h.near p hp hg)
  exact ⟨by rw [deepPoint, deepWeight_eq_zero (Or.inl hN.le)]; simp, by linarith⟩

/-- Below the level `-R` in the deep half of the glued set, and above the level `-N - 1` in the
other, with the two halves agreeing. -/
theorem glue_spec {Z : Type*} {f₁ f₂ : (ℝ × ℝ) × Z → Y} {S₁ S₂ : Set ((ℝ × ℝ) × Z)}
    (hRN : R < N) (hT : N + 2 + R ≤ 2 * T)
    (hf : ∀ p ∈ O, (g p).2 < -R → ∀ t, R < t → ∀ w : Z,
      ((p, w) ∈ S₁ ↔ (((g p).1, t), w) ∈ S₂) ∧ ((p, w) ∈ S₁ → f₁ (p, w) = f₂ (((g p).1, t), w))) :
    (∀ q : (ℝ × ℝ) × Z, q.1 ∈ O → (g q.1).2 < -R → (deepPoint N T g q.1, q.2) ∈ S₂ →
      glueCornerChart N T g f₁ f₂ q = f₂ (deepPoint N T g q.1, q.2)) ∧
    ∀ q ∈ S₁, (1 / 4 < |q.1.2| ∨ q.1 ∈ O ∧ -(N + 1) < (g q.1).2) →
      glueCornerChart N T g f₁ f₂ q = f₁ q := by
  have key : ∀ q : (ℝ × ℝ) × Z, q.1 ∈ O → (g q.1).2 < -R → -(N + 1) < (g q.1).2 →
      ((deepPoint N T g q.1, q.2) ∈ S₂ ↔ q ∈ S₁) ∧
        (q ∈ S₁ → f₁ q = f₂ (deepPoint N T g q.1, q.2)) := by
    rintro ⟨p, w⟩ hp hg hN
    obtain ⟨e, ht⟩ := h.deepPoint_overlap hp hg hN hT
    simp only [e]
    exact ⟨(hf p hp hg _ ht w).1.symm, (hf p hp hg _ ht w).2⟩
  refine ⟨fun q hp hg hm => ?_, fun q hm hq => ?_⟩
  · have h4 := (cornerShift_small (h.near _ hp hg)).1
    by_cases hN : (g q.1).2 < -N
    · exact if_pos ⟨h4.le, hN⟩
    · obtain ⟨k₁, k₂⟩ := key q hp hg (by linarith [not_lt.1 hN])
      exact (if_neg fun hc => hN hc.2).trans (k₂ (k₁.1 hm))
  · by_cases hc : |q.1.2| ≤ 1 / 4 ∧ (g q.1).2 < -N
    · rcases hq with hq | ⟨hp, hN⟩
      · exact absurd hc.1 hq.not_ge
      · exact (if_pos hc).trans ((key q hp (by linarith [hc.2]) hN).2 hm).symm
    · exact if_neg hc

/-- Near a point of the deep half the glued function is the second at the deep point, near one of
the other half the first. -/
theorem glue_eventuallyEq {Z : Type*} [TopologicalSpace Z] {f₁ f₂ : (ℝ × ℝ) × Z → Y}
    {S₁ S₂ : Set ((ℝ × ℝ) × Z)} (h₁ : IsOpen S₁) (h₂ : IsOpen S₂) (hRN : R < N)
    (hT : N + 2 + R ≤ 2 * T)
    (hf : ∀ p ∈ O, (g p).2 < -R → ∀ t, R < t → ∀ w : Z,
      ((p, w) ∈ S₁ ↔ (((g p).1, t), w) ∈ S₂) ∧ ((p, w) ∈ S₁ → f₁ (p, w) = f₂ (((g p).1, t), w))) :
    IsOpen (glueCornerSet O R N T g S₁ S₂) ∧
    (∀ q : (ℝ × ℝ) × Z, q.1 ∈ O → (g q.1).2 < -R → (deepPoint N T g q.1, q.2) ∈ S₂ →
      glueCornerChart N T g f₁ f₂ =ᶠ[𝓝 q] fun q => f₂ (deepPoint N T g q.1, q.2)) ∧
    ∀ q ∈ S₁, (1 / 4 < |q.1.2| ∨ q.1 ∈ O ∧ -(N + 1) < (g q.1).2) →
      glueCornerChart N T g f₁ f₂ =ᶠ[𝓝 q] f₁ := by
  obtain ⟨k₁, k₂⟩ := h.glue_spec hRN hT hf
  set A : Set (ℝ × ℝ) := O ∩ g ⁻¹' {a | a.2 < -R}
  have hA : IsOpen A := h.smooth_extension.continuousOn.isOpen_inter_preimage h.isOpen_extension
    (isOpen_lt continuous_snd continuous_const)
  set B : Set (ℝ × ℝ) := {p | 1 / 4 < |p.2|} ∪ (O ∩ g ⁻¹' {a | -(N + 1) < a.2})
  have hB : IsOpen B := (isOpen_lt continuous_const continuous_snd.abs).union
    (h.smooth_extension.continuousOn.isOpen_inter_preimage h.isOpen_extension
      (isOpen_lt continuous_const continuous_snd))
  have hd : ContinuousOn (deepPoint N T g) A := fun p hp => by
    have hg := ((h.smooth_extension p hp.1).contDiffAt (h.isOpen_extension.mem_nhds hp.1))
    have hs := (cornerShift_small (h.near p hp.1 hp.2)).2.2.2
    have := Real.smoothTransition.continuous
    have hgc := hg.continuousAt
    have hsc := hs.continuousAt
    have hwc : Continuous (deepWeight N T) := by
      unfold deepWeight
      fun_prop
    exact ((hgc.fst.add ((hwc.continuousAt.comp hgc.snd).mul hsc.fst)).prodMk
      ((hgc.snd.add hsc.snd).add continuousAt_const)).continuousWithinAt
  have hD : IsOpen {q : (ℝ × ℝ) × Z | q.1 ∈ O ∧ (g q.1).2 < -R ∧
      (deepPoint N T g q.1, q.2) ∈ S₂} := by
    have e : {q : (ℝ × ℝ) × Z | q.1 ∈ O ∧ (g q.1).2 < -R ∧ (deepPoint N T g q.1, q.2) ∈ S₂} =
        (A ×ˢ univ) ∩ (fun q => (deepPoint N T g q.1, q.2)) ⁻¹' S₂ := by
      ext q
      simp [A, and_assoc]
    rw [e]
    exact ((hd.comp continuous_fst.continuousOn fun q hq => hq.1).prodMk
      continuous_snd.continuousOn).isOpen_inter_preimage (hA.prod isOpen_univ) h₂
  have hU : IsOpen {q : (ℝ × ℝ) × Z | q ∈ S₁ ∧
      (1 / 4 < |q.1.2| ∨ q.1 ∈ O ∧ -(N + 1) < (g q.1).2)} :=
    h₁.inter (hB.preimage continuous_fst)
  refine ⟨hD.union hU, fun q hp hg hm => ?_, fun q hm hq => ?_⟩
  · exact mem_of_superset (hD.mem_nhds ⟨hp, hg, hm⟩) fun a ha => k₁ a ha.1 ha.2.1 ha.2.2
  · exact mem_of_superset (hU.mem_nhds ⟨hm, hq⟩) fun a ha => k₂ a ha.1 ha.2

/-- The deep point is smooth. -/
theorem contDiffAt_deepPoint {p : ℝ × ℝ} (hp : p ∈ O) (hg : (g p).2 < -R) :
    ContDiffAt ℝ ∞ (deepPoint N T g) p := by
  have hs := (h.smooth_extension p hp).contDiffAt (h.isOpen_extension.mem_nhds hp)
  have hc := (cornerShift_small (h.near p hp hg)).2.2.2
  have hw : ContDiff ℝ ∞ (deepWeight N T) :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  exact (hs.fst.add ((hw.contDiffAt.comp p hs.snd).mul hc.fst)).prodMk
    ((hs.snd.add hc.snd).add contDiffAt_const)

/-- The fibre derivative at a deep point is that of the second family there. -/
theorem fibreDeriv_glue_deep (hRN : R < N) (hT : N + 2 + R ≤ 2 * T)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hp : q.1 ∈ O) (hg : (g q.1).2 < -R)
    (hm : (deepPoint N T g q.1, q.2) ∈ V₂) :
    GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) q =
      GLUB.fibreDeriv Φ₂ (deepPoint N T g q.1, q.2) := by
  obtain ⟨-, he, -⟩ := h.glue_eventuallyEq h.fst.isOpen_source h.snd.isOpen_source hRN hT h.agree
  have hd := (h.contDiffAt_deepPoint (N := N) (T := T) hp hg).differentiableAt (by simp)
  have hG : HasFDerivAt (fun a : (ℝ × ℝ) × (Fin d → ℂ) => (deepPoint N T g a.1, a.2))
      (((fderiv ℝ (deepPoint N T g) q.1).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _)) q :=
    (hd.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hc := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)))
    (I' := 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ))) (I'' := 𝓘(ℝ, Fin d → ℂ)) q
    (g := Φ₂) (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (deepPoint N T g a.1, a.2))
    ((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).mdifferentiableAt (by simp))
    hG.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hG.fderiv] at hc
  simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
  rw [(he q hp hg hm).mfderiv_eq]
  refine ContinuousLinearMap.ext fun w =>
    (ContinuousLinearMap.ext_iff.1 hc ((0 : ℝ × ℝ), w)).trans ?_
  show GLUB.flatDeriv (E := Fin d → ℂ) Φ₂ (deepPoint N T g q.1, q.2)
    (fderiv ℝ (deepPoint N T g) q.1 0, w) = _
  rw [map_zero]
  rfl

/-- Outside the deep half the fibre derivative is that of the first family. -/
theorem fibreDeriv_glue_outer (hRN : R < N) (hT : N + 2 + R ≤ 2 * T)
    {q : (ℝ × ℝ) × (Fin d → ℂ)} (hm : q ∈ V₁)
    (hq : 1 / 4 < |q.1.2| ∨ q.1 ∈ O ∧ -(N + 1) < (g q.1).2) :
    GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) q = GLUB.fibreDeriv Φ₁ q := by
  obtain ⟨-, -, he⟩ := h.glue_eventuallyEq h.fst.isOpen_source h.snd.isOpen_source hRN hT h.agree
  simp only [GLUB.fibreDeriv, GLUB.flatDeriv]
  rw [(he q hm hq).mfderiv_eq]

omit h in
omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- On the edges the shift has no abscissa. -/
theorem cornerShift_fst_edge {p : ℝ × ℝ} (hp : p.1 = 0) : (cornerShift p).1 = 0 := by
  have hre : 0 ≤ (1 + halfPlanePoint p).re := by
    simp [ContactIndependence.halfPlanePoint, Complex.exp_re, hp]
    positivity
  have him : (1 + halfPlanePoint p).im = 0 := by
    simp [ContactIndependence.halfPlanePoint, Complex.exp_im, hp]
  simp only [cornerShift, Complex.log_im, Complex.arg_eq_zero_iff.2 ⟨hre, him⟩, zero_div]

/-- The ball over the triangle lies in the glued set. -/
theorem subset_glueCornerSet (hRN : R < N) :
    FloerAnalysis.triangleStrip ×ˢ ball 0 ρ ⊆ glueCornerSet O R N T g V₁ V₂ := by
  have hR := h.fst.time_nonneg
  rintro ⟨p, w⟩ ⟨hp, hw⟩
  have hO := h.subset_extension hp
  by_cases hg : -(N + 1) < (g p).2
  · exact Or.inr ⟨h.fst.subset_source ⟨hp, hw⟩, Or.inr ⟨hO, hg⟩⟩
  · rw [h.eq_coordinate hp, not_lt] at hg
    refine Or.inl ⟨hO, show (g p).2 < -R by rw [h.eq_coordinate hp]; linarith,
      h.snd.subset_source ⟨⟨?_, mem_univ _⟩, hw⟩⟩
    have hg1 : (cornerCoord p).2 < -1 := by linarith
    have e := congrArg Prod.fst (cornerCoordinate_eq_add_cornerShift hp hg1)
    have h1 := cornerCoord_fst_mem hp
    have h2 := (cornerCoordinate_mem hp
      (cornerZone_subset le_rfl (show p ∈ cornerZone 1 from ⟨hp, hg1⟩)).1).1.1
    rw [Prod.fst_add] at e
    simp only [deepPoint, h.eq_coordinate hp, deepWeight]
    have a0 := Real.smoothTransition.nonneg (-(cornerCoord p).2 - N - 1)
    have a1 := Real.smoothTransition.le_one (-(cornerCoord p).2 - N - 1)
    have b0 := Real.smoothTransition.nonneg ((cornerCoord p).2 + 2 * T + N + 4)
    have b1 := Real.smoothTransition.le_one ((cornerCoord p).2 + 2 * T + N + 4)
    have c0 := mul_nonneg a0 b0
    have c1 := mul_le_one₀ a1 b0 b1
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

/-- On the left edge the glued family takes values of the first family, or of the second at the
abscissa at the puncture. -/
theorem edge_glue (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) {t : ℝ} (ht : t ≠ 0) {w : Fin d → ℂ}
    (hw : w ∈ ball (0 : Fin d → ℂ) ρ) {S : Set X} {P : Prop}
    (h₁ : glueCornerChart N T g Φ₁ Φ₂ ((0, t), w) = Φ₁ ((0, t), w) →
      (glueCornerChart N T g Φ₁ Φ₂ ((0, t), w) ∈ S ↔ P))
    (h₂ : ∀ t', Φ₂ (((cornerCoord (0, t)).1, t'), w) ∈ S ↔ P) :
    glueCornerChart N T g Φ₁ Φ₂ ((0, t), w) ∈ S ↔ P := by
  obtain ⟨vd, vu⟩ := h.glue_spec hRN hT h.agree
  have hp : ((0 : ℝ), t) ∈ FloerAnalysis.triangleStrip :=
    ⟨⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩, fun e => by simp [Prod.ext_iff, ht] at e⟩
  have hO := h.subset_extension hp
  by_cases hg : -(N + 1) < (g ((0 : ℝ), t)).2
  · exact h₁ (vu _ (h.fst.subset_source ⟨hp, hw⟩) (Or.inr ⟨hO, hg⟩))
  · have e1 : (deepPoint N T g ((0 : ℝ), t)).1 = (cornerCoord (0, t)).1 := by
      rw [deepPoint, cornerShift_fst_edge rfl, h.eq_coordinate hp]
      ring
    rw [vd ((0, t), w) hO (by linarith [not_lt.1 hg]) (h.snd.subset_source
      ⟨⟨e1.symm ▸ cornerCoord_fst_mem hp, mem_univ _⟩, hw⟩)]
    have e : deepPoint N T g ((0 : ℝ), t) =
        ((cornerCoord (0, t)).1, (deepPoint N T g ((0 : ℝ), t)).2) := Prod.ext e1 rfl
    rw [e]
    exact h₂ _

/-- Below the disc the deep point is early at the abscissa of the extension. -/
theorem deepPoint_below (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) {p : ℝ × ℝ} (hp : p ∈ O)
    (hg : (g p).2 < -(2 * T + N + R + 8)) :
    (g p).2 < -R ∧ deepPoint N T g p = ((g p).1, (g p).2 + (cornerShift p).2 + 2 * T) ∧
      (g p).2 + (cornerShift p).2 + 2 * T < -R := by
  have hR := h.fst.time_nonneg
  obtain ⟨-, hs, -, -⟩ := cornerShift_small (h.near p hp (by linarith))
  exact ⟨by linarith, by rw [deepPoint, deepWeight_eq_zero (Or.inr (by linarith))]; simp,
    by linarith⟩

/-- Below the disc the glued family depends on the abscissa at the puncture alone. -/
theorem static_glueCorner (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    {p : ℝ × ℝ} (hq : q ∈ glueCornerSet O R N T g V₁ V₂)
    (hqs : q.1 ∈ FloerAnalysis.triangleStrip) (hps : p ∈ FloerAnalysis.triangleStrip)
    (hq' : (cornerCoord q.1).2 < -(2 * T + N + R + 8))
    (hp' : (cornerCoord p).2 < -(2 * T + N + R + 8))
    (hs : (cornerCoord q.1).1 = (cornerCoord p).1) :
    (p, q.2) ∈ glueCornerSet O R N T g V₁ V₂ ∧
      glueCornerChart N T g Φ₁ Φ₂ q = glueCornerChart N T g Φ₁ Φ₂ (p, q.2) := by
  have hR := h.fst.time_nonneg
  obtain ⟨vd, -⟩ := h.glue_spec hRN hT h.agree
  rw [← h.eq_coordinate hqs] at hq' hs
  rw [← h.eq_coordinate hps] at hp' hs
  have hO := h.subset_extension hqs
  have hO' := h.subset_extension hps
  obtain ⟨hq₂, e, ht⟩ := h.deepPoint_below hRN hT hO hq'
  obtain ⟨hp₂, e', ht'⟩ := h.deepPoint_below hRN hT hO' hp'
  have hm : (deepPoint N T g q.1, q.2) ∈ V₂ := by
    rcases hq with ⟨-, -, hm⟩ | ⟨-, h' | ⟨-, h'⟩⟩
    · exact hm
    · exact absurd (cornerShift_small (h.near _ hO hq₂)).1 h'.not_gt
    · linarith
  rw [e] at hm
  obtain ⟨hm', he⟩ := h.snd.static_neg _ ((g p).2 + (cornerShift p).2 + 2 * T) hm ht ht'
  simp only at hm' he
  rw [hs, ← e'] at hm'
  refine ⟨Or.inl ⟨hO', hp₂, hm'⟩, ?_⟩
  rw [vd q hO hq₂ (by rwa [e]), vd (p, q.2) hO' hp₂ hm', e, e', ← hs]
  exact he

/-- Off the times near zero a point of the glued set is one of the first set, and the glued family
is the first there. -/
theorem glue_far (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) {q : (ℝ × ℝ) × (Fin d → ℂ)}
    (hq : q ∈ glueCornerSet O R N T g V₁ V₂) (h4 : 1 / 4 < |q.1.2|) :
    q ∈ V₁ ∧ glueCornerChart N T g Φ₁ Φ₂ q = Φ₁ q := by
  obtain ⟨-, vu⟩ := h.glue_spec hRN hT h.agree
  rcases hq with ⟨hp, hg, -⟩ | ⟨hm, -⟩
  · exact absurd (cornerShift_small (h.near _ hp hg)).1 h4.not_gt
  · exact ⟨hm, vu q hm (Or.inl h4)⟩

/-- Below the disc the zero section is the vertex of the disc. -/
theorem glue_zero (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) {p : ℝ × ℝ}
    (hp : p ∈ FloerAnalysis.triangleStrip) (hpR : (cornerCoord p).2 < -(2 * T + N + R + 8)) :
    glueCornerChart N T g Φ₁ Φ₂ (p, 0) = y' := by
  obtain ⟨vd, -⟩ := h.glue_spec hRN hT h.agree
  rw [← h.eq_coordinate hp] at hpR
  have hO := h.subset_extension hp
  obtain ⟨hp₂, e, ht⟩ := h.deepPoint_below hRN hT hO hpR
  have hm : (((g p).1, (g p).2 + (cornerShift p).2 + 2 * T), (0 : Fin d → ℂ)) ∈ V₂ :=
    h.snd.subset_source ⟨⟨by rw [h.eq_coordinate hp]; exact cornerCoord_fst_mem hp,
      mem_univ _⟩, mem_ball_self h.fst.radius_pos⟩
  rw [vd (p, 0) hO hp₂ (by rwa [e]), e]
  exact h.snd.zero_neg _ hm ht

/-- The glued family and its inverse are smooth, and the fibre derivative is invertible. -/
theorem smooth_glueCorner (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ (glueCornerChart N T g Φ₁ Φ₂)
        (glueCornerSet O R N T g V₁ V₂) ∧
      (∀ q ∈ glueCornerSet O R N T g V₁ V₂,
        (GLUB.fibreDeriv (glueCornerChart N T g Φ₁ Φ₂) q).IsInvertible) ∧
      ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
        (glueCornerChart N T g Ψ₁ Ψ₂) (glueCornerSet O R N T g W₁ W₂) := by
  obtain ⟨-, hVd, hVu⟩ :=
    h.glue_eventuallyEq h.fst.isOpen_source h.snd.isOpen_source hRN hT h.agree
  obtain ⟨-, hWd, hWu⟩ := h.glue_eventuallyEq h.fst.isOpen_target h.snd.isOpen_target hRN hT
    fun p hp hg t ht z => h.agree_inverse hp hg ht z
  refine ⟨?_, ?_, ?_⟩
  · rintro q (⟨hp, hg, hm⟩ | ⟨hm, hq⟩)
    · exact (((h.snd.contMDiffOn.contMDiffAt (h.snd.isOpen_source.mem_nhds hm)).comp q
        (((h.contDiffAt_deepPoint hp hg).comp q contDiffAt_fst).prodMk
          contDiffAt_snd).contMDiffAt).congr_of_eventuallyEq
        (hVd q hp hg hm)).contMDiffWithinAt
    · exact ((h.fst.contMDiffOn.contMDiffAt
        (h.fst.isOpen_source.mem_nhds hm)).congr_of_eventuallyEq (hVu q hm hq)).contMDiffWithinAt
  · rintro q (⟨hp, hg, hm⟩ | ⟨hm, hq⟩)
    · rw [h.fibreDeriv_glue_deep hRN hT hp hg hm]
      exact h.snd.isInvertible _ hm
    · rw [h.fibreDeriv_glue_outer hRN hT hm hq]
      exact h.fst.isInvertible _ hm
  · rintro q (⟨hp, hg, hm⟩ | ⟨hm, hq⟩)
    · exact (((h.snd.contMDiffOn_inverse.contMDiffAt (h.snd.isOpen_target.mem_nhds hm)).comp q
        (((h.contDiffAt_deepPoint hp hg).contMDiffAt.comp q contMDiffAt_fst).prodMk
          contMDiffAt_snd)).congr_of_eventuallyEq (hWd q hp hg hm)).contMDiffWithinAt
    · exact ((h.fst.contMDiffOn_inverse.contMDiffAt
        (h.fst.isOpen_target.mem_nhds hm)).congr_of_eventuallyEq (hWu q hm hq)).contMDiffWithinAt

/-- On the right edge the glued family is the first. -/
theorem edge_one_glue (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) (t : ℝ) :
    ∀ w ∈ ball (0 : Fin d → ℂ) ρ,
      glueCornerChart N T g Φ₁ Φ₂ ((1, t), w) ∈ Tα ↔ w ∈ realVectors d := by
  intro w hw
  have hp : ((1 : ℝ), t) ∈ FloerAnalysis.triangleStrip :=
    ⟨⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩, fun e => by simp [Prod.ext_iff] at e⟩
  have hg : -(N + 1) < (g ((1 : ℝ), t)).2 := by
    by_contra hle
    have hR : (g ((1 : ℝ), t)).2 < -R := by
      linarith [not_lt.1 hle]
    have h1 := h.near _ (h.subset_extension hp) hR
    have h2 := (Complex.re_le_norm (-(halfPlanePoint ((1 : ℝ), t) - 1))).trans_lt
      ((norm_neg _).trans_lt h1)
    rw [Complex.neg_re, Complex.sub_re, Complex.one_re] at h2
    have h3 : (halfPlanePoint ((1 : ℝ), t)).re ≤ 0 := by
      simp [ContactIndependence.halfPlanePoint, Complex.exp_re, Real.exp_nonneg]
    linarith
  obtain ⟨-, vu⟩ := h.glue_spec hRN hT h.agree
  rw [vu ((1, t), w) (h.fst.subset_source ⟨hp, hw⟩) (Or.inr ⟨h.subset_extension hp, hg⟩)]
  exact h.fst.edge_one t w hw

/-- **The glued family is a chart family** along a triangle with vertices `x`, `y'`, `v`. -/
theorem isTriangleChart_glue (hRN : R < N) (hT : N + 2 + R ≤ 2 * T) :
    IsTriangleChart Tα Tβ Tγ x y' v (glueCornerChart N T g Φ₁ Φ₂) (glueCornerChart N T g Ψ₁ Ψ₂)
      (glueCornerSet O R N T g V₁ V₂) (glueCornerSet O R N T g W₁ W₂) ρ
      (2 * T + N + R + 8) := by
  have hR := h.fst.time_nonneg
  obtain ⟨hVo, -⟩ :=
    h.glue_eventuallyEq h.fst.isOpen_source h.snd.isOpen_source hRN hT h.agree
  obtain ⟨hWo, -⟩ := h.glue_eventuallyEq h.fst.isOpen_target h.snd.isOpen_target hRN hT
    fun p hp hg t ht z => h.agree_inverse hp hg ht z
  obtain ⟨vd, vu⟩ := h.glue_spec hRN hT h.agree
  obtain ⟨wd, wu⟩ := h.glue_spec hRN hT fun p hp hg t ht z => h.agree_inverse hp hg ht z
  exact {
    radius_pos := h.fst.radius_pos
    time_nonneg := by linarith
    isOpen_source := hVo
    isOpen_target := hWo
    subset_source := h.subset_glueCornerSet hRN
    contMDiffOn := (h.smooth_glueCorner hRN hT).1
    isInvertible := (h.smooth_glueCorner hRN hT).2.1
    contMDiffOn_inverse := (h.smooth_glueCorner hRN hT).2.2
    left_inv := by
      rintro q (⟨hp, hg, hm⟩ | ⟨hm, hq⟩)
      · obtain ⟨hW, hi⟩ := h.snd.left_inv _ hm
        rw [vd q hp hg hm, wd (q.1, _) hp hg hW]
        exact ⟨Or.inl ⟨hp, hg, hW⟩, hi⟩
      · obtain ⟨hW, hi⟩ := h.fst.left_inv _ hm
        rw [vu q hm hq, wu (q.1, _) hW hq]
        exact ⟨Or.inr ⟨hW, hq⟩, hi⟩
    right_inv := by
      rintro q (⟨hp, hg, hm⟩ | ⟨hm, hq⟩)
      · obtain ⟨hV, hi⟩ := h.snd.right_inv _ hm
        rw [wd q hp hg hm, vd (q.1, _) hp hg hV]
        exact ⟨Or.inl ⟨hp, hg, hV⟩, hi⟩
      · obtain ⟨hV, hi⟩ := h.fst.right_inv _ hm
        rw [wu q hm hq, vu (q.1, _) hV hq]
        exact ⟨Or.inr ⟨hV, hq⟩, hi⟩
    static_pos := by
      rintro ⟨⟨s, r⟩, w⟩ t hq hr ht
      simp only at hr
      have h4 : ∀ a : ℝ, 2 * T + N + R + 8 < a → 1 / 4 < |a| := fun a ha =>
        (show 1 / 4 < a by linarith).trans_le (le_abs_self a)
      obtain ⟨hm, e⟩ := h.glue_far hRN hT hq (h4 r hr)
      obtain ⟨hm', he⟩ := h.fst.static_pos _ t hm (show R < r by linarith) (by linarith)
      exact ⟨Or.inr ⟨hm', Or.inl (h4 t ht)⟩,
        e.trans (he.trans (vu _ hm' (Or.inl (h4 t ht))).symm)⟩
    static_neg := by
      rintro ⟨⟨s, r⟩, w⟩ t hq hr ht
      simp only at hr
      have h4 : ∀ a : ℝ, a < -(2 * T + N + R + 8) → 1 / 4 < |a| := fun a ha =>
        (show 1 / 4 < -a by linarith).trans_le (neg_le_abs a)
      obtain ⟨hm, e⟩ := h.glue_far hRN hT hq (h4 r hr)
      obtain ⟨hm', he⟩ := h.fst.static_neg _ t hm (show r < -R by linarith) (by linarith)
      exact ⟨Or.inr ⟨hm', Or.inl (h4 t ht)⟩,
        e.trans (he.trans (vu _ hm' (Or.inl (h4 t ht))).symm)⟩
    static_corner := fun q p hq hqs hps hq' hp' hs =>
      h.static_glueCorner hRN hT hq hqs hps hq' hp' hs
    zero_pos := fun p hp hpR => by
      obtain ⟨hm, e⟩ := h.glue_far hRN hT hp
        ((show 1 / 4 < p.2 by linarith).trans_le (le_abs_self _))
      exact e.trans (h.fst.zero_pos _ hm (by linarith))
    zero_neg := fun p hp hpR => by
      obtain ⟨hm, e⟩ := h.glue_far hRN hT hp
        ((show 1 / 4 < -p.2 by linarith).trans_le (neg_le_abs _))
      exact e.trans (h.fst.zero_neg _ hm (by linarith))
    zero_corner := fun p hp hpR => h.glue_zero hRN hT hp hpR
    edge_one := h.edge_one_glue hRN hT
    edge_lower := fun t ht w hw =>
      h.edge_glue hRN hT ht.ne hw (fun hl => hl ▸ h.fst.edge_lower t ht w hw)
        fun t' => by
          rw [cornerCoord_fst_lower ht]
          exact h.snd.edge_one t' w hw
    edge_upper := fun t ht w hw =>
      h.edge_glue hRN hT ht.ne' hw (fun hl => hl ▸ h.fst.edge_upper t ht w hw)
        fun t' => by
          rw [cornerCoord_fst_upper ht]
          exact h.snd.edge_zero t' w hw }

end IsJoinedCorner

end FarFloer.Signs

end
