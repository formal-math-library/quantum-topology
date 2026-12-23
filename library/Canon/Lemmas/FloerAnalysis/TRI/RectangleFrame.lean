/-
Complex frames along a rectangle, prescribed in the four ends and compatible with the four edges.
-/
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFrame
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAtlas
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndCoord
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTransport
import Canon.Lemmas.Analysis.Calculus.EndomorphismProduct

/-!
# Complex frames on the strip of a rectangle

A smooth family of complex structures of `ℂ^d` on the strip of a rectangle times a ball,
dependent only on the abscissa deep in the four ends, is the conjugate of `i` by a smooth frame.
The frame can be prescribed in every end up to a constant complex linear factor, and can be
corrected so that on each of the four edges the vectors sent to real vectors do not depend on the
real fibre point.

## Main results

* `FloerAnalysis.exists_rectangle_frame`: the frame with prescribed ends.
* `FloerAnalysis.exists_rectangle_edge_frame`: the correction at the four edges.
-/

open Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Gauge IndexBridge

variable {d : ℕ} {h r R : ℝ}

/-- A product of four fields with the properties of each. -/
theorem mul_four_props {S : Set (ℝ × ℝ)} {A : Fin 4 → ℝ × ℝ → RealLinearMaps d}
    (hs : ∀ k, ContDiffOn ℝ ∞ (A k) S)
    (hA : ∀ k, ∀ p ∈ S, IsUnit (A k p) ∧ Commute (A k p) (mulI d)) :
    ContDiffOn ℝ ∞ (fun p => A 0 p * A 1 p * A 2 p * A 3 p) S ∧
      (∀ p ∈ S, IsUnit (A 0 p * A 1 p * A 2 p * A 3 p) ∧
        Commute (A 0 p * A 1 p * A 2 p * A 3 p) (mulI d)) ∧
      ∀ p k, (∀ k', k' ≠ k → A k' p = 1) → A 0 p * A 1 p * A 2 p * A 3 p = A k p := by
  refine ⟨(((hs 0).clm_comp (hs 1)).clm_comp (hs 2)).clm_comp (hs 3),
    fun p hp => ⟨?_, ?_⟩, fun p k hk => ?_⟩
  · exact (((hA 0 p hp).1.mul (hA 1 p hp).1).mul (hA 2 p hp).1).mul (hA 3 p hp).1
  · exact (((hA 0 p hp).2.mul_left (hA 1 p hp).2).mul_left (hA 2 p hp).2).mul_left (hA 3 p hp).2
  · fin_cases k <;>
      simp [hk 0, hk 1, hk 2, hk 3]

/-- **The frame with prescribed ends.** For a family of complex structures that depends only on
the abscissa beyond `R` and paths `D k` carrying `i` to it at the zero section deep in the four
ends, a smooth frame that carries `i` to the family, depends only on the abscissa beyond some `T`
and equals there, at the zero section, the paths times constant maps commuting with `i`. -/
theorem exists_rectangle_frame (hh : 0 < h) (hr : 0 ≤ r)
    {J : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    (hJ : ContDiffOn ℝ ∞ J (rectangleStrip h ×ˢ closedBall 0 r))
    (hJ2 : ∀ q ∈ rectangleStrip h ×ˢ closedBall 0 r, J q * J q = -1)
    (hJR : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h R p p' →
      ∀ v ∈ closedBall (0 : Fin d → ℂ) r, J (p, v) = J (p', v))
    {D : Fin 4 → ℝ → RealLinearMaps d} (hD : ∀ k, ContDiffOn ℝ ∞ (D k) (Icc 0 1))
    (hDJ : ∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -R →
      IsUnit (D k (rectangleEndCoord h k p).1) ∧
        D k (rectangleEndCoord h k p).1 * mulI d = J (p, 0) * D k (rectangleEndCoord h k p).1) :
    ∃ (Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (K : Fin 4 → RealLinearMaps d),
      R ≤ T ∧
      ContDiffOn ℝ ∞ Θ (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ q ∈ rectangleStrip h ×ˢ closedBall 0 r, IsUnit (Θ q) ∧ Θ q * mulI d = J q * Θ q) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ v, Θ (p, v) = Θ (p', v)) ∧
      (∀ k, IsUnit (K k) ∧ Commute (K k) (mulI d)) ∧
      ∀ k, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h k p).2 ≤ -T →
        Θ (p, 0) = D k (rectangleEndCoord h k p).1 * K k := by
  obtain ⟨Θ₀, T₀, hT₀, hΘs, hΘ, hΘT⟩ := exists_rectangle_intertwiner hh hJ hJ2 hJR
  obtain ⟨R₀, hR₀, hpt, hsep, -⟩ := exists_rectangleEndPoint hh (ε := 1) one_pos
  set b := max T₀ R₀ with hb
  have hbT : T₀ ≤ b := le_max_left _ _
  have hbR : R₀ ≤ b := le_max_right _ _
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hr
  have hP : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, rectangleEndPoint h k (s, -b) ∈ rectangleStrip h ∧
      rectangleEndCoord h k (rectangleEndPoint h k (s, -b)) = (s, -b) ∧
      ContDiffAt ℝ ∞ (rectangleEndPoint h k) (s, -b) :=
    fun k s hs => hpt k s hs (-b) (by linarith)
  -- the constant that carries `i` to the first value
  set q₀ : (ℝ × ℝ) × (Fin d → ℂ) := (rectangleEndPoint h 3 (0, -b), 0) with hq₀d
  obtain ⟨hm₀, he₀, -⟩ := hP 3 0 (left_mem_Icc.2 zero_le_one)
  have hq₀ : q₀ ∈ rectangleStrip h ×ˢ closedBall 0 r := ⟨hm₀, h0⟩
  obtain ⟨hu₀, hi₀⟩ := hΘ _ hq₀
  obtain ⟨hd₀, hdi₀⟩ := hDJ 3 _ hm₀ (by rw [he₀]; simp only; linarith)
  rw [he₀] at hd₀ hdi₀
  simp only at hd₀ hdi₀
  set C₀ := Ring.inverse (Θ₀ q₀) * D 3 0 with hC₀
  have hC₀u : IsUnit C₀ := hu₀.ringInverse.mul hd₀
  have hC₀I : C₀ * mulI d = J ((1, 0), 0) * C₀ := by
    rw [hC₀, mul_assoc, hdi₀, ← mul_assoc, ← mul_ringInverse_of_intertwines hu₀ hi₀, mul_assoc]
  set Θ₁ := fun q => Θ₀ q * C₀ with hΘ₁
  have hΘ₁I : ∀ q ∈ rectangleStrip h ×ˢ closedBall 0 r,
      IsUnit (Θ₁ q) ∧ Θ₁ q * mulI d = J q * Θ₁ q := fun q hq =>
    ⟨(hΘ q hq).1.mul hC₀u, by
      rw [hΘ₁]; simp only; rw [mul_assoc, hC₀I, ← mul_assoc, (hΘ q hq).2, mul_assoc]⟩
  have hΘ₁s : ContDiffOn ℝ ∞ Θ₁ (rectangleStrip h ×ˢ closedBall 0 r) :=
    hΘs.clm_comp contDiffOn_const
  choose A K hK hAs hA hA1 hAT hAD using fun k => exists_end_correction hr hΘ₁s hΘ₁I
    (b := b) (P := fun s => rectangleEndPoint h k (s, -b)) (D := D k) (c := rectangleEndCoord h k)
    (fun s hs => (ContDiffAt.comp (g := rectangleEndPoint h k) (f := fun s : ℝ => (s, -b)) s
      (hP k s hs).2.2 (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
    (fun s hs => (hP k s hs).1) (hD k)
    (fun s hs => by
      have h' := hDJ k _ (hP k s hs).1 (by rw [(hP k s hs).2.1]; simp only; linarith)
      rwa [(hP k s hs).2.1] at h')
    (contDiffOn_rectangleEndCoord k) (fun p hp => rectangleEndCoord_fst_mem hp k)
    (fun p hp h' => by
      obtain ⟨hm, he, -⟩ := hP k _ (rectangleEndCoord_fst_mem hp k)
      simp only [hΘ₁, hΘT p hp _ hm (rectangleEndEquiv_iff.2
        ⟨k, by linarith, by rw [he]; simp only; linarith, by rw [he]⟩)])
  obtain ⟨hPs, hPu, hPk⟩ := mul_four_props hAs hA
  have hone : ∀ p ∈ rectangleStrip h, ∀ k, (rectangleEndCoord h k p).2 ≤ -b →
      A 0 p * A 1 p * A 2 p * A 3 p = A k p := fun p hp k hk =>
    hPk p k fun k' hne => hA1 k' p (by linarith [hsep p hp k k' hne.symm (by linarith)])
  refine ⟨fun q => Θ₁ q * (A 0 q.1 * A 1 q.1 * A 2 q.1 * A 3 q.1), b + 1, K, by linarith,
    hΘ₁s.clm_comp (hPs.comp contDiff_fst.contDiffOn fun q hq => hq.1), fun q hq => ?_,
    fun p hp p' hp' he v => ?_, hK, fun k p hp hk => ?_⟩
  · obtain ⟨hu, hi⟩ := hΘ₁I q hq
    obtain ⟨hAu, hAi⟩ := hPu _ hq.1
    refine ⟨hu.mul hAu, ?_⟩
    rw [mul_assoc, hAi.eq, ← mul_assoc, hi, mul_assoc]
  · obtain ⟨k, h1, h2, h3⟩ := rectangleEndEquiv_iff.1 he
    simp only [hΘ₁, hΘT p hp p' hp' (he.mono (by linarith)) v, hone p hp k (by linarith),
      hone p' hp' k (by linarith), hAT k p p' h1 h2 h3]
  · simp only [hone p hp k (by linarith), hAD k p hp hk]

/-- The weight at the height `c`: one below it on the left edge and zero above, constant near
every other height far from it, and the profile of the abscissa at `c` close to it. -/
def leftWeight (c a : ℝ) (η : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  η p * Real.smoothTransition (cornerCoordAt c p).1 +
    (1 - η p) * Real.smoothTransition ((c - p.2) / a + 2⁻¹)

/-- The properties of the weight for a cutoff of the ball of radius `2 a` at `(0, c)`. -/
theorem leftWeight_spec {c a : ℝ} (ha : 0 < a) {η : ℝ × ℝ → ℝ}
    (hη0 : ∀ p, η p ≠ 0 → dist p (0, c) ≤ 2 * a) (hη1 : ∀ p, dist p (0, c) ≤ a → η p = 1)
    (hηI : ∀ p, η p ∈ Icc (0 : ℝ) 1) :
    (∀ p, leftWeight c a η p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p : ℝ × ℝ, dist p (0, c) ≤ a →
        leftWeight c a η p = Real.smoothTransition (cornerCoordAt c p).1) ∧
      (∀ p : ℝ × ℝ, p.2 < c - 2 * a → leftWeight c a η p = 1) ∧
      (∀ p : ℝ × ℝ, c + 2 * a < p.2 → leftWeight c a η p = 0) ∧
      (∀ t < c, leftWeight c a η (0, t) = 1) ∧ ∀ t > c, leftWeight c a η (0, t) = 0 := by
  have hσm : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hout : ∀ p : ℝ × ℝ, 2 * a < |p.2 - c| → η p = 0 := fun p hp => by
    by_contra hc
    exact (abs_le_dist_puncture c p).2.not_gt ((hη0 p hc).trans_lt hp)
  have hup : ∀ t : ℝ, a / 2 ≤ c - t → Real.smoothTransition ((c - t) / a + 2⁻¹) = 1 :=
    fun t ht => Real.smoothTransition.one_of_one_le (by
      have : 1 / 2 ≤ (c - t) / a := by rw [le_div_iff₀ ha]; linarith
      linarith)
  have hdown : ∀ t : ℝ, a / 2 ≤ t - c → Real.smoothTransition ((c - t) / a + 2⁻¹) = 0 :=
    fun t ht => Real.smoothTransition.zero_of_nonpos (by
      have : (c - t) / a ≤ -(1 / 2) := by rw [div_le_iff₀ ha]; linarith
      linarith)
  have hnear : ∀ t : ℝ, |t - c| ≤ a → dist ((0, t) : ℝ × ℝ) (0, c) ≤ a := fun t ht => by
    simpa [Prod.dist_eq, Real.dist_eq, ha.le] using ht
  refine ⟨fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · obtain ⟨w0, w1⟩ := hηI p
    obtain ⟨x0, x1⟩ := hσm (cornerCoordAt c p).1
    obtain ⟨y0, y1⟩ := hσm ((c - p.2) / a + 2⁻¹)
    constructor <;> simp only [leftWeight] <;> nlinarith
  · simp [leftWeight, hη1 p hp]
  · simp [leftWeight, hout p (by rw [abs_of_nonpos] <;> linarith), hup p.2 (by linarith)]
  · simp [leftWeight, hout p (by rw [abs_of_nonneg] <;> linarith), hdown p.2 (by linarith)]
  · have e : (cornerCoordAt c (0, t)).1 = 1 := by
      simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
      exact cornerCoord_fst_lower (by linarith)
    by_cases h' : |t - c| ≤ a
    · simp [leftWeight, hη1 _ (hnear t h'), e]
    · rw [not_le, abs_of_neg (sub_neg.2 ht)] at h'
      simp [leftWeight, hup t (by linarith), e]
  · have e : (cornerCoordAt c (0, t)).1 = 0 := by
      simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
      exact cornerCoord_fst_upper (neg_lt_iff_pos_add'.1 (neg_lt_neg ht))
    by_cases h' : |t - c| ≤ a
    · simp [leftWeight, hη1 _ (hnear t h'), e]
    · rw [not_le, abs_of_pos (sub_pos.2 ht)] at h'
      simp [leftWeight, hdown t ((half_le_self ha.le).trans h'.le), e]

/-- The Euclidean size, above the height and at most twice the norm. -/
theorem euclidSize_spec (p : ℝ × ℝ) :
    |p.2| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ∧ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ 2 * ‖p‖ := by
  refine ⟨?_, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
    nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]

/-- **The correction at the four edges.** Let `Θ` carry `i` to `J`, and let the real vectors be
totally real for `J` on the edges at real `v`.  Then a frame with the same values at the zero
section has, on each edge, the same vectors sent to real vectors for all real `v`. -/
theorem exists_rectangle_edge_frame (hh : 0 < h) (hr : 0 ≤ r) {T : ℝ}
    {J Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    (hJ2 : ∀ q ∈ rectangleStrip h ×ˢ closedBall 0 r, J q * J q = -1)
    (hΘs : ContDiffOn ℝ ∞ Θ (rectangleStrip h ×ˢ closedBall 0 r))
    (hΘ : ∀ q ∈ rectangleStrip h ×ˢ closedBall 0 r, IsUnit (Θ q) ∧ Θ q * mulI d = J q * Θ q)
    (hΘT : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
      ∀ v, Θ (p, v) = Θ (p', v))
    (hedge : ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → IsUnit (edgeMap (J (p, v)))) :
    ∃ (Θ' : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T' : ℝ), T ≤ T' ∧
      ContDiffOn ℝ ∞ Θ' (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ q ∈ rectangleStrip h ×ˢ closedBall 0 r, IsUnit (Θ' q) ∧ Θ' q * mulI d = J q * Θ' q) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T' p p' →
        ∀ v, Θ' (p, v) = Θ' (p', v)) ∧
      (∀ p ∈ rectangleStrip h, Θ' (p, 0) = Θ (p, 0)) ∧
      ∀ p ∈ rectangleStrip h, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (v k).im = 0) → ∀ u,
          (∀ k, (Θ' (p, v) u k).im = 0) ↔ ∀ k, (Θ' (p, 0) u k).im = 0 := by
  obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := h) T
  set a := min (h / 16) (1 / 16) with ha
  have ha0 : 0 < a := lt_min (by linarith) (by norm_num)
  have hah : a ≤ h / 16 := min_le_left _ _
  have ha1 : a ≤ 1 / 16 := min_le_right _ _
  obtain ⟨R₀, hR₀, -, hsep, hclose⟩ :=
    exists_rectangleEndPoint hh (ε := min (δ / 6) a) (lt_min (by linarith) ha0)
  have hone := fun {P χ} => exists_edge_correction (P := P) (χ := χ) hr hJ2 hΘs hΘ hΘT hedge
  obtain ⟨η₀, hη₀s, hη₀0, hη₀1, hη₀I⟩ := exists_puncture_cut 0 (show 0 < 2 * a by linarith)
  obtain ⟨η₁, hη₁s, hη₁0, hη₁1, hη₁I⟩ := exists_puncture_cut h (show 0 < 2 * a by linarith)
  obtain ⟨w0I, w0near, w0low, w0high, w0l, w0u⟩ := leftWeight_spec ha0 hη₀0
    (fun p hp => hη₀1 p (by linarith)) hη₀I
  obtain ⟨w1I, w1near, w1low, w1high, w1l, w1u⟩ := leftWeight_spec ha0 hη₁0
    (fun p hp => hη₁1 p (by linarith)) hη₁I
  set σ := Real.smoothTransition with hσ
  have hσm : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set φ : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 ^ 2 + p.2 ^ 2) with hφ
  set κ : ℝ × ℝ → ℝ := fun p => σ (2 - 4 * p.1) with hκ
  set u₀ := leftWeight 0 a η₀ with hu₀
  set u₁ := leftWeight h a η₁ with hu₁
  set f₀ : ℝ × ℝ → ℝ := fun p => φ p with hf₀
  set f₁ : ℝ × ℝ → ℝ := fun p => φ (p + (0, -h)) with hf₁
  set ψ : ℝ × ℝ → ℝ := fun p => h * f₀ p / (f₀ p + f₁ p) with hψ
  have hφpos : ∀ p ∈ triangleStrip, 0 < φ p := fun p hp => by
    refine Real.sqrt_pos.2 ?_
    rcases eq_or_ne p.2 0 with e | e
    · have h1 : p.1 ≠ 0 := fun h1 => hp.2 (Prod.ext h1 e)
      positivity
    · positivity
  have hf₀pos : ∀ p ∈ rectangleStrip h, 0 < f₀ p := fun p hp =>
    hφpos _ (mem_triangleStrip_of_rectangleStrip hp).1
  have hf₁pos : ∀ p ∈ rectangleStrip h, 0 < f₁ p := fun p hp =>
    hφpos _ (mem_triangleStrip_of_rectangleStrip hp).2
  have hφs : ContDiffOn ℝ ∞ φ triangleStrip :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.sqrt fun p hp =>
      (Real.sqrt_pos.1 (hφpos p hp)).ne'
  have hf₀s : ContDiffOn ℝ ∞ f₀ (rectangleStrip h) :=
    hφs.mono fun p hp => (mem_triangleStrip_of_rectangleStrip hp).1
  have hf₁s : ContDiffOn ℝ ∞ f₁ (rectangleStrip h) :=
    hφs.comp (contDiff_id.add contDiff_const).contDiffOn
      fun p hp => (mem_triangleStrip_of_rectangleStrip hp).2
  have hψs : ContDiffOn ℝ ∞ ψ (rectangleStrip h) :=
    (contDiffOn_const.mul hf₀s).div (hf₀s.add hf₁s)
      fun p hp => (add_pos (hf₀pos p hp) (hf₁pos p hp)).ne'
  have hψI : ∀ p ∈ rectangleStrip h, 0 < ψ p ∧ ψ p < h := fun p hp => by
    have h0 := hf₀pos p hp
    have h1 := hf₁pos p hp
    refine ⟨div_pos (mul_pos hh h0) (add_pos h0 h1), ?_⟩
    rw [div_lt_iff₀ (add_pos h0 h1)]
    nlinarith
  have hline : ∀ {t : ℝ}, t ≠ 0 → t ≠ h → ((0, t) : ℝ × ℝ) ∈ rectangleStrip h := fun h0 h1 =>
    mem_rectangleStrip.2 ⟨left_mem_Icc.2 zero_le_one, fun _ => ⟨h0, h1⟩⟩
  have hone' : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ rectangleStrip h := fun t =>
    mem_rectangleStrip.2 ⟨right_mem_Icc.2 zero_le_one, fun e => absurd e one_ne_zero⟩
  have hσc : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f (rectangleStrip h) →
      ContDiffOn ℝ ∞ (fun p => σ (f p)) (rectangleStrip h) := fun hf =>
    Real.smoothTransition.contDiff.comp_contDiffOn hf
  have hus : ∀ {c : ℝ} {η : ℝ × ℝ → ℝ}, c = 0 ∨ c = h → ContDiff ℝ ∞ η →
      ContDiffOn ℝ ∞ (leftWeight c a η) (rectangleStrip h) := fun {c η} hc hη => by
    have hcc : ContDiffOn ℝ ∞ (cornerCoordAt c) (rectangleStrip h) := by
      rcases hc with rfl | rfl
      · exact contDiffOn_cornerCoord_rectangle.1.congr fun p _ => cornerCoordAt_zero p
      · exact contDiffOn_cornerCoord_rectangle.2
    exact (hη.contDiffOn.mul (hσc hcc.fst)).add ((contDiffOn_const.sub hη.contDiffOn).mul
      (hσc (((contDiff_const.sub contDiff_snd).div_const _).add contDiff_const).contDiffOn))
  have hκs : ContDiffOn ℝ ∞ κ (rectangleStrip h) :=
    hσc (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn
  have hκm : ∀ p, κ p ∈ Icc (0 : ℝ) 1 := fun p => hσm _
  have hmul : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x * y ∈ Icc (0 : ℝ) 1 :=
    fun hx hy => ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩
  have hsub : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → 1 - x ∈ Icc (0 : ℝ) 1 :=
    fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  obtain ⟨Ha, hHas, hHa, hHa0, hHae, hHaT⟩ := hone (P := fun p => (1, p.2))
    (χ := fun p => σ (4 * p.1 - 2)) (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun p _ => ⟨hone' _, Or.inr rfl⟩)
    (hσc ((contDiff_const.mul contDiff_fst).sub contDiff_const).contDiffOn) fun p _ => hσm _
  obtain ⟨Hb, hHbs, hHb, hHb0, hHbe, hHbT⟩ := hone (P := fun p => (0, -f₀ p))
    (χ := fun p => κ p * u₀ p) (contDiffOn_const.prodMk hf₀s.neg)
    (fun p hp => ⟨hline (by linarith [hf₀pos p hp]) (by linarith [hf₀pos p hp]), Or.inl rfl⟩)
    (hκs.mul (hus (Or.inl rfl) hη₀s)) fun p _ => hmul (hκm p) (w0I p)
  obtain ⟨Hc, hHcs, hHc, hHc0, hHce, hHcT⟩ := hone (P := fun p => (0, ψ p))
    (χ := fun p => κ p * ((1 - u₀ p) * u₁ p)) (contDiffOn_const.prodMk hψs)
    (fun p hp => ⟨hline (hψI p hp).1.ne' (hψI p hp).2.ne, Or.inl rfl⟩)
    (hκs.mul ((contDiffOn_const.sub (hus (Or.inl rfl) hη₀s)).mul (hus (Or.inr rfl) hη₁s)))
    fun p _ => hmul (hκm p) (hmul (hsub (w0I p)) (w1I p))
  obtain ⟨He, hHes, hHe, hHe0, hHee, hHeT⟩ := hone (P := fun p => (0, h + f₁ p))
    (χ := fun p => κ p * ((1 - u₀ p) * (1 - u₁ p)))
    (contDiffOn_const.prodMk (contDiffOn_const.add hf₁s))
    (fun p hp => ⟨hline (by linarith [hf₁pos p hp]) (by linarith [hf₁pos p hp]), Or.inl rfl⟩)
    (hκs.mul ((contDiffOn_const.sub (hus (Or.inl rfl) hη₀s)).mul
      (contDiffOn_const.sub (hus (Or.inr rfl) hη₁s))))
    fun p _ => hmul (hκm p) (hmul (hsub (w0I p)) (hsub (w1I p)))
  set T' := max T R₀ + 2 * h + 1 with hT'
  have hTT : T ≤ T' ∧ R₀ ≤ T' ∧ 2 * h + 1 ≤ T' := by
    have := le_max_left T R₀
    have := le_max_right T R₀
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have habs := fun p => (euclidSize_spec p).1
  have hnorm := fun p => (euclidSize_spec p).2
  -- the points on the left edge that are deep at a puncture
  have hdeep0 : ∀ {t : ℝ}, t ≠ 0 → t ≠ h → |t| < δ → (cornerCoord (0, t)).2 ≤ -T :=
    fun {t} h0 h1 ht => ((hdeep _ (hline h0 h1)).1 (by simpa [Prod.norm_def] using ht)).le
  have hdeep1 : ∀ {t : ℝ}, t ≠ 0 → t ≠ h → |t - h| < δ → (cornerCoordAt h (0, t)).2 ≤ -T :=
    fun {t} h0 h1 ht =>
      ((hdeep _ (hline h0 h1)).2 (by simpa [Prod.norm_def, ← sub_eq_add_neg] using ht)).le
  -- close to the punctures
  have hnear0 : ∀ p ∈ rectangleStrip h, (rectangleEndCoord h 1 p).2 ≤ -T' →
      σ (4 * p.1 - 2) = 0 ∧ κ p = 1 ∧ u₀ p = σ (cornerCoord p).1 ∧ u₁ p = 1 ∧
        f₀ p < δ ∧ ψ p < δ := fun p hp hk => by
    have hn := (hclose p hp).1 (by linarith)
    obtain ⟨hn1, hn2⟩ : ‖p‖ < δ / 6 ∧ ‖p‖ < a := lt_min_iff.1 hn
    have h1 : |p.1| ≤ ‖p‖ := norm_fst_le p
    have h2 : |p.2| ≤ ‖p‖ := norm_snd_le p
    rw [abs_le] at h1 h2
    refine ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), ?_, w1low p (by linarith), ?_, ?_⟩
    · rw [w0near p (by rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl, dist_zero_right]; linarith),
        cornerCoordAt_zero]
    · show φ p < δ
      linarith [hnorm p]
    · have h0 := hf₀pos p hp
      have hf1 : h / 2 ≤ f₁ p := by
        refine le_trans ?_ (habs _)
        rw [Prod.snd_add, abs_of_nonpos (by simp only; linarith)]
        simp only; linarith
      have hden : h / 2 ≤ f₀ p + f₁ p := by linarith
      show h * f₀ p / (f₀ p + f₁ p) < δ
      rw [div_lt_iff₀ (by linarith)]
      have : f₀ p < δ / 2 := by
        have := hnorm p
        show φ p < δ / 2
        linarith
      nlinarith
  have hnear1 : ∀ p ∈ rectangleStrip h, (rectangleEndCoord h 2 p).2 ≤ -T' →
      σ (4 * p.1 - 2) = 0 ∧ κ p = 1 ∧ u₀ p = 0 ∧ u₁ p = σ (cornerCoordAt h p).1 ∧
        f₁ p < δ ∧ h - ψ p < δ := fun p hp hk => by
    have hn := (hclose p hp).2 (by linarith)
    obtain ⟨hn1, hn2⟩ : ‖p + (0, -h)‖ < δ / 6 ∧ ‖p + (0, -h)‖ < a := lt_min_iff.1 hn
    have h1 : |p.1| ≤ ‖p + (0, -h)‖ := by
      have := norm_fst_le (p + (0, -h))
      change |p.1 + 0| ≤ _ at this
      rwa [add_zero] at this
    have h2 : |p.2 - h| ≤ ‖p + (0, -h)‖ := by
      have := norm_snd_le (p + (0, -h))
      change |p.2 + -h| ≤ _ at this
      rwa [← sub_eq_add_neg] at this
    rw [abs_le] at h1 h2
    refine ⟨Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), w0high p (by linarith), ?_, ?_, ?_⟩
    · rw [w1near p]
      rw [dist_eq_norm, show p - (0, h) = p + (0, -h) by ext <;> simp [sub_eq_add_neg]]
      linarith
    · show φ (p + (0, -h)) < δ
      linarith [hnorm (p + (0, -h))]
    · have h1' := hf₁pos p hp
      have hf0 : h / 2 ≤ f₀ p := by
        refine le_trans ?_ (habs _)
        rw [abs_of_nonneg (by linarith)]
        linarith
      have hden : h / 2 ≤ f₀ p + f₁ p := by linarith
      show h - h * f₀ p / (f₀ p + f₁ p) < δ
      rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ (by linarith)]
      have : f₁ p < δ / 2 := by
        have := hnorm (p + (0, -h))
        show φ (p + (0, -h)) < δ / 2
        linarith
      nlinarith
  -- the classes in the ends
  have hstat : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T' p p' → ∀ v,
      Ha (p, v) = Ha (p', v) ∧ Hb (p, v) = Hb (p', v) ∧ Hc (p, v) = Hc (p', v) ∧
        He (p, v) = He (p', v) := by
    intro p hp p' hp' he v
    rcases he with (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩
    · have key : ∀ z : ℝ × ℝ, T' ≤ z.2 → u₀ z = 0 ∧ u₁ z = 0 ∧ T ≤ h + f₁ z := fun z hz => by
        refine ⟨w0high z (by linarith), w1high z (by linarith), ?_⟩
        have := habs (z + (0, -h))
        rw [Prod.snd_add, abs_of_nonneg (by simp only; linarith)] at this
        simp only at this
        show T ≤ h + Real.sqrt ((z + (0, -h)).1 ^ 2 + (z.2 + -h) ^ 2)
        linarith
      obtain ⟨a0, a1, a2⟩ := key p h1
      obtain ⟨b0, b1, b2⟩ := key p' h2
      exact ⟨hHaT p hp p' hp' (Or.inr ⟨by simp only [h3],
          Or.inl (Or.inl ⟨by simp only; linarith, by simp only; linarith, rfl⟩)⟩) v,
        hHbT p hp p' hp' (Or.inl ⟨by simp [a0], by simp [b0]⟩) v,
        hHcT p hp p' hp' (Or.inl ⟨by simp [a1], by simp [b1]⟩) v,
        hHeT p hp p' hp' (Or.inr ⟨by simp only [hκ, a0, a1, b0, b1, h3],
          Or.inl (Or.inl ⟨a2, b2, rfl⟩)⟩) v⟩
    · have key : ∀ z : ℝ × ℝ, z.2 ≤ -T' → u₀ z = 1 ∧ -f₀ z ≤ -T := fun z hz => by
        refine ⟨w0low z (by linarith), ?_⟩
        have := habs z
        rw [abs_of_nonpos (by linarith)] at this
        show -φ z ≤ -T
        linarith
      obtain ⟨a0, a2⟩ := key p h1
      obtain ⟨b0, b2⟩ := key p' h2
      exact ⟨hHaT p hp p' hp' (Or.inr ⟨by simp only [h3],
          Or.inl (Or.inr (Or.inl ⟨by simp only; linarith, by simp only; linarith, rfl⟩))⟩) v,
        hHbT p hp p' hp' (Or.inr ⟨by simp only [hκ, a0, b0, h3],
          Or.inl (Or.inr (Or.inl ⟨a2, b2, rfl⟩))⟩) v,
        hHcT p hp p' hp' (Or.inl ⟨by simp [a0], by simp [b0]⟩) v,
        hHeT p hp p' hp' (Or.inl ⟨by simp [a0], by simp [b0]⟩) v⟩
    · obtain ⟨a1, k1, o1, i1, c1, d1⟩ := hnear0 p hp h1
      obtain ⟨a2, k2, o2, i2, c2, d2⟩ := hnear0 p' hp' h2
      have p1 := hf₀pos p hp
      have p2 := hf₀pos p' hp'
      obtain ⟨q1, q1'⟩ := hψI p hp
      obtain ⟨q2, q2'⟩ := hψI p' hp'
      refine ⟨hHaT p hp p' hp' (Or.inl ⟨a1, a2⟩) v,
        hHbT p hp p' hp' (Or.inr ⟨by simp only [k1, k2, o1, o2, h3],
          Or.inl (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))⟩) v,
        hHcT p hp p' hp' (Or.inr ⟨by simp only [k1, k2, o1, o2, i1, i2, h3],
          Or.inl (Or.inr (Or.inr ⟨?_, ?_, ?_⟩))⟩) v,
        hHeT p hp p' hp' (Or.inl ⟨by simp [i1], by simp [i2]⟩) v⟩
      · exact hdeep0 (by linarith) (by linarith) (by rwa [abs_neg, abs_of_pos p1])
      · exact hdeep0 (by linarith) (by linarith) (by rwa [abs_neg, abs_of_pos p2])
      · rw [cornerCoord_fst_lower (by linarith), cornerCoord_fst_lower (by linarith)]
      · exact hdeep0 q1.ne' q1'.ne (by rwa [abs_of_pos q1])
      · exact hdeep0 q2.ne' q2'.ne (by rwa [abs_of_pos q2])
      · rw [cornerCoord_fst_upper q1, cornerCoord_fst_upper q2]
    · obtain ⟨a1, k1, o1, i1, c1, d1⟩ := hnear1 p hp h1
      obtain ⟨a2, k2, o2, i2, c2, d2⟩ := hnear1 p' hp' h2
      have p1 := hf₁pos p hp
      have p2 := hf₁pos p' hp'
      obtain ⟨q1, q1'⟩ := hψI p hp
      obtain ⟨q2, q2'⟩ := hψI p' hp'
      refine ⟨hHaT p hp p' hp' (Or.inl ⟨a1, a2⟩) v,
        hHbT p hp p' hp' (Or.inl ⟨by simp [o1], by simp [o2]⟩) v,
        hHcT p hp p' hp' (Or.inr ⟨by simp only [k1, k2, o1, o2, i1, i2, h3],
          Or.inr ⟨?_, ?_, ?_⟩⟩) v,
        hHeT p hp p' hp' (Or.inr ⟨by simp only [k1, k2, o1, o2, i1, i2, h3],
          Or.inr ⟨?_, ?_, ?_⟩⟩) v⟩
      · exact hdeep1 q1.ne' q1'.ne (by rw [abs_of_neg (by linarith)]; linarith)
      · exact hdeep1 q2.ne' q2'.ne (by rw [abs_of_neg (by linarith)]; linarith)
      · simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
        rw [cornerCoord_fst_lower (by linarith), cornerCoord_fst_lower (by linarith)]
      · exact hdeep1 (by linarith) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
      · exact hdeep1 (by linarith) (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
      · simp only [cornerCoordAt, Prod.mk_add_mk, add_zero]
        rw [cornerCoord_fst_upper (by linarith), cornerCoord_fst_upper (by linarith)]
  refine ⟨fun q => Θ q * (Ha q * Hb q * Hc q * He q), T', hTT.1,
    hΘs.clm_comp (((hHas.clm_comp hHbs).clm_comp hHcs).clm_comp hHes), fun q hq => ?_,
    fun p hp p' hp' he v => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨ua, ca⟩ := hHa q hq
    obtain ⟨ub, cb⟩ := hHb q hq
    obtain ⟨uc, cc⟩ := hHc q hq
    obtain ⟨ue, ce⟩ := hHe q hq
    refine ⟨(hΘ q hq).1.mul (((ua.mul ub).mul uc).mul ue), ?_⟩
    rw [mul_assoc, (((ca.mul_left cb).mul_left cc).mul_left ce).eq, ← mul_assoc,
      (hΘ q hq).2, mul_assoc]
  · obtain ⟨e1, e2, e3, e4⟩ := hstat p hp p' hp' he v
    simp only [hΘT p hp p' hp' (he.mono hTT.1) v, e1, e2, e3, e4]
  · simp only [hHa0 p hp 0 (by simp), hHb0 p hp 0 (by simp), hHc0 p hp 0 (by simp),
      hHe0 p hp 0 (by simp), mul_one]
  · intro p hp hedge' v hv hvr u
    have hre : realPart d v = v := funext fun k => Complex.ext (by simp) (by simp [hvr k])
    have hkey : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, realPart d w = w →
        Θ (p, w) * (Ha (p, w) * Hb (p, w) * Hc (p, w) * He (p, w)) =
          edgeMap (J (p, w)) * Ring.inverse (Ring.inverse (Θ (p, 0)) *
            edgeMap (Θ (p, 0) * mulI d * Ring.inverse (Θ (p, 0)))) := by
      intro w hw hwr
      obtain ⟨s, t⟩ := p
      rcases hedge' with hs | hs <;> simp only at hs <;> subst hs
      · have ha' : Ha ((0, t), w) = 1 := hHa0 _ hp w (by
          simp only [hσ, Real.smoothTransition.zero_of_nonpos
            (show (4 : ℝ) * 0 - 2 ≤ 0 by norm_num), zero_smul])
        have hk : κ ((0, t) : ℝ × ℝ) = 1 := by
          simp only [hκ, hσ]
          exact Real.smoothTransition.one_of_one_le (by norm_num)
        obtain ⟨-, hne⟩ := mem_rectangleStrip.1 hp
        obtain ⟨ht0, hth⟩ := hne rfl
        have hf0t : f₀ ((0, t) : ℝ × ℝ) = |t| := by
          show Real.sqrt ((0 : ℝ) ^ 2 + t ^ 2) = |t|
          simp [Real.sqrt_sq_eq_abs]
        have hf1t : f₁ ((0, t) : ℝ × ℝ) = |t - h| := by
          show Real.sqrt (((0 : ℝ) + 0) ^ 2 + (t + -h) ^ 2) = |t - h|
          simp [Real.sqrt_sq_eq_abs, sub_eq_add_neg]
        rcases ht0.lt_or_gt with hneg | hpos
        · have ho : u₀ ((0, t) : ℝ × ℝ) = 1 := w0l t hneg
          rw [ha', one_mul, hHc0 _ hp w (by simp [ho]), mul_one, hHe0 _ hp w (by simp [ho]),
            mul_one]
          exact hHbe _ hp w hw (by simp [hf0t, abs_of_neg hneg]) (by simp [hk, ho]) hwr
        have ho : u₀ ((0, t) : ℝ × ℝ) = 0 := w0u t hpos
        rcases hth.lt_or_gt with hlt | hgt
        · have hi : u₁ ((0, t) : ℝ × ℝ) = 1 := w1l t hlt
          rw [ha', one_mul, hHb0 _ hp w (by simp [ho]), one_mul, hHe0 _ hp w (by simp [hi]),
            mul_one]
          refine hHce _ hp w hw ?_ (by simp [hk, ho, hi]) hwr
          simp only [hψ, hf0t, hf1t, abs_of_pos hpos, abs_of_neg (sub_neg.2 hlt)]
          rw [show t + -(t - h) = h by ring, mul_div_assoc, mul_div_cancel₀ _ hh.ne']
        · have hi : u₁ ((0, t) : ℝ × ℝ) = 0 := w1u t hgt
          rw [ha', one_mul, hHb0 _ hp w (by simp [ho]), one_mul, hHc0 _ hp w (by simp [hi]),
            one_mul]
          refine hHee _ hp w hw ?_ (by simp [hk, ho, hi]) hwr
          simp [hf1t, abs_of_pos (sub_pos.2 hgt)]
      · have hk : κ ((1, t) : ℝ × ℝ) = 0 := by
          simp only [hκ, hσ]
          exact Real.smoothTransition.zero_of_nonpos (by norm_num)
        rw [hHb0 _ hp w (by simp [hk]), hHc0 _ hp w (by simp [hk]), hHe0 _ hp w (by simp [hk]),
          mul_one, mul_one, mul_one]
        exact hHae _ hp w hw rfl (Real.smoothTransition.one_of_one_le (by norm_num)) hwr
    simp only []
    rw [hkey v hv hre, hkey 0 (mem_closedBall_self hr) (map_zero _)]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [edgeMap_real_iff (hedge p hp hedge' v hv hvr),
      edgeMap_real_iff (hedge p hp hedge' 0 (mem_closedBall_self hr) fun k => by simp)]

end FloerAnalysis
