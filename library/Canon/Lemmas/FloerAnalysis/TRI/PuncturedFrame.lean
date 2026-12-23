/-
Complex frames along a triangle, prescribed in the three ends and compatible with the three edges.
-/
import Canon.Lemmas.FloerAnalysis.TR.IndexBridge.Frame
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedIntertwiner

/-!
# Complex frames on the punctured strip

A smooth family of complex structures of `ℂ^d` on the punctured strip times a ball, dependent only
on the abscissa deep in the three ends, is the conjugate of `i` by a smooth frame.  The frame can
be prescribed in every end up to a constant complex linear factor, and can be corrected so that on
each of the three edges the vectors sent to real vectors do not depend on the real fibre point.

## Main results

* `FloerAnalysis.exists_punctured_frame`: the frame with prescribed ends.
* `FloerAnalysis.exists_punctured_edge_frame`: the correction at the three edges.
-/

open Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

open Gauge IndexBridge

variable {d : ℕ} {r R : ℝ}

/-- The real linear maps of `ℂ^d`. -/
abbrev RealLinearMaps (d : ℕ) : Type :=
  (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)

/-- The correction of a frame in one end, whose coordinate is `c`, with `P` the point of abscissa
`s` at height `-b` there: it carries the frame at the zero section to the path `D` up to a constant
map commuting with `i`, and is the identity before the height `-b`. -/
theorem exists_end_correction (hr : 0 ≤ r) {S : Set (ℝ × ℝ)}
    {J Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    (hΘs : ContDiffOn ℝ ∞ Θ (S ×ˢ closedBall 0 r))
    (hΘ : ∀ q ∈ S ×ˢ closedBall 0 r, IsUnit (Θ q) ∧ Θ q * mulI d = J q * Θ q)
    {b : ℝ} {P : ℝ → ℝ × ℝ} {D : ℝ → RealLinearMaps d} {c : ℝ × ℝ → ℝ × ℝ}
    (hPs : ContDiffOn ℝ ∞ P (Icc 0 1)) (hPm : ∀ s ∈ Icc (0 : ℝ) 1, P s ∈ S)
    (hDs : ContDiffOn ℝ ∞ D (Icc 0 1))
    (hDJ : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (D s) ∧ D s * mulI d = J (P s, 0) * D s)
    (hcs : ContDiffOn ℝ ∞ c S) (hcm : ∀ p ∈ S, (c p).1 ∈ Icc (0 : ℝ) 1)
    (hcP : ∀ p ∈ S, (c p).2 ≤ -b → Θ (p, 0) = Θ (P (c p).1, 0)) :
    ∃ (A : ℝ × ℝ → RealLinearMaps d) (K : RealLinearMaps d), (IsUnit K ∧ Commute K (mulI d)) ∧
      ContDiffOn ℝ ∞ A S ∧
      (∀ p ∈ S, IsUnit (A p) ∧ Commute (A p) (mulI d)) ∧
      (∀ p, -b ≤ (c p).2 → A p = 1) ∧
      (∀ p p', (c p).2 ≤ -(b + 1) → (c p').2 ≤ -(b + 1) → (c p).1 = (c p').1 → A p = A p') ∧
      ∀ p ∈ S, (c p).2 ≤ -(b + 1) → Θ (p, 0) * A p = D (c p).1 * K := by
  have hz : ∀ s ∈ Icc (0 : ℝ) 1,
      (P s, (0 : Fin d → ℂ)) ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r :=
    fun s hs => mk_mem_prod (hPm s hs) (mem_closedBall_self hr)
  obtain ⟨C, hC⟩ : ∃ C : ℝ → RealLinearMaps d, ∀ s, C s =
      Ring.inverse (Θ (P s, 0)) * D s := ⟨_, fun _ => rfl⟩
  have hCI : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (C s) ∧ Commute (C s) (mulI d) := fun s hs => by
    obtain ⟨hu, hi⟩ := hΘ _ (hz s hs)
    rw [hC]
    exact ⟨hu.ringInverse.mul (hDJ s hs).1, commute_ringInverse_mul hu hi (hDJ s hs).2⟩
  have hCs : ContDiffOn ℝ ∞ C (Icc 0 1) := by
    refine ContDiffOn.congr ?_ fun s _ => hC s
    exact (contDiffOn_ringInverse (hΘs.comp (hPs.prodMk contDiffOn_const) hz)
      fun s hs => (hΘ _ (hz s hs)).1).clm_comp hDs
  obtain ⟨K, hK⟩ : ∃ K : RealLinearMaps d, K = Ring.inverse (C 0) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ × ℝ → ℝ, ∀ p, l p = (c p).1 * Real.smoothTransition (-(c p).2 - b) :=
    ⟨_, fun _ => rfl⟩
  have hls : ContDiffOn ℝ ∞ l S :=
    (hcs.fst.mul (Real.smoothTransition.contDiff.comp_contDiffOn
      (hcs.snd.neg.sub contDiffOn_const))).congr fun p _ => hl p
  have hlm : ∀ p ∈ S, l p ∈ Icc (0 : ℝ) 1 := fun p hp => by
    rw [hl]
    exact ⟨mul_nonneg (hcm p hp).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hcm p hp).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  obtain ⟨hu0, hi0⟩ := hCI 0 (left_mem_Icc.2 zero_le_one)
  have hKI : Commute K (mulI d) := by
    rw [hK]
    exact (mul_ringInverse_of_intertwines hu0 hi0.eq).symm
  have hKu : IsUnit K := by
    rw [hK]
    exact hu0.ringInverse
  refine ⟨fun p => C (l p) * K, K, ⟨hKu, hKI⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hCs.comp hls hlm).clm_comp contDiffOn_const
  · intro p hp
    exact ⟨(hCI _ (hlm p hp)).1.mul hKu, (hCI _ (hlm p hp)).2.mul_left hKI⟩
  · intro p h
    have e : l p = 0 := by
      rw [hl, Real.smoothTransition.zero_of_nonpos (show -(c p).2 - b ≤ 0 by linarith), mul_zero]
    simp only [e, hK]
    exact Ring.mul_inverse_cancel _ hu0
  · intro p p' h h' he
    simp only [hl, he, Real.smoothTransition.one_of_one_le (show 1 ≤ -(c p).2 - b by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -(c p').2 - b by linarith)]
  · intro p hp h
    have e : l p = (c p).1 := by
      rw [hl, Real.smoothTransition.one_of_one_le (show 1 ≤ -(c p).2 - b by linarith), mul_one]
    simp only [e, hC (c p).1, hcP p hp (by linarith), ← mul_assoc,
      Ring.mul_inverse_cancel _ (hΘ _ (hz _ (hcm p hp))).1, one_mul]

/-- **The frame with prescribed ends.** For a family of complex structures that depends only on
the abscissa beyond `R` and paths `Dv`, `Dx`, `Dy` carrying `i` to it at the zero section deep in
the three ends, a smooth frame that carries `i` to the family, depends only on the abscissa beyond
some `T` and equals there, at the zero section, the paths times constant maps commuting with
`i`. -/
theorem exists_punctured_frame (hr : 0 ≤ r) {J : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    (hJ : ContDiffOn ℝ ∞ J (triangleStrip ×ˢ closedBall 0 r))
    (hJ2 : ∀ q ∈ triangleStrip ×ˢ closedBall 0 r, J q * J q = -1)
    (hJR : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv R p p' →
      ∀ v ∈ closedBall (0 : Fin d → ℂ) r, J (p, v) = J (p', v))
    {Dv Dx Dy : ℝ → RealLinearMaps d} (hDv : ContDiffOn ℝ ∞ Dv (Icc 0 1))
    (hDx : ContDiffOn ℝ ∞ Dx (Icc 0 1))
    (hDy : ContDiffOn ℝ ∞ Dy (Icc 0 1))
    (hDvJ : ∀ p ∈ triangleStrip, R ≤ p.2 →
      IsUnit (Dv p.1) ∧ Dv p.1 * mulI d = J (p, 0) * Dv p.1)
    (hDxJ : ∀ p ∈ triangleStrip, p.2 ≤ -R →
      IsUnit (Dx p.1) ∧ Dx p.1 * mulI d = J (p, 0) * Dx p.1)
    (hDyJ : ∀ p ∈ triangleStrip, (cornerCoord p).2 ≤ -R →
      IsUnit (Dy (cornerCoord p).1) ∧
        Dy (cornerCoord p).1 * mulI d = J (p, 0) * Dy (cornerCoord p).1) :
    ∃ (Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (Kv Kx Ky : RealLinearMaps d),
      R ≤ T ∧ 1 ≤ T ∧
      ContDiffOn ℝ ∞ Θ (triangleStrip ×ˢ closedBall 0 r) ∧
      (∀ q ∈ triangleStrip ×ˢ closedBall 0 r, IsUnit (Θ q) ∧ Θ q * mulI d = J q * Θ q) ∧
      (∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' →
        ∀ v, Θ (p, v) = Θ (p', v)) ∧
      (IsUnit Kv ∧ Commute Kv (mulI d)) ∧ (IsUnit Kx ∧ Commute Kx (mulI d)) ∧
      (IsUnit Ky ∧ Commute Ky (mulI d)) ∧
      ∀ p ∈ triangleStrip, (T ≤ p.2 → Θ (p, 0) = Dv p.1 * Kv) ∧
        (p.2 ≤ -T → Θ (p, 0) = Dx p.1 * Kx) ∧
        ((cornerCoord p).2 ≤ -T → Θ (p, 0) = Dy (cornerCoord p).1 * Ky) := by
  obtain ⟨Θ₀, T₀, hT₀, hΘs, hΘ, hΘT⟩ := exists_punctured_intertwiner hJ hJ2 hJR
  obtain ⟨R₁, -, hsmall⟩ := exists_corner_small (ε := 1 / 4) (by norm_num)
  set b := max T₀ (max (R₁ + 1) 1) with hb
  have hbT : T₀ ≤ b := le_max_left _ _
  have hb₁ : R₁ + 1 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb0 : 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hnear : ∀ p ∈ triangleStrip, (cornerCoord p).2 ≤ -b → |p.2| < 1 / 4 := fun p hp h => by
    have h' : |p.2| ≤ ‖p‖ := norm_snd_le p
    linarith [hsmall p hp (by linarith)]
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hr
  have hfar : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → 1 ≤ |t| →
      ((s, t) : ℝ × ℝ) ∈ triangleStrip := fun {s t} hs ht => ⟨⟨hs, trivial⟩, fun h => by
    rw [mem_singleton_iff, Prod.mk_eq_zero] at h
    rw [h.2, abs_zero] at ht
    linarith⟩
  have hbabs : 1 ≤ |b| := by rw [abs_of_pos (by linarith)]; exact hb0
  have hbabs' : 1 ≤ |(-b)| := by rwa [abs_neg]
  -- the constant that carries `i` to the first value
  have hq₀ : (((0, b) : ℝ × ℝ), (0 : Fin d → ℂ)) ∈ triangleStrip ×ˢ closedBall 0 r :=
    ⟨hfar (by simp) hbabs, h0⟩
  obtain ⟨hu₀, hi₀⟩ := hΘ _ hq₀
  obtain ⟨hd₀, hdi₀⟩ := hDvJ _ hq₀.1 (by show R ≤ b; linarith)
  set C₀ := Ring.inverse (Θ₀ ((0, b), 0)) * Dv 0 with hC₀
  have hC₀u : IsUnit C₀ := hu₀.ringInverse.mul hd₀
  have hC₀I : C₀ * mulI d = J ((1, 0), 0) * C₀ := by
    rw [hC₀, mul_assoc, hdi₀, ← mul_assoc, ← mul_ringInverse_of_intertwines hu₀ hi₀, mul_assoc]
  set Θ₁ := fun q => Θ₀ q * C₀ with hΘ₁
  have hΘ₁I : ∀ q ∈ triangleStrip ×ˢ closedBall 0 r,
      IsUnit (Θ₁ q) ∧ Θ₁ q * mulI d = J q * Θ₁ q := fun q hq =>
    ⟨(hΘ q hq).1.mul hC₀u, by
      rw [hΘ₁]; simp only; rw [mul_assoc, hC₀I, ← mul_assoc, (hΘ q hq).2, mul_assoc]⟩
  have hΘ₁s : ContDiffOn ℝ ∞ Θ₁ (triangleStrip ×ˢ closedBall 0 r) := hΘs.clm_comp contDiffOn_const
  have hΘ₁T : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T₀ p p' →
      Θ₁ (p, 0) = Θ₁ (p', 0) := fun p hp p' hp' he => by
    simp only [hΘ₁, hΘT p hp p' hp' he]
  obtain ⟨Av, Kv, hKv, hAvs, hAv, hAv1, hAvT, hAvD⟩ := exists_end_correction hr hΘ₁s hΘ₁I
    (b := b) (P := fun s => (s, b)) (D := Dv) (c := fun p => (p.1, -p.2))
    (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s hs => hfar hs hbabs) hDv (fun s hs => hDvJ _ (hfar hs hbabs) (by show R ≤ b; linarith))
    (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn (fun p hp => hp.1.1)
    (fun p hp h => hΘ₁T p hp _ (hfar hp.1.1 hbabs)
      (Or.inl ⟨by simp only at h; linarith, by simp only; linarith, rfl⟩))
  obtain ⟨Ax, Kx, hKx, hAxs, hAx, hAx1, hAxT, hAxD⟩ := exists_end_correction hr hΘ₁s hΘ₁I
    (b := b) (P := fun s => (s, -b)) (D := Dx) (c := fun p => p)
    (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun s hs => hfar hs hbabs') hDx
    (fun s hs => hDxJ _ (hfar hs hbabs') (by show -b ≤ -R; linarith))
    contDiff_id.contDiffOn (fun p hp => hp.1.1)
    (fun p hp h => hΘ₁T p hp _ (hfar hp.1.1 hbabs')
      (Or.inr (Or.inl ⟨by linarith, by simp only; linarith, rfl⟩)))
  have hcP : ∀ s ∈ Icc (0 : ℝ) 1, holoMap (cornerInv 0) (s, -b) ∈ triangleStrip ∧
      cornerCoord (holoMap (cornerInv 0) (s, -b)) = (s, -b) ∧
      ContDiffAt ℝ ∞ (holoMap (cornerInv 0)) (s, -b) :=
    fun s hs => cornerInv_point hs (by simp only; linarith)
  obtain ⟨Ay, Ky, hKy, hAys, hAy, hAy1, hAyT, hAyD⟩ :=
    exists_end_correction hr hΘ₁s hΘ₁I
    (b := b) (P := fun s => holoMap (cornerInv 0) (s, -b)) (D := Dy) (c := cornerCoord)
    (fun s hs => (ContDiffAt.comp (g := holoMap (cornerInv 0)) (f := fun s : ℝ => (s, -b)) s
      (hcP s hs).2.2 (contDiffAt_id.prodMk contDiffAt_const)).contDiffWithinAt)
    (fun s hs => (hcP s hs).1) hDy
    (fun s hs => by
      have h := hDyJ _ (hcP s hs).1 (by rw [(hcP s hs).2.1]; show -b ≤ -R; linarith)
      rwa [(hcP s hs).2.1] at h)
    contDiffOn_cornerCoord (fun p hp => cornerCoord_fst_mem hp)
    (fun p hp h => by
      obtain ⟨hm, he, -⟩ := hcP _ (cornerCoord_fst_mem hp)
      exact hΘ₁T p hp _ hm
        (Or.inr (Or.inr ⟨by linarith, by rw [he]; simp only; linarith, by rw [he]⟩)))
  have hT : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv (b + 1) p p' →
      Av p * (Ax p * Ay p) = Av p' * (Ax p' * Ay p') := by
    intro p hp p' hp' he
    rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have key : ∀ z ∈ triangleStrip, b + 1 ≤ z.2 → Ax z = 1 ∧ Ay z = 1 := fun z hz h => by
        refine ⟨hAx1 z (by linarith), hAy1 z (not_lt.1 fun hc => ?_)⟩
        linarith [hnear z hz hc.le, le_abs_self z.2]
      rw [(key p hp h1).1, (key p hp h1).2, (key p' hp' h2).1, (key p' hp' h2).2,
        hAvT p p' (by simp only; linarith) (by simp only; linarith) h3]
    · have key : ∀ z ∈ triangleStrip, z.2 ≤ -(b + 1) → Av z = 1 ∧ Ay z = 1 := fun z hz h => by
        refine ⟨hAv1 z (by simp only; linarith), hAy1 z (not_lt.1 fun hc => ?_)⟩
        linarith [hnear z hz hc.le, neg_abs_le z.2]
      rw [(key p hp h1).1, (key p hp h1).2, (key p' hp' h2).1, (key p' hp' h2).2,
        hAxT p p' h1 h2 h3]
    · have key : ∀ z ∈ triangleStrip, (cornerCoord z).2 ≤ -(b + 1) → Av z = 1 ∧ Ax z = 1 :=
        fun z hz h => by
        have := hnear z hz (by linarith)
        rw [abs_lt] at this
        exact ⟨hAv1 z (by simp only; linarith), hAx1 z (by linarith)⟩
      rw [(key p hp h1).1, (key p hp h1).2, (key p' hp' h2).1, (key p' hp' h2).2,
        hAyT p p' h1 h2 h3]
  refine ⟨fun q => Θ₁ q * (Av q.1 * (Ax q.1 * Ay q.1)), b + 1, Kv, Kx, Ky, by linarith,
    by linarith, ?_, fun q hq => ?_, fun p hp p' hp' he v => ?_, hKv, hKx, hKy,
    fun p hp => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
  · exact (hΘs.clm_comp contDiffOn_const).clm_comp
      ((hAvs.comp contDiff_fst.contDiffOn fun q hq => hq.1).clm_comp
        ((hAxs.comp contDiff_fst.contDiffOn fun q hq => hq.1).clm_comp
          (hAys.comp contDiff_fst.contDiffOn fun q hq => hq.1)))
  · obtain ⟨hu, hi⟩ := hΘ₁I q hq
    obtain ⟨hvu, hvi⟩ := hAv _ hq.1
    obtain ⟨hxu, hxi⟩ := hAx _ hq.1
    obtain ⟨hyu, hyi⟩ := hAy _ hq.1
    refine ⟨hu.mul (hvu.mul (hxu.mul hyu)), ?_⟩
    rw [mul_assoc, (hvi.mul_left (hxi.mul_left hyi)).eq, ← mul_assoc, hi, mul_assoc]
  · simp only [hΘ₁, hΘT p hp p' hp' (he.mono (by linarith)) v, hT p hp p' hp' he]
  · have hy : Ay p = 1 := hAy1 p (not_lt.1 fun hc => by
      linarith [hnear p hp hc.le, le_abs_self p.2])
    simp only [hAx1 p (by linarith), hy, mul_one, hAvD p hp (by simp only; linarith)]
  · have hy : Ay p = 1 := hAy1 p (not_lt.1 fun hc => by
      linarith [hnear p hp hc.le, neg_abs_le p.2])
    simp only [hAv1 p (by simp only; linarith), hy, mul_one, one_mul, hAxD p hp (by linarith)]
  · have := hnear p hp (by linarith)
    rw [abs_lt] at this
    simp only [hAv1 p (by simp only; linarith), hAx1 p (by linarith), one_mul,
      hAyD p hp h]

/-- The correction at one edge, to which `P` moves the points, cut off by `χ`. -/
theorem exists_edge_correction (hr : 0 ≤ r) {S : Set (ℝ × ℝ)} {E : ℝ × ℝ → ℝ × ℝ → Prop}
    {J Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    (hJ2 : ∀ q ∈ S ×ˢ closedBall 0 r, J q * J q = -1)
    (hΘs : ContDiffOn ℝ ∞ Θ (S ×ˢ closedBall 0 r))
    (hΘ : ∀ q ∈ S ×ˢ closedBall 0 r, IsUnit (Θ q) ∧ Θ q * mulI d = J q * Θ q)
    (hΘT : ∀ p ∈ S, ∀ p' ∈ S, E p p' →
      ∀ v, Θ (p, v) = Θ (p', v))
    (hedge : ∀ p ∈ S, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → IsUnit (edgeMap (J (p, v))))
    {P : ℝ × ℝ → ℝ × ℝ} {χ : ℝ × ℝ → ℝ} (hPs : ContDiffOn ℝ ∞ P S)
    (hPm : ∀ p ∈ S, P p ∈ S ∧ ((P p).1 = 0 ∨ (P p).1 = 1))
    (hχs : ContDiffOn ℝ ∞ χ S) (hχm : ∀ p ∈ S, χ p ∈ Icc (0 : ℝ) 1) :
    ∃ H : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d,
      ContDiffOn ℝ ∞ H (S ×ˢ closedBall 0 r) ∧
      (∀ q ∈ S ×ˢ closedBall 0 r, IsUnit (H q) ∧ Commute (H q) (mulI d)) ∧
      (∀ p ∈ S, ∀ v, χ p • realPart d v = 0 → H (p, v) = 1) ∧
      (∀ p ∈ S, ∀ v ∈ closedBall (0 : Fin d → ℂ) r, P p = p → χ p = 1 →
        realPart d v = v → Θ (p, v) * H (p, v) = edgeMap (J (p, v)) *
          Ring.inverse (Ring.inverse (Θ (p, 0)) *
            edgeMap (Θ (p, 0) * mulI d * Ring.inverse (Θ (p, 0))))) ∧
      ∀ p ∈ S, ∀ p' ∈ S,
        (χ p = 0 ∧ χ p' = 0 ∨ χ p = χ p' ∧ E (P p) (P p')) →
          ∀ v, H (p, v) = H (p', v) := by
  obtain ⟨M, hM⟩ : ∃ M : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d,
      ∀ q, M q = Ring.inverse (Θ q) * edgeMap (Θ q * mulI d * Ring.inverse (Θ q)) :=
    ⟨_, fun _ => rfl⟩
  have hMeq : ∀ q ∈ S ×ˢ closedBall 0 r,
      Θ q * mulI d * Ring.inverse (Θ q) = J q ∧ Θ q * M q = edgeMap (J q) := fun q hq => by
    have h : Θ q * mulI d * Ring.inverse (Θ q) = J q := by
      rw [(hΘ q hq).2, mul_assoc, Ring.mul_inverse_cancel _ (hΘ q hq).1, mul_one]
    exact ⟨h, by simp only [hM, h, ← mul_assoc, Ring.mul_inverse_cancel _ (hΘ q hq).1, one_mul]⟩
  have hMI : ∀ q ∈ S ×ˢ closedBall 0 r, Commute (M q) (mulI d) := fun q hq => by
    have he : edgeMap (J q) * mulI d = J q * edgeMap (J q) :=
      ContinuousLinearMap.ext fun v => edgeMap_I (fun v =>
        congrArg (fun L : RealLinearMaps d => L v) (hJ2 q hq)) v
    rw [hM q, (hMeq q hq).1]
    exact commute_ringInverse_mul (hΘ q hq).1 (hΘ q hq).2 he
  have hMs : ContDiffOn ℝ ∞ M (S ×ˢ closedBall 0 r) := by
    have hinv := contDiffOn_ringInverse hΘs fun q hq => (hΘ q hq).1
    refine ContDiffOn.congr ?_ fun q _ => hM q
    exact hinv.clm_comp (contDiffOn_const.add
      (((hΘs.clm_comp contDiffOn_const).clm_comp hinv).clm_comp contDiffOn_const))
  have hMT : ∀ p ∈ S, ∀ p' ∈ S, E p p' →
      ∀ v, M (p, v) = M (p', v) := fun p hp p' hp' he v => by
    simp only [hM, hΘT p hp p' hp' he v]
  have hv : ∀ q ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r,
      (P q.1, χ q.1 • realPart d q.2) ∈ S ×ˢ closedBall (0 : Fin d → ℂ) r ∧
        ∀ k, ((χ q.1 • realPart d q.2) k).im = 0 := fun q hq => by
    refine ⟨mk_mem_prod (hPm _ hq.1).1 ?_, fun k => by simp⟩
    have h2 := hq.2
    rw [mem_closedBall_zero_iff] at h2 ⊢
    refine le_trans ?_ h2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχm _ hq.1).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχm _ hq.1).2).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_)
    simp only [realPart_apply, Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm q.2 k)
  have hz : ∀ p ∈ S, (P p, (0 : Fin d → ℂ)) ∈ S ×ˢ closedBall 0 r :=
    fun p hp => mk_mem_prod (hPm p hp).1 (mem_closedBall_self hr)
  have hMu : ∀ p ∈ S, ∀ w, (P p, w) ∈ S ×ˢ closedBall 0 r →
      (∀ k, (w k).im = 0) → IsUnit (M (P p, w)) := fun p hp w hw hwr => by
    rw [hM (P p, w), (hMeq _ hw).1]
    exact (hΘ _ hw).1.ringInverse.mul (hedge _ hw.1 (hPm p hp).2 w hw.2 hwr)
  have hzu : ∀ p ∈ S, IsUnit (M (P p, 0)) := fun p hp =>
    hMu p hp 0 (hz p hp) fun k => by simp
  refine ⟨fun q => M (P q.1, χ q.1 • realPart d q.2) * Ring.inverse (M (P q.1, 0)), ?_,
    fun q hq => ?_, fun p hp v h => ?_, fun p hp v hv' hP h1 hre => ?_,
    fun p hp p' hp' h v => ?_⟩
  · have hP1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) => P q.1)
        (S ×ˢ closedBall 0 r) := hPs.comp contDiff_fst.contDiffOn fun q hq => hq.1
    refine ContDiffOn.clm_comp (hMs.comp (hP1.prodMk ((hχs.comp contDiff_fst.contDiffOn
      fun q hq => hq.1).smul ((realPart d).contDiff.comp contDiff_snd).contDiffOn))
      fun q hq => (hv q hq).1) ?_
    exact contDiffOn_ringInverse (hMs.comp (hP1.prodMk contDiffOn_const) fun q hq => hz _ hq.1)
      fun q hq => hzu _ hq.1
  · refine ⟨(hMu _ hq.1 _ (hv q hq).1 (hv q hq).2).mul (hzu _ hq.1).ringInverse,
      (hMI _ (hv q hq).1).mul_left ?_⟩
    exact (mul_ringInverse_of_intertwines (hzu _ hq.1) (hMI _ (hz _ hq.1)).eq).symm
  · simp only [h]
    exact Ring.mul_inverse_cancel _ (hzu p hp)
  · simp only [hP, h1, one_smul, hre, ← mul_assoc, (hMeq (p, v) (mk_mem_prod hp hv')).2,
      ← hM (p, 0)]
  · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, zero_smul, Ring.mul_inverse_cancel _ (hzu p hp),
        Ring.mul_inverse_cancel _ (hzu p' hp')]
    · simp only [h1, hMT _ (hPm p hp).1 _ (hPm p' hp').1 h2]

/-- **The correction at the three edges.** Let `Θ` carry `i` to `J`, and let the real vectors be
totally real for `J` on the edges at real `v`.  Then a frame with the same values at the zero
section has, on each edge, the same vectors sent to real vectors for all real `v`. -/
theorem exists_punctured_edge_frame (hr : 0 ≤ r) {T : ℝ}
    {J Θ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d}
    (hJ2 : ∀ q ∈ triangleStrip ×ˢ closedBall 0 r, J q * J q = -1)
    (hΘs : ContDiffOn ℝ ∞ Θ (triangleStrip ×ˢ closedBall 0 r))
    (hΘ : ∀ q ∈ triangleStrip ×ˢ closedBall 0 r, IsUnit (Θ q) ∧ Θ q * mulI d = J q * Θ q)
    (hΘT : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T p p' →
      ∀ v, Θ (p, v) = Θ (p', v))
    (hedge : ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      (∀ k, (v k).im = 0) → IsUnit (edgeMap (J (p, v)))) :
    ∃ (Θ' : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T' : ℝ), T ≤ T' ∧
      ContDiffOn ℝ ∞ Θ' (triangleStrip ×ˢ closedBall 0 r) ∧
      (∀ q ∈ triangleStrip ×ˢ closedBall 0 r, IsUnit (Θ' q) ∧ Θ' q * mulI d = J q * Θ' q) ∧
      (∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv T' p p' →
        ∀ v, Θ' (p, v) = Θ' (p', v)) ∧
      (∀ p ∈ triangleStrip, Θ' (p, 0) = Θ (p, 0)) ∧
      ∀ p ∈ triangleStrip, p.1 = 0 ∨ p.1 = 1 → ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
        (∀ k, (v k).im = 0) → ∀ u,
          (∀ k, (Θ' (p, v) u k).im = 0) ↔ ∀ k, (Θ' (p, 0) u k).im = 0 := by
  obtain ⟨δ, hδ, hdeep⟩ := exists_corner_deep T
  obtain ⟨R₁, -, hsmall⟩ := exists_corner_small (ε := min δ 1 / 4) (by positivity)
  set b := max T (max (R₁ + 1) 1) with hb
  have hbT : T ≤ b := le_max_left _ _
  have hb₁ : R₁ + 1 ≤ b := (le_max_left _ _).trans (le_max_right _ _)
  have hb0 : 1 ≤ b := (le_max_right _ _).trans (le_max_right _ _)
  have hone := fun {P χ} => exists_edge_correction (P := P) (χ := χ) hr hJ2 hΘs hΘ hΘT hedge
  -- the projections and the cutoffs
  set φ : ℝ × ℝ → ℝ := fun p => Real.sqrt (p.1 ^ 2 + p.2 ^ 2) with hφ
  have hφ0 : ∀ p ∈ triangleStrip, 0 < p.1 ^ 2 + p.2 ^ 2 := fun p hp => by
    rcases eq_or_ne p.2 0 with h | h
    · have h1 : p.1 ≠ 0 := fun h1 => hp.2 (Prod.ext h1 h)
      positivity
    · positivity
  have hφs : ContDiffOn ℝ ∞ φ triangleStrip :=
    ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn.sqrt fun p hp => (hφ0 p hp).ne'
  have hφpos : ∀ p ∈ triangleStrip, 0 < φ p := fun p hp => Real.sqrt_pos.2 (hφ0 p hp)
  have hφge : ∀ p : ℝ × ℝ, |p.2| ≤ φ p := fun p => by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hline : ∀ {t : ℝ}, t ≠ 0 → ((0, t) : ℝ × ℝ) ∈ triangleStrip := fun {t} ht =>
    ⟨⟨left_mem_Icc.2 zero_le_one, trivial⟩, fun h => ht (by simpa using h)⟩
  have hone' : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ triangleStrip := fun t =>
    ⟨⟨right_mem_Icc.2 zero_le_one, trivial⟩, fun h => by simp at h⟩
  set σ := Real.smoothTransition with hσ
  have hσm : ∀ x, σ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set lv : ℝ × ℝ → ℝ := fun p => σ (p.2 - b) with hlv
  set lx : ℝ × ℝ → ℝ := fun p => σ (-p.2 - b) with hlx
  set w₀ : ℝ × ℝ → ℝ := fun p => (1 - lx p - lv p) * σ (cornerCoord p).1 + lx p with hw₀
  set κ : ℝ × ℝ → ℝ := fun p => σ (2 - 4 * p.1) with hκ
  have hw₀m : ∀ p, w₀ p ∈ Icc (0 : ℝ) 1 := fun p => by
    have h1 := hσm (cornerCoord p).1
    have h2 := hσm (p.2 - b)
    have h3 := hσm (-p.2 - b)
    rcases le_total p.2 0 with h | h
    · have e : lv p = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [hw₀, e]
      constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
    · have e : lx p = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      simp only [hw₀, e]
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have hσc : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f triangleStrip →
      ContDiffOn ℝ ∞ (fun p => σ (f p)) triangleStrip := fun hf =>
    Real.smoothTransition.contDiff.comp_contDiffOn hf
  have hlvs : ContDiffOn ℝ ∞ lv triangleStrip :=
    hσc (contDiff_snd.sub contDiff_const).contDiffOn
  have hlxs : ContDiffOn ℝ ∞ lx triangleStrip :=
    hσc (contDiff_snd.neg.sub contDiff_const).contDiffOn
  have hw₀s : ContDiffOn ℝ ∞ w₀ triangleStrip :=
    (((contDiffOn_const.sub hlxs).sub hlvs).mul (hσc contDiffOn_cornerCoord.fst)).add hlxs
  have hκs : ContDiffOn ℝ ∞ κ triangleStrip :=
    hσc (contDiff_const.sub (contDiff_const.mul contDiff_fst)).contDiffOn
  obtain ⟨Ha, hHas, hHa, hHa0, hHae, hHaT⟩ := hone (P := fun p => (1, p.2))
    (χ := fun p => σ (4 * p.1 - 2)) (contDiff_const.prodMk contDiff_snd).contDiffOn
    (fun p _ => ⟨hone' _, Or.inr rfl⟩)
    (hσc ((contDiff_const.mul contDiff_fst).sub contDiff_const).contDiffOn) fun p _ => hσm _
  obtain ⟨Hb, hHbs, hHb, hHb0, hHbe, hHbT⟩ := hone (P := fun p => (0, -φ p))
    (χ := fun p => κ p * w₀ p)
    (contDiffOn_const.prodMk hφs.neg)
    (fun p hp => ⟨hline (by linarith [hφpos p hp]), Or.inl rfl⟩) (hκs.mul hw₀s)
    fun p _ => ⟨mul_nonneg (hσm _).1 (hw₀m p).1, mul_le_one₀ (hσm _).2 (hw₀m p).1 (hw₀m p).2⟩
  obtain ⟨Hc, hHcs, hHc, hHc0, hHce, hHcT⟩ := hone (P := fun p => (0, φ p))
    (χ := fun p => κ p * (1 - w₀ p)) (contDiffOn_const.prodMk hφs)
    (fun p hp => ⟨hline (hφpos p hp).ne', Or.inl rfl⟩) (hκs.mul (contDiffOn_const.sub hw₀s))
    fun p _ => ⟨mul_nonneg (hσm _).1 (by linarith [(hw₀m p).2]),
      mul_le_one₀ (hσm _).2 (by linarith [(hw₀m p).2]) (by linarith [(hw₀m p).1])⟩
  -- close to the puncture
  have hnear : ∀ p ∈ triangleStrip, (cornerCoord p).2 ≤ -(b + 1) →
      |p.1| < 1 / 4 ∧ |p.2| < 1 / 4 ∧ φ p < δ := fun p hp h => by
    have h' := hsmall p hp (by linarith)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at h'
    have hm := min_le_left δ 1
    have hm' := min_le_right δ 1
    refine ⟨by linarith, by linarith, ?_⟩
    calc φ p ≤ |p.1| + |p.2| := Real.sqrt_le_iff.2
          ⟨by positivity, by nlinarith [sq_abs p.1, sq_abs p.2, abs_nonneg p.1, abs_nonneg p.2]⟩
      _ < δ := by linarith
  have hdeep' : ∀ {t : ℝ}, t ≠ 0 → |t| < δ → (cornerCoord (0, t)).2 ≤ -T := fun {t} ht h =>
    (hdeep _ (hline ht) (by
      rw [Prod.norm_def, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
      exact h)).le
  -- the classes in the ends
  have hstat : ∀ p ∈ triangleStrip, ∀ p' ∈ triangleStrip, EndEquiv (b + 1) p p' → ∀ v,
      Ha (p, v) = Ha (p', v) ∧ Hb (p, v) = Hb (p', v) ∧ Hc (p, v) = Hc (p', v) := by
    intro p hp p' hp' he v
    rcases he with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · have hw₀1 : ∀ z : ℝ × ℝ, b + 1 ≤ z.2 → w₀ z = 0 := fun z h => by
        simp only [hw₀, hlv, hlx,
          Real.smoothTransition.zero_of_nonpos (show -z.2 - b ≤ 0 by linarith),
          hσ, Real.smoothTransition.one_of_one_le (show 1 ≤ z.2 - b by linarith)]
        ring
      have hf : ∀ z : ℝ × ℝ, b + 1 ≤ z.2 → T ≤ φ z := fun z h => by
        linarith [hφge z, le_abs_self z.2]
      refine ⟨hHaT p hp p' hp' (Or.inr ⟨by simp only [h3],
          Or.inl ⟨by simp only; linarith, by simp only; linarith, rfl⟩⟩) v,
        hHbT p hp p' hp' (Or.inl ⟨by simp only [hw₀1 p h1, mul_zero],
          by simp only [hw₀1 p' h2, mul_zero]⟩) v,
        hHcT p hp p' hp' (Or.inr ⟨by simp only [hκ, hw₀1 p h1, hw₀1 p' h2, h3],
          Or.inl ⟨hf p h1, hf p' h2, rfl⟩⟩) v⟩
    · have hw₀1 : ∀ z : ℝ × ℝ, z.2 ≤ -(b + 1) → w₀ z = 1 := fun z h => by
        simp only [hw₀, hlv, hlx,
          Real.smoothTransition.zero_of_nonpos (show z.2 - b ≤ 0 by linarith),
          hσ, Real.smoothTransition.one_of_one_le (show 1 ≤ -z.2 - b by linarith)]
        ring
      have hf : ∀ z : ℝ × ℝ, z.2 ≤ -(b + 1) → -φ z ≤ -T := fun z h => by
        linarith [hφge z, neg_abs_le z.2]
      refine ⟨hHaT p hp p' hp' (Or.inr ⟨by simp only [h3],
          Or.inr (Or.inl ⟨by simp only; linarith, by simp only; linarith, rfl⟩)⟩) v,
        hHbT p hp p' hp' (Or.inr ⟨by simp only [hκ, hw₀1 p h1, hw₀1 p' h2, h3],
          Or.inr (Or.inl ⟨hf p h1, hf p' h2, rfl⟩)⟩) v,
        hHcT p hp p' hp' (Or.inl ⟨by simp only [hw₀1 p h1, sub_self, mul_zero],
          by simp only [hw₀1 p' h2, sub_self, mul_zero]⟩) v⟩
    · have key : ∀ z ∈ triangleStrip, (cornerCoord z).2 ≤ -(b + 1) →
          κ z = 1 ∧ w₀ z = σ (cornerCoord z).1 ∧ σ (4 * z.1 - 2) = 0 ∧
            (cornerCoord (0, φ z)).2 ≤ -T ∧ (cornerCoord (0, -φ z)).2 ≤ -T := fun z hz h => by
        obtain ⟨hn1, hn2, hn3⟩ := hnear z hz h
        rw [abs_lt] at hn1 hn2
        have hp0 := hφpos z hz
        refine ⟨Real.smoothTransition.one_of_one_le (by linarith), ?_,
          Real.smoothTransition.zero_of_nonpos (by linarith),
          hdeep' hp0.ne' (by rwa [abs_of_pos hp0]),
          hdeep' (neg_ne_zero.2 hp0.ne') (by rwa [abs_neg, abs_of_pos hp0])⟩
        simp only [hw₀, hlv, hlx, hσ,
          Real.smoothTransition.zero_of_nonpos (show z.2 - b ≤ 0 by linarith),
          Real.smoothTransition.zero_of_nonpos (show -z.2 - b ≤ 0 by linarith)]
        ring
      obtain ⟨k1, o1, a1, c1, b1⟩ := key p hp h1
      obtain ⟨k2, o2, a2, c2, b2⟩ := key p' hp' h2
      refine ⟨hHaT p hp p' hp' (Or.inl ⟨a1, a2⟩) v,
        hHbT p hp p' hp' (Or.inr ⟨by simp only [k1, k2, o1, o2, h3],
          Or.inr (Or.inr ⟨b1, b2, ?_⟩)⟩) v,
        hHcT p hp p' hp' (Or.inr ⟨by simp only [k1, k2, o1, o2, h3],
          Or.inr (Or.inr ⟨c1, c2, ?_⟩)⟩) v⟩
      · rw [cornerCoord_fst_lower (neg_lt_zero.2 (hφpos p hp)),
          cornerCoord_fst_lower (neg_lt_zero.2 (hφpos p' hp'))]
      · rw [cornerCoord_fst_upper (hφpos p hp), cornerCoord_fst_upper (hφpos p' hp')]
  refine ⟨fun q => Θ q * (Ha q * (Hb q * Hc q)), b + 1, by linarith,
    hΘs.clm_comp (hHas.clm_comp (hHbs.clm_comp hHcs)), fun q hq => ?_, fun p hp p' hp' he v => ?_,
    fun p hp => ?_, ?_⟩
  · refine ⟨(hΘ q hq).1.mul ((hHa q hq).1.mul ((hHb q hq).1.mul (hHc q hq).1)), ?_⟩
    rw [mul_assoc, ((hHa q hq).2.mul_left ((hHb q hq).2.mul_left (hHc q hq).2)).eq, ← mul_assoc,
      (hΘ q hq).2, mul_assoc]
  · obtain ⟨e1, e2, e3⟩ := hstat p hp p' hp' he v
    simp only [hΘT p hp p' hp' (he.mono (by linarith)) v, e1, e2, e3]
  · simp only [hHa0 p hp 0 (by simp), hHb0 p hp 0 (by simp), hHc0 p hp 0 (by simp), mul_one]
  · intro p hp hedge' v hv hvr u
    have hre : realPart d v = v := funext fun k => Complex.ext (by simp) (by simp [hvr k])
    have hkey : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, realPart d w = w →
        Θ (p, w) * (Ha (p, w) * (Hb (p, w) * Hc (p, w))) =
          edgeMap (J (p, w)) * Ring.inverse (Ring.inverse (Θ (p, 0)) *
            edgeMap (Θ (p, 0) * mulI d * Ring.inverse (Θ (p, 0)))) := by
      intro w hw hwr
      obtain ⟨s, t⟩ := p
      rcases hedge' with hs | hs <;> simp only at hs <;> subst hs
      · have ha : Ha ((0, t), w) = 1 := hHa0 _ hp w (by
          simp only [hσ, Real.smoothTransition.zero_of_nonpos
            (show (4 : ℝ) * 0 - 2 ≤ 0 by norm_num), zero_smul])
        have hk : κ ((0, t) : ℝ × ℝ) = 1 := by
          simp only [hκ, hσ]
          exact Real.smoothTransition.one_of_one_le (by norm_num)
        have ht : t ≠ 0 := fun h => hp.2 (by rw [h]; rfl)
        rcases ht.lt_or_gt with hneg | hpos
        · have ho : w₀ ((0, t) : ℝ × ℝ) = 1 := by
            simp only [hw₀, hlv, cornerCoord_fst_lower hneg, hσ, Real.smoothTransition.one,
              Real.smoothTransition.zero_of_nonpos (show t - b ≤ 0 by linarith)]
            ring
          rw [ha, one_mul, hHc0 _ hp w (by simp [ho]), mul_one]
          refine hHbe _ hp w hw ?_ (by simp [hk, ho]) hwr
          simp [hφ, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
        · have ho : w₀ ((0, t) : ℝ × ℝ) = 0 := by
            simp only [hw₀, hlx, cornerCoord_fst_upper hpos, hσ, Real.smoothTransition.zero,
              Real.smoothTransition.zero_of_nonpos (show -t - b ≤ 0 by linarith)]
            ring
          rw [ha, one_mul, hHb0 _ hp w (by simp [ho]), one_mul]
          refine hHce _ hp w hw ?_ (by simp [hk, ho]) hwr
          simp [hφ, Real.sqrt_sq_eq_abs, abs_of_pos hpos]
      · have hk : κ ((1, t) : ℝ × ℝ) = 0 := by
          simp only [hκ, hσ]
          exact Real.smoothTransition.zero_of_nonpos (by norm_num)
        rw [hHb0 _ hp w (by simp [hk]), hHc0 _ hp w (by simp [hk]), mul_one, mul_one]
        exact hHae _ hp w hw rfl (Real.smoothTransition.one_of_one_le (by norm_num)) hwr
    simp only []
    rw [hkey v hv hre, hkey 0 (mem_closedBall_self hr) (map_zero _)]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [edgeMap_real_iff (hedge p hp hedge' v hv hvr),
      edgeMap_real_iff (hedge p hp hedge' 0 (mem_closedBall_self hr) fun k => by simp)]

end FloerAnalysis
