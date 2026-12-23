/-
Static potentials on the triangle near a given one.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.Potentials
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.TriangleField
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear

/-!
# Static potentials near a potential

A turned static potential is not static, but every potential on the triangle is, up to a small
error after weighting, one that is constant near the three corners: deep in the corners it is
replaced by a static one.

## Main results

* `FarFloer.Signs.IsTrianglePotential.exists_static_near`: the static potential.
-/

open Set Complex FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerCoordinate
  cornerDerivative exists_forall_norm_cornerPoint_lt scaleBy)
open scoped ContDiff Real Topology ComplexConjugate

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {a b c : Fin d → ℝ} {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- An endomorphism of the middle corner, weighted, is bounded by what it is in the coordinates
there. -/
theorem norm_weight_smul_le_cornerPotential (D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    {q : ℝ × ℝ} (hq : q.2 ≤ -1) :
    ‖triangleWeight (cornerPoint q) • D (cornerPoint q)‖ ≤ 6 * ‖cornerPotential D q‖ := by
  have hk : 0 < ‖cornerDerivative q‖ :=
    norm_pos_iff.2 (cornerDerivative_ne_zero (show q.2 < 0 by linarith))
  have hD : ‖D (cornerPoint q)‖ ≤ ‖cornerPotential D q‖ / ‖cornerDerivative q‖ :=
    (D (cornerPoint q)).opNorm_le_bound (by positivity) fun v => by
      have h1 := (cornerPotential D q).le_opNorm v
      simp only [cornerPotential, ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, norm_smul,
        RCLike.norm_conj] at h1 ⊢
      rw [div_mul_eq_mul_div, le_div_iff₀ hk, mul_comm]
      exact h1
  rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le _).2.2]
  refine (mul_le_mul (triangleWeight_cornerPoint_le hq) hD (norm_nonneg _) (by positivity)).trans_eq
    ?_
  field_simp

/-- **A static potential near a given one.** -/
theorem IsTrianglePotential.exists_static_near (hS : IsTrianglePotential a b c S) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ R S₀, IsTrianglePotential a b c S₀ ∧ IsTriangleStaticPotential a b c R S₀ ∧
      ∀ p ∈ triangleStrip, ‖triangleWeight p • (S₀ p - S p)‖ ≤ ε := by
  obtain ⟨R₁, S₁, hS₁, hR₁, hst⟩ := exists_static_trianglePotential a b c
  set D := fun p => S₁ p - S p with hD
  have hDs : ContDiffOn ℝ ∞ D triangleStrip := hS₁.contDiffOn.sub hS.contDiffOn
  have hdiff : ∀ {F G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} {l : Fin d → ℝ},
      EndLimit F (fun _ => diagI l) σ → EndLimit G (fun _ => diagI l) σ →
        EndLimit (fun p => F p - G p) (fun _ => 0) σ := fun hF hG =>
    ((hF.prodMk hG).comp_contDiff
      (Φ := fun z : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) =>
        z.1 - z.2) (contDiff_fst.sub contDiff_snd)).congr_limit fun _ _ => by simp
  have hside : ∀ {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {σ : ℤˣ} {l : Fin d → ℝ},
      ContDiffOn ℝ ∞ F triangleStrip → ConvergesAtEnd F (fun _ => diagI l) σ →
        EndLimit F (fun _ => diagI l) σ := fun hF h =>
    endLimit_of_convergesAtEnd (hF.mono (endRegion_one_subset_triangleStrip _)) contDiffOn_const h
  have hcorner : ∀ {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, IsTrianglePotential a b c F →
      EndLimit (cornerPotential F) (fun _ => diagI b) (-1) := fun hF =>
    endLimit_of_convergesAtEnd
      ((contDiffOn_cornerPotential hF.contDiffOn).mono endRegion_subset_corner) contDiffOn_const
      hF.corner
  obtain ⟨L₁, hL₁⟩ := exists_forall_norm_le_of_endLimit
    (hdiff (hside hS₁.contDiffOn hS₁.left) (hside hS.contDiffOn hS.left)) hε
  obtain ⟨L₂, hL₂⟩ := exists_forall_norm_le_of_endLimit
    (hdiff (hside hS₁.contDiffOn hS₁.right) (hside hS.contDiffOn hS.right)) hε
  obtain ⟨L₃, hL₃⟩ := exists_forall_norm_le_of_endLimit
    ((hdiff (hcorner hS₁) (hcorner hS)).congr (g := cornerPotential D) (T₀ := 0) fun q _ _ => by
      simp [cornerPotential, D]) (show 0 < ε / 6 by positivity)
  set r := max (max (|L₁|) (|L₂|)) R₁
  have hr1 : 1 ≤ r := hR₁.trans (le_max_right _ _)
  obtain ⟨e, he, he2, hlt⟩ := exists_cornerCoordinate_lt (max |L₃| 1)
  set μ := min e (1 / 8)
  have hμ : 0 < μ := lt_min he (by norm_num)
  let φ₁ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (-p.2 - r)
  let φ₂ : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (p.2 - r)
  let φ₃ : ℝ × ℝ → ℝ := fun p =>
    Real.smoothTransition (2 - 4 / μ ^ 2 * (p.1 ^ 2 + p.2 ^ 2))
  let φ : ℝ × ℝ → ℝ := fun p => φ₁ p + φ₂ p + φ₃ p
  have hφ : ContDiff ℝ ∞ φ :=
    ((Real.smoothTransition.contDiff.comp (contDiff_snd.neg.sub contDiff_const)).add
      (Real.smoothTransition.contDiff.comp (contDiff_snd.sub contDiff_const))).add
        (Real.smoothTransition.contDiff.comp (contDiff_const.sub
          (contDiff_const.mul ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)))))
  have z₁ : ∀ p : ℝ × ℝ, -r ≤ p.2 → φ₁ p = 0 := fun p h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have z₂ : ∀ p : ℝ × ℝ, p.2 ≤ r → φ₂ p = 0 := fun p h =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have z₃ : ∀ p : ℝ × ℝ, φ₃ p ≠ 0 → ‖p‖ < μ := fun p h => by
    have hlt : 4 / μ ^ 2 * (p.1 ^ 2 + p.2 ^ 2) < 2 := by
      by_contra hge
      exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hge]))
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at hlt
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    constructor <;> refine abs_lt.2 ⟨?_, ?_⟩ <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  have z₃' : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → φ₃ p = 0 := fun p h => by_contra fun h3 => by
    have := (norm_snd_le p).trans_lt (z₃ p h3)
    rw [Real.norm_eq_abs] at this
    linarith [min_le_right e (1 / 8)]
  have hφD : ∀ p ∈ triangleStrip, ‖triangleWeight p • (φ p • D p)‖ ≤ ε := fun p hp => by
    have hle : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ‖triangleWeight p • D p‖ ≤ ε →
        ‖triangleWeight p • (x • D p)‖ ≤ ε := fun x h0 h1 h => by
      rw [smul_comm, norm_smul, Real.norm_of_nonneg h0]
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h
    have hflat : ‖D p‖ ≤ ε → ‖triangleWeight p • D p‖ ≤ ε := fun h => by
      rw [norm_smul, Real.norm_of_nonneg (triangleWeight_le p).2.2]
      exact (mul_le_of_le_one_left (norm_nonneg _) (triangleWeight_le p).2.1).trans h
    rcases lt_or_ge p.2 (-r) with h1 | h1
    · have e : φ p = φ₁ p := by
        simp [φ, z₂ p (by linarith), z₃' p (by rw [abs_of_neg (by linarith)]; linarith)]
      rw [e]
      have hr : L₁ ≤ r :=
        (le_abs_self L₁).trans ((le_max_left _ _).trans (le_max_left _ _))
      exact hle _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hflat (hL₁ p hp.1 (by simp; linarith)))
    rcases lt_or_ge r p.2 with h2 | h2
    · have e : φ p = φ₂ p := by
        simp [φ, z₁ p h1, z₃' p (by rw [abs_of_pos (by linarith)]; linarith)]
      rw [e]
      have hr : L₂ ≤ r :=
        (le_abs_self L₂).trans ((le_max_right _ _).trans (le_max_left _ _))
      exact hle _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
        (hflat (hL₂ p hp.1 (by simp; linarith)))
    have e3 : φ p = φ₃ p := by simp [φ, z₁ p h1, z₂ p h2]
    rw [e3]
    rcases eq_or_ne (φ₃ p) 0 with h3 | h3
    · refine le_of_eq_of_le (norm_eq_zero.2 (ContinuousLinearMap.ext fun v => ?_)) hε.le
      simp [h3]
    refine hle _ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _) ?_
    have hpe := z₃ p h3
    have hs : p.1 < 1 / 2 := by
      linarith [(le_abs_self p.1).trans_lt ((norm_fst_le p).trans_lt hpe), min_le_right e (1 / 8)]
    have hq := hlt p hp (hpe.trans_le (min_le_left _ _))
    have hw := norm_weight_smul_le_cornerPotential D (q := cornerCoordinate p)
      (by linarith [le_max_right (|L₃|) 1])
    rw [cornerPoint_cornerCoordinate hp hs] at hw
    refine hw.trans ?_
    linarith [hL₃ _ (cornerCoordinate_mem hp hs).1
      (by simp; linarith [le_max_left (|L₃|) 1, le_abs_self L₃])]
  obtain ⟨Rc, hRc⟩ := exists_forall_norm_cornerPoint_lt (show (0 : ℝ) < μ / 4 by positivity)
  set S₀ := fun p => S p + φ p • D p with hS₀
  set R := max (r + 1) (max Rc 1) with hR
  have hone : ∀ p : ℝ × ℝ, φ p = 1 → S₀ p = S₁ p := fun p h => by simp [S₀, D, h]
  have hstat : IsTriangleStaticPotential a b c R S₀ := by
    refine ⟨(le_max_right _ _).trans (le_max_right _ _), fun s t =>
      ⟨fun ht => ?_, fun ht => ?_, fun hs ht => ?_⟩⟩
    · have ht' : t ≤ -(r + 1) := by linarith [le_max_left (r + 1) (max Rc 1)]
      rw [hone, (hst s t).1 (by linarith [le_max_right (max (|L₁|) (|L₂|)) R₁])]
      simp [φ, φ₁, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -t - r by linarith),
        z₂ (s, t) (show t ≤ r by linarith),
        z₃' (s, t) (show 1 ≤ |t| by rw [abs_of_neg (by linarith)]; linarith)]
    · have ht' : r + 1 ≤ t := le_trans (le_max_left _ _) ht
      rw [hone, (hst s t).2.1 (by linarith [le_max_right (max (|L₁|) (|L₂|)) R₁])]
      simp [φ, φ₂, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t - r by linarith),
        z₁ (s, t) (show -r ≤ t by linarith),
        z₃' (s, t) (show 1 ≤ |t| by rw [abs_of_pos (by linarith)]; linarith)]
    · have hn := hRc (s, t) (show t ≤ -Rc by
        linarith [le_max_left Rc 1, le_max_right (r + 1) (max Rc 1)])
      set x := cornerPoint (s, t) with hx
      have n1 : |x.1| < μ / 4 := (norm_fst_le x).trans_lt hn
      have n2 : |x.2| < μ / 4 := (norm_snd_le x).trans_lt hn
      have hμ8 : μ ≤ 1 / 8 := min_le_right _ _
      have h1 : φ x = 1 := by
        simp only [φ, φ₃, z₁ x (by linarith [(abs_lt.1 n2).1]),
          z₂ x (by linarith [(abs_lt.1 n2).2]), zero_add]
        refine Real.smoothTransition.one_of_one_le ?_
        rw [div_mul_eq_mul_div, le_sub_iff_add_le, ← le_sub_iff_add_le',
          div_le_iff₀ (by positivity)]
        nlinarith [sq_abs x.1, sq_abs x.2, abs_nonneg x.1, abs_nonneg x.2]
      have hb := (hst s t).2.2 hs (by
        linarith [le_max_right (max (|L₁|) (|L₂|)) R₁, le_max_left (r + 1) (max Rc 1)])
      rw [← hb]
      simp only [cornerPotential, ← hx, hone x h1]
  have hS₀s : ContDiffOn ℝ ∞ S₀ triangleStrip := hS.contDiffOn.add (hφ.contDiffOn.smul hDs)
  refine ⟨R, S₀, ⟨hS₀s, ?_, ?_, ?_⟩, hstat, fun p hp => by simpa [S₀] using hφD p hp⟩
  · exact ((EndLimit.const (diagI a) (-1)).congr (T₀ := R) fun p _ ht =>
      (hstat.2 p.1 p.2).1 (by simp at ht; linarith)).convergesAtEnd
  · exact ((EndLimit.const (diagI b) (-1)).congr (T₀ := R) fun q hq ht =>
      (hstat.2 q.1 q.2).2.2 hq.1 (by simp at ht; linarith)).convergesAtEnd
  · exact ((EndLimit.const (diagI c) 1).congr (T₀ := R) fun p _ ht =>
      (hstat.2 p.1 p.2).2.1 (by simpa using ht)).convergesAtEnd

end FarFloer.Signs
