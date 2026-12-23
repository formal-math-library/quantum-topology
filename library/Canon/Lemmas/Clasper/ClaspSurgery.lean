/-
A map that realises surgery on the clasp of the standard model of a graph clasper.
-/
import Canon.Lemmas.Analysis.ThinTubeFamily
import Canon.Lemmas.Clasper.ClaspBlend
import Canon.Lemmas.Clasper.ClaspFamily
import Canon.Lemmas.Clasper.ClaspShrink
import Canon.Lemmas.Clasper.HopfSurgery
import Canon.Lemmas.Clasper.TubeReparam
import Canon.Lemmas.Clasper.TubeStage
import Canon.Lemmas.Knot.SmoothIsotopyExtension
import Canon.Lemmas.Knot.TubeIsotopyExtension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Surgery on the clasp of the standard model

The framed link associated with an edge of a graph clasper is, in the standard model, the pair of
solid tori `Clasper.stdTube` and `Clasper.stdFlip false ∘ Clasper.stdTube`, whose cores are
clasped.  This file constructs a map `f` of `ℝ × ℂ` which realises surgery on this framed link
inside the regular neighbourhood `diskLeafDomain ∪ stdFlip false '' diskLeafDomain` of the
one-edge clasper (`Clasper.exists_hopfClasp_surgeryMap`).

## Method

An ambient diffeomorphism `Θ`, equal to the identity outside the neighbourhood, carries the two
solid tori onto small affine images of the two tubes of the Hopf link in Clifford position
(`Clasper.exists_diffeomorph_clasp`).  It is composed of four diffeomorphisms, each obtained from
the isotopy extension theorem for families of tubes
(`Clasper.exists_diffeomorph_of_tubeFamily`): the tori are shrunk towards a point of the band
(`Clasper.claspShrink`), moved through the explicit family of curves with frames
`Clasper.claspCore`, reparametrised, and blended into the Clifford tubes
(`Clasper.claspBlend`).  The uniform radius of the tubes of a family comes from
`ThinTube.exists_pos_forall_family`.  The map `f` is then the conjugate under `Θ` and the affine
map of the exchange map of the two solid tori of the 3-sphere
(`Clasper.exists_hopfSurgery`), and the new solid tori are the old ones, exchanged.
-/

open Set Function
open scoped ContDiff Manifold

noncomputable section

namespace Clasper

/-! ### Moving a family of tubes -/

/-- **Moving a family of tubes.**  Let `K u i` be a smooth family of tubes in `ℝ × ℂ` which for
every `u` in `[0, 1]` are embedded and disjoint on the discs of radius `ε`, with injective
differential.  For a point `c₀`, a ratio `lam > 0`, a radius `r < ε` and an open set `W` which
contains the images under the homothety `p ↦ c₀ + lam (p - c₀)` of the closed tubes of radius
`r` of all the times in `[0, 1]`, there is a diffeomorphism `ψ` of `ℝ × ℂ` with positive Jacobian
determinant, equal to the identity outside `W`, which carries the homothetic image of the closed
tubes of radius `r` at time `0` to that at time `1`, as parametrised. -/
theorem exists_diffeomorph_of_tubeFamily {ι : Type*} [Finite ι] {K : ℝ → ι → ℝ × ℂ → ℝ × ℂ}
    (hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x))
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε →
      K u i (s, x) = K u j (t, y) → i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hinv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ < ε → Injective (fderiv ℝ (K u i) (t, x)))
    (c₀ : ℝ × ℂ) {lam : ℝ} (hlam : 0 < lam) {W : Set (ℝ × ℂ)} (hW : IsOpen W)
    (hKW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ ≤ r → c₀ + lam • (K u i (t, x) - c₀) ∈ W) :
    ∃ ψ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ),
      (∀ i t x, ‖x‖ ≤ r →
        ψ (c₀ + lam • (K 0 i (t, x) - c₀)) = c₀ + lam • (K 1 i (t, x) - c₀)) ∧
      (∀ p ∉ W, ψ p = p) ∧ ∀ p, 0 < (fderiv ℝ ψ p).det := by
  have hcancel : ∀ p q : ℝ × ℂ, c₀ + lam • (p - c₀) = c₀ + lam • (q - c₀) → p = q := by
    intro p q h
    have h1 := smul_right_injective (ℝ × ℂ) hlam.ne' (add_left_cancel h)
    exact sub_left_injective h1
  have hdiff : ∀ u i p, DifferentiableAt ℝ (K u i) p := fun u i p =>
    ((hK i).comp (contDiff_const.prodMk contDiff_id) : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      K u i p).differentiable (by simp) p
  obtain ⟨ψ, hψ, hψ0, hψ1, hψW⟩ := Knot.exists_diffeomorph_family_of_tubeFamily
    (K := fun u i p => c₀ + lam • (K u i p - c₀))
    (fun i => contDiff_const.add (((hK i).sub contDiff_const).const_smul lam))
    (fun u i t x => by simp only [hper]) hr hrε
    (fun u hu i j s t x y hx hy h => hinj u hu i j s t x y hx hy (hcancel _ _ h))
    (fun u hu i t x hx => by
      have h1 : fderiv ℝ (fun p => c₀ + lam • (K u i p - c₀)) (t, x) =
          lam • fderiv ℝ (K u i) (t, x) :=
        ((((hdiff u i (t, x)).hasFDerivAt.sub_const c₀).const_smul lam).const_add c₀).fderiv
      have h2 : Injective (lam • fderiv ℝ (K u i) (t, x)) := by
        intro a b hab
        have h3 : lam • fderiv ℝ (K u i) (t, x) a = lam • fderiv ℝ (K u i) (t, x) b := hab
        exact hinv u hu i t x hx (smul_right_injective _ hlam.ne' h3)
      obtain ⟨e, he⟩ := exists_equiv_of_injective _ h2
      exact ⟨e, by rw [he, h1]⟩)
    hW hKW
  exact ⟨ψ 1, hψ1, hψW 1, fun p => SmoothPerturbation.det_fderiv_pos_of_family hψ hψ0 1 p⟩

/-! ### The angle -/

/-- The angle `Clasper.hopfAngle` is strictly increasing. -/
theorem strictMono_hopfAngle : StrictMono hopfAngle :=
  strictMono_of_deriv_pos deriv_hopfAngle_pos

/-- The angle `Clasper.hopfAngle` commutes with the translations by multiples of `2π`. -/
theorem hopfAngle_add_int_mul (t : ℝ) (k : ℤ) :
    hopfAngle (t + k * (2 * Real.pi)) = hopfAngle t + k * (2 * Real.pi) := by
  have hper : Periodic (fun t => hopfAngle t - t) (2 * Real.pi) := by
    intro t
    simp only [hopfAngle_add_two_pi]
    ring
  have h : hopfAngle (t + k * (2 * Real.pi)) - (t + k * (2 * Real.pi)) = hopfAngle t - t :=
    hper.int_mul k t
  linarith

/-- Points of the two curves `Clasper.claspCore 1 b`, in the parameter `Clasper.hopfAngle`,
agree only on the same curve at parameters that differ by a multiple of `2π`. -/
theorem claspCore_hopfAngle_eq_imp {b b' : Bool} {s t : ℝ}
    (h : claspCore 1 b (hopfAngle s) = claspCore 1 b' (hopfAngle t)) :
    b = b' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨hb, k, hk⟩ := claspCore_eq_imp (u := 1) ⟨zero_le_one, le_rfl⟩ h
  refine ⟨hb, k, ?_⟩
  have h1 : hopfAngle s = hopfAngle (t + k * (2 * Real.pi)) := by
    rw [hopfAngle_add_int_mul]
    linarith
  have h2 := strictMono_hopfAngle.injective h1
  linarith

/-! ### The family of tubes of the curves with frames -/

/-- The tube of the curve `Clasper.claspCore u b` with its frame. -/
def claspAffTube (u : ℝ) (b : Bool) : ℝ × ℂ → ℝ × ℂ :=
  affTube (claspCore u b) (claspFrame₁ u b) (claspFrame₂ u b)

theorem contDiff_claspAffTube_family (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => claspAffTube p.1 b p.2 :=
  contDiff_affTube (γ := fun u => claspCore u b) (n₁ := fun u => claspFrame₁ u b)
    (n₂ := fun u => claspFrame₂ u b) (contDiff_claspCore b) (contDiff_claspFrame₁ b)
    (contDiff_claspFrame₂ b)

theorem contDiff_claspAffTube (u : ℝ) (b : Bool) : ContDiff ℝ ∞ (claspAffTube u b) :=
  (contDiff_claspAffTube_family b).comp (contDiff_const.prodMk contDiff_id)

theorem claspAffTube_add_two_pi (u : ℝ) (b : Bool) (t : ℝ) (x : ℂ) :
    claspAffTube u b (t + 2 * Real.pi, x) = claspAffTube u b (t, x) := by
  simp only [claspAffTube, affTube, claspCore_add_two_pi, claspFrame₁_add_two_pi]
  rfl

theorem claspAffTube_zero_right (u : ℝ) (b : Bool) (t : ℝ) :
    claspAffTube u b (t, 0) = claspCore u b t := by
  simp [claspAffTube, affTube]

/-- The differential of the tube along its curve is injective, for `u` in `[0, 1]`. -/
theorem injective_fderiv_claspAffTube_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (b : Bool) (t : ℝ) :
    Injective (fderiv ℝ (claspAffTube u b) (t, 0)) :=
  injective_fderiv_affTube_zero
    ((contDiff_claspCore b).comp (contDiff_const.prodMk contDiff_id))
    ((contDiff_claspFrame₁ b).comp (contDiff_const.prodMk contDiff_id))
    ((contDiff_claspFrame₂ b).comp (contDiff_const.prodMk contDiff_id)) t
    fun _ _ _ h => claspFrame_independent hu b t h

/-- **A uniform radius for the family of curves with frames.**  For some `ε > 0` and every `u`
in `[0, 1]` the two tubes are embedded and disjoint on the discs of radius `ε`, with injective
differential. -/
theorem exists_pos_claspAffTube :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ (b b' : Bool) (s t : ℝ) (x y : ℂ), ‖x‖ < ε → ‖y‖ < ε →
        claspAffTube u b (s, x) = claspAffTube u b' (t, y) →
          b = b' ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ (b : Bool) (t : ℝ) (x : ℂ), ‖x‖ < ε → Injective (fderiv ℝ (claspAffTube u b) (t, x)) := by
  obtain ⟨ε, hε, h⟩ := ThinTube.exists_pos_forall_family (K := claspAffTube)
    (fun b => (contDiff_claspAffTube_family b).of_le (by simp))
    (fun u b t x => claspAffTube_add_two_pi u b t x)
    (fun u hu b t => exists_equiv_of_injective _ (injective_fderiv_claspAffTube_zero hu b t))
    (fun u hu b b' s t h => by
      rw [claspAffTube_zero_right, claspAffTube_zero_right] at h
      exact claspCore_eq_imp hu h)
  refine ⟨ε, hε, fun u hu => ⟨(h u hu).1, fun b t x hx => ?_⟩⟩
  obtain ⟨e, he⟩ := (h u hu).2 b t x hx
  rw [← he]
  exact e.injective

/-! ### The scale of the frames -/

theorem claspScale_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < claspScale c t :=
  div_pos (by positivity) (sqrt_two_sub_cos_pos t)

theorem claspScale_le_two {c : ℝ} (hc4 : c ≤ 1 / 4) (t : ℝ) : claspScale c t ≤ 2 := by
  have h : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [show (5 / 4 : ℝ) = Real.sqrt ((5 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [claspScale, div_le_iff₀ (sqrt_two_sub_cos_pos t)]
  linarith [Real.cos_le_one t]

/-! ### The reparametrisation -/

/-- The family from the tube of the curve `Clasper.claspCore 1 b` with its frame (`u = 0`) to
its reparametrisation `Clasper.claspAff c b` by the angle `Clasper.hopfAngle` and the scale
`Clasper.claspScale c` (`u = 1`). -/
def claspReparam (c u : ℝ) (b : Bool) (x : ℝ × ℂ) : ℝ × ℂ :=
  claspAffTube 1 b (x.1 + u * (hopfAngle x.1 - x.1),
    ((1 + u * (claspScale c x.1 - 1) : ℝ) : ℂ) * x.2)

theorem contDiff_claspReparam (c : ℝ) (b : Bool) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => claspReparam c p.1 b p.2 := by
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.1 := contDiff_fst.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => p.2.1 + p.1 * (hopfAngle p.2.1 - p.2.1) :=
    ht.add (contDiff_fst.mul ((contDiff_hopfAngle.comp ht).sub ht))
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ =>
      ((1 + p.1 * (claspScale c p.2.1 - 1) : ℝ) : ℂ) * p.2.2 :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_fst.mul
      (((contDiff_claspScale c).comp ht).sub contDiff_const)))).mul
      (contDiff_snd.comp contDiff_snd)
  exact (contDiff_claspAffTube 1 b).comp (h1.prodMk h2)

theorem claspReparam_add_two_pi (c u : ℝ) (b : Bool) (t : ℝ) (x : ℂ) :
    claspReparam c u b (t + 2 * Real.pi, x) = claspReparam c u b (t, x) := by
  have h : t + 2 * Real.pi + u * (hopfAngle (t + 2 * Real.pi) - (t + 2 * Real.pi)) =
      t + u * (hopfAngle t - t) + 2 * Real.pi := by
    rw [hopfAngle_add_two_pi]
    ring
  simp only [claspReparam, h, claspScale_add_two_pi, claspAffTube_add_two_pi]

theorem claspReparam_zero (c : ℝ) (b : Bool) (x : ℝ × ℂ) :
    claspReparam c 0 b x = claspAffTube 1 b x := by
  simp [claspReparam]

theorem claspReparam_one (c : ℝ) (b : Bool) (x : ℝ × ℂ) :
    claspReparam c 1 b x = claspAff c b x := by
  simp [claspReparam, claspAff, claspAffTube]

/-! ### The blend -/

/-- The differential of the first-order part of the tube along its core is injective. -/
theorem injective_fderiv_claspAff {c : ℝ} (hc : 0 < c) (b : Bool) (t : ℝ) :
    Injective (fderiv ℝ (claspAff c b) (t, 0)) := by
  have hA : DifferentiableAt ℝ (claspAffTube 1 b) (hopfAngle t, (claspScale c t : ℂ) * 0) :=
    (contDiff_claspAffTube 1 b).differentiable (by simp) _
  have hAinj : Injective (fderiv ℝ (claspAffTube 1 b) (hopfAngle t, (claspScale c t : ℂ) * 0)) := by
    rw [mul_zero]
    exact injective_fderiv_claspAffTube_zero ⟨zero_le_one, le_rfl⟩ b _
  exact injective_fderiv_reparam (A := claspAffTube 1 b) (θ := hopfAngle) (m := claspScale c) hA
    hAinj (contDiff_hopfAngle.differentiable (by simp) t).hasDerivAt (deriv_hopfAngle_pos t).ne'
    ((contDiff_claspScale c).differentiable (by simp) t).hasDerivAt (claspScale_pos hc t).ne'

/-- **A uniform radius for the blend.**  For some `ε > 0` and every `u` in `[0, 1]` the two
tubes `Clasper.claspBlend (1/4) u b` are embedded and disjoint on the discs of radius `ε`, with
injective differential. -/
theorem exists_pos_claspBlend :
    ∃ ε > 0, ∀ u ∈ Icc (0 : ℝ) 1,
      (∀ (b b' : Bool) (s t : ℝ) (x y : ℂ), ‖x‖ < ε → ‖y‖ < ε →
        claspBlend (1 / 4) u b (s, x) = claspBlend (1 / 4) u b' (t, y) →
          b = b' ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ (b : Bool) (t : ℝ) (x : ℂ), ‖x‖ < ε →
        Injective (fderiv ℝ (claspBlend (1 / 4) u b) (t, x)) := by
  obtain ⟨ε, hε, h⟩ := ThinTube.exists_pos_forall_family (K := claspBlend (1 / 4))
    (fun b => (contDiff_claspBlend (by norm_num) le_rfl b).of_le (by simp))
    (fun u b t x => claspBlend_add_two_pi _ u b t x)
    (fun u _ b t => exists_equiv_of_injective _ (by
      rw [fderiv_claspBlend_zero (by norm_num)]
      exact injective_fderiv_claspAff (by norm_num) b t))
    (fun u _ b b' s t h => by
      rw [claspBlend_zero_right, claspBlend_zero_right] at h
      exact claspCore_hopfAngle_eq_imp h)
  refine ⟨ε, hε, fun u hu => ⟨(h u hu).1, fun b t x hx => ?_⟩⟩
  obtain ⟨e, he⟩ := (h u hu).2 b t x hx
  rw [← he]
  exact e.injective

/-! ### The reparametrisation is a family of embedded tubes -/

/-- The members of the reparametrisation family are embedded and disjoint on the discs of half
the radius on which the tubes `Clasper.claspAffTube 1 b` are. -/
theorem claspReparam_eq_imp {ε : ℝ}
    (hA : ∀ (b b' : Bool) (s t : ℝ) (x y : ℂ), ‖x‖ < ε → ‖y‖ < ε →
      claspAffTube 1 b (s, x) = claspAffTube 1 b' (t, y) →
        b = b' ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {c u : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hu : u ∈ Icc (0 : ℝ) 1) {b b' : Bool} {s t : ℝ}
    {x y : ℂ} (hx : ‖x‖ < ε / 2) (hy : ‖y‖ < ε / 2)
    (h : claspReparam c u b (s, x) = claspReparam c u b' (t, y)) :
    b = b' ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hε : 0 < ε := by linarith [norm_nonneg x]
  refine reparam_eq_imp (A := fun b => claspAffTube 1 b) (ε := ε) (δ := ε / 2) hA
    (θ := fun t => t + u * (hopfAngle t - t)) (m := fun t => 1 + u * (claspScale c t - 1))
    ?_ ?_ ?_ ?_ ?_ hx hy h
  · intro a a' haa'
    have h1 := strictMono_hopfAngle haa'
    change a + u * (hopfAngle a - a) < a' + u * (hopfAngle a' - a')
    nlinarith [mul_nonneg hu.1 (sub_nonneg.2 h1.le), mul_nonneg (sub_nonneg.2 hu.2)
      (sub_nonneg.2 haa'.le), hu.1, hu.2]
  · intro a
    rw [hopfAngle_add_two_pi]
    ring
  · intro a
    have h1 := claspScale_pos hc a
    nlinarith [mul_nonneg hu.1 h1.le, hu.1, hu.2]
  · intro a
    rw [claspScale_add_two_pi]
  · intro a
    have h1 := claspScale_le_two hc4 a
    have h2 : 1 + u * (claspScale c a - 1) ≤ 2 := by nlinarith [hu.1, hu.2]
    nlinarith

/-- The members of the reparametrisation family have injective differential on the discs of half
the radius on which the tubes `Clasper.claspAffTube 1 b` have. -/
theorem injective_fderiv_claspReparam {ε : ℝ}
    (hA : ∀ (b : Bool) (t : ℝ) (x : ℂ), ‖x‖ < ε → Injective (fderiv ℝ (claspAffTube 1 b) (t, x)))
    {c u : ℝ} (hc : 0 < c) (hc4 : c ≤ 1 / 4) (hu : u ∈ Icc (0 : ℝ) 1) (b : Bool) (t : ℝ) {x : ℂ}
    (hx : ‖x‖ < ε / 2) : Injective (fderiv ℝ (claspReparam c u b) (t, x)) := by
  have hm1 := claspScale_pos hc t
  have hm2 := claspScale_le_two hc4 t
  have hm0 : 0 < 1 + u * (claspScale c t - 1) := by nlinarith [mul_nonneg hu.1 hm1.le, hu.1, hu.2]
  have hmle : 1 + u * (claspScale c t - 1) ≤ 2 := by nlinarith [hu.1, hu.2]
  have hnorm : ‖((1 + u * (claspScale c t - 1) : ℝ) : ℂ) * x‖ < ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm0]
    nlinarith [norm_nonneg x]
  have hθ : HasDerivAt (fun t => t + u * (hopfAngle t - t))
      (1 + u * (deriv hopfAngle t - 1)) t :=
    (hasDerivAt_id t).add ((((contDiff_hopfAngle.differentiable (by simp) t).hasDerivAt.sub
      (hasDerivAt_id t)).const_mul u))
  have hθ' : 1 + u * (deriv hopfAngle t - 1) ≠ 0 := by
    have h1 := deriv_hopfAngle_pos t
    nlinarith [mul_nonneg hu.1 h1.le, hu.1, hu.2]
  have hm : HasDerivAt (fun t => 1 + u * (claspScale c t - 1))
      (u * deriv (claspScale c) t) t := by
    have h := ((((contDiff_claspScale c).differentiable (by simp) t).hasDerivAt.sub_const
      1).const_mul u).const_add 1
    exact h
  exact injective_fderiv_reparam (A := claspAffTube 1 b)
    (θ := fun t => t + u * (hopfAngle t - t)) (m := fun t => 1 + u * (claspScale c t - 1))
    ((contDiff_claspAffTube 1 b).differentiable (by simp) _) (hA b _ _ hnorm) hθ hθ' hm hm0.ne'

/-! ### The diffeomorphism onto the Clifford position -/

/-- The point `(0, 13/5)` of the band, fixed by the half turn `stdFlip false`, about which the
regular neighbourhood of the one-edge clasper is star-shaped. -/
def claspCentre : ℝ × ℂ := ((0 : ℝ), (13 / 5 : ℂ))

/-- `Clasper.exists_diffeomorph_of_tubeFamily` with the unit ball about the centre of the
homothety as the open set: it suffices that the homothetic images of the closed tubes stay at
distance less than `1` from the centre. -/
theorem exists_diffeomorph_of_tubeFamily_ball {ι : Type*} [Finite ι]
    {K : ℝ → ι → ℝ × ℂ → ℝ × ℂ}
    (hK : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => K p.1 i p.2)
    (hper : ∀ u i t x, K u i (t + 2 * Real.pi, x) = K u i (t, x))
    {ε r : ℝ} (hr : 0 < r) (hrε : r < ε)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t x y, ‖x‖ < ε → ‖y‖ < ε →
      K u i (s, x) = K u j (t, y) → i = j ∧ x = y ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hinv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ < ε → Injective (fderiv ℝ (K u i) (t, x)))
    (c₀ : ℝ × ℂ) {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t x, ‖x‖ ≤ r → lam * ‖K u i (t, x) - c₀‖ < 1) :
    ∃ ψ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ),
      (∀ i t x, ‖x‖ ≤ r →
        ψ (c₀ + lam • (K 0 i (t, x) - c₀)) = c₀ + lam • (K 1 i (t, x) - c₀)) ∧
      (∀ p, 1 ≤ ‖p - c₀‖ → ψ p = p) ∧ ∀ p, 0 < (fderiv ℝ ψ p).det := by
  have hW : IsOpen {p : ℝ × ℂ | ‖p - c₀‖ < 1} :=
    isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  obtain ⟨ψ, h1, h2, h3⟩ := exists_diffeomorph_of_tubeFamily hK hper hr hrε hinj hinv c₀ hlam hW
    (fun u hu i t x hx => by
      change ‖c₀ + lam • (K u i (t, x) - c₀) - c₀‖ < 1
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
      exact hB u hu i t x hx)
  exact ⟨ψ, h1, fun p hp => h2 p (by simpa using hp), h3⟩

/-! ### The affine change of coordinates -/

/-- The inverse of the affine map `Clasper.hopfXi`. -/
def hopfXiSymm (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.2.im / 2, ⟨(1 + Real.sqrt 2 - p.2.re) / Real.sqrt 2, p.1 - p.2.im / 2⟩)

theorem hopfXiSymm_hopfXi (p : ℝ × ℂ) : hopfXiSymm (hopfXi p) = p := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [hopfXiSymm, hopfXi]
  · simp only [hopfXiSymm, hopfXi]
    field_simp
    ring
  · simp [hopfXiSymm, hopfXi]

theorem hopfXi_hopfXiSymm (p : ℝ × ℂ) : hopfXi (hopfXiSymm p) = p := by
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [hopfXiSymm, hopfXi]
  · simp only [hopfXiSymm, hopfXi]
    field_simp
    ring
  · simp only [hopfXiSymm, hopfXi]
    ring

theorem contDiff_hopfXiSymm : ContDiff ℝ ∞ hopfXiSymm := by
  have h : hopfXiSymm = fun p : ℝ × ℂ => (p.2.im / 2,
      (((1 + Real.sqrt 2 - p.2.re) / Real.sqrt 2 : ℝ) : ℂ) +
        ((p.1 - p.2.im / 2 : ℝ) : ℂ) * Complex.I) := by
    funext p
    refine Prod.ext rfl (Complex.ext ?_ ?_) <;> simp [hopfXiSymm]
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  rw [h]
  exact (him.div_const 2).prodMk
    ((Complex.ofRealCLM.contDiff.comp ((contDiff_const.sub hre).div_const _)).add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.sub (him.div_const 2))).mul contDiff_const))

theorem hopfXi_add (x a : ℝ × ℂ) : hopfXi (x + a) = hopfXi x + (hopfXi a - hopfXi 0) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_)
  · simp [hopfXi]; ring
  · simp [hopfXi]; ring
  · simp [hopfXi]; ring

theorem claspShrink_zero (lam η : ℝ) (b : Bool) (x : ℝ × ℂ) :
    claspShrink lam η 0 b x = if b then stdFlip false (stdTube x) else stdTube x := by
  cases b <;> simp [claspShrink]

theorem claspShrink_one (lam η : ℝ) (b : Bool) (x : ℝ × ℂ) :
    claspShrink lam η 1 b x = claspCentre + lam •
      ((if b then stdFlip false (stdTube (x.1, ((20 * η : ℝ) : ℂ) * x.2))
        else stdTube (x.1, ((20 * η : ℝ) : ℂ) * x.2)) - claspCentre) := by
  have h1 : (1 : ℝ) - 1 * (1 - lam) = lam := by ring
  have h2 : (1 : ℝ) - 1 * (1 - 20 * η) = 20 * η := by ring
  simp only [claspShrink, claspCentre, h1, h2]

/-- The determinant of the derivative of a composite of two diffeomorphisms of `ℝ × ℂ` with
positive Jacobian determinants is positive. -/
theorem det_fderiv_trans_pos
    (ψ₁ ψ₂ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ))
    (h₁ : ∀ p, 0 < (fderiv ℝ ψ₁ p).det) (h₂ : ∀ p, 0 < (fderiv ℝ ψ₂ p).det) (p : ℝ × ℂ) :
    0 < (fderiv ℝ (ψ₁.trans ψ₂) p).det := by
  have hd1 : DifferentiableAt ℝ ψ₁ p :=
    (contMDiff_iff_contDiff.mp ψ₁.contMDiff).differentiable (by simp) p
  have hd2 : DifferentiableAt ℝ ψ₂ (ψ₁ p) :=
    (contMDiff_iff_contDiff.mp ψ₂.contMDiff).differentiable (by simp) _
  have h : fderiv ℝ (ψ₁.trans ψ₂) p = (fderiv ℝ ψ₂ (ψ₁ p)).comp (fderiv ℝ ψ₁ p) :=
    fderiv_comp p hd2 hd1
  rw [h]
  change 0 < LinearMap.det ((fderiv ℝ ψ₂ (ψ₁ p) : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)).comp
    (fderiv ℝ ψ₁ p : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)))
  rw [LinearMap.det_comp]
  exact mul_pos (h₂ _) (h₁ p)

/-- **The diffeomorphism onto the Clifford position.**  For every radius `R` there are a
diffeomorphism `Θ` of `ℝ × ℂ` with positive Jacobian determinant, equal to the identity outside
the regular neighbourhood of the one-edge clasper, a ratio `lam` and a width `η` such that the
map `q ↦ c + lam (hopfXi q - c)`, `c = (0, 13/5)`, carries the ball of radius `R` into the unit
ball about `c`, and `Θ` carries the two standard solid tori, on the closed unit discs, onto the
images under this map of the two tubes of width `η/4` of the Hopf link in Clifford position (the
second one with both coordinates reflected), as parametrised. -/
theorem exists_diffeomorph_clasp (R : ℝ) :
    ∃ (Θ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ)) (lam η : ℝ), 0 < lam ∧ 0 < η ∧
      η ≤ 1 ∧ (∀ q : ℝ × ℂ, ‖q‖ ≤ R → lam * ‖hopfXi q - claspCentre‖ < 1) ∧
      (∀ p, p ∉ diskLeafDomain ∪ stdFlip false '' diskLeafDomain → Θ p = p) ∧
      (∀ p, 0 < (fderiv ℝ Θ p).det) ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
        Θ (stdTube (t, w)) =
            claspCentre + lam • (hopfXi (hopfTube (η / 4) false (t, w)) - claspCentre) ∧
          Θ (stdFlip false (stdTube (t, w))) = claspCentre +
            lam • (hopfXi (hopfTube (η / 4) true (-t, (starRingEnd ℂ) w)) - claspCentre) := by
  obtain ⟨εM, hεM, hM⟩ := exists_pos_claspAffTube
  obtain ⟨εF, hεF, hF⟩ := exists_pos_claspBlend
  set η : ℝ := min (εM / 4) (min (εF / 2) (1 / 20)) with hη_def
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hηM : η ≤ εM / 4 := min_le_left _ _
  have hηF : η ≤ εF / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη20 : η ≤ 1 / 20 := (min_le_right _ _).trans (min_le_right _ _)
  -- bounds for the tracks of the families
  obtain ⟨BM, hBM0, hBM⟩ := exists_forall_norm_sub_le (K := claspAffTube)
    (fun b => (contDiff_claspAffTube_family b).continuous) claspAffTube_add_two_pi η claspCentre
  obtain ⟨BR, hBR0, hBR⟩ := exists_forall_norm_sub_le (K := claspReparam (1 / 4))
    (fun b => (contDiff_claspReparam _ b).continuous) (claspReparam_add_two_pi _) η claspCentre
  obtain ⟨BF, hBF0, hBF⟩ := exists_forall_norm_sub_le (K := claspBlend (1 / 4))
    (fun b => (contDiff_claspBlend (by norm_num) le_rfl b).continuous)
    (claspBlend_add_two_pi _) η claspCentre
  obtain ⟨BX, hBX⟩ := (isCompact_closedBall (0 : ℝ × ℂ) R).exists_bound_of_continuousOn
    (f := fun q => hopfXi q - claspCentre)
    (contDiff_hopfXi.continuous.sub continuous_const).continuousOn
  have hBX0 : 0 ≤ max BX 0 := le_max_right _ _
  set B : ℝ := BM + BR + BF + max BX 0 + 1 with hB_def
  have hBpos : 0 < B := by positivity
  set lam : ℝ := 1 / B with hlam_def
  have hlam : 0 < lam := by positivity
  have hlam1 : lam ≤ 1 := by
    rw [hlam_def, div_le_one hBpos]
    linarith
  have hsmall : ∀ a : ℝ, a ≤ BM + BR + BF + max BX 0 → lam * a < 1 := by
    intro a ha
    rw [hlam_def, one_div, inv_mul_lt_iff₀ hBpos]
    linarith
  -- the four diffeomorphisms
  obtain ⟨ψS, hS, hSN, hSdet⟩ := exists_diffeomorph_of_tubeFamily (K := claspShrink lam η)
    (contDiff_claspShrink lam η) (claspShrink_add_two_pi lam η) (ε := 2) (r := 1) one_pos
    one_lt_two
    (fun u hu b b' s t x y hx hy h =>
      claspShrink_eq_imp hlam hlam1 hη (by linarith) hu hx hy h)
    (fun u hu b t x hx => injective_fderiv_claspShrink hlam hlam1 hη (by linarith) hu b t hx)
    claspCentre one_pos isOpen_diskLeafDomain_union
    (fun u hu b t x hx => by
      rw [one_smul, add_sub_cancel]
      exact claspShrink_mem hlam hlam1 hη (by linarith) hu b t hx)
  have hS' : ∀ (b : Bool) (t : ℝ) (x : ℂ), ‖x‖ ≤ 1 →
      ψS (if b then stdFlip false (stdTube (t, x)) else stdTube (t, x)) = claspCentre + lam •
        ((if b then stdFlip false (stdTube (t, ((20 * η : ℝ) : ℂ) * x))
          else stdTube (t, ((20 * η : ℝ) : ℂ) * x)) - claspCentre) := by
    intro b t x hx
    have h := hS b t x hx
    rw [one_smul, one_smul, add_sub_cancel, add_sub_cancel, claspShrink_zero,
      claspShrink_one] at h
    exact h
  obtain ⟨ψM, hMt, hMid, hMdet⟩ := exists_diffeomorph_of_tubeFamily_ball (K := claspAffTube)
    contDiff_claspAffTube_family claspAffTube_add_two_pi hη (by linarith : η < εM)
    (fun u hu => (hM u hu).1) (fun u hu => (hM u hu).2) claspCentre hlam
    (fun u hu b t x hx => hsmall _ ((hBM u hu b t x hx).trans (by linarith)))
  obtain ⟨ψR, hRt, hRid, hRdet⟩ := exists_diffeomorph_of_tubeFamily_ball
    (K := claspReparam (1 / 4)) (contDiff_claspReparam _) (claspReparam_add_two_pi _) hη
    (by linarith : η < εM / 2)
    (fun u hu b b' s t x y hx hy h =>
      claspReparam_eq_imp (hM 1 ⟨zero_le_one, le_rfl⟩).1 (by norm_num) le_rfl hu hx hy h)
    (fun u hu b t x hx =>
      injective_fderiv_claspReparam (hM 1 ⟨zero_le_one, le_rfl⟩).2 (by norm_num) le_rfl hu b t hx)
    claspCentre hlam
    (fun u hu b t x hx => hsmall _ ((hBR u hu b t x hx).trans (by linarith)))
  obtain ⟨ψF, hFt, hFid, hFdet⟩ := exists_diffeomorph_of_tubeFamily_ball
    (K := claspBlend (1 / 4)) (contDiff_claspBlend (by norm_num) le_rfl)
    (claspBlend_add_two_pi _) hη (by linarith : η < εF)
    (fun u hu => (hF u hu).1) (fun u hu => (hF u hu).2) claspCentre hlam
    (fun u hu b t x hx => hsmall _ ((hBF u hu b t x hx).trans (by linarith)))
  refine ⟨ψS.trans (ψM.trans (ψR.trans ψF)), lam, η, hlam, hη, by linarith, ?_, ?_, ?_, ?_⟩
  · intro q hq
    have h := hBX q (by simpa [Metric.mem_closedBall, dist_zero_right] using hq)
    exact hsmall _ (by linarith [le_max_left BX 0])
  · intro p hp
    have h1 : 1 ≤ ‖p - claspCentre‖ := by
      by_contra h
      exact hp (mem_diskLeafDomain_union_of_norm_lt (not_le.1 h))
    change ψF (ψR (ψM (ψS p))) = p
    rw [hSN p hp, hMid p h1, hRid p h1, hFid p h1]
  · exact det_fderiv_trans_pos _ _ hSdet
      (det_fderiv_trans_pos _ _ hMdet (det_fderiv_trans_pos _ _ hRdet hFdet))
  · intro t w hw
    have hx : ‖(η : ℂ) * w‖ ≤ η := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      nlinarith [norm_nonneg w]
    have key : ∀ b : Bool,
        ψF (ψR (ψM (ψS (if b then stdFlip false (stdTube (t, w)) else stdTube (t, w))))) =
          claspCentre + lam • (claspTube (1 / 4) b (t, (η : ℂ) * w) - claspCentre) := by
      intro b
      have e0 : (if b then stdFlip false (stdTube (t, ((20 * η : ℝ) : ℂ) * w))
          else stdTube (t, ((20 * η : ℝ) : ℂ) * w)) = claspAffTube 0 b (t, (η : ℂ) * w) := by
        have h := claspCore_zero_add b t ((η : ℂ) * w)
        have h20 : (20 : ℂ) * ((η : ℂ) * w) = ((20 * η : ℝ) : ℂ) * w := by
          push_cast
          ring
        rw [h20] at h
        exact h.symm
      rw [hS' b t w hw, e0, hMt b t _ hx, ← claspReparam_zero (1 / 4), hRt b t _ hx,
        claspReparam_one, ← claspBlend_zero_left, hFt b t _ hx,
        claspBlend_one _ _ _ (hx.trans (by linarith))]
    have e4 : (1 / 4 : ℝ) * η = η / 4 := by ring
    constructor
    · have h := key false
      simp only [Bool.false_eq_true, if_false] at h
      change ψF (ψR (ψM (ψS (stdTube (t, w))))) = _
      rw [h]
      simp only [claspTube, Bool.false_eq_true, if_false, hopfTube_mul, e4]
    · have h := key true
      simp only [if_true] at h
      change ψF (ψR (ψM (ψS (stdFlip false (stdTube (t, w)))))) = _
      rw [h]
      have hc : (starRingEnd ℂ) ((η : ℂ) * w) = (η : ℂ) * (starRingEnd ℂ) w := by
        rw [map_mul, Complex.conj_ofReal]
      simp only [claspTube, if_true, hc, hopfTube_mul, e4]

/-! ### The surgery map -/

/-- The derivative of an affine map is the same at all points. -/
theorem fderiv_eq_of_affine {A : ℝ × ℂ → ℝ × ℂ}
    (haff : ∀ x a, A (x + a) = A x + (A a - A 0)) (a : ℝ × ℂ) :
    fderiv ℝ A a = fderiv ℝ A 0 := by
  have h1 : fderiv ℝ (fun y => A (y + a)) 0 = fderiv ℝ A (0 + a) := fderiv_comp_add_right a
  have h2 : (fun y => A (y + a)) = fun y => A y + (A a - A 0) := funext fun y => haff y a
  rw [h2, fderiv_add_const, zero_add] at h1
  exact h1.symm

/-- For an affine map `A` with inverse `B`, the Jacobian determinants of `A` and `B`, at any two
points, have product `1`. -/
theorem det_fderiv_mul_det_fderiv_of_affine {A B : ℝ × ℂ → ℝ × ℂ} (hA : Differentiable ℝ A)
    (hB : Differentiable ℝ B) (hAB : ∀ y, A (B y) = y)
    (haff : ∀ x a, A (x + a) = A x + (A a - A 0)) (x y : ℝ × ℂ) :
    (fderiv ℝ A x).det * (fderiv ℝ B y).det = 1 := by
  have h1 : fderiv ℝ A x = fderiv ℝ A (B y) := by
    rw [fderiv_eq_of_affine haff x, fderiv_eq_of_affine haff (B y)]
  have h2 : (fderiv ℝ A (B y)).comp (fderiv ℝ B y) = ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
    rw [← fderiv_comp y (hA _) (hB y)]
    have : A ∘ B = id := funext hAB
    rw [this, fderiv_id]
  rw [h1]
  have h3 := congrArg ContinuousLinearMap.det h2
  change LinearMap.det ((fderiv ℝ A (B y) : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)).comp
    (fderiv ℝ B y : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))) = _ at h3
  rw [LinearMap.det_comp] at h3
  rw [h3]
  simp [ContinuousLinearMap.det]

/-- The core circles of the Hopf link form a closed set. -/
theorem isClosed_hopfCores : IsClosed hopfCores := by
  have h0 : Continuous fun t : ℝ => hopfTube 1 false (t, 0) := by
    have h : (fun t : ℝ => hopfTube 1 false (t, 0)) = fun t : ℝ =>
        (-Real.sin t / (Real.sqrt 2 - Real.cos t),
          Complex.exp (t * Complex.I) / ((Real.sqrt 2 - Real.cos t : ℝ) : ℂ)) :=
      funext fun t => hopfTube_false_zero 1 t
    rw [h]
    have hd : Continuous fun t : ℝ => Real.sqrt 2 - Real.cos t := by fun_prop
    refine Continuous.prodMk ?_ ?_
    · exact (Real.continuous_sin.neg).div hd fun t => (sqrt_two_sub_cos_pos t).ne'
    · refine Continuous.div (by fun_prop) (Complex.continuous_ofReal.comp hd) fun t => ?_
      exact_mod_cast (sqrt_two_sub_cos_pos t).ne'
  have h1 : Continuous fun t : ℝ => hopfTube 1 true (t, 0) := by
    have h : (fun t : ℝ => hopfTube 1 true (t, 0)) = fun t : ℝ =>
        ((hopfTube 1 false (t, 0)).1, -(hopfTube 1 false (t, 0)).2) :=
      funext fun t => hopfTube_true 1 (t, 0)
    rw [h]
    exact h0.fst.prodMk h0.snd.neg
  have hp : ∀ b, Periodic (fun t : ℝ => hopfTube 1 b (t, 0)) (2 * Real.pi) := fun b t =>
    hopfTube_add_two_pi 1 b t 0
  exact (((hp false).compact_of_continuous Real.two_pi_pos.ne' h0).isClosed).union
    (((hp true).compact_of_continuous Real.two_pi_pos.ne' h1).isClosed)

/-- The second standard solid torus with both coordinates reflected, in coordinates. -/
theorem stdFlip_stdTube_neg_conj (q : ℝ × ℂ) :
    stdFlip false (stdTube (-q.1, (starRingEnd ℂ) q.2)) =
      (Real.sin (3 * q.1) * 4⁻¹ + q.2.im * 20⁻¹,
        21 / 5 - ((2 + q.2.re * 20⁻¹ : ℝ) : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I))) := by
  refine Prod.ext ?_ ?_
  · simp only [stdFlip, stdTube, Bool.false_eq_true, if_false, Complex.conj_im, mul_neg,
      Real.sin_neg]
    ring
  · simp only [stdFlip, stdTube, Bool.false_eq_true, if_false, Complex.conj_re,
      Complex.ofReal_neg, neg_mul]
    push_cast
    ring

/-- The Jacobian determinant of the second standard solid torus with both coordinates reflected,
`(s, v) ↦ stdFlip false (stdTube (-s, conj v))`, is `(2 + Re v / 20) / 400` at `(s, v)`. -/
theorem det_fderiv_stdFlip_stdTube_neg_conj (p : ℝ × ℂ) :
    (fderiv ℝ (fun q : ℝ × ℂ => stdFlip false (stdTube (-q.1, (starRingEnd ℂ) q.2))) p).det =
      (2 + p.2.re / 20) / 400 := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => y.1) (ContinuousLinearMap.fst ℝ ℝ ℂ) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => y.2) (ContinuousLinearMap.snd ℝ ℝ ℂ) p :=
    hasFDerivAt_snd
  have hsin : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => Real.sin (3 * y.1) * 4⁻¹) _ p :=
    (h1.const_mul 3).sin.mul_const (4⁻¹ : ℝ)
  have him : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => y.2.im * 20⁻¹) _ p :=
    (Complex.imCLM.hasFDerivAt.comp p h2).mul_const (20⁻¹ : ℝ)
  have hre : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => 2 + y.2.re * 20⁻¹) _ p :=
    ((Complex.reCLM.hasFDerivAt.comp p h2).mul_const (20⁻¹ : ℝ)).const_add 2
  have hρ : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => ((2 + y.2.re * 20⁻¹ : ℝ) : ℂ)) _ p :=
    HasFDerivAt.comp (𝕜 := ℝ) p Complex.ofRealCLM.hasFDerivAt hre
  have hexp : HasFDerivAt (𝕜 := ℝ) (fun y : ℝ × ℂ => Complex.exp (-((y.1 : ℂ) * Complex.I))) _ p :=
    ((HasFDerivAt.comp (𝕜 := ℝ) p Complex.ofRealCLM.hasFDerivAt h1).mul_const Complex.I).neg.cexp
  have h := (hsin.add him).prodMk ((hρ.mul hexp).const_sub (21 / 5 : ℂ))
  have hst : HasFDerivAt (𝕜 := ℝ) (fun q : ℝ × ℂ => (Real.sin (3 * q.1) * 4⁻¹ + q.2.im * 20⁻¹,
      21 / 5 - ((2 + q.2.re * 20⁻¹ : ℝ) : ℂ) * Complex.exp (-((q.1 : ℂ) * Complex.I)))) _ p := h
  rw [show (fun q : ℝ × ℂ => stdFlip false (stdTube (-q.1, (starRingEnd ℂ) q.2))) = _ from
    funext stdFlip_stdTube_neg_conj, hst.fderiv]
  have hcs : Real.sin p.1 ^ 2 + Real.cos p.1 ^ 2 = 1 := Real.sin_sq_add_cos_sq p.1
  have e1 : Complex.exp (-((p.1 : ℂ) * Complex.I)) =
      Complex.exp (((-p.1 : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring_nf
  rw [ContinuousLinearMap.det, Manifold3.det_eq_det_matrix, Matrix.det_fin_three]
  simp [Manifold3.realComplexBasis_repr_zero, Manifold3.realComplexBasis_repr_one,
    Manifold3.realComplexBasis_repr_two, Manifold3.realComplexBasis_zero,
    Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, e1,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_neg]
  linear_combination ((2 + p.2.re / 20) / 400) * hcs

/-- The determinant of a composite of two continuous linear maps is the product of the
determinants. -/
theorem det_comp_eq (L₁ L₂ : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ)) : (L₁.comp L₂).det = L₁.det * L₂.det :=
  LinearMap.det_comp _ _

/-- The inverse of a diffeomorphism of `ℝ × ℂ` with positive Jacobian determinant has positive
Jacobian determinant. -/
theorem det_fderiv_symm_pos (Θ : (ℝ × ℂ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℂ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ))
    (h : ∀ p, 0 < (fderiv ℝ Θ p).det) (y : ℝ × ℂ) : 0 < (fderiv ℝ Θ.symm y).det := by
  have hd1 : DifferentiableAt ℝ Θ.symm y :=
    (contMDiff_iff_contDiff.mp Θ.symm.contMDiff).differentiable (by simp) y
  have hd2 : DifferentiableAt ℝ Θ (Θ.symm y) :=
    (contMDiff_iff_contDiff.mp Θ.contMDiff).differentiable (by simp) _
  have h1 : (fderiv ℝ Θ (Θ.symm y)).comp (fderiv ℝ Θ.symm y) =
      ContinuousLinearMap.id ℝ (ℝ × ℂ) := by
    rw [← fderiv_comp y hd2 hd1]
    have : (Θ : ℝ × ℂ → ℝ × ℂ) ∘ Θ.symm = id := funext Θ.apply_symm_apply
    rw [this, fderiv_id]
  have h2 := congrArg ContinuousLinearMap.det h1
  rw [det_comp_eq] at h2
  have h3 : (ContinuousLinearMap.id ℝ (ℝ × ℂ)).det = 1 := by simp [ContinuousLinearMap.det]
  rw [h3] at h2
  have h4 := h (Θ.symm y)
  by_contra hneg
  nlinarith [not_lt.1 hneg]

/-- Angles that differ by a multiple of `2π` have the same exponential. -/
theorem exp_mul_I_eq_of_eq_add {s s' : ℝ} {m : ℤ} (h : s = s' + m * (2 * Real.pi)) :
    Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((s' : ℂ) * Complex.I) := by
  have e : ((s : ℝ) : ℂ) * Complex.I = (s' : ℂ) * Complex.I + m * (2 * Real.pi * Complex.I) := by
    rw [h]; push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **A surgery map for the clasp.**  There are a map `f` of `ℝ × ℂ` and two parametrised solid
tori `ν x` such that `f` is the identity outside a compact subset of the neighbourhood
`diskLeafDomain ∪ stdFlip false '' diskLeafDomain` of the standard one-edge clasper, restricts to
an orientation-preserving diffeomorphism of the complement of the cores of the two clasped solid
tori `stdTube` and `stdFlip false ∘ stdTube` onto the complement of the cores of the `ν x`, which
are smooth, orientation-preserving, jointly injective and fill the holes, and carries the
parallel `t ↦ κ x (t, r e^{iφ})` of every torus of radius `0 < r < 1` to a meridian of the new
solid torus: `f (κ x (t, r e^{iφ})) = ν x (-φ, r e^{it})`.  These are the clauses of
`Clasper.GraphClasper.IsSurgeryMap` for the solid tori of an edge in the standard model. -/
theorem exists_hopfClasp_surgeryMap :
    ∃ (f : ℝ × ℂ → ℝ × ℂ) (ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ),
      (∃ K, IsCompact K ∧ K ⊆ diskLeafDomain ∪ stdFlip false '' diskLeafDomain ∧
        ∀ p, p ∉ K → f p = p) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ f
        (GraphClasper.tubeCores fun x : Fin 1 × Bool =>
          if x.2 then stdFlip false ∘ stdTube else stdTube)ᶜ ∧
      Set.InjOn f (GraphClasper.tubeCores fun x : Fin 1 × Bool =>
          if x.2 then stdFlip false ∘ stdTube else stdTube)ᶜ ∧
      (∀ p ∈ (GraphClasper.tubeCores fun x : Fin 1 × Bool =>
          if x.2 then stdFlip false ∘ stdTube else stdTube)ᶜ,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) f p) ∧
      (∀ x, ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (ν x) (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) ∧
      (∀ x, ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
          (ν x) q) ∧
      (∀ x x', ∀ q ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1, ∀ q' ∈ Set.univ ×ˢ Metric.ball (0 : ℂ) 1,
        ν x q = ν x' q' → x = x' ∧ q.2 = q'.2 ∧
          Complex.exp ((q.1 : ℂ) * Complex.I) = Complex.exp ((q'.1 : ℂ) * Complex.I)) ∧
      (∀ x (s : ℝ), ν x (s, 0) ∉ f '' (GraphClasper.tubeCores fun x : Fin 1 × Bool =>
          if x.2 then stdFlip false ∘ stdTube else stdTube)ᶜ) ∧
      (f '' (GraphClasper.tubeCores fun x : Fin 1 × Bool =>
          if x.2 then stdFlip false ∘ stdTube else stdTube)ᶜ ∪
        ⋃ x, ν x '' (Set.univ ×ˢ Metric.ball (0 : ℂ) 1)) = Set.univ ∧
      ∀ (x : Fin 1 × Bool) (t φ r : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 →
        f ((if x.2 then stdFlip false ∘ stdTube else stdTube)
            (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
          ν x (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) := by
  obtain ⟨F, R, hFid, hFsm, hFinj, hFim, hFdet, hFform⟩ := exists_hopfSurgery
  obtain ⟨Θ, lam, η, hlam, hη, hη1, hball, hΘid, hΘdet, hΘtube⟩ := exists_diffeomorph_clasp R
  have hΘsm : ContDiff ℝ ∞ Θ := contMDiff_iff_contDiff.mp Θ.contMDiff
  have hΘsm' : ContDiff ℝ ∞ Θ.symm := contMDiff_iff_contDiff.mp Θ.symm.contMDiff
  -- the affine map and its inverse
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ × ℂ → ℝ × ℂ,
      ∀ q, A q = claspCentre + lam • (hopfXi q - claspCentre) := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ × ℂ → ℝ × ℂ,
      ∀ p, B p = hopfXiSymm (claspCentre + lam⁻¹ • (p - claspCentre)) := ⟨_, fun _ => rfl⟩
  have hAB : ∀ p, A (B p) = p := fun p => by
    rw [hA_def, hB_def, hopfXi_hopfXiSymm, add_sub_cancel_left, smul_smul,
      mul_inv_cancel₀ hlam.ne', one_smul, add_sub_cancel]
  have hBA : ∀ q, B (A q) = q := fun q => by
    rw [hA_def, hB_def, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul,
      add_sub_cancel, hopfXiSymm_hopfXi]
  have hAsm : ContDiff ℝ ∞ A := by
    rw [show A = fun q => claspCentre + lam • (hopfXi q - claspCentre) from funext hA_def]
    exact contDiff_const.add ((contDiff_hopfXi.sub contDiff_const).const_smul lam)
  have hBsm : ContDiff ℝ ∞ B := by
    rw [show B = fun p => hopfXiSymm (claspCentre + lam⁻¹ • (p - claspCentre)) from
      funext hB_def]
    exact contDiff_hopfXiSymm.comp
      (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul lam⁻¹))
  have haff : ∀ x a, A (x + a) = A x + (A a - A 0) := fun x a => by
    rw [hA_def, hA_def, hA_def, hA_def, hopfXi_add x a]
    module
  -- the change of coordinates `Φ` onto the Clifford position, and its inverse `Ψ`
  obtain ⟨Φ, hΦ_def⟩ : ∃ Φ : ℝ × ℂ → ℝ × ℂ, ∀ p, Φ p = B (Θ p) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ψ, hΨ_def⟩ : ∃ Ψ : ℝ × ℂ → ℝ × ℂ, ∀ q, Ψ q = Θ.symm (A q) := ⟨_, fun _ => rfl⟩
  have hΨΦ : ∀ p, Ψ (Φ p) = p := fun p => by
    rw [hΨ_def, hΦ_def, hAB, Diffeomorph.symm_apply_apply]
  have hΦΨ : ∀ q, Φ (Ψ q) = q := fun q => by
    rw [hΨ_def, hΦ_def, Diffeomorph.apply_symm_apply, hBA]
  have hΦsm : ContDiff ℝ ∞ Φ := by
    rw [show Φ = fun p => B (Θ p) from funext hΦ_def]
    exact hBsm.comp hΘsm
  have hΨsm : ContDiff ℝ ∞ Ψ := by
    rw [show Ψ = fun q => Θ.symm (A q) from funext hΨ_def]
    exact hΘsm'.comp hAsm
  have hΦ0 : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 →
      Φ (stdTube (t, w)) = hopfTube (η / 4) false (t, w) := fun t w hw => by
    rw [hΦ_def, (hΘtube t w hw).1, ← hA_def, hBA]
  have hΦ1 : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Φ (stdFlip false (stdTube (t, w))) =
      hopfTube (η / 4) true (-t, (starRingEnd ℂ) w) := fun t w hw => by
    rw [hΦ_def, (hΘtube t w hw).2, ← hA_def, hBA]
  have hc0 : ∀ (c : ℝ) (b : Bool) (t : ℝ), hopfTube c b (t, 0) = hopfTube 1 b (t, 0) :=
    fun c b t => by
      cases b
      · rw [hopfTube_false_zero, hopfTube_false_zero]
      · rw [hopfTube_true, hopfTube_true, hopfTube_false_zero, hopfTube_false_zero]
  -- the cores
  set κ : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ :=
    fun x => if x.2 then stdFlip false ∘ stdTube else stdTube with hκ_def
  have hcore : ∀ p, p ∈ GraphClasper.tubeCores κ ↔ Φ p ∈ hopfCores := by
    intro p
    constructor
    · intro hp
      obtain ⟨⟨i, b⟩, t, rfl⟩ := mem_iUnion.1 hp
      cases b
      · refine Or.inl ⟨t, ?_⟩
        change hopfTube 1 false (t, 0) = Φ (stdTube (t, 0))
        rw [hΦ0 t 0 (by simp)]
        exact (hc0 _ _ _).symm
      · refine Or.inr ⟨-t, ?_⟩
        change hopfTube 1 true (-t, 0) = Φ (stdFlip false (stdTube (t, 0)))
        rw [hΦ1 t 0 (by simp), map_zero]
        exact (hc0 _ _ _).symm
    · rintro (⟨t, ht⟩ | ⟨t, ht⟩)
      · have h1 : Φ p = Φ (stdTube (t, 0)) := by
          rw [hΦ0 t 0 (by simp), hc0]; exact ht.symm
        have h2 : p = stdTube (t, 0) := by rw [← hΨΦ p, h1, hΨΦ]
        exact mem_iUnion.2 ⟨((0 : Fin 1), false), t, h2.symm⟩
      · have h1 : Φ p = Φ (stdFlip false (stdTube (-t, 0))) := by
          rw [hΦ1 (-t) 0 (by simp), map_zero, neg_neg, hc0]; exact ht.symm
        have h2 : p = stdFlip false (stdTube (-t, 0)) := by rw [← hΨΦ p, h1, hΨΦ]
        exact mem_iUnion.2 ⟨((0 : Fin 1), true), -t, h2.symm⟩
  have hmaps : ∀ p, p ∈ (GraphClasper.tubeCores κ)ᶜ ↔ Φ p ∈ hopfCoresᶜ :=
    fun p => not_congr (hcore p)
  -- the surgery map
  obtain ⟨f, hf_def⟩ : ∃ f : ℝ × ℂ → ℝ × ℂ, ∀ p, f p = Ψ (F (Φ p)) := ⟨_, fun _ => rfl⟩
  have hfim : f '' (GraphClasper.tubeCores κ)ᶜ = (GraphClasper.tubeCores κ)ᶜ := by
    apply Subset.antisymm
    · rintro _ ⟨p, hp, rfl⟩
      rw [hmaps, hf_def, hΦΨ, ← hFim]
      exact mem_image_of_mem F ((hmaps p).1 hp)
    · intro y hy
      have h1 : Φ y ∈ F '' hopfCoresᶜ := by rw [hFim]; exact (hmaps y).1 hy
      obtain ⟨q, hq, hqy⟩ := h1
      refine ⟨Ψ q, (hmaps _).2 (by rw [hΦΨ]; exact hq), ?_⟩
      rw [hf_def, hΦΨ, hqy, hΨΦ]
  obtain ⟨ν, hν_def⟩ : ∃ ν : Fin 1 × Bool → ℝ × ℂ → ℝ × ℂ, ∀ x, ν x = if x.2 then stdTube
      else fun q => stdFlip false (stdTube (-q.1, (starRingEnd ℂ) q.2)) := ⟨_, fun _ => rfl⟩
  have hre : ∀ w : ℂ, ‖w‖ < 1 → -40 < w.re := fun w hw => by
    have := (abs_le.1 (Complex.abs_re_le_norm w)).1
    linarith
  have hball2 : ∀ q : ℝ × ℂ, q ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1 → ‖q.2‖ < 1 :=
    fun q hq => mem_ball_zero_iff.1 hq.2
  refine ⟨f, ν, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the identity outside a compact subset of the neighbourhood
    refine ⟨Θ.symm '' (A '' Metric.closedBall 0 R),
      ((isCompact_closedBall 0 R).image hAsm.continuous).image hΘsm'.continuous, ?_, ?_⟩
    · rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have h3 := hball q (mem_closedBall_zero_iff.1 hq)
      have h4 : A q ∈ diskLeafDomain ∪ stdFlip false '' diskLeafDomain := by
        apply mem_diskLeafDomain_union_of_norm_lt
        change ‖A q - claspCentre‖ < 1
        rw [hA_def, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]
        exact h3
      by_contra hout
      have h5 : Θ (Θ.symm (A q)) = Θ.symm (A q) := hΘid _ hout
      rw [Diffeomorph.apply_symm_apply] at h5
      exact hout (h5 ▸ h4)
    · intro p hp
      have h2 : R ≤ ‖B (Θ p)‖ := by
        by_contra hlt
        refine hp ⟨A (B (Θ p)), ⟨B (Θ p), mem_closedBall_zero_iff.2 (not_le.1 hlt).le, rfl⟩, ?_⟩
        rw [hAB, Diffeomorph.symm_apply_apply]
      rw [hf_def, hΦ_def, hFid _ h2, hΨ_def, hAB, Diffeomorph.symm_apply_apply]
  · -- smoothness
    rw [contMDiffOn_iff_contDiffOn]
    rw [show f = fun p => Ψ (F (Φ p)) from funext hf_def]
    exact hΨsm.comp_contDiffOn (hFsm.comp hΦsm.contDiffOn fun p hp => (hmaps p).1 hp)
  · -- injectivity
    intro p hp p' hp' h
    have h1 : F (Φ p) = F (Φ p') := by
      have := congrArg Φ h
      rwa [hf_def, hf_def, hΦΨ, hΦΨ] at this
    have h2 := congrArg Ψ (hFinj ((hmaps p).1 hp) ((hmaps p').1 hp') h1)
    rwa [hΨΦ, hΨΦ] at h2
  · -- orientation
    intro p hp
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    have hq : Φ p ∈ hopfCoresᶜ := (hmaps p).1 hp
    have hq' : B (Θ p) ∈ hopfCoresᶜ := by rw [← hΦ_def]; exact hq
    have hFd : DifferentiableAt ℝ F (B (Θ p)) :=
      (hFsm.contDiffAt (isClosed_hopfCores.isOpen_compl.mem_nhds hq')).differentiableAt (by simp)
    have hd1 : DifferentiableAt ℝ Θ p := hΘsm.differentiable (by simp) p
    have hd2 : DifferentiableAt ℝ B (Θ p) := hBsm.differentiable (by simp) _
    have hd3 : DifferentiableAt ℝ A (F (B (Θ p))) := hAsm.differentiable (by simp) _
    have hd4 : DifferentiableAt ℝ Θ.symm (A (F (B (Θ p)))) := hΘsm'.differentiable (by simp) _
    have hf' : f = (Θ.symm : ℝ × ℂ → ℝ × ℂ) ∘ A ∘ F ∘ B ∘ Θ := by
      funext p
      rw [hf_def, hΨ_def, hΦ_def]
      rfl
    have e : fderiv ℝ f p = (fderiv ℝ Θ.symm (A (F (B (Θ p))))).comp
        ((fderiv ℝ A (F (B (Θ p)))).comp ((fderiv ℝ F (B (Θ p))).comp
          ((fderiv ℝ B (Θ p)).comp (fderiv ℝ Θ p)))) := by
      have e1 : fderiv ℝ (B ∘ Θ) p = (fderiv ℝ B (Θ p)).comp (fderiv ℝ Θ p) :=
        fderiv_comp p hd2 hd1
      have e2 : fderiv ℝ (F ∘ B ∘ Θ) p = (fderiv ℝ F (B (Θ p))).comp (fderiv ℝ (B ∘ Θ) p) :=
        fderiv_comp p hFd (hd2.comp p hd1)
      have e3 : fderiv ℝ (A ∘ F ∘ B ∘ Θ) p =
          (fderiv ℝ A (F (B (Θ p)))).comp (fderiv ℝ (F ∘ B ∘ Θ) p) :=
        fderiv_comp p hd3 (hFd.comp p (hd2.comp p hd1))
      have e4 : fderiv ℝ ((Θ.symm : ℝ × ℂ → ℝ × ℂ) ∘ A ∘ F ∘ B ∘ Θ) p =
          (fderiv ℝ Θ.symm (A (F (B (Θ p))))).comp (fderiv ℝ (A ∘ F ∘ B ∘ Θ) p) :=
        fderiv_comp p hd4 (hd3.comp p (hFd.comp p (hd2.comp p hd1)))
      rw [hf', e4, e3, e2, e1]
    rw [e, det_comp_eq, det_comp_eq, det_comp_eq, det_comp_eq]
    have k1 := det_fderiv_symm_pos Θ hΘdet (A (F (B (Θ p))))
    have k3 := hFdet _ hq'
    have k5 := hΘdet p
    have k24 := det_fderiv_mul_det_fderiv_of_affine (hAsm.differentiable (by simp))
      (hBsm.differentiable (by simp)) hAB haff (F (B (Θ p))) (Θ p)
    have e5 : (fderiv ℝ Θ.symm (A (F (B (Θ p))))).det * ((fderiv ℝ A (F (B (Θ p)))).det *
        ((fderiv ℝ F (B (Θ p))).det * ((fderiv ℝ B (Θ p)).det * (fderiv ℝ Θ p).det))) =
        (fderiv ℝ Θ.symm (A (F (B (Θ p))))).det * (fderiv ℝ F (B (Θ p))).det *
          (fderiv ℝ Θ p).det * ((fderiv ℝ A (F (B (Θ p)))).det * (fderiv ℝ B (Θ p)).det) := by
      ring
    rw [e5, k24, mul_one]
    exact mul_pos (mul_pos k1 k3) k5
  · -- the new solid tori are smooth
    rintro ⟨i, b⟩
    rw [contMDiffOn_iff_contDiffOn, hν_def]
    cases b
    · have h : ContDiff ℝ ∞ fun q : ℝ × ℂ =>
          stdFlip false (stdTube (-q.1, (starRingEnd ℂ) q.2)) := by
        have hflip : ContDiff ℝ ∞ (stdFlip false) := by
          change ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.1, 26 / 5 - p.2)
          exact contDiff_fst.prodMk (contDiff_const.sub contDiff_snd)
        exact hflip.comp (contDiff_stdTube.comp
          (contDiff_fst.neg.prodMk (Complex.conjCLE.contDiff.comp contDiff_snd)))
      exact h.contDiffOn
    · exact contDiff_stdTube.contDiffOn
  · -- and compatible with the orientation
    rintro ⟨i, b⟩ q hq
    rw [hν_def]
    cases b
    · refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
      change 0 < (fderiv ℝ (fun q : ℝ × ℂ =>
        stdFlip false (stdTube (-q.1, (starRingEnd ℂ) q.2))) q).det
      rw [det_fderiv_stdFlip_stdTube_neg_conj]
      have := hre _ (hball2 q hq)
      have h : 0 < 2 + q.2.re / 20 := by linarith
      positivity
    · exact preservesAt_stdTube (hre _ (hball2 q hq))
  · -- jointly injective
    rintro ⟨i, b⟩ ⟨i', b'⟩ q hq q' hq' h
    have hq2 := hball2 q hq
    have hq2' := hball2 q' hq'
    have hii : i = i' := Subsingleton.elim _ _
    rw [hν_def, hν_def] at h
    have hflip : ∀ p p' : ℝ × ℂ, stdFlip false p = stdFlip false p' → p = p' := by
      intro p p' hpp
      have := congrArg (stdFlip false) hpp
      simpa [stdFlip] using this
    cases b <;> cases b'
    · have h' : stdTube (-q.1, (starRingEnd ℂ) q.2) = stdTube (-q'.1, (starRingEnd ℂ) q'.2) :=
        hflip _ _ h
      obtain ⟨hw, m, hm⟩ := exists_int_of_stdTube_eq
        (by rw [Complex.conj_re]; exact hre _ hq2) (by rw [Complex.conj_re]; exact hre _ hq2') h'
      refine ⟨by rw [hii], (starRingEnd ℂ).injective hw, ?_⟩
      exact exp_mul_I_eq_of_eq_add (m := m) (by linarith)
    · exfalso
      refine stdTube_ne_stdFlip_stdTube false q'.1 (-q.1) (w := q'.2)
        (w' := (starRingEnd ℂ) q.2) (by linarith) (by rw [RCLike.norm_conj]; linarith) ?_
      exact h.symm
    · exfalso
      exact stdTube_ne_stdFlip_stdTube false q.1 (-q'.1) (w := q.2)
        (w' := (starRingEnd ℂ) q'.2) (by linarith) (by rw [RCLike.norm_conj]; linarith) h
    · obtain ⟨hw, m, hm⟩ := exists_int_of_stdTube_eq (hre _ hq2) (hre _ hq2') h
      refine ⟨by rw [hii], hw, ?_⟩
      exact exp_mul_I_eq_of_eq_add (m := -m) (by push_cast; linarith)
  · -- their cores are not in the image
    rintro ⟨i, b⟩ s
    rw [hfim, notMem_compl_iff, hν_def]
    cases b
    · refine mem_iUnion.2 ⟨(i, true), -s, ?_⟩
      simp [hκ_def]
    · exact mem_iUnion.2 ⟨(i, false), s, rfl⟩
  · -- the new solid tori cover the cores
    rw [hfim]
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ GraphClasper.tubeCores κ
    · right
      obtain ⟨⟨i, b⟩, t, rfl⟩ := mem_iUnion.1 hy
      cases b
      · refine mem_iUnion.2 ⟨(i, true), (t, 0), ⟨mem_univ _, by simp⟩, ?_⟩
        rw [hν_def]
        rfl
      · refine mem_iUnion.2 ⟨(i, false), (-t, 0), ⟨mem_univ _, by simp⟩, ?_⟩
        rw [hν_def]
        simp [hκ_def]
    · exact Or.inl hy
  · -- parallels go to meridians
    rintro ⟨i, b⟩ t φ r ⟨hr0, hr1⟩
    have hnorm : ∀ θ : ℝ, ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := fun θ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr0]
      exact hr1.le
    have hc1 : 0 < η / 4 := by positivity
    have hc2 : η / 4 ≤ 1 / 2 := by linarith
    rw [hν_def, hf_def]
    cases b
    · change Ψ (F (Φ (stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))))) =
        stdFlip false (stdTube (-(-φ),
          (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))))
      rw [hΦ0 t _ (hnorm φ), (hFform (η / 4) hc1 hc2 t φ r hr0 hr1).1]
      have h := hΦ1 (-(-φ)) ((starRingEnd ℂ) ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (by rw [RCLike.norm_conj]; exact hnorm t)
      rw [Complex.conj_conj, neg_neg φ] at h
      rw [← h, hΨΦ, neg_neg]
    · change Ψ (F (Φ (stdFlip false (stdTube (t, (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))))) =
        stdTube (-φ, (r : ℂ) * Complex.exp ((t : ℂ) * Complex.I))
      have e1 : (starRingEnd ℂ) ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
          (r : ℂ) * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        push_cast
        ring_nf
      have e2 : Complex.exp (-(((-t : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ((t : ℂ) * Complex.I) := by
        push_cast
        ring_nf
      rw [hΦ1 t _ (hnorm φ), e1, (hFform (η / 4) hc1 hc2 (-t) (-φ) r hr0 hr1).2, e2,
        ← hΦ0 (-φ) _ (hnorm t), hΨΦ]

end Clasper
