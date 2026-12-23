import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Bands
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.CrossesUp
import Canon.Lemmas.ComparisonTheorems.AnnulusClosure.Shear
import Canon.Lemmas.Geometry.RoundCircle

/-!
# Framed links over the planar annulus which run around it below the first axis

A framed link over the planar annulus which runs counterclockwise at the height `0` wherever it
lies over the lower half plane comes from bands in the thickened annulus that lie in every
subalgebra of the skein algebra with the closed braids of the words `σ₁ ⋯ σ_m`.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_bands_mem`: the statement above.
-/

open Set Function Filter Real Homfly Skein SkeinStructure.BandBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Homfly.FramedAnnulus (isLatticeCover_solidCover exists_isBandFamilyMod_of_solidCover)
open Knot.RegularProjection (shear shear_apply)
open Skein.Lens (solidCover solidCover_apply)
open Braid.ClosedBraid (cyl cyl_apply_zero cyl_apply_one cyl_apply_two)

/-- Over the lower half plane the framed link runs counterclockwise around the annulus at the
height `0`. -/
def RunsRound (L : ClosedLink Annulus.region) : Prop :=
  ∀ q ∈ L.1.points, q.1 1 < 0 →
    q.1 2 = 0 ∧ q.2.1 2 = 0 ∧ 0 < q.1 0 * q.2.1 1 - q.1 1 * q.2.1 0

/-- The heights of the centre lines of finitely many bands are bounded. -/
theorem exists_height_lt {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    ∃ H : ℝ, 0 < H ∧ ∀ i s, |(b i (s, 0)).2| < H := by
  have hc : Continuous fun (s : ℝ) (i : Fin n) => (b i (s, 0)).2 := continuous_pi fun i =>
    continuous_snd.comp ((hb.1 i).continuous.comp (Continuous.prodMk_left 0))
  have hp : Periodic (fun (s : ℝ) (i : Fin n) => (b i (s, 0)).2) 1 := fun s =>
    funext fun i => congrArg Prod.snd (hb.2.1 i s 0)
  obtain ⟨B, hB⟩ := ((hp.compact_of_continuous one_ne_zero hc).isBounded).exists_norm_le
  exact ⟨|B| + 1, by positivity, fun i s => lt_of_le_of_lt
    ((norm_le_pi_norm (fun i => (b i (s, 0)).2) i).trans ((hB _ ⟨s, rfl⟩).trans (le_abs_self B)))
    (lt_add_one _)⟩

/-- The angular momentum of a curve given in cylindrical coordinates. -/
theorem angular_cyl {r θ h : ℝ → ℝ} {r' θ' h' s : ℝ} (hr : HasDerivAt r r' s)
    (hθ : HasDerivAt θ θ' s) (hh : HasDerivAt h h' s) :
    deriv (fun s => cyl (r s, h s) (θ s)) s 2 = h' ∧
      cyl (r s, h s) (θ s) 0 * deriv (fun s => cyl (r s, h s) (θ s)) s 1 -
        cyl (r s, h s) (θ s) 1 * deriv (fun s => cyl (r s, h s) (θ s)) s 0 = r s ^ 2 * θ' := by
  have h1 : HasDerivAt (fun s => cyl (r s, h s) (θ s)) _ s :=
    EuclideanSurface.hasDerivAt_vec3 (hr.mul hθ.cos) (hr.mul hθ.sin) hh
  rw [h1.deriv]
  refine ⟨by simp, ?_⟩
  simp [cyl_apply_zero, cyl_apply_one]
  linear_combination r s ^ 2 * θ' * Real.sin_sq_add_cos_sq (θ s)

variable {R : Type*} [CommRing R] {a z δ : R}

/-- **Links which run around the annulus.**  A framed link over the planar annulus which runs
counterclockwise at the height `0` over the lower half plane is given by bands that lie in every
subalgebra which contains the closed braids of the words `σ₁ ⋯ σ_m`. -/
theorem exists_bands_mem (ha : IsUnit a)
    {A : Subalgebra R (FramedSkeinAlgebra annulusOrientation a z δ)}
    (hA : ∀ m, FramedAnnulus.closure a z δ (Braid.ascendingWord m) ∈ A)
    {L : ClosedLink Annulus.region} (hL : RunsRound L) :
    ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      bandClass Annulus.region _ (isBandsIn_annulusPlane hb) = Quot.mk _ L ∧
        FramedSkein.mk (thickenedOrientation annulusOrientation) a z δ b hb ∈ A := by
  obtain ⟨m, b, hb, hclass, hcore⟩ := exists_bands L
  obtain ⟨c, hc, hcov⟩ := exists_isBandFamilyMod_of_solidCover hb
  obtain ⟨H, hH0, hH⟩ := exists_height_lt hb
  have hΓ : ∀ g ∈ KCF.axisLattice, g 2 = 0 := fun g hg => by
    obtain ⟨_, -, -, h2⟩ := KCF.mem_axisLattice_iff.1 hg
    exact h2
  obtain ⟨w, hw2, hw0, hreg⟩ := exists_isRegularMod_shear_lt hc
    ((Set.countable_range fun k : ℤ => k •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))).mono
        fun x hx => AddSubgroup.mem_zmultiples_iff.1 hx) hΓ
    (show 0 < 1 / (4 * H) by positivity)
  have hb' : ∀ u, IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
      fun i p => solidCover (2 * π) (shear w u (c i p)) := fun u =>
    isLatticeCover_solidCover.isBandFamily (hc.horizontalShear hΓ hw2 u)
  have h0 : (fun i p => annulusPlane (solidCover (2 * π) (shear w 0 (c i p)))) =
      fun i p => annulusPlane (b i p) := by
    funext i p
    rw [← hcov, shear_apply, zero_smul, sub_zero]
  -- the coordinates of the centre lines
  have hsm : ∀ i k, ContDiff ℝ ∞ fun s => c i (s, 0) k := fun i k =>
    (contDiff_euclidean.1 ((hc.1 i).comp (contDiff_id.prodMk contDiff_const))) k
  have hd : ∀ i k s, HasDerivAt (fun s => c i (s, 0) k) (deriv (fun s => c i (s, 0) k) s) s :=
    fun i k s => ((hsm i k).differentiable (by simp) s).hasDerivAt
  have hpt : ∀ i, (fun s => annulusPlane (b i (s, 0))) =
      fun s => cyl (planeRadius (c i (s, 0) 1), c i (s, 0) 2) (2 * π * c i (s, 0) 0) := fun i => by
    funext s
    rw [← hcov, solidCover_apply, annulusPlane_exp]
  have hshadow : ∀ i s, Goldman.coreShadow (fun i p => solidCover (2 * π) (shear w 1 (c i p))) i s =
      (Circle.exp (2 * π * (c i (s, 0) 0 - c i (s, 0) 2 * w 0)),
        c i (s, 0) 1 - c i (s, 0) 2 * w 1) := fun i s => by
    rw [Goldman.coreShadow, solidCover_apply, shear_apply]
    simp
  have hheight : ∀ i s, |c i (s, 0) 2 * w 0| < 1 / 4 := fun i s => by
    have h1 := hH i s
    rw [← hcov, solidCover_apply] at h1
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_left hw0 hH0).trans_eq ?_)
    field_simp
  -- over the radius at the angle `-π / 2` the link is at the height `0`
  have key : ∀ i s, (Goldman.coreShadow (fun i p => solidCover (2 * π) (shear w 1 (c i p))) i s).1 =
      Circle.exp (-(π / 2)) → c i (s, 0) 2 = 0 ∧ deriv (fun s => c i (s, 0) 2) s = 0 ∧
        0 < deriv (fun s => c i (s, 0) 0) s := fun i s hs => by
    rw [hshadow, Circle.exp_eq_exp] at hs
    obtain ⟨k, hk⟩ := hs
    have hr : 0 < planeRadius (c i (s, 0) 1) := one_pos.trans (planeRadius_mem _).1
    have hang := angular_cyl ((hasDerivAt_planeRadius _).comp s (hd i 1 s))
      ((hd i 0 s).const_mul (2 * π)) (hd i 2 s)
    obtain ⟨v, hv⟩ := hcore i s
    have hlow := hL _ hv
    rw [congrFun (hpt i) s, hpt i] at hlow
    simp only [comp_def] at hang
    dsimp only at hlow
    rw [hang.1, hang.2, cyl_apply_one, cyl_apply_two] at hlow
    refine (hlow (mul_neg_of_pos_of_neg hr ?_)).imp_right (And.imp_right fun h => ?_)
    · have hcos : 0 < cos (2 * π * (c i (s, 0) 2 * w 0)) := Real.cos_pos_of_mem_Ioo (by
        have := abs_lt.1 (hheight i s)
        constructor <;> nlinarith [Real.pi_pos])
      rw [show 2 * π * c i (s, 0) 0 = 2 * π * (c i (s, 0) 2 * w 0) - π / 2 + k * (2 * π) by
        linarith, Real.sin_add_int_mul_two_pi, Real.sin_sub_pi_div_two]
      linarith
    · exact pos_of_mul_pos_right (pos_of_mul_pos_right h (sq_nonneg _)) Real.two_pi_pos.le
  refine ⟨m, _, hb' 1, ?_, mk_mem_of_crossesUp ha hA (Circle.exp (-(π / 2))) (hb' 1)
    (isLatticeCover_solidCover.isDiagram_coreShadow (fun x => by rw [solidCover_apply])
      (fun x y hxy => ?_) (hc.horizontalShear hΓ hw2 1) hreg) ?_ fun i s hs => ?_⟩
  · refine (bandClass_eq_of_bandFamily
      (B := fun u i p => annulusPlane (solidCover (2 * π) (shear w u (c i p))))
      (fun i => ((contMDiff_annulusPlane.comp (Lens.contMDiff_solidCover _)).comp
        (contDiff_shear_band hc.1 w i).contMDiff).contDiff)
      fun u _ => isBandsIn_annulusPlane (hb' u)).symm.trans ?_
    rw [← hclass]
    congr 1
  · have h0 : x 0 = y 0 := by
      simpa [Diagram.vertProj] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) hxy
    have h1 : x 1 = y 1 := by
      simpa [Diagram.vertProj] using congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hxy
    rw [solidCover_apply, solidCover_apply, h0, h1]
  · rintro x ⟨i, s, j, t, hi, hj, hne⟩ hx
    obtain ⟨h1, -, -⟩ := key i s (by rw [hi, hx])
    obtain ⟨h2, -, -⟩ := key j t (by rw [hj, hx])
    have he := hi.trans hj.symm
    simp only [hshadow, h1, h2, zero_mul, sub_zero, Prod.mk.injEq] at he
    obtain ⟨h3, -, h4⟩ := hb.2.2.2.1 i j s 0 t 0 abs_zero_le_one abs_zero_le_one (by
      rw [← hcov, ← hcov, solidCover_apply, solidCover_apply, h1, h2, he.1, he.2])
    exact hne ⟨h3, h4⟩
  · obtain ⟨-, h2, h3⟩ := key i s hs
    rw [hshadow, Circle.exp_eq_exp] at hs
    obtain ⟨k, hk⟩ := hs
    have he : (fun t => (((Circle.exp (-(π / 2)))⁻¹ * (Goldman.coreShadow
        (fun i p => solidCover (2 * π) (shear w 1 (c i p))) i t).1 : Circle) : ℂ).im) =
        fun t => sin (2 * π * (c i (t, 0) 0 - c i (t, 0) 2 * w 0) + π / 2) := by
      funext t
      rw [hshadow, ← Circle.exp_neg, neg_neg, ← Circle.exp_add, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im, add_comm]
    have hder := ((((hd i 0 s).sub ((hd i 2 s).mul_const (w 0))).const_mul (2 * π)).add_const
      (π / 2)).sin.deriv
    simp only [Pi.sub_apply] at hder
    rw [CrossesUp, he, hder, h2, zero_mul, sub_zero, hk, neg_add_eq_sub, sub_add_cancel,
      Real.cos_int_mul_two_pi, one_mul]
    exact mul_pos Real.two_pi_pos h3

end ComparisonTheorems.AnnulusClosure
