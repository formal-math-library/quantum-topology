/-
The pants of space as a bordism from two spheres to the sphere.
-/
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Bordism.Unoriented.ForgetBend
import Canon.Lemmas.Manifold.ElimCollar
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis

/-!
# The pants of space as a bordism

The closed ball of radius `4` of space minus the open unit balls around `(-2, 0, 0)` and
`(2, 0, 0)` is the manifold of a bordism from the disjoint union of two spheres to the sphere,
whose collars are radial.  It is cut out of the ball of radius `4`, a rescaled unit ball, along
the two unit spheres.

## Main definitions and results

* `BordismB.reparamOut`: a bordism with its outgoing collar reparametrised.
* `CGP.Pants.exists_ballBordism`, `CGP.Pants.BallModel`: the closed ball of radius `R` as a
  bordism from the empty surface to the sphere, with its map to space.
* `CGP.Pants.exists_pantsCut`: the cut of the ball of radius `4` along the two unit spheres.
* `CGP.Pants.exists_pantsBordism`: the pants, with its map onto the region of space and the
  inverse map.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set BordismB

noncomputable section

namespace Manifold

/-- The differential of the self-map of the half line induced by `ψ` is multiplication by `ψ'`. -/
theorem hasMFDerivAt_halfLineMap {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ ψ t) (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap ψ) p
      (deriv ψ (halfLineCoord p) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨(contMDiff_halfLineMap hψ h0).continuous.continuousAt, ?_⟩
  have hd : HasDerivAt ψ (deriv ψ (halfLineCoord p)) (p.1 0) :=
    (hψ.differentiable (by simp) _).hasDerivAt
  have hG : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 1) =>
      (WithLp.toLp 2 fun _ : Fin 1 => ψ (u 0)))
      (deriv ψ (halfLineCoord p) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) (p.1) :=
    hasFDerivAt_toLp_comp_apply_zero hd
  rw [extChartAt_halfLine_self]
  have key : ∀ q : EuclideanHalfSpace 1,
      writtenInExtChartAt (𝓡∂ 1) (𝓡∂ 1) p (halfLineMap ψ) q.1 =
        (WithLp.toLp 2 fun _ : Fin 1 => ψ (q.1 0)) := by
    intro q
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_halfLine_symm_coe]
    rw [extChartAt_self_apply]
    show (halfLineMap ψ q).1 = _
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    have h1 : halfLineCoord (halfLineMap ψ q) = ψ (halfLineCoord q) :=
      halfLineCoord_map (h0 _ (halfLineCoord_nonneg q))
    exact h1
  refine hG.hasFDerivWithinAt.congr ?_ ?_
  · intro u hu
    obtain ⟨q, rfl⟩ := hu
    exact key q
  · exact key p

end Manifold

namespace BordismB

open Manifold

/-- The self-map of the half line induced by `ψ` with `ψ' > 0` preserves its orientation. -/
theorem preserves_halfLineMap {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, 0 < deriv ψ t)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ ψ t) : halfLine.Preserves halfLine (halfLineMap ψ) := by
  intro p
  refine ⟨LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 1)) (deriv ψ (halfLineCoord p))
    (hd _).ne', fun v => ?_, ?_⟩
  · rw [(hasMFDerivAt_halfLineMap hψ h0 p).mfderiv]
    rfl
  · exact (_root_.Orientation.reindex_finCongr_rfl _ _).trans
      (Orientation.map_smul_line_of_pos (hd _))

variable {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) {ψ : ℝ → ℝ}

/-- A bordism with its out-collar reparametrised: `(t, y) ↦ W.outCollar (ψ t, y)`. -/
def reparamOut (hψ : ContDiff ℝ ∞ ψ) (hd : ∀ t, 0 < deriv ψ t) (h0 : ψ 0 = 0) :
    BordismB M N where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map (halfLineMap ψ) id
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  preserves_inCollar := W.preserves_inCollar
  isLocalDiffeomorph_outCollar := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos hψ hd h0 p)
      (W.isLocalDiffeomorph_outCollar _)
  injective_outCollar :=
    W.injective_outCollar.comp (injective_prodMap_halfLineMap (strictMono_of_deriv_pos hd) h0)
  reverses_outCollar := fun p => by
    have hnn : ∀ t, 0 ≤ t → 0 ≤ ψ t := fun t ht =>
      h0 ▸ (strictMono_of_deriv_pos hd).monotone ht
    exact Orientation.PreservesAt.comp (W.reverses_outCollar _)
      (Orientation.Preserves.prodMap (preserves_halfLineMap hψ hd hnn)
        (Orientation.Preserves.id N.orientation)
        ((contMDiff_halfLineMap hψ hnn).mdifferentiable (by simp)) mdifferentiable_id p)
      ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos hψ hd h0 p).mdifferentiableAt
        (by simp))
  disjoint_range := W.disjoint_range.mono_right (range_comp_subset_range _ _)
  boundary_eq := by
    rw [W.boundary_eq, image_comp]
    congr 2
    ext p
    constructor
    · intro hp
      exact ⟨p, hp, prodMap_halfLineMap_of_eq (by
        change ψ (p.1.1 0) = p.1.1 0
        rw [show p.1.1 0 = 0 from hp, h0])⟩
    · rintro ⟨q, hq, rfl⟩
      have h1 : Prod.map (halfLineMap ψ) (id : N.carrier → N.carrier) q = q :=
        prodMap_halfLineMap_of_eq (by
          change ψ (q.1.1 0) = q.1.1 0
          rw [show q.1.1 0 = 0 from hq, h0])
      rw [h1]
      exact hq

end BordismB

namespace CGP.Pants

/-! ### The ball of radius `R` -/

/-- Multiplication by a positive number preserves the orientation of space. -/
theorem preservesAt_smul_space {R : ℝ} (hR : 0 < R) (z : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun p : ℝ × ℝ × ℝ => R • p) z := by
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos spaceOrientation ?_
  have h1 : fderiv ℝ (fun p : ℝ × ℝ × ℝ => R • p) z =
      R • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt.const_smul R).fderiv
  rw [h1]
  change 0 < LinearMap.det (R • (LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos hR _

/-- The closed ball of radius `R ≥ 1` of space is a bordism from the empty surface to the
sphere, with a radial collar of unit speed: there are a bordism `W`, a map `ι` of `W` onto the
ball and its inverse `σ`; the whole collar stays at distance less than `R / 8` from the
boundary sphere. -/
theorem exists_ballBordism (R : ℝ) (hR : 1 ≤ R) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → W.carrier),
      ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
      range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2} ∧
      W.orientation.Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι ∧
      (∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 32 →
        ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
          ι (W.outCollar (u, x)) =
            ((R - u.1 0) * x.1 0, (R - u.1 0) * x.1 1, (R - u.1 0) * x.1 2)) ∧
      (∀ p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier,
        (R - R / 8) ^ 2 < (ι (W.outCollar p)).1 ^ 2 + (ι (W.outCollar p)).2.1 ^ 2 +
          (ι (W.outCollar p)).2.2 ^ 2) ∧
      (∀ w, σ (ι w) = w) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ
        {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2} ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2 →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation σ p := by
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
  obtain ⟨W, ι, σ, ⟨hι, hinj, hrange, hpres⟩, hcol, hσι, hσ, hσo⟩ :=
    CGP.UnitBall.exists_ballBordism
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ :=
    Manifold.exists_contDiff_squeeze (c := R / 8) (by positivity)
  -- the profile of the new collar
  have hψ : ContDiff ℝ ∞ fun t => κ t / R := hκ.div_const R
  have hψd : ∀ t, 0 < deriv (fun t => κ t / R) t := fun t => by
    rw [deriv_div_const]
    exact div_pos (hκd t) hR0
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hψ0 : (fun t => κ t / R) 0 = 0 := by simp [hκ0]
  have hψnn : ∀ t, 0 ≤ t → 0 ≤ κ t / R := fun t ht =>
    div_nonneg (hκ0 ▸ (strictMono_of_deriv_pos hκd).monotone ht) hR0.le
  have hψlt : ∀ t, κ t / R < 1 / 8 := fun t => by
    rw [div_lt_iff₀ hR0]
    linarith [hκlt t]
  -- the points of the new collar
  have hpt : ∀ (u : EuclideanHalfSpace 1) (x : (ClosedOrientedManifold.sphere 2).carrier),
      ι (W.outCollar (Manifold.halfLineMap (fun t => κ t / R) u, x)) =
        ((1 - κ (u.1 0) / R) * x.1 0, (1 - κ (u.1 0) / R) * x.1 1,
          (1 - κ (u.1 0) / R) * x.1 2) := by
    intro u x
    have hc : (Manifold.halfLineMap (fun t => κ t / R) u).1 0 = κ (u.1 0) / R :=
      Manifold.halfLineCoord_map (hψnn _ (Manifold.halfLineCoord_nonneg u))
    rw [hcol _ (by rw [hc]; exact hψlt _) x, hc]
  -- the open ball of radius `R` is scaled into the open unit ball
  have hball : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2 →
      R⁻¹ • p ∈ {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1} := by
    intro p hp
    show (R⁻¹ * p.1) ^ 2 + (R⁻¹ * p.2.1) ^ 2 + (R⁻¹ * p.2.2) ^ 2 < 1
    have h1 : (R⁻¹ * p.1) ^ 2 + (R⁻¹ * p.2.1) ^ 2 + (R⁻¹ * p.2.2) ^ 2 =
        (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / R ^ 2 := by
      field_simp
    rw [h1, div_lt_one (by positivity)]
    exact hp
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  -- multiplication by a number is smooth
  have hsm : ∀ c : ℝ, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => c • p) := fun c =>
    (c • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).contMDiff
  refine ⟨W.reparamOut hψ hψd hψ0, fun w => R • ι w, fun p => σ (R⁻¹ • p), ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · exact (hsm R).comp hι
  · exact fun a b h => hinj (smul_right_injective _ hR0.ne' h)
  · ext p
    constructor
    · rintro ⟨w, rfl⟩
      have hw : ι w ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} := by
        rw [← hrange]
        exact mem_range_self w
      have hw' : (ι w).1 ^ 2 + (ι w).2.1 ^ 2 + (ι w).2.2 ^ 2 ≤ 1 := hw
      show (R * (ι w).1) ^ 2 + (R * (ι w).2.1) ^ 2 + (R * (ι w).2.2) ^ 2 ≤ R ^ 2
      nlinarith [sq_nonneg R]
    · intro hp
      have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2 := hp
      have hmem : R⁻¹ • p ∈ range ι := by
        rw [hrange]
        show (R⁻¹ * p.1) ^ 2 + (R⁻¹ * p.2.1) ^ 2 + (R⁻¹ * p.2.2) ^ 2 ≤ 1
        have h1 : (R⁻¹ * p.1) ^ 2 + (R⁻¹ * p.2.1) ^ 2 + (R⁻¹ * p.2.2) ^ 2 =
            (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / R ^ 2 := by
          field_simp
        rw [h1, div_le_one (by positivity)]
        exact hp'
      obtain ⟨w, hw⟩ := hmem
      exact ⟨w, by show R • ι w = p; rw [hw, smul_inv_smul₀ hR0.ne']⟩
  · exact fun w => Manifold.Orientation.PreservesAt.comp (preservesAt_smul_space hR0 (ι w))
      (hpres w) ((hsm R).mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  · intro u hu x
    show R • ι (W.outCollar (Manifold.halfLineMap (fun t => κ t / R) u, x)) = _
    have hκu : κ (u.1 0) = u.1 0 := hκid _ (by linarith)
    rw [hpt u x, hκu]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show R * ((1 - u.1 0 / R) * x.1 0) = (R - u.1 0) * x.1 0
      field_simp
    · show R * ((1 - u.1 0 / R) * x.1 1) = (R - u.1 0) * x.1 1
      field_simp
    · show R * ((1 - u.1 0 / R) * x.1 2) = (R - u.1 0) * x.1 2
      field_simp
  · intro p
    show (R - R / 8) ^ 2 <
      (R • ι (W.outCollar (Manifold.halfLineMap (fun t => κ t / R) p.1, p.2))).1 ^ 2 +
        (R • ι (W.outCollar (Manifold.halfLineMap (fun t => κ t / R) p.1, p.2))).2.1 ^ 2 +
        (R • ι (W.outCollar (Manifold.halfLineMap (fun t => κ t / R) p.1, p.2))).2.2 ^ 2
    rw [hpt p.1 p.2]
    have hx : p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2 = 1 := by
      have h := Knot.norm_sq_eq_sum_three p.2.1
      rw [mem_sphere_zero_iff_norm.1 p.2.2] at h
      linarith
    have hv0 : 0 ≤ κ (p.1.1 0) / R := hψnn _ (Manifold.halfLineCoord_nonneg p.1)
    have hv1 : κ (p.1.1 0) / R < 1 / 8 := hψlt _
    have hsum : (R * ((1 - κ (p.1.1 0) / R) * p.2.1 0)) ^ 2 +
        (R * ((1 - κ (p.1.1 0) / R) * p.2.1 1)) ^ 2 +
        (R * ((1 - κ (p.1.1 0) / R) * p.2.1 2)) ^ 2 =
        (R * (1 - κ (p.1.1 0) / R)) ^ 2 * (p.2.1 0 ^ 2 + p.2.1 1 ^ 2 + p.2.1 2 ^ 2) := by
      ring
    show (R - R / 8) ^ 2 < (R * ((1 - κ (p.1.1 0) / R) * p.2.1 0)) ^ 2 +
        (R * ((1 - κ (p.1.1 0) / R) * p.2.1 1)) ^ 2 +
        (R * ((1 - κ (p.1.1 0) / R) * p.2.1 2)) ^ 2
    rw [hsum, hx, mul_one]
    have h1 : R - R / 8 < R * (1 - κ (p.1.1 0) / R) := by nlinarith
    exact pow_lt_pow_left₀ h1 (by linarith) (by norm_num)
  · intro w
    show σ (R⁻¹ • R • ι w) = w
    rw [inv_smul_smul₀ hR0.ne']
    exact hσι w
  · exact hσ.comp (hsm R⁻¹).contMDiffOn fun p hp => hball p hp
  · intro p hp
    exact Manifold.Orientation.PreservesAt.comp (hσo _ (hball p hp))
      (preservesAt_smul_space (inv_pos.2 hR0) p)
      ((hσ.contMDiffAt (hopen.mem_nhds (hball p hp))).mdifferentiableAt (by simp))
      ((hsm R⁻¹).mdifferentiableAt (by simp))

/-! ### The bicollar of the two unit spheres -/

/-- A model of the closed ball of radius `R` of space as a bordism from the empty surface to
the sphere: the data and the properties given by `exists_ballBordism`. -/
structure BallModel (R : ℝ) where
  /-- The bordism. -/
  W : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.sphere 2)
  /-- The map onto the ball. -/
  ι : W.carrier → ℝ × ℝ × ℝ
  /-- The inverse map. -/
  σ : ℝ × ℝ × ℝ → W.carrier
  contMDiff_ι : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι
  injective_ι : Function.Injective ι
  range_ι : range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2}
  preserves_ι : W.orientation.Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι
  ι_outCollar : ∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 32 →
    ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
      ι (W.outCollar (u, x)) =
        ((R - u.1 0) * x.1 0, (R - u.1 0) * x.1 1, (R - u.1 0) * x.1 2)
  lt_ι_outCollar : ∀ p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier,
    (R - R / 8) ^ 2 < (ι (W.outCollar p)).1 ^ 2 + (ι (W.outCollar p)).2.1 ^ 2 +
      (ι (W.outCollar p)).2.2 ^ 2
  σ_ι : ∀ w, σ (ι w) = w
  contMDiffOn_σ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ
    {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2}
  preservesAt_σ : ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2 →
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation σ p

/-- There is a model of the closed ball of radius `R ≥ 1`. -/
theorem nonempty_ballModel (R : ℝ) (hR : 1 ≤ R) : Nonempty (BallModel R) := by
  obtain ⟨W, ι, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_ballBordism R hR
  exact ⟨⟨W, ι, σ, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

/-- The point at the distance `1 + s` from the centre `(c, 0, 0)` in the direction of the
point `y` of the unit sphere. -/
def shellPoint (c s : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier) : ℝ × ℝ × ℝ :=
  (c + (1 + s) * y.1 0, (1 + s) * y.1 1, (1 + s) * y.1 2)

/-- The bicollar of the two unit spheres around `(-2, 0, 0)` and `(2, 0, 0)` in the ball of
radius `4`: the point at the distance `1 + s` from the centre, in the direction `y`. -/
def pantsβ (B : BallModel 4)
    (p : ℝ × ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier) :
    B.W.carrier :=
  B.σ (Sum.elim (shellPoint (-2) p.1) (shellPoint 2 p.1) p.2)

/-- The distance of a point of space to the nearer of the two unit spheres around
`(-2, 0, 0)` and `(2, 0, 0)`, negative inside them. -/
def pantsDist (p : ℝ × ℝ × ℝ) : ℝ :=
  min (Real.sqrt ((p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))
    (Real.sqrt ((p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) - 1

/-- The height function on the ball of radius `4`: the distance to the two unit spheres, cut
off at `-1/2` and `1/2`. -/
def pantsg (B : BallModel 4) (w : B.W.carrier) : ℝ :=
  max (-1 / 2) (min (1 / 2) (pantsDist (B.ι w)))

namespace BallModel

variable {R : ℝ} (B : BallModel R)

/-- On the closed ball, the map onto the ball undoes the inverse map. -/
theorem ι_σ_of_le {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ R ^ 2) :
    B.ι (B.σ p) = p := by
  have h : p ∈ range B.ι := by
    rw [B.range_ι]
    exact hp
  obtain ⟨w, rfl⟩ := h
  rw [B.σ_ι]

/-- The open ball of radius `R` of space is open. -/
theorem isOpen_openBall (R : ℝ) :
    IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2} :=
  isOpen_lt (by fun_prop) continuous_const

/-- The inverse map, as a partial diffeomorphism from the open ball of space onto its image in
the bordism. -/
def σPartialDiffeomorph :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ℝ × ℝ × ℝ) B.W.carrier ∞ where
  toFun := B.σ
  invFun := B.ι
  source := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2}
  target := B.ι ⁻¹' {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2}
  map_source' p hp := by
    have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2 := hp
    change B.ι (B.σ p) ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2}
    rw [B.ι_σ_of_le hp'.le]
    exact hp
  map_target' _ hw := hw
  left_inv' p hp := by
    have hp' : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2 := hp
    exact B.ι_σ_of_le hp'.le
  right_inv' w _ := B.σ_ι w
  open_source := isOpen_openBall R
  open_target := (isOpen_openBall R).preimage B.contMDiff_ι.continuous
  contMDiffOn_toFun := B.contMDiffOn_σ
  contMDiffOn_invFun := B.contMDiff_ι.contMDiffOn

/-- The inverse map is a local diffeomorphism at the points of the open ball. -/
theorem isLocalDiffeomorphAt_σ {p : ℝ × ℝ × ℝ} (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.σ p :=
  ⟨B.σPartialDiffeomorph, hp, fun _ _ => rfl⟩

end BallModel

/-- The squares of the coordinates of a point of the unit sphere add up to `1`. -/
theorem sphere_sq (y : (ClosedOrientedManifold.sphere 2).carrier) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
  have h : ‖(y.1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.1 y.2
  rw [← Knot.norm_sq_eq_sum_three, h, one_pow]

/-- The first coordinate of a point of the unit sphere is at most `1` in absolute value. -/
theorem abs_sphere_zero_le (y : (ClosedOrientedManifold.sphere 2).carrier) : |y.1 0| ≤ 1 := by
  have h := sphere_sq y
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (y.1 1), sq_nonneg (y.1 2)])

/-- The square of the distance of a shell point to its centre. -/
theorem shellPoint_sq_sub (c s : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier) :
    ((shellPoint c s y).1 - c) ^ 2 + (shellPoint c s y).2.1 ^ 2 + (shellPoint c s y).2.2 ^ 2 =
      (1 + s) ^ 2 := by
  have h := sphere_sq y
  simp only [shellPoint]
  linear_combination (1 + s) ^ 2 * h

/-- The shell points around `(-2, 0, 0)` and `(2, 0, 0)` of radius less than `2` lie in the
open ball of radius `4`. -/
theorem shellPoint_mem_ball {c s : ℝ} (hc : c = -2 ∨ c = 2) (hs : -1 ≤ s) (hs1 : s < 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) :
    (shellPoint c s y).1 ^ 2 + (shellPoint c s y).2.1 ^ 2 + (shellPoint c s y).2.2 ^ 2 <
      (4 : ℝ) ^ 2 := by
  have h := shellPoint_sq_sub c s y
  have hy := abs_le.1 (abs_sphere_zero_le y)
  have h1 : (shellPoint c s y).1 = c + (1 + s) * y.1 0 := rfl
  rcases hc with rfl | rfl
  · nlinarith [mul_le_mul_of_nonneg_left hy.1 (by linarith : (0 : ℝ) ≤ 1 + s)]
  · nlinarith [mul_le_mul_of_nonneg_left hy.2 (by linarith : (0 : ℝ) ≤ 1 + s)]

/-- The distance to the two unit spheres of a shell point around `(-2, 0, 0)`. -/
theorem pantsDist_shellPoint_left {s : ℝ} (hs : -1 ≤ s) (hs1 : s ≤ 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) : pantsDist (shellPoint (-2) s y) = s := by
  have h := shellPoint_sq_sub (-2) s y
  have hy := abs_le.1 (abs_sphere_zero_le y)
  have h1 : (shellPoint (-2) s y).1 = -2 + (1 + s) * y.1 0 := rfl
  have h0 : (0 : ℝ) ≤ 1 + s := by linarith
  have hA : ((shellPoint (-2) s y).1 + 2) ^ 2 + (shellPoint (-2) s y).2.1 ^ 2 +
      (shellPoint (-2) s y).2.2 ^ 2 = (1 + s) ^ 2 := by
    rw [← h]
    ring
  have hle : ((shellPoint (-2) s y).1 + 2) ^ 2 + (shellPoint (-2) s y).2.1 ^ 2 +
      (shellPoint (-2) s y).2.2 ^ 2 ≤ ((shellPoint (-2) s y).1 - 2) ^ 2 +
      (shellPoint (-2) s y).2.1 ^ 2 + (shellPoint (-2) s y).2.2 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy.2 h0]
  rw [pantsDist, min_eq_left (Real.sqrt_le_sqrt hle), hA, Real.sqrt_sq h0]
  ring

/-- The distance to the two unit spheres of a shell point around `(2, 0, 0)`. -/
theorem pantsDist_shellPoint_right {s : ℝ} (hs : -1 ≤ s) (hs1 : s ≤ 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) : pantsDist (shellPoint 2 s y) = s := by
  have h := shellPoint_sq_sub 2 s y
  have hy := abs_le.1 (abs_sphere_zero_le y)
  have h1 : (shellPoint 2 s y).1 = 2 + (1 + s) * y.1 0 := rfl
  have h0 : (0 : ℝ) ≤ 1 + s := by linarith
  have hle : ((shellPoint 2 s y).1 - 2) ^ 2 + (shellPoint 2 s y).2.1 ^ 2 +
      (shellPoint 2 s y).2.2 ^ 2 ≤ ((shellPoint 2 s y).1 + 2) ^ 2 +
      (shellPoint 2 s y).2.1 ^ 2 + (shellPoint 2 s y).2.2 ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy.1 h0]
  rw [pantsDist, min_eq_right (Real.sqrt_le_sqrt hle), h, Real.sqrt_sq h0]
  ring


/-- The height function on the bicollar: `g (β (s, z)) = s` for `|s| < 1/2`. -/
theorem pantsg_pantsβ (B : BallModel 4)
    {p : ℝ × ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier}
    (hp : |p.1| < 1 / 2) : pantsg B (pantsβ B p) = p.1 := by
  obtain ⟨s, z⟩ := p
  have hs : -(1 / 2) < s ∧ s < 1 / 2 := abs_lt.1 hp
  have hs0 : -1 ≤ s := by linarith [hs.1]
  have hs1 : s < 1 := by linarith [hs.2]
  have hm : max (-1 / 2) (min (1 / 2) s) = s := by
    rw [min_eq_right hs.2.le, max_eq_right (by linarith [hs.1])]
  rcases z with y | y
  · have h1 : B.ι (pantsβ B (s, Sum.inl y)) = shellPoint (-2) s y :=
      B.ι_σ_of_le (shellPoint_mem_ball (Or.inl rfl) hs0 hs1 y).le
    rw [pantsg, h1, pantsDist_shellPoint_left hs0 hs1.le]
    exact hm
  · have h1 : B.ι (pantsβ B (s, Sum.inr y)) = shellPoint 2 s y :=
      B.ι_σ_of_le (shellPoint_mem_ball (Or.inr rfl) hs0 hs1 y).le
    rw [pantsg, h1, pantsDist_shellPoint_right hs0 hs1.le]
    exact hm

/-- A number whose cut-off at `-1/2` and `1/2` is less than `1/2` in absolute value is itself
less than `1/2` in absolute value. -/
theorem abs_lt_of_abs_clamp_lt {d : ℝ} (h : |max (-1 / 2) (min (1 / 2) d)| < 1 / 2) :
    |d| < 1 / 2 := by
  rw [abs_lt] at h ⊢
  rcases le_total d (1 / 2) with h1 | h1
  · rw [min_eq_right h1] at h
    rcases le_total d (-1 / 2) with h2 | h2
    · rw [max_eq_left h2] at h
      linarith [h.1]
    · rw [max_eq_right h2] at h
      exact h
  · rw [min_eq_left h1, max_eq_right (by norm_num)] at h
    linarith [h.2]

/-- Every point at the distance `1 + s > 0` from the centre `(c, 0, 0)` is a shell point. -/
theorem exists_shellPoint_eq {c s : ℝ} (hs : 0 < 1 + s) {p : ℝ × ℝ × ℝ}
    (hp : (p.1 - c) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (1 + s) ^ 2) :
    ∃ y : (ClosedOrientedManifold.sphere 2).carrier, shellPoint c s y = p := by
  have hn : ‖(!₂[(p.1 - c) / (1 + s), p.2.1 / (1 + s), p.2.2 / (1 + s)] :
      EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
    rw [Knot.norm_sq_eq_sum_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    field_simp
    linarith
  refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩
  have h0 := hs.ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [shellPoint]
    field_simp
    ring
  · simp [shellPoint]
    field_simp
  · simp [shellPoint]
    field_simp

/-- The points of height less than `1/2` in absolute value lie on the bicollar. -/
theorem mem_image_pantsβ (B : BallModel 4) {w : B.W.carrier} (hw : |pantsg B w| < 1 / 2) :
    w ∈ pantsβ B '' {p | |p.1| < 1 / 2} := by
  have hd : |pantsDist (B.ι w)| < 1 / 2 := abs_lt_of_abs_clamp_lt hw
  have hd' := abs_lt.1 hd
  rcases le_total (Real.sqrt (((B.ι w).1 + 2) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2))
    (Real.sqrt (((B.ι w).1 - 2) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2)) with h | h
  · have hr : Real.sqrt (((B.ι w).1 + 2) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2) =
        1 + pantsDist (B.ι w) := by
      rw [pantsDist, min_eq_left h]
      ring
    have hA : ((B.ι w).1 - (-2)) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 =
        (1 + pantsDist (B.ι w)) ^ 2 := by
      rw [← hr, Real.sq_sqrt (by positivity)]
      ring
    obtain ⟨y, hy⟩ := exists_shellPoint_eq (by linarith [hd'.1]) hA
    refine ⟨(pantsDist (B.ι w), Sum.inl y), hd, ?_⟩
    change B.σ (shellPoint (-2) (pantsDist (B.ι w)) y) = w
    rw [hy, B.σ_ι]
  · have hr : Real.sqrt (((B.ι w).1 - 2) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2) =
        1 + pantsDist (B.ι w) := by
      rw [pantsDist, min_eq_right h]
      ring
    have hA : ((B.ι w).1 - 2) ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 =
        (1 + pantsDist (B.ι w)) ^ 2 := by
      rw [← hr, Real.sq_sqrt (by positivity)]
    obtain ⟨y, hy⟩ := exists_shellPoint_eq (by linarith [hd'.1]) hA
    refine ⟨(pantsDist (B.ι w), Sum.inr y), hd, ?_⟩
    change B.σ (shellPoint 2 (pantsDist (B.ι w)) y) = w
    rw [hy, B.σ_ι]

/-- Shell points with the same centre and positive radii are equal only for equal radii and
equal directions. -/
theorem shellPoint_inj {c s s' : ℝ} (hs : 0 < 1 + s) (hs' : 0 < 1 + s')
    {y y' : (ClosedOrientedManifold.sphere 2).carrier}
    (h : shellPoint c s y = shellPoint c s' y') : s = s' ∧ y = y' := by
  have h1 := shellPoint_sq_sub c s y
  rw [h, shellPoint_sq_sub] at h1
  have hss : s = s' := by
    have := (sq_eq_sq₀ hs'.le hs.le).1 h1
    linarith
  subst hss
  refine ⟨rfl, Subtype.ext ?_⟩
  have e0 : c + (1 + s) * y.1 0 = c + (1 + s) * y'.1 0 := congrArg Prod.fst h
  have e1 : (1 + s) * y.1 1 = (1 + s) * y'.1 1 := congrArg (fun q => q.2.1) h
  have e2 : (1 + s) * y.1 2 = (1 + s) * y'.1 2 := congrArg (fun q => q.2.2) h
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hs.ne' (add_left_cancel e0)
  · exact mul_left_cancel₀ hs.ne' e1
  · exact mul_left_cancel₀ hs.ne' e2

/-- Shell points of radii less than `2` around `(-2, 0, 0)` and around `(2, 0, 0)` are
different. -/
theorem shellPoint_left_ne_right {s s' : ℝ} (hs : -1 ≤ s) (hs1 : s < 1) (hs' : -1 ≤ s')
    (hs1' : s' < 1) (y y' : (ClosedOrientedManifold.sphere 2).carrier) :
    shellPoint (-2) s y ≠ shellPoint 2 s' y' := by
  intro h
  have e : -2 + (1 + s) * y.1 0 = 2 + (1 + s') * y'.1 0 := congrArg Prod.fst h
  have hy := abs_le.1 (abs_sphere_zero_le y)
  have hy' := abs_le.1 (abs_sphere_zero_le y')
  nlinarith [mul_le_mul_of_nonneg_left hy.2 (by linarith : (0 : ℝ) ≤ 1 + s),
    mul_le_mul_of_nonneg_left hy'.1 (by linarith : (0 : ℝ) ≤ 1 + s')]

/-- The bicollar is injective on the depths less than `1/2` in absolute value. -/
theorem injOn_pantsβ (B : BallModel 4) : InjOn (pantsβ B) {p | |p.1| < 1 / 2} := by
  have key : ∀ (c : ℝ), c = -2 ∨ c = 2 → ∀ t : ℝ, |t| < 1 / 2 →
      ∀ y : (ClosedOrientedManifold.sphere 2).carrier,
        B.ι (B.σ (shellPoint c t y)) = shellPoint c t y := fun c hc t ht y =>
    B.ι_σ_of_le (shellPoint_mem_ball hc (by linarith [(abs_lt.1 ht).1])
      (by linarith [(abs_lt.1 ht).2]) y).le
  rintro ⟨s, z⟩ hp ⟨s', z'⟩ hp' h
  have hp1 : |s| < 1 / 2 := hp
  have hp1' : |s'| < 1 / 2 := hp'
  have hs := abs_lt.1 hp1
  have hs' := abs_lt.1 hp1'
  have h' := congrArg B.ι h
  rcases z with y | y <;> rcases z' with y' | y'
  · have e : shellPoint (-2) s y = shellPoint (-2) s' y' := by
      rw [← key (-2) (Or.inl rfl) s hp1 y, ← key (-2) (Or.inl rfl) s' hp1' y']
      exact h'
    obtain ⟨rfl, rfl⟩ := shellPoint_inj (by linarith [hs.1]) (by linarith [hs'.1]) e
    rfl
  · have e : shellPoint (-2) s y = shellPoint 2 s' y' := by
      rw [← key (-2) (Or.inl rfl) s hp1 y, ← key 2 (Or.inr rfl) s' hp1' y']
      exact h'
    exact absurd e (shellPoint_left_ne_right (by linarith [hs.1]) (by linarith [hs.2])
      (by linarith [hs'.1]) (by linarith [hs'.2]) y y')
  · have e : shellPoint 2 s y = shellPoint (-2) s' y' := by
      rw [← key 2 (Or.inr rfl) s hp1 y, ← key (-2) (Or.inl rfl) s' hp1' y']
      exact h'
    exact absurd e.symm (shellPoint_left_ne_right (by linarith [hs'.1]) (by linarith [hs'.2])
      (by linarith [hs.1]) (by linarith [hs.2]) y' y)
  · have e : shellPoint 2 s y = shellPoint 2 s' y' := by
      rw [← key 2 (Or.inr rfl) s hp1 y, ← key 2 (Or.inr rfl) s' hp1' y']
      exact h'
    obtain ⟨rfl, rfl⟩ := shellPoint_inj (by linarith [hs.1]) (by linarith [hs'.1]) e
    rfl

/-- The distance to the two unit spheres is continuous. -/
theorem continuous_pantsDist : Continuous pantsDist := by
  unfold pantsDist
  fun_prop

/-- The height function is continuous. -/
theorem continuous_pantsg (B : BallModel 4) : Continuous (pantsg B) :=
  continuous_const.max (continuous_const.min
    (continuous_pantsDist.comp B.contMDiff_ι.continuous))

/-- A point of space at the distance more than `7/2` from the origin is at the distance at
least `3/2` from the point `(-c, 0, 0)` when `|c| = 2`. -/
theorem le_sqrt_shift {c : ℝ} (hc : c ^ 2 = 4) {p : ℝ × ℝ × ℝ}
    (hp : (4 - 4 / 8 : ℝ) ^ 2 < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :
    3 / 2 ≤ Real.sqrt ((p.1 + c) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) := by
  rw [Real.le_sqrt' (by norm_num)]
  rcases le_total (|p.1|) (7 / 2) with h | h
  · have h' := abs_le.1 h
    have hc' : |c| = 2 := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (sq_eq_sq_iff_abs_eq_abs c 2).1 (by rw [hc]; norm_num)
    have hc2 := abs_le.1 hc'.le
    nlinarith [h'.1, h'.2, hc2.1, hc2.2, mul_le_mul_of_nonneg_left hc2.1 (abs_nonneg p.1),
      abs_mul_abs_self p.1, neg_abs_le (p.1 * c), abs_mul p.1 c, sq_nonneg p.2.1,
      sq_nonneg p.2.2]
  · have hc' : |c| = 2 := by
      rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact (sq_eq_sq_iff_abs_eq_abs c 2).1 (by rw [hc]; norm_num)
    have h1 : -(|p.1| * 2) ≤ p.1 * c := by
      rw [← hc', ← abs_mul]
      exact neg_abs_le _
    nlinarith [abs_mul_abs_self p.1, sq_nonneg p.2.1, sq_nonneg p.2.2,
      mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ |p.1| - 1 / 2)]

/-- The height function is `1/2` at least on the collar of the boundary sphere. -/
theorem le_pantsg_outCollar (B : BallModel 4)
    (p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier) :
    1 / 2 ≤ pantsg B (B.W.outCollar p) := by
  have h := B.lt_ι_outCollar p
  have h1 := le_sqrt_shift (c := 2) (by norm_num) h
  have h2 := le_sqrt_shift (c := -2) (by norm_num) h
  have hd : 1 / 2 ≤ pantsDist (B.ι (B.W.outCollar p)) := by
    rw [pantsDist, le_sub_iff_add_le]
    exact le_min (by linarith) (by rw [← sub_eq_add_neg] at h2; linarith)
  exact le_max_of_le_right (le_min le_rfl hd)

/-- The translation by `(c, 0, 0)`, from Euclidean space to the space of triples of numbers,
as a diffeomorphism. -/
def shiftDiffeo (c : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ ℝ × ℝ × ℝ where
  toFun v := (c, 0, 0) + Knot.coords3 v
  invFun p := Skein.ofCoords3 (p - (c, 0, 0))
  left_inv v := by simp [Skein.ofCoords3_coords3]
  right_inv p := by simp [Skein.coords3_ofCoords3]
  contMDiff_toFun := (contDiff_const.add Knot.coords3.contDiff).contMDiff
  contMDiff_invFun := (Skein.ofCoords3.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff

/-- The value of the translation by `(c, 0, 0)`. -/
theorem shiftDiffeo_apply (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    shiftDiffeo c v = (c, 0, 0) + Knot.coords3 v := rfl

/-- A shell point is the translate of a point in polar coordinates. -/
theorem shellPoint_eq_shiftDiffeo (c s : ℝ) (y : (ClosedOrientedManifold.sphere 2).carrier) :
    shellPoint c s y = shiftDiffeo c (UnitBall.polarMap (-s, y)) := by
  rw [shiftDiffeo_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [shellPoint, UnitBall.polarMap, Knot.coords3_apply]

/-- The bicollar of one sphere, `(s, y) ↦ σ (c + (1 + s) y)`, is a local diffeomorphism at the
depths between `-1` and `1`. -/
theorem isLocalDiffeomorphAt_σ_shellPoint (B : BallModel 4) {c : ℝ} (hc : c = -2 ∨ c = 2)
    {p : ℝ × (ClosedOrientedManifold.sphere 2).carrier} (hp : -1 < p.1) (hp1 : p.1 < 1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => B.σ (shellPoint c q.1 q.2))
      p := by
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (-q.1, q.2)) p :=
    (((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph).prodCongr
      (Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞)).isLocalDiffeomorph p
  have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ UnitBall.polarMap (-p.1, p.2) :=
    UnitBall.isLocalDiffeomorphAt_polarMap (p := (-p.1, p.2)) (by
      change -p.1 < 1
      linarith)
  have h2 : IsLocalDiffeomorphAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (shiftDiffeo c)
      (UnitBall.polarMap (-p.1, p.2)) := (shiftDiffeo c).isLocalDiffeomorph _
  have h3 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.σ
      (shiftDiffeo c (UnitBall.polarMap (-p.1, p.2))) :=
    B.isLocalDiffeomorphAt_σ (by
      rw [← shellPoint_eq_shiftDiffeo]
      exact shellPoint_mem_ball hc hp.le hp1 p.2)
  have h := IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) B.W.carrier
    (IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)
      (IsLocalDiffeomorphAt.comp (𝓡 3) (EuclideanSpace ℝ (Fin 3)) h0 h1) h2) h3
  have e : (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier =>
      B.σ (shellPoint c q.1 q.2)) = B.σ ∘ (shiftDiffeo c ∘ (UnitBall.polarMap ∘
        fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (-q.1, q.2))) :=
    funext fun q => by rw [shellPoint_eq_shiftDiffeo]; rfl
  rw [e]
  exact h

/-- The bicollar of the two spheres is made of the bicollars of each. -/
theorem pantsβ_eq_elimCollar (B : BallModel 4) :
    pantsβ B = Manifold.elimCollar
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => B.σ (shellPoint (-2) q.1 q.2))
      (fun q : ℝ × (ClosedOrientedManifold.sphere 2).carrier => B.σ (shellPoint 2 q.1 q.2)) := by
  funext p
  obtain ⟨s, y | y⟩ := p <;> rfl

/-- The bicollar is a local diffeomorphism at the depths less than `1/2` in absolute value. -/
theorem isLocalDiffeomorphAt_pantsβ (B : BallModel 4)
    {p : ℝ × ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier}
    (hp : |p.1| < 1 / 2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (pantsβ B) p := by
  obtain ⟨s, z⟩ := p
  have hs : -(1 / 2) < s ∧ s < 1 / 2 := abs_lt.1 hp
  rw [pantsβ_eq_elimCollar]
  rcases z with y | y
  · exact Manifold.isLocalDiffeomorphAt_elimCollar_inl
      (isLocalDiffeomorphAt_σ_shellPoint B (Or.inl rfl) (p := (s, y)) (by linarith [hs.1])
        (by linarith [hs.2]))
  · exact Manifold.isLocalDiffeomorphAt_elimCollar_inr
      (isLocalDiffeomorphAt_σ_shellPoint B (Or.inr rfl) (p := (s, y)) (by linarith [hs.1])
        (by linarith [hs.2]))

/-! ### Outward polar coordinates preserve orientation -/

/-- Outward polar coordinates of space around the origin, read on the half-line: the point at
the distance `1 + t` from the origin in the direction of the point `y` of the unit sphere. -/
def outPolar (q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier) :
    EuclideanSpace ℝ (Fin 3) :=
  (1 + q.1.1 0) • (q.2.1 : EuclideanSpace ℝ (Fin 3))

/-- The derivative of the polar formula `(t, v) ↦ (1 + t) • v` on `ℝ × ℝ³`. -/
theorem hasFDerivAt_outPolarAux (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 + q.1) • q.2)
      ((1 + s) • ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)) +
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight y) (s, y) := by
  have hc : HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => 1 + q.1)
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))) (s, y) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := EuclideanSpace ℝ (Fin 3)) (p := (s, y))).const_add 1
  exact hc.smul hasFDerivAt_snd

/-- Outward polar coordinates are differentiable. -/
theorem mdifferentiableAt_outPolar
    (p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier) :
    MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) outPolar p := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        (-Manifold.halfLineCoord q.1, q.2)) :=
    (Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).neg.prodMk contMDiff_snd
  have h2 : outPolar = UnitBall.polarMap ∘
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        (-Manifold.halfLineCoord q.1, q.2)) := by
    funext q
    change (1 + q.1.1 0) • (q.2.1 : EuclideanSpace ℝ (Fin 3)) = (1 - -(q.1.1 0)) • _
    rw [sub_neg_eq_add]
  rw [h2]
  exact (UnitBall.contMDiff_polarMap.comp h1).mdifferentiableAt (by simp)

/-- The differential of outward polar coordinates at the point `(u, y)`: a tangent vector
`(x, w)` goes to `(1 + u 0) • dι w + x 0 • y`, where `dι` is the differential of the inclusion
of the sphere into space. -/
theorem mfderiv_outPolar (u : EuclideanHalfSpace 1)
    (y : (ClosedOrientedManifold.sphere 2).carrier) (x : EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 2)) :
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) outPolar (u, y)
        ((x, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      (1 + u.1 0) • mvfderiv (𝓡 2)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) y w +
        x 0 • (y.1 : EuclideanSpace ℝ (Fin 3)) := by
  have hG := Manifold.hasMFDerivAt_comp_halfLineCoord_prod
    (F := fun q : ℝ × EuclideanSpace ℝ (Fin 3) => (1 + q.1) • q.2)
    ((u, (y.1 : EuclideanSpace ℝ (Fin 3))) : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3))
    (hasFDerivAt_outPolarAux (Manifold.halfLineCoord u) y.1)
  have hι : MDifferentiableAt (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      y :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (m := ∞)).mdifferentiableAt
      (by simp)
  have hΨ : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 3))
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3))) (u, y)
      ((mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) u).prodMap
        (mfderiv (𝓡 2) (𝓡 3)
          (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
            EuclideanSpace ℝ (Fin 3)) y)) :=
    HasMFDerivAt.prodMap (p := (u, y)) (hasMFDerivAt_id u) hι.hasMFDerivAt
  have hid : mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1) u =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := mfderiv_id
  rw [hid] at hΨ
  have hcomp := HasMFDerivAt.comp (x := (u, y))
    (g := fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3) =>
      (1 + Manifold.halfLineCoord q.1) • q.2)
    (f := Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3))) hG hΨ
  have hfun : (fun q : EuclideanHalfSpace 1 × EuclideanSpace ℝ (Fin 3) =>
        (1 + Manifold.halfLineCoord q.1) • q.2) ∘
      Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) = outPolar := rfl
  rw [hfun] at hcomp
  exact DFunLike.congr_fun hcomp.mfderiv
    ((x, w) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))

/-- Outward polar coordinates preserve orientation: the half-line points out of the ball, and
the sphere is oriented with the outward normal first. -/
theorem preservesAt_outPolar
    (p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier) :
    (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) outPolar p := by
  obtain ⟨u, y⟩ := p
  have hu : 0 ≤ u.1 0 := Manifold.halfLineCoord_nonneg u
  have hne : Nonempty (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨0, by rw [finrank_euclideanSpace_fin]; norm_num⟩⟩
  let oy : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    (Manifold.sphereOrientation 2).toFun y
  let c : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 2)) :=
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).adjustToOrientation oy
  have hc : c.orientation = oy := Module.Basis.orientation_adjustToOrientation _ _
  let c' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    c.reindex (finCongr finrank_euclideanSpace_fin)
  let e : Module.Basis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis
  let b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
    (e.prod c').reindex finSumFinEquiv
  have hb0 : b 0 = (e 0, 0) := by
    change ((e.prod c').reindex finSumFinEquiv) 0 = _
    rw [Module.Basis.reindex_apply]
    have h : (finSumFinEquiv (m := 1) (n := 2)).symm 0 = Sum.inl 0 := by decide
    rw [h, Module.Basis.prod_apply]
    rfl
  have hb1 : b 1 = (0, c' 0) := by
    change ((e.prod c').reindex finSumFinEquiv) 1 = _
    rw [Module.Basis.reindex_apply]
    have h : (finSumFinEquiv (m := 1) (n := 2)).symm 1 = Sum.inr 0 := by decide
    rw [h, Module.Basis.prod_apply]
    rfl
  have hb2 : b 2 = (0, c' 1) := by
    change ((e.prod c').reindex finSumFinEquiv) 2 = _
    rw [Module.Basis.reindex_apply]
    have h : (finSumFinEquiv (m := 1) (n := 2)).symm 2 = Sum.inr 1 := by decide
    rw [h, Module.Basis.prod_apply]
    rfl
  have hc' : c'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm) = c := by
    apply Module.Basis.eq_of_apply_eq
    intro k
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    exact congrArg c (Fin.ext rfl)
  have hor : (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).toFun (u, y) =
      (b.reindex (finCongr UnitBall.finrank_halfLine_prod_plane.symm)).orientation := by
    have h := UnitBall.prod_orientation_of_finrank_one_two
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
      UnitBall.finrank_halfLine_prod_plane e c' b hb0 hb1 hb2
    rw [hc', hc] at h
    exact h
  refine Manifold.Orientation.preservesAt_of_basis_det_pos UnitBall.finrank_halfLine_prod_plane
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) b
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis hor ?_ ?_
  · exact (Module.Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm
  · have hpos := (Manifold.basis_orientation_eq_sphereOrientation_iff 2 y c).1 hc
    have hc0 : c' 0 = c (finCongr finrank_euclideanSpace_fin.symm 0) :=
      Module.Basis.reindex_apply _ _ _
    have hc1 : c' 1 = c (finCongr finrank_euclideanSpace_fin.symm 1) :=
      Module.Basis.reindex_apply _ _ _
    have he0 : (e 0) 0 = 1 := by simp [e]
    have h0 := mfderiv_outPolar u y (e 0) 0
    have h1 := mfderiv_outPolar u y 0 (c' 0)
    have h2 := mfderiv_outPolar u y 0 (c' 1)
    rw [← hb0] at h0
    rw [← hb1] at h1
    rw [← hb2] at h2
    have hz : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) z (0 : EuclideanSpace ℝ (Fin 2)) = 0 := fun z => map_zero _
    have hzero : ((0 : EuclideanSpace ℝ (Fin 1)) 0 : ℝ) = 0 := rfl
    rw [hz y, he0, smul_zero, zero_add, one_smul] at h0
    rw [hzero, zero_smul, add_zero, hc0] at h1
    rw [hzero, zero_smul, add_zero, hc1] at h2
    let w : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      Fin.cons (y.1 : EuclideanSpace ℝ (Fin 3)) fun j : Fin 2 =>
        mvfderiv (𝓡 2) (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
          EuclideanSpace ℝ (Fin 3)) y (c (finCongr finrank_euclideanSpace_fin.symm j))
    have hfam : (fun i => mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 3) outPolar (u, y) (b i)) =
        fun i => (![1, 1 + u.1 0, 1 + u.1 0] : Fin 3 → ℝ) i • w i := by
      funext i
      fin_cases i
      · refine h0.trans ?_
        change (y.1 : EuclideanSpace ℝ (Fin 3)) = (1 : ℝ) • (y.1 : EuclideanSpace ℝ (Fin 3))
        rw [one_smul]
      · exact h1
      · exact h2
    have hlt : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun i => (![1, 1 + u.1 0, 1 + u.1 0] : Fin 3 → ℝ) i • w i) := by
      rw [AlternatingMap.map_smul_univ, Fin.prod_univ_three]
      have hw : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det w := hpos
      have hs : 0 < 1 + u.1 0 := by linarith
      have e0 : (![1, 1 + u.1 0, 1 + u.1 0] : Fin 3 → ℝ) 0 = 1 := rfl
      have e1 : (![1, 1 + u.1 0, 1 + u.1 0] : Fin 3 → ℝ) 1 = 1 + u.1 0 := rfl
      have e2 : (![1, 1 + u.1 0, 1 + u.1 0] : Fin 3 → ℝ) 2 = 1 + u.1 0 := rfl
      rw [e0, e1, e2, smul_eq_mul, one_mul]
      exact mul_pos (mul_pos hs hs) hw
    exact lt_of_lt_of_eq hlt (congrArg (fun f : Fin 3 → EuclideanSpace ℝ (Fin 3) =>
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det f) hfam).symm

/-- The shell around `(c, 0, 0)` in outward polar coordinates: a translate of the outward polar
coordinates around the origin, read in the coordinates of space. -/
theorem shellPoint_eq_comp (c : ℝ) :
    (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
      shellPoint c (q.1.1 0) q.2) =
    Knot.coords3 ∘ (fun x : EuclideanSpace ℝ (Fin 3) => Skein.ofCoords3 (c, 0, 0) + x) ∘
      outPolar := by
  funext q
  simp [shellPoint, outPolar, Knot.coords3_apply, Skein.ofCoords3_apply]

/-- Read on the half-line, the shells around `(c, 0, 0)` in outward polar coordinates preserve
orientation: the half-line points away from the centre, and the sphere is oriented with the
outward normal first. -/
theorem preservesAt_shellPoint (c : ℝ)
    (p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier) :
    (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation)
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        shellPoint c (q.1.1 0) q.2) p := by
  rw [shellPoint_eq_comp]
  have d1 := mdifferentiableAt_outPolar p
  have d2 : MDifferentiableAt (𝓡 3) (𝓡 3)
      (fun x : EuclideanSpace ℝ (Fin 3) => Skein.ofCoords3 (c, 0, 0) + x) (outPolar p) :=
    ((contDiff_const.add contDiff_id).contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) Knot.coords3
      (Skein.ofCoords3 (c, 0, 0) + outPolar p) :=
    (Knot.coords3.contMDiff (n := ∞)).mdifferentiableAt (by simp)
  have h12 := Manifold.Orientation.PreservesAt.comp
    (g := fun x : EuclideanSpace ℝ (Fin 3) => Skein.ofCoords3 (c, 0, 0) + x) (f := outPolar)
    (Manifold.Orientation.euclidean_preserves_add_left (Skein.ofCoords3 (c, 0, 0)) (outPolar p))
    (preservesAt_outPolar p) d2 d1
  exact Manifold.Orientation.PreservesAt.comp (g := Knot.coords3)
    (f := (fun x : EuclideanSpace ℝ (Fin 3) => Skein.ofCoords3 (c, 0, 0) + x) ∘ outPolar)
    (UnitBall.preserves_coords3 _) h12 d3
    (MDifferentiableAt.comp p
      (g := fun x : EuclideanSpace ℝ (Fin 3) => Skein.ofCoords3 (c, 0, 0) + x) (f := outPolar)
      d2 d1)

/-- The outward polar map around `(c, 0, 0)`, read on the half-line, is smooth. -/
theorem contMDiff_shellPoint (c : ℝ) :
    ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        shellPoint c (q.1.1 0) q.2) := by
  have h : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        shiftDiffeo c (UnitBall.polarMap (-(q.1.1 0), q.2))) :=
    (shiftDiffeo c).contMDiff.comp (UnitBall.contMDiff_polarMap.comp
      ((Manifold.contMDiff_halfLineCoord.comp contMDiff_fst).neg.prodMk contMDiff_snd))
  have e : (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
      shellPoint c (q.1.1 0) q.2) = fun q => shiftDiffeo c (UnitBall.polarMap (-(q.1.1 0), q.2)) :=
    funext fun q => shellPoint_eq_shiftDiffeo c _ _
  rw [e]
  exact h

/-- Read on the half-line, the bicollar of one sphere preserves orientation at the depths less
than `1`. -/
theorem preservesAt_σ_shellPoint (B : BallModel 4) {c : ℝ} (hc : c = -2 ∨ c = 2)
    {p : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier} (hp : p.1.1 0 < 1) :
    (halfLine.prod (ClosedOrientedManifold.sphere 2).orientation).PreservesAt B.W.orientation
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        B.σ (shellPoint c (q.1.1 0) q.2)) p := by
  have hp0 : (0 : ℝ) ≤ p.1.1 0 := p.1.2
  have hmem := shellPoint_mem_ball hc (by linarith : (-1 : ℝ) ≤ p.1.1 0) hp p.2
  have hd1 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        shellPoint c (q.1.1 0) q.2) p :=
    (contMDiff_shellPoint c).mdifferentiableAt (by simp)
  have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) B.σ
      (shellPoint c (p.1.1 0) p.2) :=
    (B.contMDiffOn_σ.contMDiffAt
      ((BallModel.isOpen_openBall 4).mem_nhds hmem)).mdifferentiableAt (by simp)
  exact Manifold.Orientation.PreservesAt.comp (B.preservesAt_σ _ hmem)
    (preservesAt_shellPoint c p) hd2 hd1

/-- Read on the half-line, the bicollar preserves orientation at the depths less than `1/2`. -/
theorem preservesAt_pantsβ (B : BallModel 4)
    {p : EuclideanHalfSpace 1 ×
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier}
    (hp : p.1.1 0 < 1 / 2) :
    (halfLine.prod
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).orientation
      ).PreservesAt B.W.orientation
      (fun q : EuclideanHalfSpace 1 ×
          ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier =>
        pantsβ B (q.1.1 0, q.2)) p := by
  have e : (fun q : EuclideanHalfSpace 1 ×
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier =>
        pantsβ B (q.1.1 0, q.2)) = Manifold.elimCollar
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        B.σ (shellPoint (-2) (q.1.1 0) q.2))
      (fun q : EuclideanHalfSpace 1 × (ClosedOrientedManifold.sphere 2).carrier =>
        B.σ (shellPoint 2 (q.1.1 0) q.2)) := by
    funext q
    obtain ⟨u, y | y⟩ := q <;> rfl
  rw [e]
  obtain ⟨u, y | y⟩ := p
  · exact Manifold.Orientation.preservesAt_elimCollar_inl
      (preservesAt_σ_shellPoint B (Or.inl rfl) (p := (u, y)) (hp.trans (by norm_num)))
  · exact Manifold.Orientation.preservesAt_elimCollar_inr
      (preservesAt_σ_shellPoint B (Or.inr rfl) (p := (u, y)) (hp.trans (by norm_num)))

/-- The ball of radius `4` is cut along the two unit spheres around `(-2, 0, 0)` and
`(2, 0, 0)`: the data of a cut, with the bicollar `pantsβ` and the height `pantsg`. -/
theorem exists_pantsCut (B : BallModel 4) :
    ∃ D : BicollarCut B.W
        ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)),
      D.β = pantsβ B ∧ D.g = pantsg B ∧ D.δ = 1 / 2 ∧ D.a = 1 / 8 := by
  obtain ⟨κ, hκ, hd, hκ0, hκlt⟩ := Manifold.exists_contDiff_squeeze (c := 1 / 2) (by norm_num)
  refine ⟨{
    β := pantsβ B
    g := pantsg B
    δ := 1 / 2
    κ := κ
    a := 1 / 8
    δ_pos := by norm_num
    continuous_g := continuous_pantsg B
    isLocalDiffeomorphAt_β := fun p hp => isLocalDiffeomorphAt_pantsβ B hp
    injOn_β := injOn_pantsβ B
    preservesAt_β := fun p hp => preservesAt_pantsβ B hp
    g_β := fun p hp => pantsg_pantsβ B hp
    cover := fun x hx => mem_image_pantsβ B hx
    g_inCollar := fun p _ => isEmptyElim p.2
    g_outCollar := fun p => le_pantsg_outCollar B _
    contDiff_κ := hκ
    deriv_κ_pos := hd
    a_pos := by norm_num
    κ_of_le := fun t ht => hκ0 t (by linarith)
    κ_lt := hκlt }, rfl, rfl, rfl, rfl⟩

/-! ### The pants from the cut -/

/-- A point of space is not inside the two unit spheres exactly when its distance to them is
not negative. -/
theorem pantsDist_nonneg_iff (p : ℝ × ℝ × ℝ) :
    0 ≤ pantsDist p ↔ 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  unfold pantsDist
  rw [sub_nonneg, le_min_iff, Real.one_le_sqrt, Real.one_le_sqrt]

/-- A point of space is outside the two closed unit balls exactly when its distance to the two
spheres is positive. -/
theorem pantsDist_pos_iff (p : ℝ × ℝ × ℝ) :
    0 < pantsDist p ↔ 1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  unfold pantsDist
  rw [sub_pos, lt_min_iff, Real.lt_sqrt zero_le_one, Real.lt_sqrt zero_le_one, one_pow]

/-- The height function is not negative exactly outside the two open unit balls. -/
theorem pantsg_nonneg_iff (B : BallModel 4) (w : B.W.carrier) :
    0 ≤ pantsg B w ↔ 0 ≤ pantsDist (B.ι w) := by
  unfold pantsg
  rw [le_max_iff, le_min_iff]
  constructor
  · rintro (h | ⟨-, h⟩)
    · norm_num at h
    · exact h
  · intro h
    exact Or.inr ⟨by norm_num, h⟩

/-- The height function is positive exactly outside the two closed unit balls. -/
theorem pantsg_pos_iff (B : BallModel 4) (w : B.W.carrier) :
    0 < pantsg B w ↔ 0 < pantsDist (B.ι w) := by
  unfold pantsg
  rw [lt_max_iff, lt_min_iff]
  constructor
  · rintro (h | ⟨-, h⟩)
    · norm_num at h
    · exact h
  · intro h
    exact Or.inr ⟨by norm_num, h⟩

/-- The height function is not negative over the points of the pants region. -/
theorem pantsg_σ_nonneg (B : BallModel 4) {p : ℝ × ℝ × ℝ}
    (h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧ 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) : 0 ≤ pantsg B (B.σ p) := by
  rw [pantsg_nonneg_iff, B.ι_σ_of_le h.1]
  exact (pantsDist_nonneg_iff p).2 h.2

/-- The inclusion of the upper part of a cut into the bordism preserves orientation, also at
the points of the new end. -/
theorem _root_.BordismB.BicollarCut.preserves_incl {m : ℕ} {M N L : ClosedOrientedManifold m}
    {W : BordismB M N} (D : BicollarCut W L) : D.orientation.Preserves W.orientation D.incl := by
  intro w
  rcases (D.g_incl_nonneg w).lt_or_eq with hx | hx
  · exact D.preservesAt_incl hx
  · obtain ⟨y, rfl⟩ := D.exists_inCollar_eq hx.symm
    set p : EuclideanHalfSpace 1 × L.carrier := (Manifold.halfLineMk 0, y) with hp
    have hp0 : p.1.1 0 = 0 := Manifold.halfLineCoord_mk_of_nonneg le_rfl
    have hβ := D.preservesAt_β p (by rw [hp0]; exact D.δ_pos)
    have hev : (fun q : EuclideanHalfSpace 1 × L.carrier => D.β (q.1.1 0, q.2)) =ᶠ[𝓝 p]
        D.incl ∘ D.inCollar := by
      have hopen : IsOpen {q : EuclideanHalfSpace 1 × L.carrier |
          Manifold.halfLineCoord q.1 < D.a} :=
        isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) continuous_const
      have hmem : p ∈ {q : EuclideanHalfSpace 1 × L.carrier |
          Manifold.halfLineCoord q.1 < D.a} := by
        change p.1.1 0 < D.a
        rw [hp0]
        exact D.a_pos
      filter_upwards [hopen.mem_nhds hmem] with q hq
      exact (D.incl_inCollar_of_le (le_of_lt hq)).symm
    have hcomp := hβ.congr_of_eventuallyEq hev
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := D.inCollar) (ψ := D.incl)
      (D.preserves_inCollar p) hcomp ((D.contMDiff_incl _).mdifferentiableAt (by simp))
      ((D.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp))

section Cut

variable {B : BallModel 4}
  (D : BicollarCut B.W
    ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)))

/-- The map of the upper part of the cut of the ball of radius `4` to space. -/
def pantsMap (w : D.Carrier) : ℝ × ℝ × ℝ := B.ι (D.incl w)

variable {D}

/-- The map of the upper part of the cut to space is smooth. -/
theorem contMDiff_pantsMap : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (pantsMap D) :=
  B.contMDiff_ι.comp D.contMDiff_incl

/-- The map of the upper part of the cut to space is injective. -/
theorem injective_pantsMap : Function.Injective (pantsMap D) :=
  B.injective_ι.comp D.injective_incl

/-- The image of the upper part of the cut lies in the pants region. -/
theorem pantsMap_mem (hg : D.g = pantsg B) (w : D.Carrier) :
    (pantsMap D w).1 ^ 2 + (pantsMap D w).2.1 ^ 2 + (pantsMap D w).2.2 ^ 2 ≤ 4 ^ 2 ∧
      1 ≤ ((pantsMap D w).1 + 2) ^ 2 + (pantsMap D w).2.1 ^ 2 + (pantsMap D w).2.2 ^ 2 ∧
      1 ≤ ((pantsMap D w).1 - 2) ^ 2 + (pantsMap D w).2.1 ^ 2 + (pantsMap D w).2.2 ^ 2 := by
  refine ⟨?_, ?_⟩
  · have h : pantsMap D w ∈ range B.ι := mem_range_self _
    rw [B.range_ι] at h
    exact h
  · have h := D.g_incl_nonneg w
    rw [hg, pantsg_nonneg_iff] at h
    exact (pantsDist_nonneg_iff _).1 h

/-- The image of the upper part of the cut is the pants region. -/
theorem range_pantsMap (hg : D.g = pantsg B) :
    range (pantsMap D) = {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
      1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact pantsMap_mem hg w
  · intro hp
    have h : 0 ≤ D.g (B.σ p) := by
      rw [hg]
      exact pantsg_σ_nonneg B hp
    exact ⟨D.point (B.σ p) h, B.ι_σ_of_le hp.1⟩

/-- The map of the upper part of the cut to space preserves orientation. -/
theorem preserves_pantsMap : D.orientation.Preserves
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (pantsMap D) := fun w =>
  Manifold.Orientation.PreservesAt.comp (g := B.ι) (f := D.incl) (B.preserves_ι _)
    (D.preserves_incl w) ((B.contMDiff_ι _).mdifferentiableAt (by simp))
    ((D.contMDiff_incl w).mdifferentiableAt (by simp))

/-- The collar of the new ends is radial: the image in space of the point at height `t < 1/32`
over a point of one of the two spheres is the point of the shell of radius `1 + t`. -/
theorem pantsMap_inCollar (hβ : D.β = pantsβ B) (ha : D.a = 1 / 8) (u : EuclideanHalfSpace 1)
    (hu : u.1 0 < 1 / 32)
    (y : ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier) :
    pantsMap D (D.inCollar (u, y)) =
      Sum.elim (shellPoint (-2) (u.1 0)) (shellPoint 2 (u.1 0)) y := by
  have hq : Manifold.halfLineCoord (u, y).1 ≤ D.a := by
    rw [ha]
    exact le_of_lt (lt_trans hu (by norm_num))
  have hu0 : 0 ≤ u.1 0 := u.2
  unfold pantsMap
  rw [D.incl_inCollar_of_le hq, hβ]
  unfold pantsβ
  apply B.ι_σ_of_le
  rcases y with x | x
  · exact (shellPoint_mem_ball (Or.inl rfl) (by linarith) (by linarith) x).le
  · exact (shellPoint_mem_ball (Or.inr rfl) (by linarith) (by linarith) x).le

/-- The collar of the old end is radial: the image in space of the point at depth `t < 1/32`
under the point `x` of the sphere is `(4 - t) x`. -/
theorem pantsMap_outCollar (ha : D.a = 1 / 8) (u : EuclideanHalfSpace 1) (hu : u.1 0 < 1 / 32)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    pantsMap D (D.outCollar (u, x)) =
      ((4 - u.1 0) * x.1 0, (4 - u.1 0) * x.1 1, (4 - u.1 0) * x.1 2) := by
  have hq : Manifold.halfLineCoord (u, x).1 ≤ D.a := by
    rw [ha]
    exact le_of_lt (lt_trans hu (by norm_num))
  unfold pantsMap
  rw [D.incl_outCollar_of_le hq]
  exact B.ι_outCollar u hu x

/-- The inverse of the map of the upper part of the cut onto the pants region; outside the
region its value is the point over the origin. -/
def pantsInv (hg : D.g = pantsg B) (p : ℝ × ℝ × ℝ) : D.Carrier :=
  if h : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧ 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 then
    D.point (B.σ p) (by rw [hg]; exact pantsg_σ_nonneg B h)
  else
    D.point (B.σ 0) (by rw [hg]; exact pantsg_σ_nonneg B (by norm_num))

/-- On the pants region, the inverse map followed by the inclusion into the ball is the
inverse map of the ball. -/
theorem incl_pantsInv (hg : D.g = pantsg B) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧ 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) : D.incl (pantsInv hg p) = B.σ p := by
  unfold pantsInv
  rw [dif_pos hp]
  rfl

/-- The inverse map is a left inverse of the map to space. -/
theorem pantsInv_pantsMap (hg : D.g = pantsg B) (w : D.Carrier) :
    pantsInv hg (pantsMap D w) = w := by
  apply D.injective_incl
  rw [incl_pantsInv hg (pantsMap_mem hg w)]
  exact B.σ_ι _

/-- On the pants region, the inverse map is a right inverse of the map to space. -/
theorem pantsMap_pantsInv (hg : D.g = pantsg B) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧ 1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) : pantsMap D (pantsInv hg p) = p := by
  unfold pantsMap
  rw [incl_pantsInv hg hp, B.ι_σ_of_le hp.1]

/-- The inverse map is smooth at the interior points of the pants region. -/
theorem contMDiffAt_pantsInv (hg : D.g = pantsg B) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 ∧ 1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (pantsInv hg) p := by
  have hopen : IsOpen {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 4 ^ 2 ∧
      1 < (q.1 + 2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 ∧ 1 < (q.1 - 2) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2} :=
    (isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt continuous_const (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop)))
  have hball : IsOpen {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 < 4 ^ 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ B.σ p :=
    B.contMDiffOn_σ.contMDiffAt (hball.mem_nhds hp.1)
  have hle : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
      1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 :=
    ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have hev : D.incl ∘ pantsInv hg =ᶠ[𝓝 p] B.σ := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact incl_pantsInv hg ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩
  have hpos : 0 < D.g (D.incl (pantsInv hg p)) := by
    rw [incl_pantsInv hg hle, hg, pantsg_pos_iff, B.ι_σ_of_le hle.1]
    exact (pantsDist_pos_iff p).2 hp.2
  have hcont : ContinuousAt (pantsInv hg) p := by
    rw [D.isEmbedding_incl.continuousAt_iff]
    exact hσ.continuousAt.congr hev.symm
  refine ((D.isLocalDiffeomorphAt_incl hpos).contMDiffAt_comp_iff_left hcont).1 ?_
  exact hσ.congr_of_eventuallyEq hev

/-- The inverse map preserves orientation at the interior points of the pants region. -/
theorem preservesAt_pantsInv (hg : D.g = pantsg B) {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 ∧ 1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧
      1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      D.orientation (pantsInv hg) p := by
  have h1 := preserves_pantsMap (D := D) (pantsInv hg p)
  have h2 : D.orientation.PreservesAt D.orientation (pantsInv hg ∘ pantsMap D)
      (pantsInv hg p) := by
    have h : pantsInv hg ∘ pantsMap D = id := funext (pantsInv_pantsMap hg)
    rw [h]
    exact Manifold.Orientation.preservesAt_id _ _
  have hp' := pantsMap_pantsInv hg (p := p) ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩
  have h3 := Manifold.Orientation.PreservesAt.of_comp_right (j := pantsMap D)
    (ψ := pantsInv hg) h1 h2
    (by rw [hp']; exact (contMDiffAt_pantsInv hg hp).mdifferentiableAt (by simp))
    ((contMDiff_pantsMap _).mdifferentiableAt (by simp))
  rwa [hp'] at h3

end Cut

/-- The closed ball of radius `4` of space minus the open unit balls around `(-2, 0, 0)` and
`(2, 0, 0)` is a bordism from two spheres to the sphere, with radial collars of unit speed:
there are a bordism `W`, a map `ι` of `W` onto the region and its inverse `σ`, smooth and
orientation-preserving in the interior of the region. -/
theorem exists_pantsBordism :
    ∃ (W : BordismB ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
        (ClosedOrientedManifold.sphere 2))
      (ι : W.carrier → ℝ × ℝ × ℝ) (σ : ℝ × ℝ × ℝ → W.carrier),
      ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ ι ∧ Function.Injective ι ∧
      range ι = {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 4 ^ 2 ∧
        1 ≤ (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 ≤ (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} ∧
      W.orientation.Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) ι ∧
      (∀ u : EuclideanHalfSpace 1, u.1 0 < 1 / 32 →
        ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
          ι (W.inCollar (u, Sum.inl x)) =
            (-2 + (1 + u.1 0) * x.1 0, (1 + u.1 0) * x.1 1, (1 + u.1 0) * x.1 2) ∧
          ι (W.inCollar (u, Sum.inr x)) =
            (2 + (1 + u.1 0) * x.1 0, (1 + u.1 0) * x.1 1, (1 + u.1 0) * x.1 2) ∧
          ι (W.outCollar (u, x)) =
            ((4 - u.1 0) * x.1 0, (4 - u.1 0) * x.1 1, (4 - u.1 0) * x.1 2)) ∧
      (∀ w, σ (ι w) = w) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ σ
        {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 ∧
          1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ∧ 1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2} ∧
      ∀ p : ℝ × ℝ × ℝ, p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < 4 ^ 2 →
        1 < (p.1 + 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 → 1 < (p.1 - 2) ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 →
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
          W.orientation σ p := by
  obtain ⟨B⟩ := nonempty_ballModel 4 (by norm_num)
  obtain ⟨D, hβ, hg, -, ha⟩ := exists_pantsCut B
  exact ⟨D.bordism, pantsMap D, pantsInv hg, contMDiff_pantsMap, injective_pantsMap,
    range_pantsMap hg, preserves_pantsMap,
    fun u hu x => ⟨pantsMap_inCollar hβ ha u hu (Sum.inl x),
      pantsMap_inCollar hβ ha u hu (Sum.inr x), pantsMap_outCollar ha u hu x⟩,
    pantsInv_pantsMap hg, fun p hp => (contMDiffAt_pantsInv hg hp).contMDiffWithinAt,
    fun p h4 h1 h2 => preservesAt_pantsInv hg ⟨h4, h1, h2⟩⟩

end CGP.Pants
