/-
The exterior fields of positive gluings from the fields in coefficients of the quaternion frame.
-/
import Canon.Bridge.Proofs.CGP.Torsion.Phase.Coordinates
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Exterior
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.PositiveGluing
import Canon.Bridge.Proofs.CGP.Torsion.PhaseExists.PushForward
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger

/-!
# Exterior fields of positive gluings

The adapted field of a positive gluing, pulled back through the exterior map and read in the
quaternion frame, is tangent to the meridians near the tubes and its locus has index one.

## Main results

* `CGP.exists_exteriorField`
-/

open Set Filter Topology Metric Manifold3.IsChargeStructure
open scoped Manifold ContDiff Real

noncomputable section

namespace CGP.ExteriorCharge

open Knot Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {ψ : SphereThree → N}

/-- A field of the manifold pulled back through a map, in coefficients. -/
def pullCoeff (ψ : SphereThree → N) (X : ∀ x : N, TangentSpace (𝓡 3) x) (x : S3) : E3 :=
  coeff x ((differential (𝓡 3) (𝓡 3) ψ x).inverse (X (ψ x)))

omit [IsManifold (𝓡 3) ∞ N] in
theorem differential_pullCoeff {x : S3} (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x)
    (X : ∀ x : N, TangentSpace (𝓡 3) x) :
    differential (𝓡 3) (𝓡 3) ψ x (Manifold.quatFrame x (pullCoeff ψ X x)) = (X (ψ x) : E3) := by
  refine (congrArg (differential (𝓡 3) (𝓡 3) ψ x)
    (quatFrame_coeff x ((differential (𝓡 3) (𝓡 3) ψ x).inverse (X (ψ x))))).trans ?_
  exact ContinuousLinearMap.IsInvertible.self_apply_inverse
    ⟨ContinuousLinearEquiv.ofBijective (differential (𝓡 3) (𝓡 3) ψ x)
      (LinearMap.ker_eq_bot.2 (hψ.mfderivToContinuousLinearEquiv (by simp)).injective)
      (LinearMap.range_eq_top.2 (hψ.mfderivToContinuousLinearEquiv (by simp)).surjective), rfl⟩ _

omit [IsManifold (𝓡 3) ∞ N] in
theorem pullCoeff_eq {x : S3} (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x)
    {X : ∀ x : N, TangentSpace (𝓡 3) x} {a : TangentSpace (𝓡 3) x}
    (h : (mfderiv (𝓡 3) (𝓡 3) ψ x a : E3) = X (ψ x)) : pullCoeff ψ X x = coeff x a := by
  have h1 := differential_pullCoeff hψ X
  have h2 : Manifold.quatFrame x (pullCoeff ψ X x) = a :=
    (hψ.mfderivToContinuousLinearEquiv (by simp)).injective (h1.trans h.symm)
  rw [← h2, coeff_quatFrame]

/-- A continuous field is pulled back continuously where the map is a local diffeomorphism. -/
theorem continuousAt_pullCoeff {x : S3} (hψ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x)
    {X : ∀ x : N, TangentSpace (𝓡 3) x}
    (hX : Continuous fun q => (⟨q, X q⟩ : TangentBundle (𝓡 3) N)) :
    ContinuousAt (pullCoeff ψ X) x := by
  obtain ⟨Φ, hx, he⟩ := hψ
  have ht : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target)
      (Bundle.TotalSpace.proj ⁻¹' Φ.target) :=
    Φ.symm.contMDiffOn_toFun.continuousOn_tangentMapWithin (by simp) Φ.open_target.uniqueMDiffOn
  have hmem : ψ x ∈ Φ.target := by rw [he hx]; exact Φ.map_source hx
  have hWx : ContinuousAt (fun a : S3 => (⟨ψ a, X (ψ a)⟩ : TangentBundle (𝓡 3) N)) x :=
    hX.continuousAt.comp
      ((show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x from ⟨Φ, hx, he⟩).contMDiffAt.continuousAt)
  have hc : ContinuousAt (fun a : S3 =>
      tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target (⟨ψ a, X (ψ a)⟩ : TangentBundle (𝓡 3) N)) x :=
    ContinuousAt.comp (g := tangentMapWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target)
      (ht.continuousAt ((Φ.open_target.preimage
        (FiberBundle.continuous_proj E3 (TangentSpace (𝓡 3)))).mem_nhds hmem)) hWx
  refine (continuous_coeff.continuousAt.comp hc).congr ?_
  filter_upwards [Φ.open_source.mem_nhds hx] with a ha
  have hfy : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ a := ⟨Φ, ha, he⟩
  have hyt : ψ a ∈ Φ.target := he ha ▸ Φ.map_source ha
  have hsa : Φ.symm (ψ a) = a := (congrArg Φ.symm (he ha)).trans (Φ.left_inv ha)
  have hd := (Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hyt)).mdifferentiableAt
    (by simp)
  have hid : Φ.symm ∘ ψ =ᶠ[𝓝 a] id := by
    filter_upwards [Φ.open_source.mem_nhds ha] with y hy
    exact (congrArg Φ.symm (he hy)).trans (Φ.left_inv hy)
  have hcomp := (mfderiv_comp a hd (hfy.contMDiffAt.mdifferentiableAt (by simp))).symm.trans
    (hid.mfderiv_eq.trans mfderiv_id)
  have key : ∀ y z : S3, y = z → ∀ b : E3, coeff y b = coeff z b := by
    rintro y _ rfl b
    rfl
  show coeff (Φ.symm (ψ a)) (mfderivWithin (𝓡 3) (𝓡 3) Φ.symm Φ.target (ψ a) (X (ψ a))) = _
  rw [mfderivWithin_of_isOpen Φ.open_target hyt]
  refine (key _ _ hsa _).trans (congrArg (coeff a) ?_)
  have h := (congrArg (differential (𝓡 3) (𝓡 3) ψ a)
    (quatFrame_coeff a ((differential (𝓡 3) (𝓡 3) ψ a).inverse (X (ψ a))))).symm.trans
    (differential_pullCoeff hfy X)
  exact (congrArg (mfderiv (𝓡 3) (𝓡 3) Φ.symm (ψ a)) h.symm).trans
    (DFunLike.congr_fun hcomp _)

variable {F : Canon.Link} {oN : ManifoldOrientation (𝓡 3) N}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {σ : Fin F.numComponents → ℝ × ℂ → N}

/-- The tube of the gluing of half the radius, in the sphere. -/
abbrev halfTube (g : F.IsSurgeryGluing oN τ ψ σ) :
    Knot.Tube (Knot.Link.ofPeriodOne F (Equiv.refl _)).toSphere :=
  (Knot.Tube.ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num)

/-- The exterior map on the tube of half the radius. -/
theorem gluing_halfTube (g : F.IsSurgeryGluing oN τ ψ σ) (i : Fin F.numComponents) (t : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    ψ (halfTube g i (t, (ρ : ℂ) * unitPoint x)) =
      σ i (x, ((ρ / 2 : ℝ) : ℂ) * unitPoint ((2 * π)⁻¹ * t)) := by
  rw [g.gluing i x ((2 * π)⁻¹ * t) (ρ / 2) (by positivity)]
  refine congrArg ψ ?_
  rw [Knot.toSphereThree_eq_stereoInv]
  show stereoInv (τ i ((2 * π)⁻¹ * t, ((1 / 2 : ℝ) : ℂ) * ((ρ : ℂ) * unitPoint x))) = _
  push_cast
  ring_nf

theorem mem_complement (g : F.IsSurgeryGluing oN τ ψ σ) {i : Fin F.numComponents} {p : ℝ × ℂ}
    (hp : p.2 ≠ 0) : halfTube g i p ∉ F.sphereImage := by
  have h := (halfTube g).mem_complement i p.1 hp
  rw [Knot.sphereImage_eq_carrier_ofPeriodOne F (Equiv.refl _)]
  exact h

/-- The meridional and the radial vector of the tube in the coordinates of the new solid tori. -/
theorem mfderiv_halfTube (g : F.IsSurgeryGluing oN τ ψ σ) (i : Fin F.numComponents) (p : ℝ × ℂ)
    (hp : p.2 ≠ 0) :
    ∃ q : ℝ × ℂ, ‖q.2‖ = ‖p.2‖ / 2 ∧ ψ (halfTube g i p) = σ i q ∧
      (mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i p)
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (halfTube g i) p
            (0, ((2 * π : ℝ) : ℂ) * Complex.I * p.2)) : E3) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q (1, 0) ∧
      (mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i p)
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (halfTube g i) p (0, p.2)) : E3) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q (0, q.2) := by
  obtain ⟨t, z⟩ := p
  set ρ := ‖z‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hp
  set x := (2 * π)⁻¹ * Complex.arg z with hx
  have hz : z = (ρ : ℂ) * unitPoint x := by
    rw [hx, unitPoint, Circle.coe_exp, mul_inv_cancel_left₀ (by positivity), hρ,
      Complex.norm_mul_exp_arg_mul_I]
  set q : ℝ × ℂ := (x, ((ρ / 2 : ℝ) : ℂ) * unitPoint ((2 * π)⁻¹ * t)) with hq
  refine ⟨q, ?_, by rw [hz]; exact gluing_halfTube g i t hρ0 x, ?_, ?_⟩
  · show ‖((ρ / 2 : ℝ) : ℂ) * unitPoint _‖ = ρ / 2
    rw [norm_mul, unitPoint, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  all_goals
    have hT := ((halfTube g).contMDiff_self i).mdifferentiableAt (x := (t, (ρ : ℂ) * unitPoint x))
      (by simp)
    have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (halfTube g i (t, (ρ : ℂ) * unitPoint x)) :=
      (g.exterior_localDiffeomorph _ (mem_complement g (p := (t, (ρ : ℂ) * unitPoint x))
        (hz ▸ hp))).contMDiffAt.mdifferentiableAt (by simp)
    have hσ : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q :=
      (g.solid_localDiffeomorph i q).contMDiffAt.mdifferentiableAt (by simp)
    -- two curves with one image
    have key : ∀ (c k : ℝ → ℝ × ℂ) (c' k' : ℝ × ℂ) (a : ℝ), c a = (t, (ρ : ℂ) * unitPoint x) →
        k a = q → HasDerivAt c c' a → HasDerivAt k k' a →
        (∀ᶠ b in 𝓝 a, ψ (halfTube g i (c b)) = σ i (k b)) →
        (mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i (t, (ρ : ℂ) * unitPoint x))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (halfTube g i) (t, (ρ : ℂ) * unitPoint x) c') : E3) =
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q k' := by
      intro c k c' k' a hca hka hc hk he
      have h1 := HasMFDerivAt.comp a (hka.symm ▸ hσ.hasMFDerivAt) hk.hasFDerivAt.hasMFDerivAt
      have hTψ : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (ψ ∘ halfTube g i) (c a)
          ((mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i (c a))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (halfTube g i) (c a))) := by
        rw [hca]
        exact HasMFDerivAt.comp _ hψ.hasMFDerivAt hT.hasMFDerivAt
      have h2 := (HasMFDerivAt.comp a hTψ hc.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := σ i ∘ k) (he.mono fun b hb => hb.symm)
      have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 h1) (1 : ℝ)
      rw [hca, hka] at h3
      have h4 : (mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i (t, (ρ : ℂ) * unitPoint x))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (halfTube g i) (t, (ρ : ℂ) * unitPoint x) ((1 : ℝ) • c')) :
            E3) = differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q ((1 : ℝ) • k') := h3
      rw [one_smul, one_smul] at h4
      exact h4
  · rw [hz]
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) ψ _) (Knot.Tube.mfderiv_prod_eq_self _ i _ _)).trans
      (key (fun b => (t, (ρ : ℂ) * unitPoint b))
        (fun b => (b, ((ρ / 2 : ℝ) : ℂ) * unitPoint ((2 * π)⁻¹ * t))) _ _ x rfl rfl
        ((hasDerivAt_const x t).prodMk ?_)
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x _))
        (Eventually.of_forall fun b => gluing_halfTube g i t hρ0 b))
    refine ((hasDerivAt_unitPoint x).const_mul (ρ : ℂ)).congr_deriv ?_
    push_cast
    ring
  · rw [hz]
    refine (congrArg (mfderiv (𝓡 3) (𝓡 3) ψ _) (Knot.Tube.mfderiv_prod_eq_self _ i _ _)).trans
      (key (fun b => (t, ((b * ρ : ℝ) : ℂ) * unitPoint x))
        (fun b => (x, ((b * ρ / 2 : ℝ) : ℂ) * unitPoint ((2 * π)⁻¹ * t))) _ _ 1
        (by simp) (by simp [hq]) ((hasDerivAt_const _ t).prodMk ?_)
        ((hasDerivAt_const _ x).prodMk ?_)
        ((eventually_gt_nhds zero_lt_one).mono fun b hb =>
          gluing_halfTube g i t (mul_pos hb hρ0) x))
    · simpa using (((hasDerivAt_id (1 : ℝ)).mul_const ρ).ofReal_comp.mul_const (unitPoint x))
    · simpa [hq] using ((((hasDerivAt_id (1 : ℝ)).mul_const ρ).div_const 2).ofReal_comp.mul_const
        (unitPoint ((2 * π)⁻¹ * t)))

end CGP.ExteriorCharge

namespace Canon

open SolidTorus (coverManifoldOrientation)

/-- Positive tubes have the sign one. -/
theorem Link.IsOpenTubeFamily.tubeSign_eq_one {L : Link}
    {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (h : L.IsOpenTubeFamily τ)
    (hpos : ∀ i p, PreservesOrientationAt coverManifoldOrientation (standardOrientation 3) (τ i) p)
    (i : Fin L.numComponents) : tubeSign (τ i) = 1 := by
  rcases h.preservesOrientationAt_of_tubeSign i with ⟨e, -⟩ | ⟨-, hneg⟩
  · exact e
  · exact absurd (hneg (0, 0)) (hpos i (0, 0)).not_neg

end Canon

namespace CGP

open ExteriorCharge Knot Knot.Tube Canon

/-- **The exterior fields exist.**  For a positive gluing and an adapted field with its locus
there is a field of the exterior with the charge of the locus which is the inward normal near the
tubes of radius `1 / 2` and is carried to the adapted field outside the tubes of radius `1`. -/
theorem exists_exteriorField {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Canon.ManifoldOrientation (𝓡 3) N} {F : Canon.Link}
    {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : Canon.SphereThree → N}
    {σ : Fin F.numComponents → ℝ × ℂ → N} (g : F.IsSurgeryGluing oN τ ψ σ)
    (v : Canon.NonsingularVectorField 3 N) (w : ∀ x : N, TangentSpace (𝓡 3) x) (C : Canon.Link)
    (h : ∀ i j, Canon.AreDisjointLoops (C.curve j) (F.curve i))
    (hpos : ∀ i p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation
      (Canon.standardOrientation 3) (τ i) p)
    (hcf : F.IsChargeField τ ψ σ v w C) :
    ∃ u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y,
      IsChargeField ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num))
        (fun j => Canon.Link.locusCharge F C h j) u ∧
      (∀ y ∈ ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num)).exterior,
        (∀ i (p : ℝ × ℂ), ‖p.2‖ < 2 →
          (ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) i p ≠ y) →
        (mfderiv (𝓡 3) (𝓡 3) ψ y (u y) : EuclideanSpace ℝ (Fin 3)) = v (ψ y)) ∧
      ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
        (mfderiv (𝓡 3) (𝓡 3) ψ
          ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) i p)
          (u ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) i p)) :
            EuclideanSpace ℝ (Fin 3)) =
          turnCut ‖p.2‖ • (show EuclideanSpace ℝ (Fin 3) from v (ψ
            ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) i p))) +
          (1 - turnCut ‖p.2‖) • (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) ψ
            ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) i p)
            (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
              ((ofPeriodOne g.tubes (Equiv.refl _)).toSphere.scale (1 / 2) (by norm_num) i) p
              (0, ((-1 / ‖p.2‖ : ℝ) : ℂ) * p.2))) := by
  obtain ⟨hwc, hv, hw, hCL, hC0, hind, hidx⟩ := hcf
  set T₃ := (ofPeriodOne g.tubes (Equiv.refl _)).scale (1 / 2) (by norm_num) with hT₃
  have hT : T₃.toSphere = halfTube g := rfl
  set C₃ := Knot.Link.ofPeriodOne C (Equiv.refl _) with hC₃
  have hloc : ∀ x ∈ (halfTube g).exterior, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ x := fun x hx =>
    g.exterior_localDiffeomorph x fun hm => by
      rw [Knot.sphereImage_eq_carrier_ofPeriodOne F (Equiv.refl _)] at hm
      exact (halfTube g).exterior_subset_coe_complement hx hm
  have hCs : ∀ j t, toSphereThree (C.curve j t) ∉ F.sphereImage := fun j t ⟨y, hy, e⟩ =>
    hCL j t (toSphereThree_injective e ▸ hy)
  have hCψ : ∀ j t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (toSphereThree (C.curve j t)) :=
    fun j t => g.exterior_localDiffeomorph _ (hCs j t)
  -- the locus lies off the tubes
  have hCT : ∀ c t i (p : ℝ × ℂ), ‖p.2‖ < 2 → C₃ c t ≠ T₃ i p := by
    intro c t i p hp e
    have hmem : toSphereThree (C.curve c ((2 * π)⁻¹ * t)) = halfTube g i p := by
      rw [Knot.toSphereThree_eq_stereoInv]
      exact congrArg stereoInv e
    have hp0 : p.2 ≠ 0 := fun h0 => hCs c ((2 * π)⁻¹ * t) <| by
      rw [hmem, Knot.sphereImage_eq_carrier_ofPeriodOne F (Equiv.refl _)]
      refine mem_iUnion.2 ⟨i, p.1, ?_⟩
      rw [← (halfTube g).core i p.1, ← h0]
    obtain ⟨q, hq, hψ, -, -⟩ := mfderiv_halfTube g i p hp0
    have hq1 : ‖q.2‖ < 1 := by rw [hq]; linarith
    have h0 : w (σ i q) = 0 := by
      rw [← hψ, ← hmem]
      exact hC0 _ _
    have hd : differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) q (0, q.2) = 0 := (hw i q hq1).symm.trans h0
    have := (bijective_differential (g.solid_localDiffeomorph i q) (by simp)).1
      (hd.trans (map_zero _).symm)
    have hq0 : q.2 = 0 := (Prod.ext_iff.1 this).2
    rw [hq0, norm_zero] at hq
    linarith [norm_pos_iff.2 hp0]
  have htan : ∀ i (p : ℝ × ℂ), 1 ≤ ‖p.2‖ → ‖p.2‖ < 2 →
      pullCoeff ψ (fun x => v x) (halfTube g i p) =
        tubeVec (halfTube g) i p (0, ((-(2 * π) : ℝ) : ℂ) * Complex.I * p.2) ∧
      pullCoeff ψ w (halfTube g i p) = tubeVec (halfTube g) i p (0, ((1 : ℝ) : ℂ) * p.2) := by
    intro i p hp hp2
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans_le hp)
    obtain ⟨q, hq, hψ, h1, h2⟩ := mfderiv_halfTube g i p hp0
    have hq1 : ‖q.2‖ < 1 := by rw [hq]; linarith
    have hl := g.exterior_localDiffeomorph _ (mem_complement g (i := i) hp0)
    let D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (halfTube g i) p
    let P : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i p)
    refine ⟨pullCoeff_eq hl ?_, pullCoeff_eq hl ?_⟩
    · show P (D (0, _)) = v (ψ _)
      rw [show ((0 : ℝ), ((-(2 * π) : ℝ) : ℂ) * Complex.I * p.2) =
        -((0 : ℝ), ((2 * π : ℝ) : ℂ) * Complex.I * p.2) by simp, map_neg, map_neg]
      refine (congrArg Neg.neg h1).trans ?_
      have e := hv i q hq1
      rw [g.tubes.tubeSign_eq_one hpos i, neg_one_smul] at e
      refine e.symm.trans ?_
      rw [hψ]
    · rw [Complex.ofReal_one, one_mul]
      refine h2.trans ((hw i q hq1).symm.trans ?_)
      rw [hψ]
  refine Exists.elim (exists_field T₃ C₃ hCT
    (v := pullCoeff ψ fun x => v x) (w := pullCoeff ψ w)
    (fun x hx => (continuousAt_pullCoeff (hloc x hx) v.continuous_toFun).continuousWithinAt)
    (fun x hx => (continuousAt_pullCoeff (hloc x hx) hwc).continuousWithinAt)
    (fun x hx h0 => by
      have e := differential_pullCoeff (hloc x hx) fun x => v x
      rw [h0, map_zero] at e
      exact v.ne_zero _ (e.symm.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) ψ x))))
    (a := -(2 * π)) (by simp [Real.pi_ne_zero]) (fun i p hp hp2 => (htan i p hp hp2).1)
    (fun i p hp hp2 => ⟨1, one_pos, (htan i p hp hp2).2⟩) (fun c t => ?_) (fun x hx hne => ?_)
    (fun c => ?_)) fun u hu' => ?_
  rotate_left 3
  · obtain ⟨hu, hu1, hu2⟩ := hu'
    refine ⟨fun x => Manifold.quatFrame x (u x), ?_, fun y hy hne => ?_, fun i p hp hp2 => ?_⟩
    · rw [show (fun j => Canon.Link.locusCharge F C h j) =
        fun j => ∑ c, Knot.curveLinkingNumber (C₃ c) (Knot.Link.ofPeriodOne F (Equiv.refl _) j) from
        funext fun j => Finset.sum_congr rfl fun c _ =>
          Knot.linkingNumber_eq_curveLinkingNumber (h j c)]
      exact hu
    · refine Eq.trans ?_ (differential_pullCoeff (hloc y hy) _)
      exact congrArg (fun c => differential (𝓡 3) (𝓡 3) ψ y (Manifold.quatFrame y c)) (hu1 y hy hne)
    · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡 3) (𝓡 3) ψ (halfTube g i p)
      have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (halfTube g i p) :=
        g.exterior_localDiffeomorph _ (mem_complement g (norm_pos_iff.1 (one_pos.trans_le hp)))
      show D (Manifold.quatFrame (halfTube g i p) (u (halfTube g i p))) = _
      rw [show u (halfTube g i p) = _ from hu2 i p hp hp2, map_add, map_smul, map_smul]
      refine (D.map_add _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · exact (D.map_smul _ _).trans
          (congrArg (turnCut ‖p.2‖ • ·) (differential_pullCoeff hl _))
      · exact (D.map_smul _ _).trans
          (congrArg ((1 - turnCut ‖p.2‖) • D ·) (quatFrame_coeff _ _))
  · have hl := hCψ c ((2 * π)⁻¹ * t)
    rw [Knot.toSphereThree_eq_stereoInv] at hl
    refine (pullCoeff_eq hl (a := 0) ?_).trans (map_zero _)
    rw [map_zero]
    have e := hC0 c ((2 * π)⁻¹ * t)
    rw [Knot.toSphereThree_eq_stereoInv] at e
    exact e.symm
  · have hxi : x ∉ F.sphereImage := fun hm => by
      rw [Knot.sphereImage_eq_carrier_ofPeriodOne F (Equiv.refl _)] at hm
      exact (halfTube g).exterior_subset_coe_complement hx hm
    have hli := hind (ψ x) (fun i t e => g.core_notMem i t ⟨x, hxi, e⟩) fun j t e => by
      have e' := g.exterior_injective hxi (hCs j t) e
      refine hne j (2 * π * t) ?_
      rw [e', Knot.toSphereThree_eq_stereoInv]
      show stereoInv (C.curve j ((2 * π)⁻¹ * (2 * π * t))) = _
      rw [inv_mul_cancel_left₀ (by positivity)]
    rw [LinearIndependent.pair_iff] at hli ⊢
    intro a b e
    let Q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (differential (𝓡 3) (𝓡 3) ψ x).toLinearMap ∘ₗ (Manifold.quatFrame x).toLinearMap
    have e2 := congrArg Q e
    rw [map_add, map_smul, map_smul, map_zero] at e2
    refine hli a b (Eq.trans ?_ e2)
    exact congrArg₂ (fun c d => a • c + b • d) (differential_pullCoeff (hloc x hx) _).symm
      (differential_pullCoeff (hloc x hx) _).symm
  · obtain ⟨v₃, W, hv₃, hW, hWd, hWp⟩ := hidx c 0
    have hc : C.curve c 0 = C₃ c 0 := by
      show _ = C.curve c ((2 * π)⁻¹ * 0)
      rw [mul_zero]
    have hsd : ∀ y : EuclideanSpace ℝ (Fin 3), toSphereThree y ∉ F.sphereImage →
        ∀ (a : EuclideanSpace ℝ (Fin 3)) (X : ∀ x : N, TangentSpace (𝓡 3) x),
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) y a =
          (X (ψ (toSphereThree y)) : EuclideanSpace ℝ (Fin 3)) →
        (mfderiv (𝓡 3) (𝓡 3) stereoInv y a : EuclideanSpace ℝ (Fin 3)) =
          Manifold.quatFrame (stereoInv y) (pullCoeff ψ X (stereoInv y)) := by
      intro y hy a X hX
      rw [Knot.toSphereThree_eq_stereoInv] at hy hX
      have hl := g.exterior_localDiffeomorph _ hy
      rw [pullCoeff_eq hl (a := mfderiv (𝓡 3) (𝓡 3) stereoInv y a) ?_]
      · exact (quatFrame_coeff _ _).symm
      · refine Eq.trans ?_ hX
        exact (DFunLike.congr_fun (mfderiv_comp y (hl.contMDiffAt.mdifferentiableAt (by simp))
          ((contMDiff_stereoInv y).mdifferentiableAt (by simp))) a).symm
    refine ⟨v₃, W, ?_, ?_, ?_, ?_, fun x y hxy => ?_⟩
    · rw [← hc]
      exact hsd _ (hCs c 0) _ _ hv₃
    · rw [← hc]
      filter_upwards [hW,
        (continuous_toSphereThree.continuousAt (x := C.curve c 0)).preimage_mem_nhds
          (F.isClosed_sphereImage.isOpen_compl.mem_nhds (hCs c 0))] with y hy hy'
      exact hsd y hy' _ _ hy
    · rw [← hc]
      have e := hW.self_of_nhds
      rw [hC0 c 0] at e
      exact (bijective_differential ((Canon.CircleSurgery.isLocalDiffeomorphAt_toSphereThree
        (C.curve c 0)).comp (𝓡 3) N (hCψ c 0)) (by simp)).1
          (e.trans (map_zero (differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (C.curve c 0))).symm)
    · rw [← hc]; exact hWd
    · rw [← hc]
      refine hWp x y ?_
      have hd : deriv (C₃ c) 0 = (2 * π)⁻¹ • deriv (C.curve c) 0 := by
        show deriv (fun t => C.curve c ((2 * π)⁻¹ * t)) 0 = _
        rw [Knot.Link.deriv_curve_comp_const_mul, mul_zero]
      rw [hd] at hxy
      have hs : Canon.tripleProduct ((2 * π)⁻¹ • deriv (C.curve c) 0) x y =
          (2 * π)⁻¹ * Canon.tripleProduct (deriv (C.curve c) 0) x y := by
        simp [Canon.tripleProduct, Matrix.det_fin_three]
        ring
      rw [hs] at hxy
      exact (_root_.pos_iff_pos_of_mul_pos hxy).1 (by positivity)

end CGP
