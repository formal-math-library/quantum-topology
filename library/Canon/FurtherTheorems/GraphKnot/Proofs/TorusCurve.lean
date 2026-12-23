/-
Knots on tori about a tame curve of the 3-sphere.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.IteratedTorusKnot
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Knot.SatelliteFramedTube
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold3.CliffordCurveComplements
import Canon.FurtherTheorems.GraphKnot.Proofs.IntegralSlopesComplement
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Knots on tori about a tame curve

Let a knot of the 3-sphere run along the core of an open solid torus, on a torus about the core.
Up to a homeomorphism of the sphere the solid torus is smooth, and then the knot is a cable of the
core, or isotopic to it.  So its slopes are under control when those of the core are.

## Main results

* `FurtherTheorems.GraphKnot.exists_isCable_torusKnot`
* `FurtherTheorems.GraphKnot.exists_homeomorph_tube`
* `FurtherTheorems.GraphKnot.hasIntegralJonesSlopes_of_tube`
-/

noncomputable section

open Set Topology Metric Function
open Canon
open scoped Manifold ContDiff

namespace FurtherTheorems.GraphKnot

variable {J K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A torus curve in any tube of a knot of the 3-sphere is a cable of the knot. -/
theorem exists_isCable_torusKnot (T : Knot.Tube J) {p q : ℤ} (h : IsCoprime p q) {z : ℂ}
    (hz : z ≠ 0) : ∃ r : ℤ, Knot.IsCable r q J (T.torusKnot 0 p q z hz h) := by
  obtain ⟨U, hU, hUT⟩ := T.exists_preservesOrientation_eq
  obtain ⟨s, hs⟩ : ∃ s : ℤ, ∀ t : ℝ,
      U 0 ((q : ℝ) * t, Complex.exp (((s : ℝ) * t : ℝ) * Complex.I)) =
        T 0 ((q : ℝ) * t, Complex.exp (((p : ℝ) * t : ℝ) * Complex.I)) := by
    rcases hUT 0 with h | h
    · exact ⟨p, fun t => by rw [h]⟩
    · refine ⟨-p, fun t => ?_⟩
      rw [h, Knot.Tube.conj_apply, ← Complex.exp_conj]
      simp
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨k, hk⟩ := U.exists_isZeroFramed_twist
  refine ⟨s - k 0 * q, U.twist k, hk, U.preservesOrientation_twist_sphere hU k,
    T.torusKnot 0 p q 1 one_ne_zero h, fun t => ?_, T.torusKnot_isotopic 0 p q hz one_ne_zero h⟩
  rw [Knot.Tube.torusKnot_apply, one_mul, ← hs, Knot.Tube.twist_apply, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- An open solid torus in the 3-sphere is regular at the points of a
compact set after a homeomorphism of the sphere. -/
theorem exists_homeomorph_isLocalDiffeomorphAt {S T : Circle × ℂ → SphereThree}
    (hS : IsOpenEmbedding S) (hSd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ S)
    (hT : IsOpenEmbedding T) {C : Set (Circle × ℂ)} (hC : IsCompact C) :
    ∃ Φ : SphereThree ≃ₜ SphereThree,
      ∀ p ∈ C, IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Φ ∘ T) p := by
  let M : TopologicalSpace.Opens SphereThree := ⟨range S, hS.isOpen_range⟩
  let N : TopologicalSpace.Opens SphereThree := ⟨range T, hT.isOpen_range⟩
  let s : Circle × ℂ ≃ₜ M := hS.isEmbedding.toHomeomorph
  let t : Circle × ℂ ≃ₜ N := hT.isEmbedding.toHomeomorph
  obtain ⟨H, A, hA, -, hHA, -, hreg, -⟩ := Manifold3.SmoothUniqueness.exists_regular_on_compact
    (s.symm.trans t) isClosed_empty (empty_subset _) (hC.image s.continuous) isOpen_univ
    (subset_univ _)
  obtain ⟨Φ, hΦ⟩ := Manifold3.exists_homeomorph_extend hT (s.trans (H.trans s.symm)).continuous
    (s.trans (H.trans s.symm)).bijective (s.isCompact_preimage.2 hA) fun p hp => by
      simp [hHA (s p) hp]
  refine ⟨Φ, fun p hp => ?_⟩
  -- the new solid torus, read in the smooth one
  let a : M → SphereThree := fun x => t (s.symm (H x))
  have ha : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ a (s p) :=
    IsLocalDiffeomorphAt.comp (𝓡 3) SphereThree (hreg (Or.inr (mem_image_of_mem s hp)))
      (Manifold.isLocalDiffeomorph_subtype_val N _)
  have ha' : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (extend Subtype.val a id) (S p) :=
    Manifold.isLocalDiffeomorphAt_of_comp_right (w := s p)
      (Manifold.isLocalDiffeomorph_subtype_val M _)
      (by rwa [show extend Subtype.val a id ∘ Subtype.val = a from
        funext (Subtype.val_injective.extend_apply a id)])
  have h : Φ ∘ T = extend Subtype.val a id ∘ S := funext fun q =>
    (hΦ q).trans (Subtype.val_injective.extend_apply a id (s q)).symm
  rw [h]
  exact (hSd p).comp (𝓡 3) SphereThree ha'

/-- The radial embedding of the plane as the disc of radius two, on the unit circle. -/
theorem univBall_two_apply {z : ℂ} (hz : ‖z‖ = 1) :
    OpenPartialHomeomorph.univBall (0 : ℂ) 2 z = (2 * (√2)⁻¹ : ℝ) * z := by
  rw [OpenPartialHomeomorph.univBall, dif_pos two_pos]
  show OpenPartialHomeomorph.unitBallBall (0 : ℂ) 2 two_pos
    (OpenPartialHomeomorph.univUnitBall z) = _
  rw [OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply, hz,
    vadd_eq_add, add_zero, one_pow, one_add_one_eq_two, smul_smul, Complex.real_smul]

/-- The radial embedding of the plane as the disc of radius two is a local diffeomorphism. -/
theorem isLocalDiffeomorph_univBall_two :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (OpenPartialHomeomorph.univBall (0 : ℂ) 2) := fun w => by
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) 2
  have he : e.target = ball 0 2 := OpenPartialHomeomorph.univBall_target _ two_pos
  exact ⟨{ e with
    contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
    contMDiffOn_invFun := he ▸ (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := ⊤)
      (c := (0 : ℂ)) (r := 2)).contMDiffOn }, by simp [e], fun y _ => rfl⟩

/-- **Smoothing a solid torus.**  The closed unit part of an open solid torus in the 3-sphere is
that of a tube of a smooth knot, up to a change of the radius and a homeomorphism of the sphere. -/
theorem exists_homeomorph_tube {S T : Circle × ℂ → SphereThree} (hS : IsOpenEmbedding S)
    (hSd : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ S) (hT : IsOpenEmbedding T) :
    ∃ (Φ : SphereThree ≃ₜ SphereThree)
      (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Knot.Tube J),
      (∀ z, U.circleTube 0 (z, 0) = Φ (T (z, 0))) ∧
        ∀ z w : Circle, U.circleTube 0 (z, (w : ℂ)) = Φ (T (z, (w : ℂ))) := by
  -- the unit circle of the plane is moved to the circle on which the radial embedding puts it
  have hc : ((2 * (√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  let f : Circle × ℂ → SphereThree := fun p => T (p.1, ((2 * (√2)⁻¹ : ℝ) : ℂ)⁻¹ * p.2)
  have hf : IsOpenEmbedding f := hT.comp
    (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ _ (inv_ne_zero hc)).isOpenEmbedding)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_isLocalDiffeomorphAt hS hSd hf
    (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 2))
  let e := OpenPartialHomeomorph.univBall (0 : ℂ) 2
  have he : IsOpenEmbedding e := e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  let g : Circle × ℂ → SphereThree := fun p => Φ (f (p.1, e p.2))
  have hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ g := fun p =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.1).prodMap
      (isLocalDiffeomorph_univBall_two p.2)).comp (𝓡 3) SphereThree (hΦ (p.1, e p.2)
        ⟨trivial, ball_subset_closedBall (by
          rw [← OpenPartialHomeomorph.univBall_target (0 : ℂ) two_pos]
          exact e.map_source (by simp [e]))⟩)
  obtain ⟨J, U, hU⟩ := SharedLemmasB.exists_tube_solidTorus_eq (τ := fun q => g (q.1, q.2))
    ⟨g, Φ.isOpenEmbedding.comp (hf.comp (IsOpenEmbedding.id.prodMap he)), hg.contMDiff,
      fun p => ((hg p).mfderivToContinuousLinearEquiv (by simp)).injective, fun _ => rfl⟩
  refine ⟨Φ, J, U, fun z => (congrFun hU (z, ⟨0, by simp⟩)).trans ?_,
    fun z w => (congrFun hU (SolidTorus.boundaryMap (z, w))).trans ?_⟩
  · simp [g, f, e]
  · show Φ (T (z, _ * e w)) = _
    rw [univBall_two_apply w.norm_coe, inv_mul_cancel_left₀ hc]

/-- **Curves on a torus about a tame curve.**  Let `T` be an open solid torus in the 3-sphere.  If
the knots with the complement of its core have integral Jones slopes, then so has every knot on a
torus about the core that runs along it. -/
theorem hasIntegralJonesSlopes_of_tube {T : Circle × ℂ → SphereThree} (hT : IsOpenEmbedding T)
    {a b : ℤ} (hab : IsCoprime a b) (ha : a ≠ 0) (u : Circle) (v : ℂ)
    (hK : K.carrier = range fun θ : Circle => T (θ ^ a * u, ((θ ^ b : Circle) : ℂ) * v))
    (hJ : ∀ J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      Nonempty (↥J.carrierᶜ ≃ₜ ↥(range fun z => T (z, 0))ᶜ) → HasIntegralJonesSlopes J) :
    HasIntegralJonesSlopes K := by
  -- a parameter of the point `u`
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s ^ a = u := by
    refine ⟨Complex.arg (u : ℂ) / a, ?_⟩
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.2 ha), Circle.exp_arg]
  rcases eq_or_ne v 0 with rfl | hv
  · refine hJ K ⟨Homeomorph.setCongr (congrArg compl (hK.trans ?_))⟩
    ext x
    simp only [mul_zero, mem_range]
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨Circle.exp (Complex.arg (z : ℂ) / a - s), ?_⟩
      rw [← hs, ← mul_zpow, ← Circle.exp_add, sub_add_cancel, ← Circle.exp_intCast_mul,
        mul_div_cancel₀ _ (Int.cast_ne_zero.2 ha), Circle.exp_arg]
  · -- the solid torus is scaled so that the knot lies on its boundary, and made smooth
    have hv' : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hv
    obtain ⟨B, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
      (subset_univ _)
    obtain ⟨Φ, J, U, hU0, hU⟩ := exists_homeomorph_tube (B.isOpenEmbedding_circleTube 0)
      (B.isLocalDiffeomorph_circleTube 0) (hT.comp
        (IsOpenEmbedding.id.prodMap (Homeomorph.mulLeft₀ (‖v‖ : ℂ) hv').isOpenEmbedding))
    -- the knot on the boundary of the smooth solid torus
    let v₁ : Circle := ⟨v / ‖v‖, by simp [Submonoid.unitSphere, hv]⟩
    have hv₁ : ‖v‖ * (v₁ : ℂ) = v := mul_div_cancel₀ _ hv'
    obtain ⟨z₁, hz₁⟩ : ∃ z₁ : Circle, z₁ = Circle.exp s ^ (-b) * v₁ := ⟨_, rfl⟩
    let C := U.torusKnot 0 b a (z₁ : ℂ) (Circle.coe_ne_zero _) hab.symm
    have hcurve : ∀ t : ℝ, C 0 t = Φ (T (Circle.exp (t - s) ^ a * u,
        ((Circle.exp (t - s) ^ b : Circle) : ℂ) * v)) := fun t => by
      have h1 : Circle.exp (t - s) ^ a * u = Circle.exp (a * t) := by
        rw [← hs, ← mul_zpow, ← Circle.exp_add, sub_add_cancel, Circle.exp_intCast_mul]
      have h4 : Circle.exp (t - s) ^ b * v₁ = z₁ * Circle.exp (b * t) := by
        rw [hz₁, Circle.exp_intCast_mul, Circle.exp_sub, div_zpow, zpow_neg, div_eq_mul_inv]
        ac_rfl
      have h5 : ‖v‖ * ((z₁ * Circle.exp (b * t) : Circle) : ℂ) =
          ((Circle.exp (t - s) ^ b : Circle) : ℂ) * v := by
        rw [← h4, Circle.coe_mul, mul_left_comm, hv₁]
      calc C 0 t =
          U.circleTube 0 (Circle.exp (a * t), ((z₁ * Circle.exp (b * t) : Circle) : ℂ)) := by
            rw [U.circleTube_exp 0, Knot.Tube.torusKnot_apply, Circle.coe_mul, Circle.coe_exp]
        _ = _ := by
            rw [hU, h1, ← h5]
            rfl
    have hC : C.carrier = Φ '' K.carrier := by
      rw [hK, ← range_comp]
      refine Subset.antisymm (iUnion_subset fun i => ?_) ?_
      · obtain rfl := Subsingleton.elim i 0
        rintro _ ⟨t, rfl⟩
        exact ⟨Circle.exp (t - s), (hcurve t).symm⟩
      · rintro _ ⟨θ, rfl⟩
        refine mem_iUnion.2 ⟨0, Complex.arg (θ : ℂ) + s, (hcurve _).trans ?_⟩
        rw [add_sub_cancel_right, Circle.exp_arg]
        rfl
    have hJc : J.carrier = Φ '' range fun z => T (z, 0) := by
      rw [← range_comp]
      refine Eq.trans ?_ (congrArg range (funext fun z => (hU0 z).trans (by simp)))
      rw [U.range_circleTube_core 0]
      exact Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim i 0])
        (subset_iUnion (fun i => range (J i)) 0)
    have h1 := hJ J ⟨(Φ.subtype fun x => by
      rw [hJc, mem_compl_iff, mem_compl_iff, Φ.injective.mem_set_image]).symm⟩
    have h2 : HasIntegralJonesSlopes C := by
      have hJ0 : J.component 0 = J := Knot.Link.ext fun i t => by rw [Subsingleton.elim i 0]; rfl
      rcases (Int.one_le_abs ha).eq_or_lt with h | h
      · rcases (abs_eq zero_le_one).1 h.symm with rfl | rfl
        · exact h1.of_isotopicB (hJ0 ▸ U.component_isotopic_torusKnot_one 0 b _ _)
        · have h3 := h1.of_isotopicB (hJ0 ▸ U.component_isotopic_torusKnot_one 0 (-b) _
            (Circle.coe_ne_zero z₁))
          have h4 := U.torusKnot_neg_neg 0 (-b) 1 _ (Circle.coe_ne_zero z₁) isCoprime_one_right
          simp only [neg_neg] at h4
          exact (show C = _ from h4) ▸ h3.reverse
      · obtain ⟨k, hk⟩ := exists_isCable_torusKnot U hab.symm (Circle.coe_ne_zero z₁)
        exact h1.cable h hk
    exact h2.of_homeomorph_compl (Φ.subtype fun x => by
      rw [hC, mem_compl_iff, mem_compl_iff, Φ.injective.mem_set_image]).symm

end FurtherTheorems.GraphKnot
