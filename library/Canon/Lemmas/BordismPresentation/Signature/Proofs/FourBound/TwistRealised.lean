/-
Every twist class comes from a diffeomorphism of three-space with compact support.
-/
import Canon.Bridge.Proofs.Manifold.DiscTheorem
import Canon.Lemmas.Bordism.SphereReflection
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Ball
import Canon.Lemmas.BordismPresentation.Signature.FourBound.IsoAlgebra
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Strip
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Tripod
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.SphereChart

/-!
# The twists are supported in a hemisphere

The class of the ball renamed by a diffeomorphism of the sphere is additive in the diffeomorphism
with values in a commutative group, so it does not change under conjugation.  A diffeomorphism of
the sphere is a product of two which are fixed near a point, by the disc theorem, and such a one
is conjugate to one which is, in the gnomonic chart, a diffeomorphism of three-space with compact
support.  These form a group, so every twist class is a value at one of them; neither isotopies
nor any knowledge of the diffeotopy group of the sphere enter.

## Main results

* `BordismPresentation.Signature.Filling.delta_map_trans`: additivity.
* `BordismPresentation.Signature.Filling.exists_gnomonic_of_mem_twistClasses`.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace BordismPresentation.Signature.Filling

open BordismB

variable {Y : ClosedOrientedManifold 3} [Nonempty Y.carrier] (A : Filling Y)

/-- The difference from the renamed filling is additive in the renaming. -/
theorem delta_map_trans {e f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y.carrier}
    (he : Y.orientation.Preserves Y.orientation e)
    (hf : Y.orientation.Preserves Y.orientation f) :
    A.delta (A.map (e.trans f) (he.diffeomorph_trans hf)) =
      A.delta (A.map e he) + A.delta (A.map f hf) := by
  have h : (A.map f hf).delta ((A.map e he).map f hf) =
      (A.map f hf).delta (A.map (e.trans f) (he.diffeomorph_trans hf)) :=
    (A.map f hf).delta_congr_right (A.mapMapIso e he f hf)
  rw [← A.delta_map (A.map e he) f hf, h, add_comm]
  exact (delta_add A (A.map f hf) _).symm

/-- The identity gives zero. -/
theorem delta_map_refl :
    A.delta (A.map (Diffeomorph.refl (𝓡 3) Y.carrier ∞) (Manifold.Orientation.Preserves.id _)) =
      0 :=
  (A.delta_congr_right A.mapReflIso).trans A.delta_self

/-- A ball is positive, or is so after an isometry. -/
theorem exists_isometry_preserves {j : EuclideanSpace ℝ (Fin 3) →
    (ClosedOrientedManifold.sphere 3).carrier} (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 3).Preserves
        (ClosedOrientedManifold.sphere 3).orientation (j ∘ L) := by
  set o := (ClosedOrientedManifold.sphere 3).orientation
  rcases (Manifold.Orientation.euclidean 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    isPreconnected_univ (fun x _ => hj x) with h | h
  · exact ⟨LinearIsometryEquiv.refl ℝ _, fun x => h x (mem_univ x)⟩
  · refine ⟨firstReflection 2, ?_⟩
    have hr : (Manifold.Orientation.euclidean 3).Preserves (-Manifold.Orientation.euclidean 3)
        (firstReflection 2).toContinuousLinearEquiv :=
      (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2
        ((det_firstReflection 2).trans_lt (by norm_num))
    refine Manifold.Orientation.Preserves.comp ?_ hr (fun x => (hj x).mdifferentiableAt (by simp))
      ((firstReflection 2).toContinuousLinearEquiv.toDiffeomorph.contMDiff.mdifferentiable
        (by simp))
    intro x
    have h' := h x (mem_univ x)
    have hnn : - -o = o := Manifold.Orientation.ext fun y => neg_neg (o.toFun y)
    rw [← Manifold.Orientation.preservesAt_neg_neg_iff, hnn] at h'
    exact h'

/-- A small positive ball of the sphere at a given point. -/
theorem exists_positiveBall (a : (ClosedOrientedManifold.sphere 3).carrier)
    {U : Set (ClosedOrientedManifold.sphere 3).carrier} (hU : U ∈ 𝓝 a) :
    ∃ k : EuclideanSpace ℝ (Fin 3) → (ClosedOrientedManifold.sphere 3).carrier,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ k ∧ Injective k ∧
        (Manifold.Orientation.euclidean 3).Preserves
          (ClosedOrientedManifold.sphere 3).orientation k ∧
        k 0 = a ∧ range k ⊆ U := by
  obtain ⟨i, hil, hii, hi0⟩ :=
    Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) a
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1
    (hil.contMDiff.continuous.continuousAt.preimage_mem_nhds (hi0.symm ▸ hU))
  set j : EuclideanSpace ℝ (Fin 3) → (ClosedOrientedManifold.sphere 3).carrier :=
    i ∘ OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
  have hjU : ∀ v, j v ∈ U := fun v => hrU (by
    have hm := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).map_source
      (x := v) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at hm)
  have hjl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j := fun v =>
    ((Manifold.partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 3)) hr).isLocalDiffeomorphAt
      _ _ _ (by simp [Manifold.partialDiffeomorphUnivBall])).comp _ _ (hil _)
  have hji : Injective j := hii.comp fun v w h =>
    (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).injOn (by simp) (by simp) h
  have hj0 : j 0 = a := by simp [j, OpenPartialHomeomorph.univBall_apply_zero, hi0]
  obtain ⟨L, hL⟩ := exists_isometry_preserves hjl
  exact ⟨j ∘ L, fun v => (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp
    _ _ (hjl _), hji.comp L.injective, hL, by simp [hj0],
    range_subset_iff.2 fun v => hjU _⟩

/-- The gnomonic map is the inverse of the gnomonic chart. -/
theorem gnomonic_eq_chart_symm :
    (Strip.gnomonic : EuclideanSpace ℝ (Fin 3) → (ClosedOrientedManifold.sphere 3).carrier) =
      Manifold.gnomonicChart.symm := funext fun w => by
  have hc : 0 < ‖Strip.split (1, w)‖⁻¹ :=
    inv_pos.2 (zero_lt_one.trans_le (Strip.one_le_norm_split_one w))
  have hs : (Strip.gnomonic w) ∈ Manifold.gnomonicChart.source :=
    hc.trans_eq (Strip.gnomonic_zero w).symm
  have hw : Manifold.gnomonicChart (Strip.gnomonic w) = w := by
    rw [Manifold.gnomonicChart_apply]
    show Manifold.gnomonicFun (‖Strip.split (1, w)‖⁻¹ • Strip.split (1, w)) = w
    have h0 : ∀ i : Fin 3, (Strip.split (1, w)).ofLp i.succ = w.ofLp i := fun i => by
      show (WithLp.toLp 2 (Fin.cons (1 : ℝ) w.ofLp) : EuclideanSpace ℝ (Fin 4)).ofLp i.succ = _
      simp
    have h1 := h0 0
    have h2 := h0 1
    have h3 := h0 2
    ext i
    fin_cases i <;> simp_all [Manifold.gnomonicFun]
  exact ((congrArg Manifold.gnomonicChart.symm hw).symm.trans
    (Manifold.gnomonicChart.left_inv hs)).symm

/-- A diffeomorphism of the sphere which is fixed where the first coordinate is at most one half
is, in the gnomonic chart, a diffeomorphism of three-space with compact support. -/
theorem exists_gnomonic_of_eqOn
    (D : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier)
    (hD : ∀ u, u.1.ofLp 0 ≤ 1 / 2 → D u = u) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      (∀ w, R < ‖w‖ → h w = w) ∧ ∀ w, D (Strip.gnomonic w) = Strip.gnomonic (h w) := by
  let c : OpenPartialHomeomorph (ClosedOrientedManifold.sphere 3).carrier
      (EuclideanSpace ℝ (Fin 3)) := Manifold.gnomonicChart
  have hg : ∀ w, Strip.gnomonic w = c.symm w := congrFun gnomonic_eq_chart_symm
  have hsmooth : ∀ F : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier, (∀ u, u.1.ofLp 0 ≤ 1 / 2 → F u = u) →
      (∀ w, c.symm (c (F (c.symm w))) = F (c.symm w)) ∧
        ContMDiff (𝓡 3) (𝓡 3) ∞ fun w => c (F (c.symm w)) := fun F hF => by
    have hsrc : ∀ w, F (c.symm w) ∈ c.source := fun w => by
      have h0 : 0 < (c.symm w).1.ofLp 0 := c.map_target (mem_univ w)
      show 0 < (F (c.symm w)).1.ofLp 0
      by_contra hc
      have e : F (c.symm w) = c.symm w :=
        F.injective (hF _ ((le_of_not_gt hc).trans (by norm_num)))
      rw [e] at hc
      exact hc h0
    refine ⟨fun w => c.left_inv (hsrc w), fun w => ?_⟩
    exact ((contMDiffOn_of_mem_maximalAtlas (Manifold.gnomonicChart_mem_maximalAtlas ∞)).contMDiffAt
      (c.open_source.mem_nhds (hsrc w))).comp w
      ((F.contMDiff _).comp w (Manifold.isLocalDiffeomorphAt_chart_symm
        (Manifold.gnomonicChart_mem_maximalAtlas ∞) (mem_univ w)).contMDiffAt)
  have hD' : ∀ u, u.1.ofLp 0 ≤ 1 / 2 → D.symm u = u := fun u hu => by
    conv_lhs => rw [← hD u hu]
    exact D.symm_apply_apply u
  obtain ⟨h1, s1⟩ := hsmooth D hD
  obtain ⟨h2, s2⟩ := hsmooth D.symm hD'
  let h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun w => c (D (c.symm w))
      invFun := fun w => c (D.symm (c.symm w))
      left_inv := fun w => by
        show c (D.symm (c.symm (c (D (c.symm w))))) = w
        rw [h1, D.symm_apply_apply]
        exact c.right_inv (mem_univ w)
      right_inv := fun w => by
        show c (D (c.symm (c (D.symm (c.symm w))))) = w
        rw [h2, D.apply_symm_apply]
        exact c.right_inv (mem_univ w)
      contMDiff_toFun := s1
      contMDiff_invFun := s2 }
  set K : Set (ClosedOrientedManifold.sphere 3).carrier := {u | 1 / 2 ≤ u.1.ofLp 0}
  have hK : IsCompact K := (isClosed_le continuous_const (by fun_prop)).isCompact
  have hKi : IsCompact (c.symm ⁻¹' K) := by
    have heq : c.symm ⁻¹' K = c '' K := by
      have hsub : K ⊆ c.source := fun u (hu : 1 / 2 ≤ u.1.ofLp 0) =>
        show 0 < u.1.ofLp 0 by linarith
      ext w
      exact ⟨fun hw => ⟨c.symm w, hw, c.right_inv (mem_univ w)⟩, fun ⟨u, hu, hw⟩ => by
        rw [mem_preimage, ← hw, c.left_inv (hsub hu)]; exact hu⟩
    rw [heq]
    exact hK.image_of_continuousOn (c.continuousOn.mono fun u (hu : 1 / 2 ≤ u.1.ofLp 0) =>
      show 0 < u.1.ofLp 0 by linarith)
  obtain ⟨R, hR⟩ := hKi.isBounded.subset_closedBall 0
  refine ⟨h, R, fun w hw => ?_, fun w => ?_⟩
  · show c (D (c.symm w)) = w
    rw [hD _ (le_of_not_ge fun hu => ?_)]
    · exact c.right_inv (mem_univ w)
    exact not_le.2 hw (mem_closedBall_zero_iff.1 (hR hu))
  · rw [hg, hg]
    exact (h1 w).symm

/-- **A diffeomorphism of the sphere fixed near a point** has the class of one with support in
the gnomonic hemisphere. -/
theorem exists_supported_of_eventually_eq
    {φ : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      (ClosedOrientedManifold.sphere 3).carrier}
    (hφ : (ClosedOrientedManifold.sphere 3).orientation.Preserves
      (ClosedOrientedManifold.sphere 3).orientation φ)
    {a : (ClosedOrientedManifold.sphere 3).carrier} (ha : ∀ᶠ u in 𝓝 a, φ u = u) :
    ∃ (D : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (ClosedOrientedManifold.sphere 3).carrier)
      (hD : (ClosedOrientedManifold.sphere 3).orientation.Preserves
        (ClosedOrientedManifold.sphere 3).orientation D),
      (∀ u, u.1.ofLp 0 ≤ 1 / 2 → D u = u) ∧
        ball.delta (ball.map D hD) = ball.delta (ball.map φ hφ) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let n : (ClosedOrientedManifold.sphere 3).carrier :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨k, hkl, hki, hko, -, hkU⟩ := exists_positiveBall a ha
  -- a ball which covers the lower part
  set s : EuclideanSpace ℝ (Fin 3) → (ClosedOrientedManifold.sphere 3).carrier :=
    Manifold.sphereBall n
  have hsl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ s := Manifold.isLocalDiffeomorph_sphereBall n
  have hsi : Injective s := Manifold.injective_sphereBall n
  have hse : Topology.IsOpenEmbedding s :=
    .of_continuous_injective_isOpenMap hsl.contMDiff.continuous hsi hsl.isOpenMap
  set K : Set (ClosedOrientedManifold.sphere 3).carrier := {u | u.1.ofLp 0 ≤ 1 / 2}
  have hKs : K ⊆ range s := fun u (hu : u.1.ofLp 0 ≤ 1 / 2) => by
    rw [show range s = {n}ᶜ from Manifold.range_sphereBall n]
    intro h
    rw [mem_singleton_iff.1 h] at hu
    simp [n] at hu
    linarith
  obtain ⟨ρ, hρ, hρK⟩ := (hse.isInducing.isCompact_preimage'
    ((isClosed_le (by fun_prop) continuous_const).isCompact : IsCompact K)
    hKs).isBounded.subset_closedBall_lt 0 0
  let ℓ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (Units.mk0 ρ hρ.ne')
  have hsℓ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (s ∘ ℓ) := fun v =>
    (ℓ.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hsl _)
  obtain ⟨L, hL⟩ := exists_isometry_preserves hsℓ
  have hcover : ∀ u ∈ K, ∃ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, s (ℓ (L v)) = u :=
    fun u hu => by
      obtain ⟨x, rfl⟩ := hKs hu
      refine ⟨L.symm (ℓ.symm x), ?_, by simp⟩
      rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map,
        show ℓ.symm x = ρ⁻¹ • x from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
        inv_mul_le_iff₀ hρ, mul_one]
      exact mem_closedBall_zero_iff.1 (hρK hu)
  have hpre : IsPreconnected (univ : Set (ClosedOrientedManifold.sphere 3).carrier) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) (0 : EuclideanSpace ℝ (Fin 4)) 1) |>.isPreconnected_univ
  obtain ⟨c, hco, -, hc⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    (ClosedOrientedManifold.sphere 3).orientation isOpen_univ hpre
    (fun x _ => BoundarylessManifold.isInteriorPoint) hkl hki hko (fun v => mem_univ _)
    (i' := (s ∘ ℓ) ∘ L)
    (fun v => (L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (hsℓ _))
    ((hsi.comp ℓ.injective).comp L.injective) hL (fun v => mem_univ _)
  have hc' := hco (ClosedOrientedManifold.sphere 3).orientation
  refine ⟨c.symm.trans (φ.trans c),
    (Manifold.Orientation.Preserves.diffeomorph_symm hc').diffeomorph_trans
      (hφ.diffeomorph_trans hc'), fun u hu => ?_, ?_⟩
  · obtain ⟨v, hv, rfl⟩ := hcover u hu
    show c (φ (c.symm (s (ℓ (L v))))) = s (ℓ (L v))
    rw [show s (ℓ (L v)) = ((s ∘ ℓ) ∘ L) v from rfl, ← hc v hv, c.symm_apply_apply,
      show φ (k v) = k v from hkU (mem_range_self v)]
  · rw [delta_map_trans ball (Manifold.Orientation.Preserves.diffeomorph_symm hc')
      (hφ.diffeomorph_trans hc'), delta_map_trans ball hφ hc', delta_map_symm_eq_neg ball _ hc']
    abel

/-- **Every twist class is the value at a diffeomorphism supported in a hemisphere.** -/
theorem exists_gnomonic_of_mem_twistClasses {θ : BordismGroup 4} (hθ : θ ∈ twistClasses) :
    ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)) (R : ℝ),
      (∀ w, R < ‖w‖ → h w = w) ∧
      ∃ (D : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
          (ClosedOrientedManifold.sphere 3).carrier)
        (hD : (ClosedOrientedManifold.sphere 3).orientation.Preserves
          (ClosedOrientedManifold.sphere 3).orientation D),
        (∀ w, D (Strip.gnomonic w) = Strip.gnomonic (h w)) ∧
        (∀ u, u.1.ofLp 0 ≤ 0 → D u = u) ∧ ball.delta (ball.map D hD) = θ := by
  suffices key : ∃ (D : (ClosedOrientedManifold.sphere 3).carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        (ClosedOrientedManifold.sphere 3).carrier)
      (hD : (ClosedOrientedManifold.sphere 3).orientation.Preserves
        (ClosedOrientedManifold.sphere 3).orientation D),
      (∀ u, u.1.ofLp 0 ≤ 1 / 2 → D u = u) ∧ ball.delta (ball.map D hD) = θ by
    obtain ⟨D, hD, hfix, hval⟩ := key
    obtain ⟨h, R, hR, hh⟩ := exists_gnomonic_of_eqOn D hfix
    exact ⟨h, R, hR, D, hD, hh, fun u hu => hfix u (hu.trans (by norm_num)), hval⟩
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  induction hθ using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨φ, hφ, rfl⟩ := hx
    let p : (ClosedOrientedManifold.sphere 3).carrier := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨q, hqp, hqφ⟩ : ∃ q, q ≠ p ∧ φ p ≠ q := by
      obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℝ (Fin 3), φ p ≠ Manifold.sphereBall p x := by
        by_contra! hall
        obtain ⟨x, hx⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
        exact hx (Manifold.injective_sphereBall p ((hall x).symm.trans (hall 0)))
      refine ⟨_, ?_, hx⟩
      have := mem_range_self (f := Manifold.sphereBall (n := 3) p) x
      rwa [Manifold.range_sphereBall] at this
    obtain ⟨i, hil, hii, hio, hi0, hiU⟩ := exists_positiveBall p
      (U := {u | u ≠ q ∧ φ u ≠ q}) ((isOpen_ne.inter
        (isOpen_ne.preimage φ.continuous)).mem_nhds ⟨hqp.symm, hqφ⟩)
    have hW : IsPreconnected ({q}ᶜ : Set (ClosedOrientedManifold.sphere 3).carrier) :=
      (Manifold.isConnected_compl_singleton_sphere (m := 3) q).isPreconnected
    obtain ⟨g, hgo, ⟨K, hKc, hKW, hgK⟩, hg⟩ :=
      Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
        (ClosedOrientedManifold.sphere 3).orientation isOpen_compl_singleton hW
        (fun x _ => BoundarylessManifold.isInteriorPoint) hil hii hio
        (fun v => (hiU (mem_range_self v)).1) (i' := φ ∘ i)
        (fun v => (hil v).comp _ _ (φ.isLocalDiffeomorph _)) (φ.injective.comp hii)
        (Manifold.Orientation.Preserves.comp hφ hio (φ.contMDiff.mdifferentiable (by simp))
          fun v => (hil v).mdifferentiableAt (by simp))
        (fun v => (hiU (mem_range_self v)).2)
    have hg' := hgo (ClosedOrientedManifold.sphere 3).orientation
    have hψ : ∀ᶠ u in 𝓝 p, g.symm (φ u) = u := by
      refine Filter.mem_of_superset
        ((hil.isOpenMap _ isOpen_ball).mem_nhds
          ⟨0, mem_ball_self one_pos, hi0⟩) ?_
      rintro _ ⟨v, hv, rfl⟩
      show g.symm ((φ ∘ i) v) = i v
      rw [← hg v (ball_subset_closedBall hv), g.symm_apply_apply]
    obtain ⟨D₁, hD₁, hf₁, hv₁⟩ := exists_supported_of_eventually_eq hg'
      (Filter.eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds
        (show q ∈ Kᶜ from fun hq => hKW hq rfl)) hgK)
    obtain ⟨D₂, hD₂, hf₂, hv₂⟩ := exists_supported_of_eventually_eq
      (φ := φ.trans g.symm)
      (hφ.diffeomorph_trans (Manifold.Orientation.Preserves.diffeomorph_symm hg')) hψ
    refine ⟨D₂.trans D₁, hD₂.diffeomorph_trans hD₁,
      fun u hu => (congrArg D₁ (hf₂ u hu)).trans (hf₁ u hu), ?_⟩
    rw [delta_map_trans ball hD₂ hD₁, hv₁, hv₂,
      delta_map_trans ball hφ (Manifold.Orientation.Preserves.diffeomorph_symm hg'),
      delta_map_symm_eq_neg ball _ hg']
    abel
  | zero =>
    exact ⟨Diffeomorph.refl (𝓡 3) _ ∞, Manifold.Orientation.Preserves.id _, fun _ _ => rfl,
      ball.delta_map_refl⟩
  | add x y _ _ hx hy =>
    obtain ⟨D₁, hD₁, hf₁, rfl⟩ := hx
    obtain ⟨D₂, hD₂, hf₂, rfl⟩ := hy
    exact ⟨D₁.trans D₂, hD₁.diffeomorph_trans hD₂,
      fun u hu => (congrArg D₂ (hf₁ u hu)).trans (hf₂ u hu), delta_map_trans ball hD₁ hD₂⟩
  | neg x _ hx =>
    obtain ⟨D, hD, hf, rfl⟩ := hx
    exact ⟨D.symm, Manifold.Orientation.Preserves.diffeomorph_symm hD,
      fun u hu => (congrArg D.symm (hf u hu)).symm.trans (D.symm_apply_apply u),
      delta_map_symm_eq_neg ball _ hD⟩

end BordismPresentation.Signature.Filling

end
