/-
The left-invariant and the right-invariant frame of the 3-sphere.
-/
import Canon.Lemmas.Brouwer.Sphere
import Canon.Lemmas.Kuperberg.PresentedPair
import Canon.Lemmas.Kuperberg.PresentedSphere
import Canon.Lemmas.Kuperberg.RightPartnerSphere
import Canon.Lemmas.Manifold.PositiveFramesSecondHomotopy

/-!
# The left-invariant and the right-invariant frame of the 3-sphere

At a unit quaternion `p` the right-invariant frame `(i p, j p, k p)` arises from the left-invariant
one `(p i, p j, p k)` by the rotation `a ↦ p⁻¹ a p` of the imaginary quaternions. The unit
quaternions cover the rotations, so a homotopy between the two frames would lift to a homotopy from
a constant map of the 3-sphere to `p ↦ p⁻¹` or `p ↦ -p⁻¹`. But the 3-sphere is not contractible.

* `Kuperberg.not_framingHomotopic_quatFrame_rightQuatFrame`: the two frames are not homotopic.
* `Kuperberg.exists_isPresentedFraming_quatFrame`: the diagram of genus zero presents their mean, up
  to a homotopy of the second one.
-/

open scoped Manifold Quaternion unitInterval ContDiff
open Metric Module Manifold Manifold.ClosedBall Quaternion

namespace Kuperberg

/-- The coordinates of a family of tangent vectors of the 3-sphere in the left-invariant frame are
continuous if the family is. -/
theorem continuous_quatFrame_symm {X : Type*} [TopologicalSpace X]
    {p : X → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {v : (x : X) → TangentSpace (𝓡 3) (p x)}
    (h : Continuous fun x => (⟨p x, v x⟩ :
      TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    Continuous fun x => (quatFrame (p x)).symm (v x) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hp : Continuous p := (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) _).comp h
  have h1 := (contMDiff_coe_sphere (n := 3) (m := ∞)
    (E := EuclideanSpace ℝ (Fin 4))).continuous_tangentMap (by simp)
  have h2 : Continuous fun x => mvfderiv (𝓡 3)
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (p x)
      (v x) :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin 4))).continuous.comp (h1.comp h))
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  exact (h2.inner (continuous_quatMul.comp ((continuous_subtype_val.comp hp).prodMk
    continuous_const))).congr fun x => (quatFrame_symm_apply _ _ i).symm

/-- The coordinates of the vectors of a framing of the 3-sphere in the left-invariant frame form a
positive frame of `ℝ³`. -/
theorem quatFrame_symm_mem_positiveFrames
    {F : (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hF : IsFraming (sphereOrientation 3) F) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (fun i => (quatFrame p).symm (F p (EuclideanSpace.single i 1))) ∈ PositiveFrames 3 := by
  have h1 : _root_.Orientation.map _ ((F p).trans (quatFrame p).symm)
      ((Manifold.Orientation.euclidean 3).toFun 0) =
        (Manifold.Orientation.euclidean 3).toFun 0 := by
    refine (Manifold.Orientation.map_trans_apply _ (quatFrame p).symm _).trans ?_
    rw [hF.2 p, ← quatFrame_orientation p]
    exact (_root_.Orientation.map _ (quatFrame p)).symm_apply_apply _
  have h2 := (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).1 h1
  have h3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det_comp
    ((F p).trans (quatFrame p).symm : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [Basis.det_self, mul_one] at h3
  change 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det _
  refine lt_of_lt_of_eq h2 (h3.symm.trans (congrArg _ (funext fun i => ?_)))
  simp

/-- A pair of anticommuting square roots of `-1` is recovered from its triple. -/
theorem toImPairs_ofImPairs (r : ImPairs) :
    PositiveFrames.toImPairs (PositiveFrames.ofImPairs r) = r := by
  have h := PositiveFrames.orthonormalize_eq_self (w := PositiveFrames.ofImPairs r)
    (PositiveFrames.orthonormal_imPairFrame r.2)
  have h1 := (re_eq_zero_and_normSq_of_mul_self_eq_neg_one r.2.1).1
  have h2 := (re_eq_zero_and_normSq_of_mul_self_eq_neg_one r.2.2.1).1
  refine Subtype.ext ((congrArg (fun w : PositiveFrames 3 =>
    (PositiveFrames.vectorQuat (w.1 0), PositiveFrames.vectorQuat (w.1 1))) h).trans ?_)
  refine Prod.ext ?_ ?_
  · ext
    exacts [h1.symm, rfl, rfl, rfl]
  · ext
    exacts [h2.symm, rfl, rfl, rfl]

/-- The inverse of a unit quaternion. -/
noncomputable def conjSphere :
    C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : ℍ[ℝ]) 1) where
  toFun p := ⟨star (linearIsometryEquivTuple.symm p), by
    rw [mem_sphere_zero_iff_norm, norm_star, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩
  continuous_toFun := by fun_prop

/-- The rotation `Kuperberg.rightTurn p` takes an imaginary quaternion `a` to `p⁻¹ a p`. -/
theorem imVector_conjSphere (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) {a : ℍ[ℝ]}
    (ha : a.re = 0) :
    PositiveFrames.imVector ((conjSphere p : ℍ[ℝ]) * a * star (conjSphere p : ℍ[ℝ])) =
      rightTurn p (PositiveFrames.imVector a) := by
  obtain ⟨q, hq⟩ : ∃ q, q = linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4)) :=
    ⟨_, rfl⟩
  have h0 : (p : EuclideanSpace ℝ (Fin 4)) 0 = q.re := by rw [hq]; rfl
  have h1 : (p : EuclideanSpace ℝ (Fin 4)) 1 = q.imI := by rw [hq]; rfl
  have h2 : (p : EuclideanSpace ℝ (Fin 4)) 2 = q.imJ := by rw [hq]; rfl
  have h3 : (p : EuclideanSpace ℝ (Fin 4)) 3 = q.imK := by rw [hq]; rfl
  have h : (conjSphere p : ℍ[ℝ]) = star q := by rw [hq]; rfl
  rw [h]
  ext k
  rw [rightTurn_apply]
  fin_cases k <;>
    simp [PositiveFrames.imVector, rightTurnMatrix, Fin.sum_univ_three, ha, h0, h1, h2, h3] <;>
    ring

/-- Conjugation by a unit quaternion is multiplicative. -/
private theorem conj_mul_conj (p : sphere (0 : ℍ[ℝ]) 1) (a b : ℍ[ℝ]) :
    (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ])) =
      (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
  have h : star (p : ℍ[ℝ]) * (p : ℍ[ℝ]) = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp
  calc (p : ℍ[ℝ]) * a * star (p : ℍ[ℝ]) * ((p : ℍ[ℝ]) * b * star (p : ℍ[ℝ]))
      = (p : ℍ[ℝ]) * a * (star (p : ℍ[ℝ]) * (p : ℍ[ℝ])) * b * star (p : ℍ[ℝ]) := by
        simp only [mul_assoc]
    _ = (p : ℍ[ℝ]) * (a * b) * star (p : ℍ[ℝ]) := by
        rw [h, mul_one, mul_assoc (p : ℍ[ℝ]) a b]

/-- The triple of the pair `(q i q⁻¹, q j q⁻¹)` consists of the conjugates of `i`, `j` and `k`. -/
theorem imPairFrame_adPair (q : sphere (0 : ℍ[ℝ]) 1) :
    ∃ e : Fin 3 → ℍ[ℝ], ∀ i, (e i).re = 0 ∧
      PositiveFrames.imVector (e i) = EuclideanSpace.single i 1 ∧
      PositiveFrames.imPairFrame (adPair q) i =
        PositiveFrames.imVector ((q : ℍ[ℝ]) * e i * star (q : ℍ[ℝ])) := by
  refine ⟨![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 1, 0, 0⟩ * ⟨0, 0, 1, 0⟩], fun i => ?_⟩
  have h : (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 1, 0⟩ = ⟨0, 0, 0, 1⟩ := by ext <;> simp
  fin_cases i
  · refine ⟨rfl, ?_, rfl⟩
    ext k
    fin_cases k <;> simp [PositiveFrames.imVector]
  · refine ⟨rfl, ?_, rfl⟩
    ext k
    fin_cases k <;> simp [PositiveFrames.imVector]
  · refine ⟨congrArg (fun a : ℍ[ℝ] => a.re) h, ?_,
      congrArg PositiveFrames.imVector (conj_mul_conj q _ _)⟩
    refine (congrArg PositiveFrames.imVector h).trans ?_
    ext k
    fin_cases k <;> simp [PositiveFrames.imVector]

/-- The coordinates of the right-invariant frame in the left-invariant one are the triple of the
pair `(p⁻¹ i p, p⁻¹ j p)`. -/
theorem toImPairs_rightQuatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    PositiveFrames.toImPairs ⟨_, quatFrame_symm_mem_positiveFrames isFraming_rightQuatFrame p⟩ =
      adPairCover (conjSphere p) := by
  rw [← toImPairs_ofImPairs (adPairCover (conjSphere p))]
  refine congrArg _ (Subtype.ext (funext fun i => ?_))
  obtain ⟨e, he⟩ := imPairFrame_adPair (conjSphere p)
  exact ((quatFrame p).symm_apply_apply _).trans ((congrArg (rightTurn p) (he i).2.1.symm).trans
    ((imVector_conjSphere p (he i).1).symm.trans (he i).2.2.symm))

/-- The coordinates of the left-invariant frame in itself are the triple of the pair `(i, j)`. -/
theorem toImPairs_quatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    PositiveFrames.toImPairs ⟨_, quatFrame_symm_mem_positiveFrames isFraming_quatFrame p⟩ =
      adPairCover ⟨1, by simp⟩ := by
  rw [← toImPairs_ofImPairs (adPairCover ⟨1, by simp⟩)]
  refine congrArg _ (Subtype.ext (funext fun i => ?_))
  obtain ⟨e, he⟩ := imPairFrame_adPair ⟨1, by simp⟩
  refine ((quatFrame p).symm_apply_apply _).trans ((he i).2.1.symm.trans ?_)
  refine Eq.trans ?_ (he i).2.2.symm
  rw [one_mul, star_one, mul_one]

/-- The left-invariant frame `(p i, p j, p k)` and the right-invariant frame `(i p, j p, k p)` of
the 3-sphere are not homotopic. -/
theorem not_framingHomotopic_quatFrame_rightQuatFrame :
    ¬FramingHomotopic (sphereOrientation 3) quatFrame rightQuatFrame := by
  rintro ⟨Γ, hΓ, hf, h0, h1⟩
  let W : C(I × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, PositiveFrames 3) :=
    ⟨fun q => ⟨_, quatFrame_symm_mem_positiveFrames (hf q.1) q.2⟩,
      Continuous.subtype_mk (continuous_pi fun i => continuous_quatFrame_symm
        (hΓ.comp (continuous_id.prodMk continuous_const))) _⟩
  have hW0 (p) : PositiveFrames.toImPairs (W (0, p)) =
      adPairCover (⟨1, by simp⟩ : sphere (0 : ℍ[ℝ]) 1) := by
    rw [← toImPairs_quatFrame p]
    refine congrArg PositiveFrames.toImPairs (Subtype.ext (funext fun i => ?_))
    exact congrArg (fun F => (quatFrame p).symm (F p (EuclideanSpace.single i 1))) h0
  have hW1 (p) : PositiveFrames.toImPairs (W (1, p)) = adPairCover (conjSphere p) := by
    rw [← toImPairs_rightQuatFrame p]
    refine congrArg PositiveFrames.toImPairs (Subtype.ext (funext fun i => ?_))
    exact congrArg (fun F => (quatFrame p).symm (F p (EuclideanSpace.single i 1))) h1
  let L := isCoveringMap_adPairCover.liftHomotopy (PositiveFrames.toImPairs.comp W)
    (ContinuousMap.const _ ⟨1, by simp⟩) hW0
  let g : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphere (0 : ℍ[ℝ]) 1) :=
    ⟨fun p => L (1, p), by fun_prop⟩
  have hg (p) : adPairCover (g p) = adPairCover (conjSphere p) :=
    (congrFun (isCoveringMap_adPairCover.liftHomotopy_lifts _ _ hW0) (1, p)).trans (hW1 p)
  have hn : g.Nullhomotopic := by
    refine ⟨⟨1, by simp⟩, ContinuousMap.Homotopic.symm ⟨⟨L, fun p => ?_, fun p => rfl⟩⟩⟩
    exact isCoveringMap_adPairCover.liftHomotopy_zero _ _ hW0 p
  have : PreconnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨a⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hc : conjSphere.Nullhomotopic := by
    rcases adPair_eq_iff.1 (congrArg Subtype.val (hg a)) with h | h
    · have h' := isCoveringMap_adPairCover.eq_of_comp_eq g.continuous conjSphere.continuous
        (funext hg) a h.symm
      rwa [← DFunLike.coe_injective h']
    · let ν : C(sphere (0 : ℍ[ℝ]) 1, sphere (0 : ℍ[ℝ]) 1) := ⟨fun q => -q, by fun_prop⟩
      have h' := isCoveringMap_adPairCover.eq_of_comp_eq (ν.comp g).continuous
        conjSphere.continuous (funext fun p => (Subtype.ext (adPair_eq_iff.2 (Or.inr
          (neg_neg _).symm))).trans (hg p)) a h.symm
      rw [← DFunLike.coe_injective h']
      exact hn.comp_right ν
  have hm (q : sphere (0 : ℍ[ℝ]) 1) : linearIsometryEquivTuple (star (q : ℍ[ℝ])) ∈
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, Quaternion.norm_star,
      norm_eq_of_mem_sphere]
  exact Brouwer.not_nullhomotopic_of_leftInverse conjSphere
    ⟨fun q => ⟨_, hm q⟩, Continuous.subtype_mk
      (linearIsometryEquivTuple.continuous.comp (by fun_prop)) hm⟩
    (fun p => Subtype.ext ((congrArg _ (star_star _)).trans
      (linearIsometryEquivTuple.apply_symm_apply _))) hc

/-- The vectors of the left-invariant frame at the unit quaternion `p` are `p i`, `p j`, `p k`. -/
theorem quaternion_quatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (quatFrame p a)) =
      linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4)) * ⟨0, a 0, a 1, a 2⟩ := by
  rw [mvfderiv_coe_quatFrame]
  refine Eq.trans ?_ (QuaternionAlgebra.mk_mul_mk _ _ _ _ _ _ _ _).symm
  ext <;> simp [quatMul] <;> ring

/-- The vectors of the right-invariant frame at the unit quaternion `p` are `i p`, `j p`, `k p`. -/
theorem quaternion_rightQuatFrame (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (a : EuclideanSpace ℝ (Fin 3)) :
    linearIsometryEquivTuple.symm (mvfderiv (𝓡 3)
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p
        (rightQuatFrame p a)) =
      ⟨0, a 0, a 1, a 2⟩ * linearIsometryEquivTuple.symm (p : EuclideanSpace ℝ (Fin 4)) := by
  rw [mvfderiv_coe_rightQuatFrame]
  refine Eq.trans ?_ (QuaternionAlgebra.mk_mul_mk _ _ _ _ _ _ _ _).symm
  ext <;> simp [quatMulLeft] <;> ring

/-- The framed Heegaard diagram of genus zero on the hemispheres presents the mean of the
left-invariant frame and of a framing which is homotopic to the right-invariant one. -/
theorem exists_isPresentedFraming_quatFrame
    (α β : Fin 0 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ G, FramingHomotopic (sphereOrientation 3) G rightQuatFrame ∧
      IsPresentedFraming (sphereOrientation 3) quatFrame G
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace.single 0 1)}
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | inner ℝ (x : EuclideanSpace ℝ (Fin 4))
            (EuclideanSpace.single 0 1) ≤ 0}
        α β := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨G, h₁, h₂, h₃, h₄⟩ := exists_rightPartner_quatFrame
  exact ⟨G, h₄, isPresentedFraming_of_isPartner
    (isFramedHeegaardCode_sphere α β (X := Fin 0) Fin.elim0 Fin.elim0 Fin.elim0 Fin.elim0)
    (isPresentedIn_sphere α β) ⟨h₁, h₂, h₃⟩⟩

end Kuperberg
