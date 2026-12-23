/-
Smooth cyclic branched covers of knots exist.
-/
import Canon.Lemmas.CassonGordon.BranchedCover.RootCover
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps
import Canon.Lemmas.Manifold.SubmersiveLevelSetOrientation
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Knot.SmoothCyclicBranchedCover

/-!
# Existence of smooth cyclic branched covers

The root cover of a function that cuts out a knot is a submersive level set, so it is an
orientable smooth 3-manifold; the branch charts are smooth, and the projection, a local
diffeomorphism off the knot, preserves one of the two orientations, the part off the knot being
connected.

* `Knot.CutOut.exists_isSmoothCyclicBranchedCover_proj`: the root cover, oriented.
* `Knot.Link.exists_isSmoothCyclicBranchedCover`: every knot has an `n`-fold smooth cyclic
  branched cover.
-/

open Set Metric Filter Module
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Knot.CutOut

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (C : CutOut K) (n : ℕ)
  [NeZero n]

/-- The charts of the root cover. -/
instance chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (C.rootCover n) :=
  (C.isSubmersiveLevelSet_rootCover n).chartedSpace finrank_rootEq

/-- The root cover is a smooth manifold. -/
instance isManifold : IsManifold (𝓡 3) ∞ (C.rootCover n) :=
  (C.isSubmersiveLevelSet_rootCover n).isManifold finrank_rootEq

/-- The inclusion of the root cover is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ) ∞
    (Subtype.val : C.rootCover n → EuclideanSpace ℝ (Fin 4) × ℂ) :=
  (C.isSubmersiveLevelSet_rootCover n).contMDiff_val finrank_rootEq

/-- The projection is smooth. -/
theorem contMDiff_proj : ContMDiff (𝓡 3) (𝓡 3) ∞ (C.proj n) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ((contDiff_fst.contMDiff).comp (C.contMDiff_val n)).codRestrict_sphere
    fun q => ((C.mem_rootCover n).1 q.2).1

/-- Off the knot the differential of the projection is bijective. -/
theorem bijective_mfderiv_proj {q : C.rootCover n} (hq : C.proj n q ∉ K.carrier) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (C.proj n) q) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (C.proj n) q
  suffices hA : Function.Injective A from ⟨hA, (LinearMap.injective_iff_surjective
    (f := (A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))).1 hA⟩
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) × ℂ :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4) × ℂ) (Subtype.val : C.rootCover n → _) q
  have hval := ((C.contMDiff_val n) q).mdifferentiableAt (by simp)
  -- the first component of `L` is the differential of the projection
  have h1 : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℂ).comp L =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → EuclideanSpace ℝ (Fin 4)) (C.proj
            n q)).comp A := by
    have e1 := mfderiv_comp q
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
        (x := C.proj n q)) ((C.contMDiff_proj n).mdifferentiableAt (by simp) (x := q))
    have e2 := mfderiv_comp q
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℂ).hasMFDerivAt.mdifferentiableAt
        (x := (q : EuclideanSpace ℝ (Fin 4) × ℂ))) hval
    rw [(ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℂ).hasMFDerivAt.mfderiv] at e2
    exact e2.symm.trans e1
  -- the equations are constant on the root cover
  have h2 : ∀ v, fderiv ℝ (C.rootEq n) q (L v) = 0 := fun v => by
    have hconst : C.rootEq n ∘ (Subtype.val : C.rootCover n → _) = fun _ => (0 : ℝ × ℂ) :=
      funext fun y => y.2
    have e := mfderiv_comp q (g := C.rootEq n)
      (((C.isSubmersiveLevelSet_rootCover n).contDiff.differentiable (by simp))
        (q : EuclideanSpace ℝ (Fin 4) × ℂ)).mdifferentiableAt hval
    rw [hconst, mfderiv_const, mfderiv_eq_fderiv] at e
    exact (congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ => T v) e).symm
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have hfst : (L v).1 = 0 := by
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4) => T v) h1
    exact this.trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → EuclideanSpace ℝ (Fin 4)) (C.proj n
          q)) hv).trans (map_zero _))
  have hsnd : (L v).2 = 0 := by
    obtain ⟨b, hb⟩ : ∃ b, L v = (0, b) := ⟨_, Prod.ext hfst rfl⟩
    have hline : HasFDerivAt (fun s : ℝ => C.rootEq n (q.1 + s • ((0 : EuclideanSpace ℝ (Fin 4)),
        b)))
        (ContinuousLinearMap.toSpanSingleton ℝ ((0 : ℝ), (n : ℂ) * q.1.2 ^ (n - 1) * b)) 0 := by
      rw [← hasDerivAt_iff_hasFDerivAt]
      have hd : HasDerivAt (fun s : ℝ => (q.1.2 + (s : ℂ) * b) ^ n)
          ((n : ℂ) * q.1.2 ^ (n - 1) * b) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const b).const_add q.1.2).fun_pow n
      exact ((hasDerivAt_const (0 : ℝ) (‖q.1.1‖ ^ 2 - 1)).prodMk
        (hd.sub_const (C.g q.1.1))).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [rootEq, Complex.real_smul])
    have hG := ((C.isSubmersiveLevelSet_rootCover n).contDiff.differentiable (by simp)
      q.1).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => q.1 + s • ((0 : EuclideanSpace ℝ (Fin 4)), b))
        ((0 : EuclideanSpace ℝ (Fin 4)), b) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
        ((0 : EuclideanSpace ℝ (Fin 4)), b)).const_add q.1
    have e := (hG.comp_hasDerivAt_of_eq 0 hl (by simp)).unique
      (hasDerivAt_iff_hasFDerivAt.2 hline)
    have h0 := h2 v
    rw [hb, e, Prod.mk_eq_zero] at h0
    rw [hb]
    have hne : (n : ℂ) * q.1.2 ^ (n - 1) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n))
      (pow_ne_zero _ fun h => hq ((C.proj_mem_carrier_iff n q).2 h))
    exact (mul_eq_zero.1 h0.2).resolve_left hne
  exact (C.isSubmersiveLevelSet_rootCover n).injective_mfderiv_val finrank_rootEq q
    ((Prod.ext hfst hsnd : L v = 0).trans (map_zero L).symm)

/-- Every point over the knot has smooth branching index `n`. -/
theorem hasSmoothBranchingIndex_proj {q : C.rootCover n} (hq : C.proj n q ∈ K.carrier) :
    HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) (C.proj n) K.carrier q n := by
  obtain ⟨t₀, hqs, hq0⟩ := C.exists_branchChart n hq
  let e : PartialDiffeomorph (𝓡 3) 𝓘(ℝ, ℂ × ℝ) (C.rootCover n) (ℂ × ℝ) ∞ :=
    { (C.branchChart n t₀).toPartialEquiv with
      open_source := (C.branchChart n t₀).open_source
      open_target := (C.branchChart n t₀).open_target
      contMDiffOn_toFun := by
        intro y hy
        have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z : C.rootCover n =>
            (chartScale n : ℂ) * z.1.2) y :=
          (contDiff_const.mul contDiff_snd).contMDiff.contMDiffAt.comp y (C.contMDiff_val n y)
        have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun z : C.rootCover n =>
            (C.baseChart t₀ (C.proj n z)).2) y :=
          contDiff_snd.contMDiff.contMDiffAt.comp y
            (((C.baseChart t₀).contMDiffOn_toFun.contMDiffAt
              ((C.baseChart t₀).open_source.mem_nhds hy)).comp y (C.contMDiff_proj n y))
        exact (h1.prodMk_space h2).contMDiffWithinAt
      contMDiffOn_invFun := by
        intro z hz
        refine (Manifold.IsSubmersiveLevelSet.contMDiffAt_of_val
          (C.isSubmersiveLevelSet_rootCover n) finrank_rootEq
          ((C.branchChart n t₀).continuousAt_symm hz) ?_).contMDiffWithinAt
        have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
          ⟨finrank_euclideanSpace_fin⟩
        have hm : ContMDiff 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ fun w : ℂ × ℝ => (w.1 ^ n, w.2) :=
          ((contDiff_fst.pow n).prodMk contDiff_snd).contMDiff
        have h1 := (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 4)) (m := ∞)).contMDiffAt.comp
          z (((C.baseChart t₀).contMDiffOn_invFun.contMDiffAt
            ((C.baseChart t₀).open_target.mem_nhds (pow_mem_branchingCylinder n hz))).comp z
              hm.contMDiffAt)
        refine (h1.prodMk_space
          ((contDiff_fst.div_const (chartScale n : ℂ)).contMDiff.contMDiffAt)).congr_of_eventuallyEq
            ?_
        filter_upwards [isOpen_branchingCylinder.mem_nhds hz] with w hw
        simp [branchChart, dif_pos hw] }
  exact ⟨Nat.pos_of_ne_zero (NeZero.ne n), e, C.baseChart t₀, hqs, rfl, rfl,
    fun _ hy => hy, hq0, fun y _ => C.baseChart_proj n t₀ y,
    fun _ _ => C.mem_carrier_iff_baseChart⟩

/-- **The root cover is, suitably oriented, the smooth cyclic branched cover.** -/
theorem exists_isSmoothCyclicBranchedCover_proj :
    ∃ o : Manifold.Orientation (𝓡 3) (C.rootCover n),
      IsSmoothCyclicBranchedCover n K o (C.proj n) := by
  obtain ⟨o₀⟩ := (C.isSubmersiveLevelSet_rootCover n).nonempty_orientation finrank_rootEq
  obtain ⟨q₀, hq₀⟩ := (C.isConnected_preimage_compl n).nonempty
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡 3) (C.rootCover n),
      o.PreservesAt (Manifold.sphereOrientation 3) (C.proj n) q₀ := by
    rcases Manifold.Orientation.preservesAt_or_neg o₀ (Manifold.sphereOrientation 3)
      (C.bijective_mfderiv_proj n hq₀) with h | h
    · exact ⟨o₀, h⟩
    · refine ⟨-o₀, Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_⟩
      rwa [Manifold.Orientation.neg_neg]
  exact ⟨o, C.isCyclicBranchedCoveringOverKnot_proj n, C.contMDiff_proj n,
    fun q hq => C.hasSmoothBranchingIndex_proj n hq, fun q hq =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        (K.isClosed_carrier.isOpen_compl.preimage (C.continuous_proj n))
        (C.isConnected_preimage_compl n).isPreconnected
        ((C.contMDiff_proj n).of_le (by simp)).contMDiffOn
        (fun y hy => C.bijective_mfderiv_proj n hy) hq₀ ho hq⟩

end Knot.CutOut

/-- **Every knot has an `n`-fold smooth cyclic branched cover.** -/
theorem Knot.Link.exists_isSmoothCyclicBranchedCover
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ) [NeZero n] :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Knot.IsSmoothCyclicBranchedCover n K o p := by
  obtain ⟨C⟩ := Knot.CutOut.nonempty K
  obtain ⟨o, ho⟩ := C.exists_isSmoothCyclicBranchedCover_proj n
  exact ⟨_, inferInstance, inferInstance, inferInstance, o, _, ho⟩
