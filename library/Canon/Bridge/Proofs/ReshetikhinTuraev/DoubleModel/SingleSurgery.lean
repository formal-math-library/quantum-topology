/-
Two connected fillings of a surface are one surgery on each other.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.MarkedTrans
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RelativeSurgery

/-!
# A single surgery between connected fillings

The slice surgeries which forget the knotting of a filling follow one another at the level of marked
closed manifolds, so they make one surgery step from the standard mark of the sphere, and two
connected fillings are joined by a single surgery.

## Main results

* `Canon.StandardPair.exists_isSurgeryStep_toSphereThree`
* `Canon.Bordism.exists_isSurgeryAlong_of_connected`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace StandardPair

variable {S : ClosedOrientedManifold 2} {genera : List ℕ}
  {c : S.reverse.carrier × openUnitInterval → standardHandlebodyUnion genera}
  (hc : IsBoundaryCollar (Skein.thickeningOrientation S.reverse.orientation)
    (standardHandlebodyOrientation genera) c)
  {p₀ : standardHandlebodyUnion genera}

/-- A connected filling is what some mark leaves in a closed manifold which one surgery step
carries from the standard mark of the sphere. -/
theorem exists_isSurgeryStep_toSphereThree (x : Bordism (ClosedOrientedManifold.empty 2) S)
    [ConnectedSpace x.carrier] :
    ∃ (C : ClosedOrientedManifold 3) (f : E3 → C.carrier) (j : x.carrier → C.carrier),
      (reverseDomain (p₀ := p₀) hc).IsPlacement C f ∧
      (reverseDomain (p₀ := p₀) hc).IsOutside x C f j ∧
      (reverseDomain (p₀ := p₀) hc).IsSurgeryStep orientedSphereThree C toSphereThree f := by
  set D := reverseDomain (p₀ := p₀) hc
  have hD := isOrientationPreserving_collarMap (p₀ := p₀) hc
  let sh : E3 → E3 := fun v => v + p₀
  let sh' : E3 → E3 := fun v => v - p₀
  have hsh : ∀ v, sh' (sh v) = v := fun v => add_sub_cancel_right v _
  obtain ⟨l, g, B, hB, hAB, hBU, hg, hgd, hmodel⟩ :=
    exists_sliceModel_standardHandlebodyUnion genera
      (D.isCompact_carrier.image (show Continuous sh by fun_prop))
      (image_subset_iff.2 fun v hv => (add_mem_iff hc).2 (.inl hv))
  have : ConnectedSpace (x.comp (handlebodies (p₀ := p₀) hc)).carrier :=
    D.connectedSpace_comp_cofilling hD x
  obtain ⟨C, κ, K, T, ψ₂, σ₂, V, e, hκ, hgl, hVo, hDV, hAV, hei, he, hval, hseam⟩ :=
    exists_isSurgeryGluing_embedding hc x (hB.image (show Continuous sh' by fun_prop))
      (image_subset_iff.2 fun v hv => (add_mem_iff (p₀ := p₀) hc).1 (by
        simpa [sh'] using hBU hv))
  -- the two marks of the sphere
  have hT : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree v := fun v =>
    CircleSurgery.isLocalDiffeomorphAt_toSphereThree v
  have hsub : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ sh' v ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) sh' v := fun v => by
    have hd : ∀ y, fderiv ℝ sh' y = ContinuousLinearMap.id ℝ E3 := fun y =>
      ((hasFDerivAt_id y).sub_const _).fderiv
    refine ⟨isLocalDiffeomorphAt_of_injOn isOpen_univ
      ((contDiff_id.sub contDiff_const).contMDiff.contMDiffOn) sub_left_injective.injOn
      (fun y _ => by rw [mfderiv_eq_fderiv, hd]; exact bijective_id) (mem_univ v), ?_⟩
    show PreservesOrientation (differential (𝓡 3) (𝓡 3) sh' v).toLinearMap _ _
    rw [differential, mfderiv_eq_fderiv, hd]
    exact preservesOrientation_id _
  let f₀ : E3 → SphereThree := toSphereThree ∘ sh'
  let f' : E3 → SphereThree := toSphereThree ∘ e ∘ sh'
  have hf₀ : ∀ v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f₀ v ∧
      PreservesOrientationAt (standardOrientation 3) orientedSphereThree.orientation f₀ v :=
    fun v => ⟨(hsub v).1.comp _ _ (hT _), (preservesOrientationAt_toSphereThree _).comp (hsub v).2
      ((hT _).mdifferentiableAt (by simp)) ((hsub v).1.mdifferentiableAt (by simp))⟩
  have hf₀i : Injective f₀ := toSphereThree_injective.comp sub_left_injective
  set U : Set E3 := sh' ⁻¹' V
  have hUo : IsOpen U := hVo.preimage (by fun_prop)
  have hBU' : B ⊆ U := fun v hv => hAV (mem_image_of_mem sh' hv)
  have hf' : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f' v ∧
      PreservesOrientationAt (standardOrientation 3) orientedSphereThree.orientation f' v :=
    fun v hv => by
      obtain ⟨hel, heo, -⟩ := he _ hv
      have hl := (hsub v).1.comp _ _ hel
      exact ⟨hl.comp _ _ (hT _), (preservesOrientationAt_toSphereThree _).comp
        (heo.comp (hsub v).2 (hel.mdifferentiableAt (by simp))
          ((hsub v).1.mdifferentiableAt (by simp)))
        ((hT _).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))⟩
  have hf'i : InjOn f' U := fun v hv w hw h =>
    sub_left_injective (hei hv hw (toSphereThree_injective h))
  -- the diffeomorphism of the sphere between the balls
  have hgl' : ∀ j, ∀ v ∈ ball (0 : E3) 2, g j v ∈ U := fun j v hv =>
    hBU' ((hg j).2 (mem_image_of_mem _ (ball_subset_closedBall hv)))
  have hgloc : ∀ j v, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g j) v := fun j v =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ (hg j).1.2.1.contMDiffOn (hg j).1.1.injective.injOn
      (fun y _ => (hg j).1.bijective_mfderiv y) (mem_univ v)
  have : ConnectedSpace orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  obtain ⟨Φ, hΦ, hΦg⟩ := exists_diffeomorph_eqOn_balls (C := orientedSphereThree)
    (g := fun j => f₀ ∘ g j) (g' := fun j => f' ∘ g j)
    (fun j => ⟨(hf₀i.comp (hg j).1.1.injective).injOn, fun v _ => ⟨(hgloc j v).comp _ _ (hf₀ _).1,
      (hf₀ _).2.comp ((hg j).1.isOrientationPreserving v)
        ((hf₀ _).1.mdifferentiableAt (by simp)) ((hgloc j v).mdifferentiableAt (by simp))⟩⟩)
    (fun j => ⟨fun v hv w hw h => (hg j).1.1.injective (hf'i (hgl' j v hv) (hgl' j w hw) h),
      fun v hv => ⟨(hgloc j v).comp _ _ (hf' _ (hgl' j v hv)).1,
        (hf' _ (hgl' j v hv)).2.comp ((hg j).1.isOrientationPreserving v)
          ((hf' _ (hgl' j v hv)).1.mdifferentiableAt (by simp))
          ((hgloc j v).mdifferentiableAt (by simp))⟩⟩)
    (fun i j hij => disjoint_left.2 fun y hy hy' => by
      obtain ⟨v, -, rfl⟩ := hy
      obtain ⟨w, -, hw⟩ := hy'
      exact disjoint_left.1 (hgd hij) ⟨v, rfl⟩ ⟨w, hf₀i hw⟩)
    (fun i j hij => disjoint_left.2 fun y hy hy' => by
      obtain ⟨v, hv, rfl⟩ := hy
      obtain ⟨w, hw, hwv⟩ := hy'
      exact disjoint_left.1 (hgd hij) ⟨v, rfl⟩ ⟨w, hf'i (hgl' j w hw) (hgl' i v hv) hwv⟩)
  let f : E3 → SphereThree := Φ ∘ f₀
  have hf : ∀ v ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f v ∧
      PreservesOrientationAt (standardOrientation 3) orientedSphereThree.orientation f v :=
    fun v _ => ⟨(hf₀ v).1.comp _ _ (Φ.isLocalDiffeomorph _),
      PreservesOrientationAt.comp (g := ⇑Φ) (hΦ _) (hf₀ v).2
        (Φ.mdifferentiable (by simp) _) ((hf₀ v).1.mdifferentiableAt (by simp))⟩
  have hNU : (⋃ j, g j '' ball 0 1) ⊆ U := iUnion_subset fun j => image_subset_iff.2 fun v hv =>
    hgl' j v (ball_subset_ball one_le_two hv)
  have hff' : EqOn f f' (⋃ j, g j '' ball 0 1) := fun y hy => by
    obtain ⟨j, v, hv, rfl⟩ := mem_iUnion.1 hy
    exact hΦg j v hv
  obtain ⟨M, hcore, hMd⟩ := hmodel U hBU'
  -- the common surgery
  obtain ⟨C₁, σ, σ', ψ, ψ', hex, hex', hnear⟩ := M.exists_common_surgery hUo
    (isOpen_iUnion fun j => (hg j).1.1.isOpenMap _ isOpen_ball) hNU hf
    (Φ.injective.comp hf₀i).injOn hf' hf'i hff'
  have hsv : ∀ v ∈ D.carrier, sh v ∈ M.core ∧ sh v ∉ tubeCores M.tube ∧ sh v ∈ U := fun v hv =>
    ⟨hcore (mem_image_of_mem sh hv), disjoint_left.1 hMd (mem_image_of_mem sh hv),
      by show sh' (sh v) ∈ V; rw [hsh]; exact hDV hv⟩
  have htU : tubeCores M.tube ⊆ U := fun v hv => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv
    exact M.supp_subset (M.tube_mem i _)
  let m₀ : E3 → SphereThree := Φ ∘ toSphereThree
  let m' : E3 → SphereThree := toSphereThree ∘ e
  have hm₀e : f ∘ sh = m₀ := funext fun v => by
    show Φ (toSphereThree (sh' (sh v))) = _
    rw [hsh]
    rfl
  have hm'e : f' ∘ sh = m' := funext fun v => by
    show toSphereThree (e (sh' (sh v))) = _
    rw [hsh]
    rfl
  have hm₀ : D.IsPlacement orientedSphereThree m₀ :=
    ⟨univ, isOpen_univ, subset_univ _, (Φ.injective.comp toSphereThree_injective).injOn,
      fun v _ => ⟨(hT v).comp _ _ (Φ.isLocalDiffeomorph _),
        PreservesOrientationAt.comp (g := ⇑Φ) (hΦ _) (preservesOrientationAt_toSphereThree v)
          (Φ.mdifferentiable (by simp) _)
          ((hT v).mdifferentiableAt (by simp))⟩⟩
  have hm' : D.IsPlacement orientedSphereThree m' :=
    ⟨V, hVo, hDV, fun v hv w hw h => hei hv hw (toSphereThree_injective h),
      fun v hv => ⟨(he v hv).1.comp _ _ (hT _), (preservesOrientationAt_toSphereThree _).comp
        (he v hv).2.1 ((hT _).mdifferentiableAt (by simp))
        ((he v hv).1.mdifferentiableAt (by simp))⟩⟩
  have hdis₀ : Disjoint (m₀ '' D.carrier) (tubeCores fun i => f ∘ M.tube i) := by
    rw [tubeCores_comp, ← hm₀e, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    exact (hsv v hv).2.1 ((Φ.injective.comp hf₀i) hwv ▸ hw)
  have hdis' : Disjoint (m' '' D.carrier) (tubeCores fun i => f' ∘ M.tube i) := by
    rw [tubeCores_comp, ← hm'e, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    exact (hsv v hv).2.1 (hf'i (htU hw) (hsv v hv).2.2 hwv ▸ hw)
  obtain ⟨hm₁, hstep'⟩ := hm'.comp_exchange hex' hdis'
  have hstep₀ : D.IsSurgeryStep orientedSphereThree C₁ m₀ (ψ' ∘ m') := by
    refine ⟨_, _, σ, ψ, hex, hdis₀, eventually_nhdsSet_iff_forall.2 fun v hv => ?_⟩
    have h := ((show Continuous sh by fun_prop).tendsto v).eventually
      (hnear _ (hsv v hv).1 (hsv v hv).2.1)
    filter_upwards [h] with w hw
    show ψ (m₀ w) = ψ' (m' w)
    rwa [← hm₀e, ← hm'e]
  have hdis₂ : Disjoint (m' '' D.carrier) (tubeCores fun i p => toSphereThree (T i p)) := by
    rw [hgl.tubes.tubeCores_toSphereThree, disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, hwv⟩
    exact (he v (hDV hv)).2.2 (toSphereThree_injective hwv ▸ hw)
  obtain ⟨hm₂, hstep₂⟩ :=
    hm'.comp_exchange (C' := C) hgl.isSurgeryExchange hdis₂
  have hx := D.isOutside_of_diffeomorph hD x (f := ψ₂ ∘ m') κ hκ hVo hDV hval hseam
  refine ⟨C, _, _, hm₂, hx, ?_⟩
  exact Manifold.CollaredDomain.isSurgeryStep_trans hm₀
    (Manifold.CollaredDomain.isSurgeryStep_of_diffeomorph Φ hΦ fun _ => rfl)
    (Manifold.CollaredDomain.isSurgeryStep_trans hm₁ hstep₀
      (Manifold.CollaredDomain.isSurgeryStep_trans hm' (hstep'.symm hm') hstep₂))

end StandardPair

/-- Of two connected fillings of a non-empty surface each is surgery on the other along a framed
link in the interior, relative to the boundary. -/
theorem Bordism.exists_isSurgeryAlong_of_connected {S : ClosedOrientedManifold 2}
    [Nonempty S.carrier] (W W' : Bordism (ClosedOrientedManifold.empty 2) S)
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier] :
    ∃ (n : ℕ) (τ : Fin n → Circle × ℂ → W.carrier) (σ : Fin n → Circle × ℂ → W'.carrier)
      (ψ : W.carrier → W'.carrier), W.IsSurgeryAlong W' τ σ ψ := by
  obtain ⟨_, _, p₀, hc, -⟩ := StandardPair.exists_collar S
  obtain ⟨C, f, j, hf, hx, h⟩ := StandardPair.exists_isSurgeryStep_toSphereThree (p₀ := p₀) hc W
  obtain ⟨C', f', j', -, hx', h'⟩ :=
    StandardPair.exists_isSurgeryStep_toSphereThree (p₀ := p₀) hc W'
  have : Nonempty orientedSphereThree.carrier := ⟨toSphereThree 0⟩
  have hT : (StandardPair.reverseDomain (p₀ := p₀) hc).IsPlacement orientedSphereThree
      toSphereThree :=
    ⟨univ, isOpen_univ, subset_univ _, toSphereThree_injective.injOn, fun v _ =>
      ⟨CircleSurgery.isLocalDiffeomorphAt_toSphereThree v, preservesOrientationAt_toSphereThree v⟩⟩
  exact (Manifold.CollaredDomain.isSurgeryStep_trans hT (h.symm hT) h').exists_isSurgeryAlong
    hf hx hx'

end Canon

end
