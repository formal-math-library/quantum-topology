/-
The double of the join as a gluing along the boundaries of two balls.
-/
import Canon.Bridge.Proofs.Manifold.BoundaryJoin.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SphereGluing
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.TopologicalGluing
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides

/-!
# The double of the join as surgery on a pair of points

For fillings `x`, `y` of `X ⊔ X'` by closed manifolds, a closed manifold on `B ∘ B'⁻` is glued
from one on `A ∘ A'⁻` by removing two balls and identifying their boundary spheres.

## Main results

* `Canon.BoundaryJoin.exists_isGlued`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.BoundaryJoin

open Canon.Manifold

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {E E' X X' F : ClosedOrientedManifold 2} {iL : Plane → X.carrier}
  {iR : Plane → X'.carrier}
  {ψ₁ : puncturedAt (𝓡 2) (iL 0) → F.carrier} {ψ₂ : puncturedAt (𝓡 2) (iR 0) → F.carrier}
  (h : IsOrientedConnectedSumBy X.orientation X'.orientation F.orientation iL iR ψ₁ ψ₂)
  (x : Bordism E (X.disjointUnion X')) (y : Bordism E' (X.disjointUnion X'))

include h in
/-- Each of the two balls on the seam is an open embedding. -/
theorem isOpenEmbedding_seamBall (b : Bool) : IsOpenEmbedding (seamBall x y iL iR b) :=
  ((doubleGluing x y).isOpenEmbedding_seam.comp
    ((isOpenEmbedding_foot h b).prodMap IsOpenEmbedding.id)).comp ballHomeomorph.isOpenEmbedding

/-- The orientation of the plane times the line. -/
private abbrev spaceOrientation : ManifoldOrientation ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ) :=
  (standardOrientation 2).prod ManifoldOrientation.real

/-- The linear map near the axis. -/
private def axisLinear : E3 ≃L[ℝ] Plane × ℝ :=
  axisSplit.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num)))

/-- The linear map near the axis is differentiable at every point. -/
private theorem mdifferentiableAt_axisLinear (v : E3) :
    MDifferentiableAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) axisLinear v := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact axisLinear.differentiableAt.mdifferentiableAt

/-- The linear map near the axis has invertible differential at every point. -/
private theorem bijective_differential_axisLinear (v : E3) :
    Bijective (differential (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) axisLinear v) := by
  unfold differential
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv, axisLinear.fderiv]
  exact axisLinear.bijective

/-- At positive times the seam of the double preserves orientation. -/
theorem preservesOrientationAt_seam {a : (X.disjointUnion X').carrier} {t : ℝ} (ht : 0 < t) :
    PreservesOrientationAt ((X.disjointUnion X').orientation.prod ManifoldOrientation.real)
      (doubleBordism x y).orientation (doubleGluing x y).seam (a, t) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set G := doubleGluing x y
  have hU₁ := (x.comp (unjoined X X')).isOrientationPreserving_gluing₁
    (y.comp (unjoined X X')).reverse
  have hU₂ := (x.comp (unjoined X X')).isOrientationReversing_gluing₂
    (y.comp (unjoined X X')).reverse
  set z := halfLineMk t with hz
  have hzc : halfLineCoord z = t := by rw [hz, halfLineCoord_mk, max_eq_left ht.le]
  have hmk : PreservesOrientationAt ManifoldOrientation.real (ManifoldOrientation.halfSpace 1)
      halfLineMk t := by
    refine PreservesOrientationAt.of_comp_left (g := halfLineCoord)
      (o'' := ManifoldOrientation.real) (isOrientationPreserving_halfLineCoord z)
      ((preservesOrientationAt_id t).congr ?_)
      (contMDiff_halfLineCoord.mdifferentiable (n := ∞) (by simp) _)
      ((isLocalDiffeomorphAt_halfLineMk (n := ∞) ht).mdifferentiableAt hn)
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact max_eq_left (le_of_lt hs)
  have haway : G.collar₂ (a, z) ∈ G.away₂ := G.collar₂_mem_away₂ (by rw [hzc]; exact ht)
  have hmd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2)
      (Prod.map id halfLineMk : (X.disjointUnion X').carrier × ℝ →
        (X.disjointUnion X').carrier × EuclideanHalfSpace 1) (a, t) :=
    mdifferentiableAt_id.prodMap
      ((isLocalDiffeomorphAt_halfLineMk (n := ∞) ht).mdifferentiableAt hn)
  have hc : PreservesOrientationAt ((X.disjointUnion X').orientation.prod ManifoldOrientation.real)
      (y.comp (unjoined X X')).reverse.orientation
      (G.collar₂ ∘ Prod.map id halfLineMk) (a, t) :=
    PreservesOrientationAt.comp
      ((y.comp (unjoined X X')).reverse.isOrientationPreserving_inCollar (a, z))
      ((preservesOrientationAt_id a).prodMap hmk mdifferentiableAt_id
        ((isLocalDiffeomorphAt_halfLineMk (n := ∞) ht).mdifferentiableAt hn))
      (G.isLocalDiffeomorph₂.mdifferentiable hn _) hmd
  refine (PreservesOrientationAt.comp (f := G.collar₂ ∘ Prod.map id halfLineMk) (x := (a, t))
    (G.preservesOrientationAt_inr (hc₁ := hU₁) (hc₂ := hU₂) haway) hc
    ((G.isLocalDiffeomorphAt_inr haway).mdifferentiableAt hn)
    ((G.isLocalDiffeomorph₂.mdifferentiable hn _).comp _ hmd)).congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds ht] with q hq
  exact G.seam_of_nonneg (le_of_lt hq)

/-- The disc `false` is met with the orientation opposite to that of the disc `true`. -/
private theorem preservesOrientationAt_seam_foot (h : IsOrientedConnectedSumBy X.orientation
      X'.orientation F.orientation iL iR ψ₁ ψ₂) (b : Bool) {v : Plane} {t : ℝ} (ht : 0 < t) :
    PreservesOrientationAt spaceOrientation
      (cond b (doubleBordism x y).orientation (-(doubleBordism x y).orientation))
      ((doubleGluing x y).seam ∘ Prod.map (foot iL iR b) id) (v, t) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hs := (doubleGluing x y).isLocalDiffeomorph_seam.mdifferentiable hn
    (foot iL iR b v, t)
  cases b
  · have hd := (h.disc₂.isLocalDiffeomorph v).mdifferentiableAt hn
    have hf : PreservesOrientationAt (standardOrientation 2) (-(X.disjointUnion X').orientation)
        (foot iL iR false) v := by
      refine PreservesOrientationAt.comp (g := Sum.inr) (f := iR) ?_
        (h.disc₂.preservesOrientationAt v) (mdifferentiableAt_inr _) hd
      exact preservesOrientationAt_neg_neg_iff.2
        (X.orientation.isOrientationPreserving_inr X'.orientation _)
    refine PreservesOrientationAt.comp
      (preservesOrientationAt_neg_neg_iff.2 (preservesOrientationAt_seam x y ht)) ?_ hs
      (MDifferentiableAt.prodMap (g := id) (show MDifferentiableAt (𝓡 2) (𝓡 2) (foot iL iR false) v
        from (mdifferentiableAt_inr _).comp v hd) mdifferentiableAt_id)
    rw [show -((X.disjointUnion X').orientation.prod ManifoldOrientation.real) =
        (-(X.disjointUnion X').orientation).prod ManifoldOrientation.real from
      ManifoldOrientation.ext (funext fun q => (prodOrientation_neg_left _ _).symm)]
    exact hf.prodMap (preservesOrientationAt_id t) ((mdifferentiableAt_inr _).comp v hd)
      mdifferentiableAt_id
  · have hd := (h.disc₁.isLocalDiffeomorph v).mdifferentiableAt hn
    have hf : PreservesOrientationAt (standardOrientation 2) (X.disjointUnion X').orientation
        (foot iL iR true) v :=
      PreservesOrientationAt.comp (g := Sum.inl) (f := iL)
        (X.orientation.isOrientationPreserving_inl X'.orientation _)
        (h.disc₁.preservesOrientationAt v) (mdifferentiableAt_inl _) hd
    exact PreservesOrientationAt.comp (preservesOrientationAt_seam x y ht)
      (hf.prodMap (preservesOrientationAt_id t) ((mdifferentiableAt_inl _).comp v hd)
        mdifferentiableAt_id) hs
      (MDifferentiableAt.prodMap (g := id) (show MDifferentiableAt (𝓡 2) (𝓡 2) (foot iL iR true) v
        from (mdifferentiableAt_inl _).comp v hd) mdifferentiableAt_id)

include h in
/-- **The double of the join is surgery on a pair of points of the double.** -/
theorem exists_isGlued (M N : ClosedOrientedManifold 3)
    (κ : M.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (doubleBordism x y).carrier)
    (hκ : IsOrientationPreserving M.orientation (doubleBordism x y).orientation κ)
    (ν : N.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (joinBordism h x y).carrier)
    (hν : IsOrientationPreserving N.orientation (joinBordism h x y).orientation ν) :
    ∃ D : SphereGluingData Unit Unit, D.part () = M ∧ D.IsGlued N := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set ρ : Bool → E3 → M.carrier := fun b v => κ.symm (seamBall x y iL iR b v) with hρ
  have hρe : ∀ b, IsOpenEmbedding (ρ b) := fun b =>
    κ.symm.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_seamBall h x y b)
  -- the orientations at the point of the axis
  obtain ⟨β, hβ, hor⟩ : ∃ β : Bool → Bool, (∀ b, β (!b) = !(β b)) ∧ ∀ b,
      IsTopologicallyOrientationPreserving (standardOrientation 3)
        (cond b M.orientation (-M.orientation)) (ρ (β b)) := by
    suffices key : ∀ o : ManifoldOrientation (𝓡 3) E3,
        PreservesOrientationAt o spaceOrientation axisLinear axisPoint →
        ∀ b, IsTopologicallyOrientationPreserving o
          (cond b M.orientation (-M.orientation)) (ρ b) by
      rcases preservesOrientationAt_or_neg (o := standardOrientation 3) (o' := spaceOrientation)
        (bijective_differential_axisLinear axisPoint) with hs | hs
      · exact ⟨id, fun _ => rfl, key _ hs⟩
      · refine ⟨not, fun _ => rfl, fun b => ?_⟩
        have hk := key _ (preservesOrientationAt_neg_left_iff.2 hs) (!b)
        rw [isTopologicallyOrientationPreserving_iff_forall_at] at hk ⊢
        refine ⟨hk.1, fun v => ?_⟩
        have h' := (hk.2 v).neg
        cases b <;> simpa using h'
    intro o ho b
    refine isTopologicallyOrientationPreserving_of_at (hρe b).continuous (hρe b).injective
      (x := axisPoint) ?_
    have hax : axisLinear axisPoint = ((0 : Plane), (1 / 2 : ℝ)) := by
      simp [axisLinear, axisPoint]
    set g : Plane × ℝ → (doubleBordism x y).carrier :=
      (doubleGluing x y).seam ∘ Prod.map (foot iL iR b) id
    have hloc : ρ b =ᶠ[𝓝 axisPoint] κ.symm ∘ g ∘ axisLinear := by
      filter_upwards [ballMap_eventuallyEq] with v hv
      show κ.symm (seamBall x y iL iR b v) = κ.symm (g (axisLinear v))
      rw [seamBall, hv]
      rfl
    have hfd : MDifferentiableAt (𝓡 2) (𝓡 2) (foot iL iR b) (0 : Plane) := by
      cases b
      · exact (mdifferentiableAt_inr _).comp _
          ((h.disc₂.isLocalDiffeomorph 0).mdifferentiableAt hn)
      · exact (mdifferentiableAt_inl _).comp _
          ((h.disc₁.isLocalDiffeomorph 0).mdifferentiableAt hn)
    have hgd : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ)) (collarModel 2) g (axisLinear axisPoint) := by
      rw [hax]
      exact ((doubleGluing x y).isLocalDiffeomorph_seam.mdifferentiable hn _).comp _
        (hfd.prodMap mdifferentiableAt_id)
    have hg : PreservesOrientationAt spaceOrientation
        (cond b (doubleBordism x y).orientation (-(doubleBordism x y).orientation)) g
        (axisLinear axisPoint) := by
      rw [hax]
      exact preservesOrientationAt_seam_foot x y h b (by norm_num)
    have hk : PreservesOrientationAt
        (cond b (doubleBordism x y).orientation (-(doubleBordism x y).orientation))
        (cond b M.orientation (-M.orientation)) κ.symm (g (axisLinear axisPoint)) := by
      cases b
      · exact preservesOrientationAt_neg_neg_iff.2 (hκ.symm_diffeomorph _)
      · exact hκ.symm_diffeomorph _
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (κ.symm ∘ g ∘ axisLinear) axisPoint :=
      ((κ.symm.mdifferentiable hn) _).comp _
        (hgd.comp _ (mdifferentiableAt_axisLinear axisPoint))
    have hp : PreservesOrientationAt o (cond b M.orientation (-M.orientation)) (ρ b) axisPoint :=
      (PreservesOrientationAt.comp (f := g ∘ axisLinear) (x := axisPoint) hk
        (hg.comp ho hgd (mdifferentiableAt_axisLinear axisPoint))
        (κ.symm.mdifferentiable hn _) (hgd.comp _ (mdifferentiableAt_axisLinear axisPoint))).congr
        hloc
    exact isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ (mem_univ _)
      (hρe b).continuous.continuousOn (hρe b).injective.injOn (hd.congr_of_eventuallyEq hloc) hp
  have hβi : Injective β := fun b c e => by
    by_contra hne
    have : c = !b := by cases b <;> cases c <;> simp at hne ⊢
    rw [this, hβ] at e
    exact Bool.self_ne_not _ e
  have hdisj : ∀ b (v w : E3), ρ b v ≠ ρ (!b) w := fun b v w e =>
    foot_ne (congrArg Prod.fst ((doubleGluing x y).seam_injective (κ.symm.injective e)))
  let D : SphereGluingData Unit Unit :=
    { part := fun _ => M
      piece := fun _ _ => ()
      disc := fun _ b => ρ (β b)
      isOpenEmbedding := fun _ b => hρe (β b)
      orientation_true := fun _ => hor true
      orientation_false := fun _ => hor false
      disjoint := fun u u' hne => disjoint_left.2 fun p hp hp' => by
        obtain ⟨_, ⟨v, -, rfl⟩, rfl⟩ := hp
        obtain ⟨_, ⟨v', -, rfl⟩, e⟩ := hp'
        have e' : ρ (β u'.2) v' = ρ (β u.2) v := eq_of_heq (Sigma.mk.inj e).2
        have hu : u.2 = !u'.2 := by
          obtain ⟨⟨⟩, b⟩ := u
          obtain ⟨⟨⟩, b'⟩ := u'
          cases b <;> cases b' <;> simp at hne ⊢
        rw [hu, hβ] at e'
        exact hdisj _ _ _ e' }
  refine ⟨D, rfl, ?_⟩
  let f : M.carrier → N.carrier := fun p => ν.symm (glueMap h x y (κ p))
  have hball : ∀ b (v : E3) (p : M.carrier),
      (⟨(), p⟩ : D.Parts) = D.discIn () b v ↔ κ p = seamBall x y iL iR (β b) v := fun b v p => by
    show (⟨(), p⟩ : D.Parts) = ⟨(), ρ (β b) v⟩ ↔ _
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [eq_of_heq (Sigma.mk.inj e).2]
      exact κ.apply_symm_apply _
    · rw [show ρ (β b) v = p by simp only [hρ, ← e, κ.symm_apply_apply]]
  have hβs : ∀ b, ∃ c, β c = b := fun b => (Finite.injective_iff_surjective.1 hβi) b
  have hext : ∀ p : M.carrier, (⟨(), p⟩ : D.Parts) ∈ D.exterior ↔
      κ p ∈ glueOutside x y iL iR := fun p => by
    rw [SphereGluingData.mem_exterior_iff]
    refine ⟨fun hp b v hv e => ?_, fun hp s b v hv e => hp (β b) v hv ((hball b v p).1 e)⟩
    obtain ⟨c, rfl⟩ := hβs b
    exact hp () c v hv ((hball c v p).2 e)
  have hint : ∀ p : M.carrier, p ∈ D.interior () → κ p ∈ glueInner x y iL iR := by
    intro p hp b v hv e
    obtain ⟨c, rfl⟩ := hβs b
    exact SphereGluingData.notMem_interior_of_eq_discIn hv ((hball c v p).2 e) hp
  have hsnd : Continuous fun q : D.Parts => κ q.2 :=
    κ.continuous.comp (continuous_sigma fun _ => continuous_id)
  refine ⟨fun _ => f, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_sigmaMk (σ := fun _ : Unit => N.carrier) (i := ())).comp
      ν.symm.continuous).comp_continuousOn ((continuousOn_glueMap h x y).comp hsnd.continuousOn
        fun ⟨⟨⟩, p⟩ hp => (hext p).1 hp)
  · rintro ⟨⟨⟩, z⟩ -
    obtain ⟨q, hq, e⟩ := exists_glueMap_eq h x y (ν z)
    refine ⟨⟨(), κ.symm q⟩, (hext _).2 (by rwa [κ.apply_symm_apply]), ?_⟩
    show (⟨(), ν.symm (glueMap h x y (κ (κ.symm q)))⟩ : Σ _ : Unit, N.carrier) = _
    rw [κ.apply_symm_apply, e, ν.symm_apply_apply]
  · rintro ⟨⟨⟩, p⟩ hp ⟨⟨⟩, q⟩ hq
    show (⟨(), f p⟩ : Σ _ : Unit, N.carrier) = ⟨(), f q⟩ ↔ _
    rw [Sigma.mk.injEq, heq_eq_eq, and_iff_right rfl]
    show ν.symm (glueMap h x y (κ p)) = ν.symm (glueMap h x y (κ q)) ↔ _
    refine ((ν.symm.injective.eq_iff (a := glueMap h x y (κ p)) (b := glueMap h x y (κ q))).trans
      (glueMap_eq_iff h x y ((hext p).1 hp) ((hext q).1 hq))).trans ?_
    refine or_congr ⟨fun e => by rw [κ.injective e], fun e => ?_⟩ ?_
    · rw [eq_of_heq (Sigma.mk.inj e).2]
    · constructor
      · rintro ⟨b, v, hv, e₁, e₂⟩
        obtain ⟨c, rfl⟩ := hβs b
        exact ⟨(), c, v, mem_sphere_zero_iff_norm.2 hv, (hball c v p).2 e₁,
          (hball (!c) v q).2 (by rw [e₂, hβ])⟩
      · rintro ⟨s, c, v, hv, e₁, e₂⟩
        exact ⟨β c, v, mem_sphere_zero_iff_norm.1 hv, (hball c v p).1 e₁,
          by rw [← hβ]; exact (hball (!c) v q).1 e₂⟩
  · rintro ⟨⟩
    have hmaps : MapsTo (fun u : D.interior () => κ u.1) univ (glueOutside x y iL iR) :=
      fun u _ => glueInner_subset x y (hint u.1 u.2)
    have hfc : Continuous fun u : D.interior () => f u.1 :=
      ν.symm.continuous.comp (continuousOn_univ.1 ((continuousOn_glueMap h x y).comp
        (κ.continuous.comp continuous_subtype_val).continuousOn hmaps))
    have hfi : Injective fun u : D.interior () => f u.1 := fun u w e => by
      rcases (glueMap_eq_iff h x y (hmaps (mem_univ u)) (hmaps (mem_univ w))).1
        (ν.symm.injective e) with e' | ⟨b, v, hv, e₁, -⟩
      · exact Subtype.ext (κ.injective e')
      · exact absurd e₁ (hint u.1 u.2 b v hv.le)
    refine isTopologicallyOrientationPreserving_of_dense hfc hfi
      (S := {u : D.interior () | κ u.1 ∈ glueGood x y iL iR}) (fun u => ?_) fun u hu => ?_
    · rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      show (u : M.carrier) ∈ closure _
      have h₁ : (u : M.carrier) ∈
          closure ((D.interior () : Set M.carrier) ∩ κ ⁻¹' glueGood x y iL iR) :=
        (D.interior ()).isOpen.inter_closure ⟨u.2, by
          rw [show (⇑κ ⁻¹' glueGood x y iL iR) = κ.toHomeomorph ⁻¹' glueGood x y iL iR from rfl,
            ← κ.toHomeomorph.preimage_closure]
          exact mem_closure_glueGood h x y (hint u.1 u.2)⟩
      refine closure_mono ?_ h₁
      rintro p ⟨hp, hp'⟩
      exact ⟨⟨p, hp⟩, hp', rfl⟩
    · refine (isTopologicallyOrientationPreservingAt_restrict_iff (f := f) u).2 ?_
      have hg := isLocalDiffeomorphAt_glueMap h x y hu
      refine isTopologicallyOrientationPreservingAt_of_preservesOrientation (D.interior ()).isOpen
        u.2 (continuousOn_iff_continuous_domRestrict.2 hfc)
        (fun p hp q hq e => congrArg Subtype.val (@hfi ⟨p, hp⟩ ⟨q, hq⟩ e))
        ((ν.symm.mdifferentiable hn _).comp _
          ((hg.mdifferentiableAt hn).comp _ (κ.mdifferentiable hn _))) ?_
      exact PreservesOrientationAt.comp (f := glueMap h x y ∘ κ) (x := u.1) (hν.symm_diffeomorph _)
        (PreservesOrientationAt.comp (f := κ) (preservesOrientationAt_glueMap h x y hu) (hκ _)
          (hg.mdifferentiableAt hn) (κ.mdifferentiable hn _))
        (ν.symm.mdifferentiable hn _)
        ((hg.mdifferentiableAt hn).comp _ (κ.mdifferentiable hn _))

end Canon.BoundaryJoin

end
