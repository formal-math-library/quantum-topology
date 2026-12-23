/-
Cylinders of isomorphisms as identities with a moved end.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.CylinderRefl
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Reparam

/-!
# Cylinders of isomorphisms

The tracks of the cylinder of a diffeomorphism are the tracks of the cylinder of the identity
over the carried frames.  Hence the cylinder of an isomorphism of spin surfaces is the identity
with its outgoing end moved by the isomorphism.

## Main results

* `Canon.SpinLinkedBordism.track_push`
* `Canon.SpinLinkedBordism.cylinder_isEquivalent_idCylinder_postcomp`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Manifold.OrientedFrameBundle
open BordismB.ExtendedSpinSurface (SpinIso)

noncomputable section

namespace Manifold.OrientedFrameBundle

universe v

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I 1 R]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {P : Type v} [TopologicalSpace P] [ChartedSpace G P] [IsManifold J 1 P]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {K : Type*} [TopologicalSpace K] {L : ModelWithCorners ℝ D K}
  {W : Type*} [TopologicalSpace W] [ChartedSpace K W] [IsManifold L 1 W]
  {oR : Orientation I R} {oP : Orientation J P} {o : Orientation L W}

/-- The first vectors of a carried product frame are those of the first frame, carried by the
restriction of the map to the line through the point of the second. -/
theorem vec_pushMap_prodMap_inl {f : R × P → W} (hf : (oR.prod oP).Preserves o f)
    (hc : ContMDiff (I.prod J) L 1 f) (h : finrank ℝ (E × F) = finrank ℝ D)
    (a : OrientedFrameBundle oR) (p : OrientedFrameBundle oP) (i : Fin (finrank ℝ E)) :
    (pushMap hf hc h (prodMap oR oP (a, p))).1.2
        (Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inl i))) =
      tangentMap I L (fun t => f (t, p.1.1)) (a.1.2 i) := by
  obtain ⟨c, -, hv⟩ := a.2
  show tangentMap (I.prod J) L f ((equivTangentBundleProd I R J P).symm
    (Sum.elim _ _ ((_root_.Orientation.finSumFinrankEquiv ℝ E F).symm _))) = _
  simp only [Fin.cast_cast, Fin.cast_eq_self, Equiv.symm_apply_apply, Sum.elim_inl]
  refine Eq.trans ?_ (tangentMap_comp_at (g := f) (f := fun t => (t, p.1.1)) (a.1.2 i)
    (hc.mdifferentiable one_ne_zero _) (mdifferentiableAt_id.prodMk mdifferentiableAt_const)).symm
  rw [tangentMap_prod_left, hv i]
  rfl

variable {P' : Type v} [TopologicalSpace P'] [ChartedSpace G P'] [IsManifold J 1 P']
  {oP' : Orientation J P'}

/-- A product frame carried by a map is the frame with the second one carried, when the maps
commute with the change of the second factor. -/
theorem pushMap_prodMap_push {f : R × P → W} {f' : R × P' → W}
    (hf : (oR.prod oP).Preserves o f) (hc : ContMDiff (I.prod J) L 1 f)
    (hf' : (oR.prod oP').Preserves o f') (hc' : ContMDiff (I.prod J) L 1 f')
    (h : finrank ℝ (E × F) = finrank ℝ D) {g : P → P'} (hg : oP.Preserves oP' g)
    (hgd : ContMDiff J J 1 g) (e : ∀ t x, f (t, x) = f' (t, g x))
    (a : OrientedFrameBundle oR) (p : OrientedFrameBundle oP) :
    pushMap hf' hc' h (prodMap oR oP' (a, push hg hgd p)) =
      pushMap hf hc h (prodMap oR oP (a, p)) := by
  refine Subtype.ext (Prod.ext (e _ _).symm (funext fun k => ?_))
  obtain ⟨l, hl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ E F).surjective (Fin.cast h.symm k)
  obtain rfl : k = Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ E F l) := by rw [hl]; simp
  cases l with
  | inl i =>
    refine (vec_pushMap_prodMap_inl hf' hc' h a _ i).trans (Eq.trans ?_
      (vec_pushMap_prodMap_inl hf hc h a p i).symm)
    exact congrArg (fun F => tangentMap I L F (a.1.2 i)) (funext fun t => (e t p.1.1).symm)
  | inr i =>
    refine (vec_pushMap_prodMap_inr hf' hc' h a _ i).trans (Eq.trans ?_
      (vec_pushMap_prodMap_inr hf hc h a p i).symm)
    show tangentMap J L (fun x => f' (a.1.1, x)) (tangentMap J J g (p.1.2 i)) = _
    refine (tangentMap_comp_at (p.1.2 i) ((hc'.mdifferentiable one_ne_zero _).comp _
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      (hgd.mdifferentiable one_ne_zero _)).symm.trans ?_
    exact congrArg (fun F => tangentMap J L F (p.1.2 i)) (funext fun x => (e a.1.1 x).symm)

end Manifold.OrientedFrameBundle

namespace Canon.SpinLinkedBordism

open LinkedBordism (unitCylinder verticalFreeFrame)

variable {S T : BordismB.ExtendedSpinSurface}
  (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
  (hg : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation g)

/-- **The tracks of a diffeomorphism** over carried frames are those of the identity, in the
whole cylinder. -/
theorem track_push (t : Icc (0 : ℝ) 1)
    (p : _root_.Manifold.OrientedFrameBundle S.toExtendedSurface.surface.orientation) :
    push ((plainCylinder g hg).bordism.orientationB.restrictOpens_preserves
        (plainCylinder g hg).linkFree) (contMDiff_subtype_val (n := 1))
      (track g hg (t, push hg (g.contMDiff.of_le (by simp)) p)) =
    push ((plainCylinder (idMap S) (preserves_idMap S)).bordism.orientationB.restrictOpens_preserves
        (plainCylinder (idMap S) (preserves_idMap S)).linkFree) (contMDiff_subtype_val (n := 1))
      (track (idMap S) (preserves_idMap S) (t, p)) := by
  let P := S.toExtendedSurface.surface
  let Q := T.toExtendedSurface.surface
  let M₀ := plainCylinder g hg
  let M₁ := plainCylinder (idMap S) (preserves_idMap S)
  let f : Icc (0 : ℝ) 1 × P.carrier → M₁.bordism.carrier := fun z =>
    (freeCopyInv (idMap S) (preserves_idMap S) ((BordismB.cylinderDiffeomorph P).symm z)).1
  let f' : Icc (0 : ℝ) 1 × Q.carrier → M₀.bordism.carrier := fun z =>
    (freeCopyInv g hg ((BordismB.cylinderDiffeomorph Q).symm z)).1
  have hfc : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) 1 f :=
    (contMDiff_subtype_val (n := 1)).comp ((contMDiff_freeCopyInv _ _).comp
      ((BordismB.cylinderDiffeomorph P).symm.contMDiff.of_le (by simp)))
  have hfc' : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (collarModel 2) 1 f' :=
    (contMDiff_subtype_val (n := 1)).comp ((contMDiff_freeCopyInv g hg).comp
      ((BordismB.cylinderDiffeomorph Q).symm.contMDiff.of_le (by simp)))
  have hfP : ((_root_.Manifold.Orientation.icc (0 : ℝ) 1).prod P.orientation).Preserves
      M₁.bordism.orientationB f := fun z =>
    ((plainCylinder (idMap S) (preserves_idMap S)).bordism.orientationB.restrictOpens_preserves
        (plainCylinder (idMap S) (preserves_idMap S)).linkFree _).comp
      ((preserves_freeCopyInv (idMap S) (preserves_idMap S) _).comp
        (BordismB.preserves_cylinderDiffeomorph_symm P z)
        ((contMDiff_freeCopyInv _ _).mdifferentiable one_ne_zero _)
        ((BordismB.cylinderDiffeomorph P).symm.mdifferentiable (by simp) _))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((contMDiff_freeCopyInv _ _).comp
        ((BordismB.cylinderDiffeomorph P).symm.contMDiff.of_le (by simp))).mdifferentiable
          one_ne_zero _)
  have hfQ : ((_root_.Manifold.Orientation.icc (0 : ℝ) 1).prod Q.orientation).Preserves
      M₀.bordism.orientationB f' := fun z =>
    (M₀.bordism.orientationB.restrictOpens_preserves M₀.linkFree _).comp
      ((preserves_freeCopyInv g hg _).comp (BordismB.preserves_cylinderDiffeomorph_symm Q z)
        ((contMDiff_freeCopyInv g hg).mdifferentiable one_ne_zero _)
        ((BordismB.cylinderDiffeomorph Q).symm.mdifferentiable (by simp) _))
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((contMDiff_freeCopyInv g hg).comp
        ((BordismB.cylinderDiffeomorph Q).symm.contMDiff.of_le (by simp))).mdifferentiable
          one_ne_zero _)
  have e : ∀ t x, (f (t, x) : M₀.bordism.carrier) = f' (t, g x) := fun t x => by
    have h₁ : f (t, x) = (x, trackTime t) :=
      congrArg (fun w : Icc (0 : ℝ) 1 × P.carrier => (w.2, trackTime w.1))
        ((BordismB.cylinderDiffeomorph P).apply_symm_apply (t, x))
    have h₂ : f' (t, g x) = (g.symm (g x), trackTime t) :=
      congrArg (fun w : Icc (0 : ℝ) 1 × Q.carrier => (g.symm w.2, trackTime w.1))
        ((BordismB.cylinderDiffeomorph Q).apply_symm_apply (t, g x))
    rw [g.symm_apply_apply] at h₂
    exact h₁.trans h₂.symm
  refine Eq.trans ?_ ((_root_.Manifold.OrientedFrameBundle.pushMap_prodMap_push (o := M₀.bordism.orientationB) hfP hfc hfQ hfc' Bordism.finrank_collar_eq hg
    (g.contMDiff.of_le (by simp)) e (_root_.Manifold.unitFrame t) p).trans ?_)
  · refine Subtype.ext (Prod.ext rfl (funext fun k => ?_))
    show tangentMap _ _ Subtype.val (tangentMap _ _ (freeCopyInv g hg)
      (tangentMap _ _ (BordismB.cylinderDiffeomorph Q).symm _)) = _
    rw [← tangentMap_comp_at _ ((contMDiff_freeCopyInv g hg).mdifferentiable one_ne_zero _)
      ((BordismB.cylinderDiffeomorph Q).symm.mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((contMDiff_freeCopyInv g hg).comp
        ((BordismB.cylinderDiffeomorph Q).symm.contMDiff.of_le (by simp))).mdifferentiable
          one_ne_zero _)]
    rfl
  · refine Subtype.ext (Prod.ext rfl (funext fun k => Eq.symm ?_))
    show tangentMap _ _ Subtype.val (tangentMap _ _ (freeCopyInv (idMap S) (preserves_idMap S))
      (tangentMap _ _ (BordismB.cylinderDiffeomorph P).symm _)) = _
    rw [← tangentMap_comp_at _ ((contMDiff_freeCopyInv _ _).mdifferentiable one_ne_zero _)
      ((BordismB.cylinderDiffeomorph P).symm.mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero _)
      (((contMDiff_freeCopyInv _ _).comp
        ((BordismB.cylinderDiffeomorph P).symm.contMDiff.of_le (by simp))).mdifferentiable
          one_ne_zero _)]
    rfl

/-- **The cylinder of an isomorphism** is the identity with its outgoing end moved. -/
theorem cylinder_isEquivalent_idCylinder_postcomp (g : SpinIso S T) :
    (cylinder g.toDiffeomorph g.preserves g.comap_spin).IsEquivalent
      ((idCylinder S).postcomp g) := by
  let q : _root_.Manifold.RigidSpinStructure
      (plainCylinder g.toDiffeomorph g.preserves).freeOrientation := ((idCylinder S).postcomp g).spin
  have h : ∀ p, q.transport.toFun (((timeToOne ⟨0, by simp⟩).prod (Path.refl p)).map
      (track g.toDiffeomorph g.preserves).continuous) = 1 := fun p => by
    let p' := push g.symm.preserves g.symm.contMDiff p
    have hp : push g.preserves g.contMDiff p' = p := by
      refine (push_push g.symm.preserves g.preserves (g.symm.trans g).preserves g.symm.contMDiff
        g.contMDiff p).trans ((isImageFrame_push _ _ p).eq
          ⟨(g.toDiffeomorph.apply_symm_apply _).symm, fun i => ?_⟩)
      rw [show (g.toDiffeomorph ∘ g.symm.toDiffeomorph :
          T.toExtendedSurface.surface.carrier → _) = id from
        funext g.toDiffeomorph.apply_symm_apply, tangentMap_id]
      rfl
    refine Eq.trans ?_ (idCylinder_toFun_track S p')
    refine q.transport.toFun_congr _ _ fun s => ?_
    refine (isEmbedding_push_val _ (plainCylinder g.toDiffeomorph g.preserves).linkFree).injective ?_
    show push _ _ (track g.toDiffeomorph g.preserves (_, p)) =
      push _ _ (track (idMap S) (preserves_idMap S) (_, p'))
    exact (congrArg (fun a => push _ _ (track g.toDiffeomorph g.preserves (_, a))) hp).symm.trans
      (track_push g.toDiffeomorph g.preserves _ p')
  refine ⟨rfl, Diffeomorph.refl _ _ _, fun _ hx => hx, _root_.Manifold.Orientation.Preserves.id _,
    fun _ => Eventually.of_forall fun _ => rfl, fun _ => Eventually.of_forall fun _ => rfl,
    LinkedBordism.image_tangentMap_id _, ?_⟩
  exact isPullback_id_of_track (q := q)
    (q' := (cylinder g.toDiffeomorph g.preserves g.comap_spin).spin) g.toDiffeomorph g.preserves
    ((idCylinder S).postcomp g).restricts_out
    (cylinder g.toDiffeomorph g.preserves g.comap_spin).restricts_out h
    (cylinder_toFun_track_refl _ _ g.comap_spin)

end Canon.SpinLinkedBordism

end
