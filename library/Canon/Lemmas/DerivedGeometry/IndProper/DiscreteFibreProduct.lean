import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.SubprestackAdjointable

/-!
# Fibre products over a discrete prestack inside the product

Over a prestack with discrete points the fibre product of `q : X ⟶ V` and `t : U ⟶ V` is the
subprestack of the product `X × U` on the pairs of points with the same image, so the pullback of
sheaves to it from `U` is pullback to the product followed by restriction to that subprestack.

## Main results

* `DerivedGeometry.Prestack.sameImage_closed`: the pairs are closed under edges.
* `DerivedGeometry.Prestack.isRightAdjoint_sheafPullback_snd_of_discrete`: the reduction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The points of the point have unique lifts. -/
theorem isDiscreteLeftFibration_point : IsDiscreteLeftFibration (point k).proj :=
  fun _ t _ hx => ⟨t, ⟨rfl, hx.symm⟩, fun _ hy => hy.1⟩

variable {X U V : Prestack k} (q : X ⟶ V) (t : U ⟶ V)

/-- The points of the product with the same image. -/
def sameImage : Set ((fibreProduct (toPoint X) (toPoint U)).points _⦋0⦌) :=
  {p | (Hom.points q).app _ ((Hom.points (fibreProduct.fst (toPoint X) (toPoint U))).app _ p) =
    (Hom.points t).app _ ((Hom.points (fibreProduct.snd (toPoint X) (toPoint U))).app _ p)}

/-- The two images of a point of the product lie over the same algebra. -/
theorem fst_comp_proj_eq_snd_comp_proj :
    (Hom.points (fibreProduct.fst (toPoint X) (toPoint U)) ≫ Hom.points q) ≫ V.proj =
      (Hom.points (fibreProduct.snd (toPoint X) (toPoint U)) ≫ Hom.points t) ≫ V.proj := by
  rw [Category.assoc, Category.assoc, Hom.points_proj, Hom.points_proj, Hom.points_proj,
    Hom.points_proj]

variable {q t} (hV : IsDiscreteLeftFibration V.proj)

include hV in
/-- Over a discrete prestack the pairs with the same image are closed under targets of edges. -/
theorem sameImage_closed (a b : (fibreProduct (toPoint X) (toPoint U)).points _⦋0⦌)
    (e : SSet.Edge a b) (ha : a ∈ sameImage q t) : b ∈ sameImage q t := by
  have he : (Hom.points (fibreProduct.fst (toPoint X) (toPoint U)) ≫ Hom.points q).app _ e.edge =
      (Hom.points (fibreProduct.snd (toPoint X) (toPoint U)) ≫ Hom.points t).app _ e.edge :=
    hV.simplex_ext
      (ConcreteCategory.congr_hom
        (NatTrans.congr_app (fst_comp_proj_eq_snd_comp_proj q t) (op ⦋1⦌)) e.edge) (by
      rw [vertexOf_app, vertexOf_app, show vertexOf e.edge 0 = a from
        (vertexOf_zero_one _).trans e.src_eq]
      exact ha)
  have h := congrArg (V.points.δ 0) he
  rwa [← SSet.δ_naturality_apply, ← SSet.δ_naturality_apply, e.tgt_eq] at h

/-- The fibre product over a discrete prestack, inside the product. -/
theorem isPullback_sameImage :
    IsPullback (Hom.points (subprestackMap _ (sameImage_closed (q := q) (t := t) hV) ≫
        fibreProduct.fst (toPoint X) (toPoint U)))
      (Hom.points (subprestackMap _ (sameImage_closed (q := q) (t := t) hV) ≫
        fibreProduct.snd (toPoint X) (toPoint U)))
      (Hom.points q) (Hom.points t) := by
  let W := fibreProduct (toPoint X) (toPoint U)
  let A := InfinityCat.fullSubcomplex W.points (sameImage q t)
  have hd := fibreProduct.isPullback_of_discrete isDiscreteLeftFibration_point (toPoint X)
    (toPoint U)
  refine IsPullback.mk' (hV.hom_ext (by
      show ((A.ι ≫ _) ≫ _) ≫ _ = ((A.ι ≫ _) ≫ _) ≫ _
      simp only [Category.assoc]
      exact congrArg (A.ι ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((fst_comp_proj_eq_snd_comp_proj q t).trans (Category.assoc _ _ _))))
      fun v => (vertex_mem_fullSubcomplex_iff (P := sameImage q t) v.1).1 v.2)
    (fun T a b h₁ h₂ => (cancel_mono A.ι).1 (hd.hom_ext ((Category.assoc _ _ _).trans
      (h₁.trans (Category.assoc _ _ _).symm)) ((Category.assoc _ _ _).trans
      (h₂.trans (Category.assoc _ _ _).symm))))
    fun T x y h => ?_
  have hp : x ≫ Hom.points (toPoint X) = y ≫ Hom.points (toPoint U) := by
    have h' := h =≫ V.proj
    rw [Category.assoc, Category.assoc, Hom.points_proj, Hom.points_proj] at h'
    exact h'
  refine ⟨SSet.Subcomplex.lift (hd.lift x y hp) (range_le_fullSubcomplex _ fun v => ?_), ?_, ?_⟩
  · show (Hom.points q).app _ ((hd.lift x y hp ≫ Hom.points (fibreProduct.fst _ _)).app _ v) =
      (Hom.points t).app _ ((hd.lift x y hp ≫ Hom.points (fibreProduct.snd _ _)).app _ v)
    rw [hd.lift_fst, hd.lift_snd]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) v
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).trans (hd.lift_fst _ _ _))
  · exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (SSet.Subcomplex.lift_ι _ _)).trans (hd.lift_snd _ _ _))

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **Pullback to a fibre product over a discrete prestack has a left adjoint as soon as pullback
to the pairs with the same image does.** -/
theorem isRightAdjoint_sheafPullback_snd_of_discrete
    (h : (sheafPullback (subprestackMap _ (sameImage_closed (q := q) (t := t) hV) ≫
      fibreProduct.snd (toPoint X) (toPoint U))).IsRightAdjoint) :
    (sheafPullback (fibreProduct.snd q t)).IsRightAdjoint := by
  let j := subprestackMap _ (sameImage_closed (q := q) (t := t) hV)
  have sq := isPullback_sameImage (q := q) (t := t) hV
  have w : (j ≫ fibreProduct.fst (toPoint X) (toPoint U)) ≫ q =
      (j ≫ fibreProduct.snd (toPoint X) (toPoint U)) ≫ t :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w)
  let κ := fibreProduct.lift (j ≫ fibreProduct.fst (toPoint X) (toPoint U))
    (j ≫ fibreProduct.snd (toPoint X) (toPoint U)) w
  have hd := fibreProduct.isPullback_of_discrete hV q t
  have hκ : Hom.points κ = (sq.isoIsPullback _ _ hd).hom :=
    hd.hom_ext (by
      rw [IsPullback.isoIsPullback_hom_fst]
      exact congrArg Hom.points (fibreProduct.lift_fst (j ≫ fibreProduct.fst _ _)
        (j ≫ fibreProduct.snd _ _) w)) (by
      rw [IsPullback.isoIsPullback_hom_snd]
      exact congrArg Hom.points (fibreProduct.lift_snd (j ≫ fibreProduct.fst _ _)
        (j ≫ fibreProduct.snd _ _) w))
  have : IsIso (Hom.points κ) := hκ ▸ inferInstance
  have : (sheafPullback κ).IsEquivalence :=
    isEquivalence_qcohHo_map_of_rlp κ (MorphismProperty.of_isIso _ (Hom.points κ))
  rw [← fibreProduct.lift_snd (j ≫ fibreProduct.fst (toPoint X) (toPoint U))
    (j ≫ fibreProduct.snd (toPoint X) (toPoint U)) w, sheafPullback_comp] at h
  let e := (sheafPullback κ).asEquivalence
  have : (sheafPullback (fibreProduct.snd q t) ⋙ e.functor).IsRightAdjoint := h
  have : ((sheafPullback (fibreProduct.snd q t) ⋙ e.functor) ⋙ e.inverse).IsRightAdjoint :=
    Functor.isRightAdjoint_comp
  exact Functor.isRightAdjoint_of_iso (Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ e.unitIso.symm ≪≫ Functor.rightUnitor _)

end DerivedGeometry.Prestack

end
