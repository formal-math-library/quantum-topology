import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.Transport
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpensSections
import Canon.Bridge.Proofs.FactorizationHomology.Properties.TransportUnique
import Canon.Bridge.Proofs.FactorizationHomology.Properties.FatSlice
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.UnderlyingFibre
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# The unions of cubes and the transport

For a symmetric monoidal map out of the families of pieces, the values on the unions of cubes are
naturally equivalent, in the underlying infinity-category, to the ends of the transport along the
folds.  So the cylinders of both on the active cubes over a piece have the same colimits.

## Main results

* `InfinityCat.altSliceOver.slimCocone_app`.
* `FactorizationHomology.CubeCollage.collapseFoldable_unionMap`.
* `FactorizationHomology.CubeCollage.isColimitCylinder_unionMap_iff`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.Rectification
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat.altSliceOver

/-- The simplices of the collapsing cylinder of a slice. -/
theorem slimCocone_app {W : SSet.{w}} (x : W _⦋0⦌) {m : SimplexCategoryᵒᵖ}
    (u : (SSet.overVertex x : SSet.{w}).obj m) (t : (Δ[1] : SSet.{w}).obj m) :
    (slimCocone x).app m ((u, t) : (SSet.overVertex x ⊗ Δ[1] : SSet.{w}).obj m) =
      W.map (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv t)).op u.1 := by
  show W.map _ (W.map _ u.1) = _
  rw [← W.map_comp_apply, ← op_comp]
  refine congrArg (fun f => W.map (Quiver.Hom.op f) u.1) ?_
  ext i : 3
  show (SSet.overVertex.collapseExtend (SSet.stdSimplex.objEquiv t)).toOrderHom i.castSucc =
    if (SSet.stdSimplex.objEquiv t).toOrderHom i = 0 then i.castSucc else Fin.last _
  rw [SSet.overVertex.collapseExtend_castSucc]

end InfinityCat.altSliceOver

namespace FactorizationHomology.CubeCollage

open Canon.coherentNerve (objAt)

variable {n : ℕ}

/-- The component of the cylinder of the folds at a vertex is the edge of an exact morphism. -/
theorem exists_isExact_foldCylinder
    (v : (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})) _⦋0⦌) :
    ∃ (X Y : FrFam.{w} n) (f : X ⟶ Y), FrFam.Hom.IsExact f ∧
      SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ foldCylinder.{w} n) =
        (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  rw [Rectification.component_eq]
  let z : ((SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})) ⊗ Δ[1]).obj (op ⦋1⦌) :=
    ((SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).σ 0 v, unitEdge)
  let S := (foldCylinder.{w} n).app (op ⦋1⦌) z
  refine ⟨_, _, _, ?_, CoherentNerve.eq_ofOrderFunctor_mk₁ S⟩
  let A := z.1.down
  let i : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  let j : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨1⟩⟩
  let e := SimplicialCategory.homEquiv' i j
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{0} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have h := isSideLift_sideSimplex.{w} (s := 0) (t := 1) (Fin.zero_le 1) (A.2.1 j)
    ((A.1.map i j).app (op ⦋0⦌) e) (A.2.2 i j (op ⦋0⦌) e) (stdSimplex.vertex 0)
  have hid : homAt ((A.1.map i j).app (op ⦋0⦌) e) (stdSimplex.vertex 0) =
      𝟙 (objAt v.down.1 ⟨⟨0⟩⟩) :=
    (congrArg (fun k => homAt k (stdSimplex.vertex 0))
      (Canon.coherentNerve.map_self_eq_eId v.down.1 ⟨⟨0⟩⟩ _ _)).trans rfl
  rw [hid] at h
  refine (congrArg FrFam.Hom.IsExact ?_).mpr (isExact_sideFold.{w} 1 (objAt v.down.1 ⟨⟨0⟩⟩))
  refine (CoherentNerve.underlying_map S _).trans ?_
  refine ((FrFam.simplexMap_homEquiv' _ (stdSimplex.vertex 0)).symm.trans (congrArg
    (fun k => FrFam.simplexMap k (stdSimplex.vertex 0)) (Equiv.apply_symm_apply _ _))).trans ?_
  exact ((Category.id_comp _).symm.trans h.1).trans (Category.id_comp _)

/-- The simplices of the collapse. -/
theorem collapseFoldable_app {X : FrFam.{0} n} (hX : X.card = 1) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{w, 0}.obj (activeSlice X : SSet.{0})).obj m)
    (t : (Δ[1] : SSet.{w}).obj m) :
    (collapseFoldable hX).app m
        ((x, t) : (SSet.uliftFunctor.{w, 0}.obj (activeSlice X : SSet.{0}) ⊗ Δ[1]).obj m) =
      (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).map
        (SSet.overVertex.collapseMap m.unop (SSet.stdSimplex.objEquiv t)).op
        (⟨⟨x.down.1.1, mem_foldable hX x.down⟩⟩ :
          (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).obj (op ⦋m.unop.len + 1⦌)) :=
  rfl

/-- The simplices of the slice of the unions. -/
theorem unionSlice_app_val (P : Piece n) {m : SimplexCategoryᵒᵖ}
    (x : (SSet.uliftFunctor.{w, 0}.obj (activeSlice (FrFam.single.{0} P) : SSet.{0})).obj m) :
    ((unionSlice.{w} P ≫ (unionsOver P).ι).app m x).1 = coneSimplex x.down :=
  rfl

/-- Collapsing onto the vertex and putting the cubes in their union is the cylinder of the slice
of the unions. -/
theorem collapseFoldable_unionMap (P : Piece n) :
    collapseFoldable.{w} (X := FrFam.single.{0} P) rfl ≫ unionMap n =
      (unionSlice P ≫ (unionsOver P).ι) ▷ Δ[1] ≫
        altSliceOver.slimCocone (IsChiralHomology.pieceVertex P) := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨x, t⟩ := z
  refine (congrArg ((unionMap.{w} n).app m) (collapseFoldable_app rfl x t)).trans ?_
  refine (NatTrans.naturality_apply (unionMap.{w} n) _ _).trans ?_
  refine Eq.trans ?_ (altSliceOver.slimCocone_app (IsChiralHomology.pieceVertex.{w} P)
    ((unionSlice.{w} P ≫ (unionsOver P).ι).app m x) t).symm
  exact congrArg (fun y => (underlying (FrOp.proj.{w} n) : SSet.{w}).map _ y)
    (unionSlice_app_val P x).symm

/-- The collapse ends at the vertex. -/
theorem ι₁_collapseFoldable (P : Piece n) :
    SSet.ι₁ ≫ collapseFoldable.{w} (X := FrFam.single.{0} P) rfl =
      SSet.const (pieceFoldable P) := by
  refine NatTrans.ext (funext fun m => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨x⟩ := z
  refine ULift.ext _ _ (Subtype.ext ?_)
  show (nerve n).map _ x.1.1 = (nerve n).map _ (familyVertex (FrFam.single P))
  conv_rhs => rw [← x.1.2, ← Functor.map_comp_apply, ← op_comp]
  refine congrArg (fun f => (nerve n).map (Quiver.Hom.op f) x.1.1) ?_
  ext i : 3
  refine (if_neg ?_ : (if ((1 : Fin 2) = 0) then i.castSucc else Fin.last _) = Fin.last _)
  decide

/-- The unions of cubes lie over the set with one element. -/
theorem unionEnd_proj : unionEnd.{w} n ≫ FrOp.proj n = SSet.const (NFin.pt 1) := by
  rw [← show unionMap n ≫ (underlying (FrOp.proj.{w} n)).ι = unionEnd n from
    SSet.Subcomplex.lift_ι _ _, Category.assoc, fibre_ι_comp, SSet.comp_const]

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}} {Fl : FrOp.{w} n ⟶ elements q}
  {hb : Fl ≫ elementsBase q = FrOp.proj n}

/-- The end of the transport, in the underlying infinity-category. -/
def transportEnd (Fl : FrOp.{w} n ⟶ elements q) (hb : Fl ≫ elementsBase q = FrOp.proj n) :
    SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⟶ (underlying q : SSet.{w}) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ transport Fl hb) (range_le_fibre q _ _ (by
    rw [Category.assoc, transport_proj, ← Category.assoc]
    exact unionEnd_proj))

/-- The values on the unions of cubes and the ends of the transport are naturally equivalent. -/
theorem areNaturallyEquivalentOver_unionEnd (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : FrOp.{w} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
    (hl : Fl ≫ elementsToTotal q = F) :
    AreNaturallyEquivalentOver q (unionEnd n ≫ F) (SSet.ι₁ ≫ transport Fl hb) := by
  have := hq.isCoCartesianFibration.1
  have : SSet.Quasicategory NFin.{w} :=
    inferInstanceAs (SSet.Quasicategory (CategoryTheory.nerve FinPtd.{w}))
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration q
  have key := IsCoCartesianFibration.areNaturallyEquivalentOver_of_transformations
    hq.isCoCartesianFibration
    (G := foldCylinder n ≫ F) (G' := transport Fl hb)
    ((transport_proj Fl hb).trans
      ((congrArg (foldCylinder n ≫ ·) hF.1.symm).trans (Category.assoc _ _ _).symm))
  rw [← Category.assoc] at key
  refine key (fun v => ?_) (fun v => ?_) ?_
  · obtain ⟨X, Y, f, hf, hv⟩ := exists_isExact_foldCylinder v
    refine (congrArg (IsCoCartesianEdge q) ?_).mpr
      (Canon.isCoCartesianEdge_of_isExact hF X Y f hf)
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hv]
  · rw [Rectification.component_eq]
    exact isCoCartesianEdge_transport Fl hb v unitEdge
  · rw [ι₀_transport, ι₀_foldCylinder, hl]
    exact AreNaturallyEquivalentOver.refl_of_quasicategory q _

/-- On the active cubes over a piece the cylinder of the values on the unions is a colimit
exactly when the cylinder of the ends of the transport is one. -/
theorem isColimitCylinder_unionMap_iff (hq : InfinityCat.IsSymmetricMonoidal q)
    {F : FrOp.{w} n ⟶ V} (hF : IsSymMonFunctor (FrOp.proj n) q F)
    (hl : Fl ≫ elementsToTotal q = F) (P : Piece n) :
    SSet.IsColimitCylinder
        (((unionSlice P ≫ (unionsOver P).ι) ▷ Δ[1]) ≫
          altSliceOver.slimCocone (IsChiralHomology.pieceVertex P) ≫ underlyingMap F hF.1)
        ((underlyingMap F hF.1).app _ (IsChiralHomology.pieceVertex P)) ↔
      SSet.IsColimitCylinder
        (collapseFoldable.{w} (X := FrFam.single.{0} P) rfl ≫ transportEnd Fl hb)
        ((transportEnd Fl hb).app _ (pieceFoldable P)) := by
  have := hq.isCoCartesianFibration.1
  have := quasicategory_underlying hq
  have : SSet.Quasicategory NFin.{w} :=
    inferInstanceAs (SSet.Quasicategory (CategoryTheory.nerve FinPtd.{w}))
  have : SSet.Quasicategory V := SSet.quasicategory_of_innerFibration q
  obtain ⟨h, h₀, h₁, hp, hi⟩ :=
    (areNaturallyEquivalentOver_unionEnd (hb := hb) hq hF hl).exists_invertibleTransformation
  have hconst : h ≫ q = SSet.const (NFin.pt 1) := by
    rw [hp, Category.assoc, hF.1, unionEnd_proj, SSet.comp_const]
  let L : SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⊗ Δ[1] ⟶
      (underlying q : SSet.{w}) :=
    SSet.Subcomplex.lift h (range_le_fibre q _ _ hconst)
  have hL : IsInvertibleTransformation L := fun v =>
    hq.isCoCartesianFibration.isInvertibleEdge_fibre _ (isCoCartesianEdge_of_isEquivalenceEdge
      hq.isCoCartesianFibration.1 ((isInvertibleEdge_iff_isEquivalenceEdge _).1 (hi v)))
  let H : SSet.Homotopy (unionMap n ≫ underlyingMap F hF.1) (transportEnd Fl hb) :=
    SSet.Homotopy.ofCylinder L ((cancel_mono (underlying q).ι).1 h₀)
      ((cancel_mono (underlying q).ι).1 h₁)
  let f := collapseFoldable.{w} (X := FrFam.single.{0} P) rfl
  let H' : SSet.Homotopy (f ≫ unionMap n ≫ underlyingMap F hF.1) (f ≫ transportEnd Fl hb) :=
    SSet.Homotopy.ofCylinder (f ▷ Δ[1] ≫ L)
      (by rw [SSet.ι₀_comp_assoc]; exact congrArg (f ≫ ·) H.h₀)
      (by rw [SSet.ι₁_comp_assoc]; exact congrArg (f ≫ ·) H.h₁)
  have hH' : H'.IsInvertible := (isInvertibleTransformation_iff_isInvertible H').1 fun a =>
    isInvertibleEdge_of_edge_eq (f := SSet.Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const (f.app _ a)) (𝟙 Δ[1]) ≫ L))) (congrArg SSet.yonedaEquiv (by
        show _ = lift _ _ ≫ f ▷ Δ[1] ≫ L
        rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]))
      (hL (f.app _ a))
  have hend : SSet.ι₁ ▷ Δ[1] ≫ H'.h =
      snd _ _ ≫ SSet.yonedaEquiv.symm (H.track (pieceFoldable P)).edge := by
    show SSet.ι₁ ▷ Δ[1] ≫ f ▷ Δ[1] ≫ L = _
    rw [← MonoidalCategory.comp_whiskerRight_assoc, ι₁_collapseFoldable,
      show (H.track (pieceFoldable P)).edge = SSet.yonedaEquiv
        (lift (SSet.const (pieceFoldable P)) (𝟙 Δ[1]) ≫ L) from ?_, Equiv.symm_apply_apply,
      ← Category.assoc]
    · refine congrArg (· ≫ L) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
          CartesianMonoidalCategory.whiskerRight_fst, SSet.comp_const, SSet.comp_const]
      · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
          CartesianMonoidalCategory.whiskerRight_snd, Category.comp_id]
    · refine congrArg (L.app _) (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => ?_))
      · exact (SSet.Edge.id_edge _).trans (congrArg
          (fun g => (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).map g (pieceFoldable P))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
      · fin_cases i <;> rfl
  refine Iff.trans ?_ (SSet.IsColimitCylinder.iff_of_homotopy H' hH' (H.track (pieceFoldable P))
    ((isInvertibleTransformation_iff_isInvertible H).1 hL _) hend)
  rw [← Category.assoc, ← collapseFoldable_unionMap, Category.assoc]
  exact iff_of_eq (congrArg (SSet.IsColimitCylinder _)
    (congrArg ((underlyingMap F hF.1).app _) (unionMap_pieceFoldable P).symm))

end FactorizationHomology.CubeCollage
