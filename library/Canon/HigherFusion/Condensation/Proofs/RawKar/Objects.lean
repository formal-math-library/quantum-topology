import Canon.HigherFusion.Condensation.Proofs.RawKar.Points
import Canon.HigherFusion.Condensation.Proofs.RawKar.Restriction
import Canon.Lemmas.HigherFusion.Condensation.ChainObjects

/-!
# Restricting functors by their objects at the vertices

A natural family of points in a functor of shapes, one at each vertex of the first index, gives
each functor out of the shapes an object at each vertex.  The functors whose objects lie in given
path components form a base change of all functors, along which restriction is natural.

## Main definitions

* `HigherFusion.Condensation.vertexObjects α`: the objects at the vertices.
* `HigherFusion.Condensation.restrictObjects α S`: the functors with these objects in `S`.

## Main results

* `HigherFusion.Condensation.isIso_app_of_range_eq`
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- The point of the unit. -/
noncomputable def unitPoint : (𝟙_ (NUpleSimplicialSpace.{u} n)).Obj :=
  objMap (toUnit (representable.{u} (zeroIndex n))) (representableGenerator (zeroIndex n))

variable {A B : (Fin (n + 1) → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} (n + 1)}

/-- The objects of functors out of the shapes at the points that `α` marks, as families over the
vertices of the first index. -/
noncomputable def vertexObjects (α : vertexPoints.{u} n ⟶ A)
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    mapsFrom A X ⟶ firstPower n (coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) X) :=
  mapsFromPrecomp α X ≫ verticesPower X

/-- Objects at the vertices after restriction are those at the images of the points. -/
theorem mapsFromPrecomp_vertexObjects (α : vertexPoints.{u} n ⟶ A) (β : A ⟶ B)
    (X : NUpleSimplicialSpace.{u} (n + 1)) :
    mapsFromPrecomp β X ≫ vertexObjects α X = vertexObjects (α ≫ β) X := by
  ext K : 2
  change coherentNat.precomp (β.app K.unop) X ≫ coherentNat.precomp (α.app K.unop) X ≫ _ =
    coherentNat.precomp (α.app K.unop ≫ β.app K.unop) X ≫ _
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (coherentNat.precomp_comp _ _ _).symm)

/-- The components of objects of `X` in `S`, among those of transformations out of the unit. -/
def unitComponents {X : NUpleSimplicialSpace.{u} (n + 1)}
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) :
    Set (SSet.π₀ (coherentNat (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) X)) :=
  SSet.mapπ₀ (coherentNat.evalAt (op (zeroIndex (n + 1))) unitPoint) ⁻¹' S

/-- The object of a functor at the vertex `v` is its value at the point that marks `v`. -/
theorem π₀_vertexObjects_mem_iff (α : vertexPoints.{u} n ⟶ A)
    {X : NUpleSimplicialSpace.{u} (n + 1)} (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1))))))
    {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ} (φ : ((mapsFrom A X).obj K) _⦋0⦌)
    (v : Fin ((K.unop 0).len + 1)) :
    SSet.π₀.mk ((((vertexObjects α X).app K).app (op ⦋0⦌) φ) v) ∈ unitComponents S ↔
      SSet.π₀.mk ((coherentNat.evalAt (op (zeroIndex (n + 1)))
        (objMap (α.app K.unop) (ULift.up v))).app (op ⦋0⦌) φ) ∈ S := by
  have h : objMap (pointsInclusion (𝟙_ (NUpleSimplicialSpace.{u} (n + 1))) K.unop v ≫
      (inv (pointsUnit.{u} n)).app K.unop ≫ α.app K.unop) unitPoint =
      objMap (α.app K.unop) (ULift.up v) := by
    have e : (inv (pointsUnit.{u} n)).app K.unop = (λ_ ((vertexPoints.{u} n).obj K.unop)).hom := by
      rw [NatIso.isIso_inv_app]
      exact IsIso.inv_eq_of_hom_inv_id ((λ_ _).inv_hom_id)
    rw [e, leftUnitor_hom, pointsInclusion, lift_snd_assoc]
    exact congrArg (objMap (α.app K.unop)) (objMap_constantAt _ _)
  change SSet.mapπ₀ _ (SSet.π₀.mk _) ∈ S ↔ _
  rw [SSet.mapπ₀_mk, ← h]
  change SSet.π₀.mk ((coherentNat.precomp (α.app K.unop) X ≫
      coherentNat.precomp ((inv (pointsUnit.{u} n)).app K.unop) X ≫
        coherentNat.precomp (pointsInclusion _ K.unop v) X ≫
          coherentNat.evalAt _ unitPoint).app (op ⦋0⦌) φ) ∈ S ↔ _
  refine Iff.of_eq (congrArg
    (fun t : coherentNat (A.obj K.unop) X ⟶ X.obj (op (zeroIndex (n + 1))) =>
    SSet.π₀.mk (t.app (op ⦋0⦌) φ) ∈ S) ?_)
  exact (congrArg (coherentNat.precomp (α.app K.unop) X ≫ ·)
      (congrArg (coherentNat.precomp ((inv (pointsUnit.{u} n)).app K.unop) X ≫ ·)
        (coherentNat.precomp_evalAt _ _ _))).trans
    ((congrArg (coherentNat.precomp (α.app K.unop) X ≫ ·)
      (coherentNat.precomp_evalAt _ _ _)).trans (coherentNat.precomp_evalAt _ _ _))

/-- The functors out of the shapes whose objects at the marked points lie in `S`. -/
noncomputable abbrev restrictObjects (α : vertexPoints.{u} n ⟶ A)
    {X : NUpleSimplicialSpace.{u} (n + 1)} (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) :
    NUpleSimplicialSpace.{u} (n + 1) :=
  restrictPoints (vertexObjects α X) (unitComponents S)

variable {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- Restriction along a map of marked shapes, on functors with objects in `S`. -/
noncomputable abbrev restrictObjectsMap {α : vertexPoints.{u} n ⟶ A}
    {α' : vertexPoints.{u} n ⟶ B} (β : A ⟶ B) (h : α ≫ β = α')
    (S : Set (SSet.π₀ (X.obj (op (zeroIndex (n + 1)))))) :
    restrictObjects α' S ⟶ restrictObjects α S :=
  restrictPointsMap _ (mapsFromPrecomp β X) (h ▸ mapsFromPrecomp_vertexObjects α β X)

variable {Y : NUpleSimplicialSpace.{u} (n + 1)} {Z : SSet.{u}} {u : X ⟶ firstPower n Z}
  (S : Set (SSet.π₀ Z))

/-- A map all whose points have their values in `S` lifts to the restriction. -/
theorem exists_restrictPointsLift (g : Y ⟶ X)
    (hg : ∀ (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (y : (Y.obj K) _⦋0⦌)
      (v : Fin ((K.unop 0).len + 1)),
      SSet.π₀.mk (((g ≫ u).app K).app (op ⦋0⦌) y v) ∈ S) :
    ∃ g' : Y ⟶ restrictPoints u S, g' ≫ restrictPointsι u S = g := by
  have mem : ∀ (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ) (y : (Y.obj K).obj L)
      (v : Fin ((K.unop 0).len + 1)),
      ((g ≫ u).app K).app L y v ∈ (componentsSubcomplex Z S).obj L := fun K L y v i => by
    have e := congrFun (NatTrans.naturality_apply ((g ≫ u).app K)
      (SimplexCategory.const ⦋0⦌ L.unop i).op y) v
    exact (congrArg (fun t => SSet.π₀.mk t ∈ S) e).mp (hg K _ v)
  let q : Y ⟶ firstPower n (componentsSubcomplex Z S : SSet.{u}) :=
    { app := fun K =>
        { app := fun L => ↾fun y v => ⟨_, mem K L y v⟩
          naturality := fun L L' θ => by
            refine ConcreteCategory.hom_ext _ _ fun y => funext fun v => Subtype.ext ?_
            exact congrFun (NatTrans.naturality_apply ((g ≫ u).app K) θ y) v }
      naturality := fun K K' φ => by
        ext L y
        funext v
        refine Subtype.ext ?_
        exact congrFun (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((g ≫ u).naturality φ) L) y) v }
  exact ⟨pullback.lift g q (by ext K L y; rfl), pullback.lift_fst _ _ _⟩

/-- A map into a level of the restriction that the inclusion makes injective, with image all
simplices whose values have their vertices in `S`, is bijective. -/
theorem isIso_app_of_range_eq {W : SSet.{u}} {K : (Fin (n + 1) → SimplexCategory)ᵒᵖ}
    (h : W ⟶ (restrictPoints u S).obj K)
    (hinj : ∀ L, Function.Injective ((h ≫ (restrictPointsι u S).app K).app L))
    (hsurj : ∀ L (x : (X.obj K).obj L),
      (∀ v, (u.app K).app L x v ∈ (componentsSubcomplex Z S).obj L) →
        ∃ w, (h ≫ (restrictPointsι u S).app K).app L w = x) :
    IsIso h := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro L
  have sq := (Types.isPullback_iff _ _ _ _).1
    (((IsPullback.of_hasPullback u (firstPowerMap (componentsSubcomplex Z S).ι)).app K).app L)
  refine (isIso_iff_bijective _).2 ⟨fun w w' e => hinj L ?_, fun y => ?_⟩
  · exact congrArg (((restrictPointsι u S).app K).app L) e
  · let x := ((restrictPointsι u S).app K).app L y
    obtain ⟨w, hw⟩ := hsurj L x fun v => by
      have e := congrFun (ConcreteCategory.congr_hom sq.1 y) v
      exact (congrArg (fun t => t ∈ (componentsSubcomplex Z S).obj L) e).mpr
        ((((pullback.snd u (firstPowerMap (componentsSubcomplex Z S).ι)).app K).app L y) v).2
    refine ⟨w, sq.2.1 _ _ ⟨hw, funext fun v => Subtype.ext ?_⟩⟩
    have e₁ := congrFun (ConcreteCategory.congr_hom sq.1 y) v
    have e₂ := congrFun (ConcreteCategory.congr_hom sq.1 (h.app L w)) v
    exact e₂.symm.trans ((congrArg (fun t => (u.app K).app L t v) hw).trans e₁)

end HigherFusion.Condensation
