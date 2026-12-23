/-
The classes of 1-morphisms of the morphisms of a homotopy category.
-/
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.Device.Part

/-!
# The classes of 1-morphisms of the morphisms of a homotopy category

A morphism of the homotopy category of a complete 3-fold Segal space has a class of 1-morphisms. It
does not change when the morphism is composed with isomorphisms, it is natural in the space, and
its ends are the classes of the two objects.

* `FusionFieldTheory.Dualizable.edgeClassOf`: the class of a morphism of a homotopy category, with
  `edgeClassOf_comp_left`, `edgeClassOf_comp_right`, `edgeClassOf_map`, `edgeClassOf_id` and
  `endVertex_edgeClassOf`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink

namespace FusionFieldTheory.Dualizable

/-- The index of the first cells with second index `0`, as a functor of the first. -/
def columnIndex : Prod.sectL SimplexCategory ⦋0⦌ ⋙ cellIndexFunctor 1 3 ≅
    Prod.sectL SimplexCategory (zeroIndex 2) ⋙ consFunctor 2 :=
  NatIso.ofComponents (fun _ => Pi.isoMk fun i => match i with
      | ⟨0, _⟩ => Iso.refl _
      | ⟨1, _⟩ => Iso.refl _
      | ⟨2, _⟩ => Iso.refl _)
    fun f => hom_three_ext ((Category.comp_id f).trans (Category.id_comp f).symm)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)

variable {X Y : NUpleSimplicialSpace.{0} 3}

/-- The edges of the levels in the first direction, read as 1-morphisms. -/
noncomputable def edgeLevelMap (X : NUpleSimplicialSpace.{0} 3) :
    X.zeroSlice _⦋1⦌ ⟶ X.obj (op edgeIndex) :=
  X.map (columnIndex.hom.app ⦋1⦌).op

/-- The class of 1-morphisms of a morphism of the homotopy category. -/
noncomputable def edgeClassOf (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) : SSet.π₀ (X.obj (op edgeIndex)) :=
  SSet.mapπ₀ (edgeLevelMap X) (arrowClass hX f)

/-- Composing with an isomorphism on the left keeps the class. -/
theorem edgeClassOf_comp_left (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) [IsIso f] (g : hoCat.mk y ⟶ hoCat.mk z) :
    edgeClassOf hX (f ≫ g) = edgeClassOf hX g :=
  congrArg (SSet.mapπ₀ (edgeLevelMap X)) (arrowClass_comp_left hX f g)

/-- Composing with an isomorphism on the right keeps the class. -/
theorem edgeClassOf_comp_right (hX : IsCompleteNFoldSegal X) {x y z : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) (g : hoCat.mk y ⟶ hoCat.mk z) [IsIso g] :
    edgeClassOf hX (f ≫ g) = edgeClassOf hX f :=
  congrArg (SSet.mapπ₀ (edgeLevelMap X)) (arrowClass_comp_right hX f g)

/-- The class of an image is the image of the class. -/
theorem edgeClassOf_map (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (F : X ⟶ Y)
    {x y : X.Obj} (f : hoCat.mk x ⟶ hoCat.mk y) :
    edgeClassOf hY ((hoCat.map F).map f) =
      SSet.mapπ₀ (F.app (op edgeIndex)) (edgeClassOf hX f) := by
  refine (congrArg (SSet.mapπ₀ (edgeLevelMap Y)) (arrowClass_map hX hY F f)).trans ?_
  obtain ⟨e, he⟩ := SSet.π₀.mk_surjective (arrowClass hX f)
  rw [edgeClassOf, ← he]
  refine ((congrArg _ (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _)).trans (Eq.trans ?_
    ((congrArg _ (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _)).symm)
  exact (congrArg SSet.π₀.mk (congrArg (fun θ => θ.app (op ⦋0⦌) e)
    (F.naturality (columnIndex.hom.app ⦋1⦌).op)).symm)

/-- An object read in any index with all entries `⦋0⦌` is the object. -/
theorem map_toZero_objZero (x : X.Obj) {K : Fin 3 → SimplexCategory}
    (u : K ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2)) :
    (X.map u.op).app (op ⦋0⦌) (X.objZero x) = (X.map (toZero K).op).app (op ⦋0⦌) x := by
  rw [objZero, ← NatTrans.comp_app_apply, ← Functor.map_comp, ← op_comp,
    hom_zeroIndex_ext (u ≫ toZero ((consFunctor 2).obj (⦋0⦌, zeroIndex 2))) (toZero K)]

/-- The class of an identity is that of the identity 1-morphism. -/
theorem edgeClassOf_id (hX : IsCompleteNFoldSegal X) (x : X.Obj) :
    edgeClassOf hX (𝟙 (hoCat.mk x)) =
      SSet.mapπ₀ (X.map (toZero edgeIndex).op) (SSet.π₀.mk x) := by
  refine ((congrArg (SSet.mapπ₀ (edgeLevelMap X)) (arrowClass_id hX x)).trans
    (SSet.mapπ₀_mk _ _)).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
  refine congrArg SSet.π₀.mk ?_
  let σ : (consFunctor 2).obj (⦋1⦌, zeroIndex 2) ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) :=
    (Prod.sectL SimplexCategory (zeroIndex 2) ⋙ consFunctor 2).map (SimplexCategory.σ 0)
  exact ((congrArg (fun θ => θ.app (op ⦋0⦌) (X.objZero x))
    (X.map_comp σ.op (columnIndex.hom.app ⦋1⦌).op)).symm).trans
      (map_toZero_objZero x (columnIndex.hom.app ⦋1⦌ ≫ σ))

/-- The ends of the class of a morphism are the classes of its objects. -/
theorem endVertex_edgeClassOf (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    (f : hoCat.mk x ⟶ hoCat.mk y) (i : Fin 2) :
    SSet.mapπ₀ (X.map (endVertex i).op) (edgeClassOf hX f) = SSet.π₀.mk (![x, y] i) := by
  obtain ⟨e, he⟩ := SSet.π₀.mk_surjective (arrowClass hX f)
  have h := ((SSet.mapπ₀_mk _ _).symm.trans (congrArg _ he)).trans (arrowClass_end hX f i)
  refine (congrArg (fun c => SSet.mapπ₀ (X.map (endVertex i).op) (SSet.mapπ₀ (edgeLevelMap X) c))
    he.symm).trans (((congrArg _ (SSet.mapπ₀_mk _ _)).trans (SSet.mapπ₀_mk _ _)).trans ?_)
  let u : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋0⦌, zeroIndex 2) := fun j => match j with
    | ⟨0, _⟩ => 𝟙 _
    | ⟨1, _⟩ => 𝟙 _
    | ⟨2, _⟩ => 𝟙 _
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (X.map u.op)) h).trans ?_)
  · refine Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm
    refine congrArg SSet.π₀.mk ?_
    let c : (consFunctor 2).obj (⦋0⦌, zeroIndex 2) ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) :=
      (Prod.sectL SimplexCategory (zeroIndex 2) ⋙ consFunctor 2).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
    refine ((congrArg (fun θ => θ.app (op ⦋0⦌) e)
      (X.map_comp (columnIndex.hom.app ⦋1⦌).op (endVertex i).op)).symm).trans
      (Eq.trans ?_ (congrArg (fun θ => θ.app (op ⦋0⦌) e) (X.map_comp c.op u.op)))
    refine congrArg (fun θ : zeroIndex 3 ⟶ (consFunctor 2).obj (⦋1⦌, zeroIndex 2) =>
      (X.map θ.op).app (op ⦋0⦌) e) ?_
    exact hom_three_ext ((Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).trans
        (Category.id_comp _).symm)
      (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _)
  · refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ((map_toZero_objZero _ u).trans ?_))
    rw [hom_zeroIndex_ext (toZero (zeroIndex 3)) (𝟙 _), op_id, X.map_id]
    rfl

end FusionFieldTheory.Dualizable
