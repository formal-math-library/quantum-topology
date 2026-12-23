/-
Tests for the representable geometric structures.
-/
import Canon.Geometry.Manifold.Bordism.Local.Basic
import Canon.Lemmas.Manifold.StructuredPlane

/-!
# Tests for the representable geometric structures

The geometric structure represented by an object `X` of `FEmb_d`
(`StructuredManifoldSite.representableStructure`) is the presheaf of the morphisms into `X`, as a
presheaf of discrete simplicial sets.

* Its simplices of every degree over `Y` are the morphisms `Y ⟶ X`, its simplicial operators are
  identities (so the two faces of an edge agree), it is restricted along `Z ⟶ Y` by composition
  before, and a morphism `X ⟶ X'` acts by composition after.  In simplicial degree `0` it is the
  Yoneda embedding of Mathlib.
* The Yoneda lemma (`bijective_app_app_id`): the maps from it to a geometric structure `Z` are the
  vertices of `Z` over `X`, by the image of the identity of `X`.
* The plane over the point: the identity and the exchange of the two coordinates are two different
  vertices of its representable structure over itself, and the restriction along the exchange
  exchanges them.
* The empty geometric structure is represented by no object, and the one-point geometric structure
  is not represented by the plane over the point.
-/

namespace StructuredManifoldSite

namespace BasicSanity

open CategoryTheory Opposite Simplicial
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {S : StructuredManifoldSite} {d : ℕ}

/-- The simplices of every degree of the structure represented by `X`, over `Y`, are the morphisms
from `Y` to `X`. -/
theorem representableStructure_obj_obj_obj (X Y : S.FEmb d) (n : SimplexCategoryᵒᵖ) :
    (((representableStructure S d).obj X).obj (op Y)).obj n = (Y ⟶ X) :=
  rfl

/-- The simplicial operators of a representable structure are identities: it is a presheaf of
discrete simplicial sets. -/
theorem representableStructure_obj_obj_map (X Y : S.FEmb d) {n n' : SimplexCategoryᵒᵖ}
    (f : n ⟶ n') (g : Y ⟶ X) :
    (((representableStructure S d).obj X).obj (op Y)).map f g = g :=
  rfl

/-- The two faces of an edge of a representable structure agree. -/
theorem representableStructure_δ_zero_eq_δ_one (X Y : S.FEmb d)
    (x : (((representableStructure S d).obj X).obj (op Y)).obj (op ⦋1⦌)) :
    (((representableStructure S d).obj X).obj (op Y)).map (SimplexCategory.δ 0).op x =
      (((representableStructure S d).obj X).obj (op Y)).map (SimplexCategory.δ 1).op x :=
  rfl

/-- A representable structure is restricted along a morphism by composition before. -/
theorem representableStructure_obj_map_app (X : S.FEmb d) {Y Z : S.FEmb d} (φ : Z ⟶ Y)
    (n : SimplexCategoryᵒᵖ) (g : Y ⟶ X) :
    (((representableStructure S d).obj X).map φ.op).app n g = φ ≫ g :=
  rfl

/-- A morphism `X ⟶ X'` acts on the represented structures by composition after. -/
theorem representableStructure_map_app_app {X X' : S.FEmb d} (ψ : X ⟶ X') (Y : S.FEmb d)
    (n : SimplexCategoryᵒᵖ) (g : Y ⟶ X) :
    (((representableStructure S d).map ψ).app (op Y)).app n g = g ≫ ψ :=
  rfl

/-- In simplicial degree `0`, the representable structures are given by the Yoneda embedding. -/
theorem representableStructure_comp_evaluation :
    representableStructure S d ⋙ (Functor.whiskeringRight _ _ _).obj
      ((evaluation SimplexCategoryᵒᵖ Type).obj (op ⦋0⦌)) = yoneda :=
  rfl

/-- A map from a representable structure is determined by the image of the identity. -/
theorem representableStructure_hom_ext {X : S.FEmb d} {Z : S.GeometricStructure d}
    (α β : (representableStructure S d).obj X ⟶ Z)
    (h : (α.app (op X)).app (op ⦋0⦌) (𝟙 X) = (β.app (op X)).app (op ⦋0⦌) (𝟙 X)) : α = β := by
  have key : ∀ (γ : (representableStructure S d).obj X ⟶ Z) (Y : S.FEmb d)
      (n : SimplexCategoryᵒᵖ) (g : Y ⟶ X),
      (γ.app (op Y)).app n g = ((Z.map g.op).app n)
        ((Z.obj (op X)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
          ((γ.app (op X)).app (op ⦋0⦌) (𝟙 X))) := by
    intro γ Y n g
    have h1 : (((representableStructure S d).obj X).map g.op ≫ γ.app (op Y)).app n =
        (γ.app (op X) ≫ Z.map g.op).app n := by rw [γ.naturality g.op]
    have h2 : (((representableStructure S d).obj X).obj (op X)).map
          (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ (γ.app (op X)).app n =
        (γ.app (op X)).app (op ⦋0⦌) ≫ (Z.obj (op X)).map
          (SimplexCategory.const n.unop ⦋0⦌ 0).op :=
      (γ.app (op X)).naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op
    have h1' := ConcreteCategory.congr_hom h1 (𝟙 X)
    have h2' := ConcreteCategory.congr_hom h2 (𝟙 X)
    have e : (((representableStructure S d).obj X).map g.op).app n (𝟙 X) = g :=
      Category.comp_id g
    change (γ.app (op Y)).app n ((((representableStructure S d).obj X).map g.op).app n (𝟙 X)) =
      (Z.map g.op).app n ((γ.app (op X)).app n (𝟙 X)) at h1'
    rw [e] at h1'
    rw [h1']
    exact congrArg _ h2'
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun g => ?_))
  exact (key α Y.unop n g).trans ((congrArg _ (congrArg _ h)).trans (key β Y.unop n g).symm)

/-- The map from the structure represented by `X` to a geometric structure `Z` given by a vertex
`z` of `Z` over `X`: a morphism `g : Y ⟶ X` goes to the restriction of `z` along `g`, degenerated
to the degree at hand. -/
def homOfVertex {X : S.FEmb d} (Z : S.GeometricStructure d) (z : (Z.obj (op X)).obj (op ⦋0⦌)) :
    (representableStructure S d).obj X ⟶ Z where
  app Y :=
    { app := fun n => TypeCat.ofHom fun g : Y.unop ⟶ X =>
        (Z.map g.op).app n ((Z.obj (op X)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op z)
      naturality := fun n n' f => by
        ext g
        have h2 : (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ f =
            (SimplexCategory.const n'.unop ⦋0⦌ 0).op :=
          congrArg Quiver.Hom.op
            (SimplexCategory.eq_const_to_zero (f.unop ≫ SimplexCategory.const n.unop ⦋0⦌ 0))
        refine (congrArg ((Z.map g.op).app n') ?_).trans
          (ConcreteCategory.congr_hom ((Z.map g.op).naturality f)
            ((Z.obj (op X)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op z))
        rw [← h2]
        exact ConcreteCategory.congr_hom ((Z.obj (op X)).map_comp _ f) z }
  naturality := fun Y Y' φ => by
    ext n g
    exact ConcreteCategory.congr_hom (congrArg (fun t => t.app n) (Z.map_comp g.op φ))
      ((Z.obj (op X)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op z)

/-- The map given by a vertex `z` over `X` sends the identity of `X` to `z`. -/
theorem homOfVertex_app_app_id {X : S.FEmb d} (Z : S.GeometricStructure d)
    (z : (Z.obj (op X)).obj (op ⦋0⦌)) :
    ((homOfVertex Z z).app (op X)).app (op ⦋0⦌) (𝟙 X) = z := by
  have h1 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := (SimplexCategory.eq_const_to_zero _).symm
  change (Z.map (𝟙 (op X))).app (op ⦋0⦌)
    ((Z.obj (op X)).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op z) = z
  rw [h1]
  simp

/-- The Yoneda lemma for the representable structures: the maps from the structure represented by
`X` to a geometric structure `Z` are the vertices of `Z` over `X`, by the image of the identity. -/
theorem bijective_app_app_id (X : S.FEmb d) (Z : S.GeometricStructure d) :
    Function.Bijective fun α : (representableStructure S d).obj X ⟶ Z =>
      (α.app (op X)).app (op ⦋0⦌) (𝟙 X) :=
  ⟨fun α β h => representableStructure_hom_ext α β h,
    fun z => ⟨homOfVertex Z z, homOfVertex_app_app_id Z z⟩⟩

/-- The exchange of the two coordinates of the plane over the point is not the identity. -/
theorem planeSwap_ne_id : planeSwap ≠ 𝟙 planeOverPoint := fun h => by
  have h1 : planeSwapHom (planePoint 0 1) = planePoint 0 1 :=
    congrArg (fun φ : planeOverPoint ⟶ planeOverPoint =>
      manSite.reduction.map φ.hom.hom.left (planePoint 0 1)) h
  have h2 := congrArg (planeCoord 0) h1
  rw [planeCoord_planeSwapHom, Equiv.swap_apply_left, planeCoord_planePoint_one,
    planeCoord_planePoint_zero] at h2
  exact one_ne_zero h2

/-- The structure represented by the plane over the point has two different vertices over the
plane over the point: the identity and the exchange of the coordinates. -/
theorem exists_ne_representableStructure_planeOverPoint :
    ∃ a b : (((representableStructure manSite 2).obj planeOverPoint).obj
      (op planeOverPoint)).obj (op ⦋0⦌), a ≠ b :=
  ⟨planeSwap, 𝟙 planeOverPoint, planeSwap_ne_id⟩

/-- The exchange of the two coordinates of the plane over the point is an involution. -/
theorem planeSwap_comp_planeSwap : planeSwap ≫ planeSwap = 𝟙 planeOverPoint := by
  apply InducedWideCategory.Hom.ext
  apply ObjectProperty.hom_ext
  apply Arrow.hom_ext
  · exact planeSwapHom_comp_self
  · exact isTerminalPoint.hom_ext _ _

/-- A restriction in the structure represented by the plane over the point: restricted along the
exchange of the coordinates, the vertex given by the exchange is the vertex given by the
identity. -/
theorem representableStructure_map_planeSwap_app_planeSwap :
    (((representableStructure manSite 2).obj planeOverPoint).map planeSwap.op).app (op ⦋0⦌)
      planeSwap = 𝟙 planeOverPoint :=
  planeSwap_comp_planeSwap

/-- The empty geometric structure. -/
def emptyStructure (S : StructuredManifoldSite) (d : ℕ) : S.GeometricStructure d :=
  (Functor.const _).obj ((Functor.const _).obj PEmpty)

/-- The empty geometric structure is not representable: a representable structure has a vertex,
the identity. -/
theorem not_nonempty_iso_emptyStructure (X : S.FEmb d) :
    ¬ Nonempty ((representableStructure S d).obj X ≅ emptyStructure S d) := fun ⟨e⟩ =>
  PEmpty.elim ((e.hom.app (op X)).app (op ⦋0⦌) (𝟙 X))

/-- The one-point geometric structure. -/
def pointStructure (S : StructuredManifoldSite) (d : ℕ) : S.GeometricStructure d :=
  (Functor.const _).obj ((Functor.const _).obj PUnit)

/-- The plane over the point does not represent the one-point geometric structure: the structure
that it represents has two different vertices over the plane. -/
theorem not_nonempty_iso_pointStructure :
    ¬ Nonempty ((representableStructure manSite 2).obj planeOverPoint ≅ pointStructure manSite 2) :=
  fun ⟨e⟩ => by
    have h0 : (e.hom.app (op planeOverPoint)).app (op ⦋0⦌) ≫
        (e.inv.app (op planeOverPoint)).app (op ⦋0⦌) = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, e.hom_inv_id]
      rfl
    have h : ∀ g : planeOverPoint ⟶ planeOverPoint,
        (e.inv.app (op planeOverPoint)).app (op ⦋0⦌)
          ((e.hom.app (op planeOverPoint)).app (op ⦋0⦌) g) = g :=
      fun g => ConcreteCategory.congr_hom h0 g
    exact planeSwap_ne_id ((h planeSwap).symm.trans ((congrArg _ (Subsingleton.elim (α := PUnit)
      _ _)).trans (h (𝟙 planeOverPoint))))

end BasicSanity

end StructuredManifoldSite
