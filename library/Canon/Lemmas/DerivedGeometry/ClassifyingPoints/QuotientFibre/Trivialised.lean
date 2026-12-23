import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Translation
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Elements

/-!
# Trivialised points of a quotient prestack

Let `G = Spec H` act on a functor `F`.  A trivialised point of `[F/G]` is a point with a map of
its trivial torsor to the trivial torsor of a point of `G`.  The trivialised points fibre over
the points of `[F/G]`, with the universal point over `R ⊗ H` as a left adjoint of the projection,
and contain the points of `F` reflectively: a point `x` with the trivialisation `m` and the point
`s` of `G` goes to `(s⁻¹ m) • x`.  So `F` is the fibre of `[F/G]` over the trivial torsor.

## Main definitions

* `DerivedGeometry.ActedFunctor.projection`, `DerivedGeometry.ActedFunctor.atlas`: the maps of
  `[F/G]` to `pt/G` and of `F` to `[F/G]`.
* `DerivedGeometry.ActedFunctor.Trivialised`: the trivialised points.
* `DerivedGeometry.ActedFunctor.trivialise`, `DerivedGeometry.ActedFunctor.trivialiseAdjunction`:
  the universal trivialisation.
* `DerivedGeometry.ActedFunctor.untwist`, `DerivedGeometry.ActedFunctor.untwistAdjunction`: the
  reflection onto the points of `F`.
-/

universe u

open CategoryTheory Limits

noncomputable section

namespace DerivedGeometry.ActedFunctor

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (A : ActedFunctor (affineGroupFunctor k H))

/-- The map to the point is equivariant. -/
def toPoint : A.Hom (ActedFunctor.point (affineGroupFunctor k H)) where
  toNatTrans := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
  equivariant _ _ _ := rfl

/-- The projection of the quotient prestack to the classifying prestack. -/
def projection :
    (ClassicalPrestack.quotient A).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory :=
  ClassicalPrestack.quotientMap A.toPoint

/-- The points of the functor, as points of the quotient prestack. -/
def atlasFunctor : A.space.Elements ⥤ A.QuotientPoint where
  obj y := ⟨y.1, y.2⟩
  map f := ⟨f.1, 1, by rw [map_one]; exact f.2⟩
  map_id _ := rfl
  map_comp f g := QuotientPoint.Hom.ext rfl
    (show (1 : (affineGroupFunctor k H).obj _) = 1 * (affineGroupFunctor k H).map _ 1 by
      rw [map_one, one_mul])

/-- The atlas of the quotient prestack. -/
def atlas :
    (ClassicalPrestack.ofFunctor A.space).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient A).toBasedCategory where
  toFunctor := A.atlasFunctor
  w := rfl

/-- The trivial torsor of a point. -/
abbrev torsorFunctor : A.QuotientPoint ⥤ TrivialTorsors k H where
  obj a := Translation.torsor a.base
  map f := ⟨f.base, f.elem, rfl⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The projection is the trivial torsor of a point. -/
theorem projection_toFunctor : A.projection.toFunctor = A.torsorFunctor := rfl

/-- The trivialised points of the quotient prestack. -/
abbrev Trivialised : Type (u + 1) :=
  Comma A.torsorFunctor (Translation.forgetPoint k H)

/-- The universal trivialisation of a point. -/
abbrev universalTriple (t : A.QuotientPoint) : A.Trivialised where
  left := t
  right := Translation.universalObj k H (A.torsorFunctor.obj t)
  hom := Translation.unitHom (A.torsorFunctor.obj t)

/-- A map out of a universal trivialisation is a map of the points. -/
def universalTripleEquiv (t : A.QuotientPoint) (d : A.Trivialised) :
    (A.universalTriple t ⟶ d) ≃ (t ⟶ d.left) where
  toFun φ := φ.left
  invFun f :=
    { left := f
      right := (Translation.homEquiv _ _).symm (A.torsorFunctor.map f ≫ d.hom)
      w := ((Translation.homEquiv _ _).apply_symm_apply _).symm }
  left_inv φ := CommaMorphism.ext rfl ((Equiv.symm_apply_eq _).2 φ.w)
  right_inv _ := rfl

/-- The universal trivialisation, as a functor. -/
def trivialise : A.QuotientPoint ⥤ A.Trivialised :=
  Adjunction.leftAdjointOfEquiv (G := Comma.fst A.torsorFunctor (Translation.forgetPoint k H))
    A.universalTripleEquiv fun _ _ _ _ _ => rfl

/-- The universal trivialisation is left adjoint to the projection. -/
def trivialiseAdjunction : A.trivialise ⊣ Comma.fst _ _ :=
  Adjunction.adjunctionOfEquivLeft (G := Comma.fst A.torsorFunctor (Translation.forgetPoint k H))
    A.universalTripleEquiv fun _ _ _ _ _ => rfl

/-- The universal trivialisation keeps the points. -/
theorem trivialise_fst :
    A.trivialise ⋙ Comma.fst A.torsorFunctor (Translation.forgetPoint k H) =
      𝟭 A.QuotientPoint :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ f => heq_of_eq (Category.comp_id f)

/-- The point of the functor of a trivialised point. -/
def untwistPoint (d : A.Trivialised) : A.space.obj d.right.base :=
  let m : (affineGroupFunctor k H).obj d.right.base := d.hom.elem
  A.act _ ((Translation.groupPoint d.right)⁻¹ * m) (A.space.map d.hom.base d.left.point)

/-- Maps of trivialised points carry their points of the functor. -/
theorem map_untwistPoint {d d' : A.Trivialised} (φ : d ⟶ d') :
    A.space.map φ.right.base (A.untwistPoint d) = A.untwistPoint d' := by
  have hw := φ.w
  have hb : φ.left.base ≫ d'.hom.base = d.hom.base ≫ φ.right.base :=
    congrArg (fun q => QuotientPoint.Hom.base q) hw
  have he : (d'.hom.elem : (affineGroupFunctor k H).obj d'.right.base) *
      (affineGroupFunctor k H).map d'.hom.base φ.left.elem =
      φ.right.elem * (affineGroupFunctor k H).map φ.right.base d.hom.elem :=
    congrArg (fun q => QuotientPoint.Hom.elem q) hw
  rw [untwistPoint, untwistPoint, A.natural, ← φ.left.act_map, A.natural,
    ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← hb]
  refine Eq.trans ?_ (congrFun (map_mul (A.act d'.right.base) _ _) _)
  refine congrArg (fun g => A.act d'.right.base g _) ?_
  rw [map_mul, map_inv, ← Translation.act_groupPoint φ.right, mul_inv_rev, mul_assoc, mul_assoc,
    he, inv_mul_cancel_left]

/-- The reflection of the trivialised points onto the points of the functor. -/
def untwist : A.Trivialised ⥤ A.space.Elements where
  obj d := ⟨d.right.base, A.untwistPoint d⟩
  map φ := CategoryOfElements.homMk _ _ φ.right.base (A.map_untwistPoint φ)
  map_id _ := CategoryOfElements.ext _ _ _ rfl
  map_comp _ _ := CategoryOfElements.ext _ _ _ rfl

/-- The unit point over the algebra of a point of the functor. -/
def unitPoint : A.space.Elements ⥤ Translation k H where
  obj y := ⟨y.1, (1 : (affineGroupFunctor k H).obj y.1)⟩
  map f := Translation.homOfBase f.1
  map_id _ := Translation.hom_ext CategoryOfElements.id_val
  map_comp _ _ := Translation.hom_ext CategoryOfElements.comp_val

/-- A point of the functor, trivialised by the unit. -/
def constantTriple : A.space.Elements ⥤ A.Trivialised where
  obj y :=
    { left := A.atlasFunctor.obj y
      right := A.unitPoint.obj y
      hom := 𝟙 (Translation.torsor y.1 : TrivialTorsors k H) }
  map {y y'} f :=
    { left := A.atlasFunctor.map f
      right := A.unitPoint.map f
      w := QuotientPoint.Hom.ext
        ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)
        (show (1 : (affineGroupFunctor k H).obj y'.1) *
            (affineGroupFunctor k H).map (𝟙 y'.1) (1 : (affineGroupFunctor k H).obj y'.1) =
          (1 * ((affineGroupFunctor k H).map f.1 1)⁻¹) * (affineGroupFunctor k H).map f.1 1 by
          simp) }
  map_id y := CommaMorphism.ext (A.atlasFunctor.map_id y) (A.unitPoint.map_id y)
  map_comp f g := CommaMorphism.ext (A.atlasFunctor.map_comp f g) (A.unitPoint.map_comp f g)

/-- The reflection fixes the points of the functor. -/
theorem untwistPoint_constantTriple (y : A.space.Elements) :
    A.untwistPoint (A.constantTriple.obj y) = y.2 := by
  change A.act y.1 ((1 : (affineGroupFunctor k H).obj y.1)⁻¹ * 1) (A.space.map (𝟙 y.1) y.2) = y.2
  rw [inv_one, mul_one, map_one, Functor.map_id_apply]
  rfl

/-- A map to a trivialised point of the functor is known from its map of algebras. -/
theorem hom_constantTriple_ext {d : A.Trivialised} {y : A.space.Elements}
    {φ ψ : d ⟶ A.constantTriple.obj y} (h : φ.right.base = ψ.right.base) : φ = ψ := by
  have hr : φ.right = ψ.right := Translation.hom_ext h
  have hl : A.torsorFunctor.map φ.left = A.torsorFunctor.map ψ.left :=
    (Category.comp_id _).symm.trans ((φ.w.trans (by rw [hr])).trans
      (ψ.w.symm.trans (Category.comp_id _)))
  have hb : φ.left.base = ψ.left.base := congrArg (fun q : A.torsorFunctor.obj d.left ⟶ A.torsorFunctor.obj (A.constantTriple.obj y).left =>
      QuotientPoint.Hom.base q) hl
  exact CommaMorphism.ext (QuotientPoint.Hom.ext hb
    (congrArg (fun q : A.torsorFunctor.obj d.left ⟶ A.torsorFunctor.obj (A.constantTriple.obj y).left =>
      QuotientPoint.Hom.elem q) hl)) hr

/-- A trivialised point maps to that of its point of the functor, over the same algebra. -/
def untwistUnit (d : A.Trivialised) : d ⟶ A.constantTriple.obj (A.untwist.obj d) where
  left :=
    { base := d.hom.base
      elem := (Translation.groupPoint d.right)⁻¹ *
        (show (affineGroupFunctor k H).obj d.right.base from d.hom.elem)
      act_map := rfl }
  right := Translation.homOfBase (𝟙 _)
  w := by
    refine (Category.comp_id _).trans (QuotientPoint.Hom.ext (Category.comp_id d.hom.base).symm ?_)
    change (Translation.groupPoint d.right)⁻¹ * (show (affineGroupFunctor k H).obj d.right.base
        from d.hom.elem) =
      (1 * ((affineGroupFunctor k H).map (𝟙 d.right.base) (Translation.groupPoint d.right))⁻¹) *
        (affineGroupFunctor k H).map (𝟙 d.right.base) d.hom.elem
    rw [one_mul, CategoryTheory.Functor.map_id]
    rfl

/-- The reflection is left adjoint to trivialising the points of the functor by the unit. -/
def untwistAdjunction : A.untwist ⊣ A.constantTriple :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun d y =>
        { toFun := fun f => A.untwistUnit d ≫ A.constantTriple.map f
          invFun := fun φ => CategoryOfElements.homMk _ _ φ.right.base
            ((A.map_untwistPoint φ).trans (A.untwistPoint_constantTriple y))
          left_inv := fun _ => CategoryOfElements.ext _ _ _ (Category.id_comp _)
          right_inv := fun _ => A.hom_constantTriple_ext (Category.id_comp _) }
      homEquiv_naturality_left_symm := fun _ _ => CategoryOfElements.ext _ _ _ rfl
      homEquiv_naturality_right := fun _ _ => A.hom_constantTriple_ext
        (Category.assoc _ _ _).symm }

/-- Maps of points of a functor are equal when their maps of algebras are, also between equal
points. -/
theorem elements_map_heq {a a' b b' : A.space.Elements} (h : a = a') (h' : b = b') (g : a ⟶ b)
    (g' : a' ⟶ b') (hg : HEq g.1 g'.1) : HEq g g' := by
  subst h h'
  exact heq_of_eq (CategoryOfElements.ext _ _ _ (eq_of_heq hg))

/-- The reflection is a retraction on points. -/
theorem untwist_obj_constantTriple (y : A.space.Elements) :
    A.untwist.obj (A.constantTriple.obj y) = y :=
  congrArg (fun p => (⟨y.1, p⟩ : A.space.Elements)) (A.untwistPoint_constantTriple y)

/-- The reflection is a retraction. -/
theorem constantTriple_untwist : A.constantTriple ⋙ A.untwist = 𝟭 A.space.Elements :=
  CategoryTheory.Functor.hext A.untwist_obj_constantTriple fun y y' _ =>
    A.elements_map_heq (A.untwist_obj_constantTriple y) (A.untwist_obj_constantTriple y') _ _
      HEq.rfl

end DerivedGeometry.ActedFunctor
