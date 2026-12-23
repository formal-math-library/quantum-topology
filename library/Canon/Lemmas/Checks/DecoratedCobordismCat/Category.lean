/-
Decorated surfaces and decorated cobordisms form a category.
-/
import Canon.CGP.CobordismClass
import Canon.CGP.CobordismFunctor
import Canon.Lemmas.CGP.EmptyUnion
import Canon.Lemmas.CGP.GluingAssociative
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.Checks.DecoratedCobordismCat.LeftUnit

/-!
# The category of decorated cobordisms

The decorated surfaces are the objects of a category whose morphisms are the diffeomorphism classes
of decorated cobordisms: every two composable decorated cobordisms have a gluing, its class depends
on the classes of the two only, gluing is associative, and the identity cylinders are units on both
sides.  The functors on this category are the pairs of maps of `CGP.IsCobordismFunctor`.

## Main definitions and results

* `Checks.Cob`: the category.
* `Checks.Cob.hom_comp_hom_eq_iff`, `Checks.Cob.hom_eq_id`: its composition is the gluing and its
  identities are the identity cylinders.
* `Checks.Cob.functorEquiv`: its functors are the pairs of maps of `CGP.IsCobordismFunctor`.
-/

open scoped Manifold ContDiff
open CategoryTheory CGP

noncomputable section

namespace Checks

/-- The category of decorated cobordisms: its objects are the decorated surfaces. -/
def Cob (r : ℕ) : Type 1 :=
  DecoratedSurface r

namespace Cob

variable {r : ℕ} [NeZero r] {S T U : DecoratedSurface r}

/-- A decorated surface as an object of the category. -/
def of (S : DecoratedSurface r) : Cob r :=
  S

/-- The class of the gluings of two classes of decorated cobordisms. -/
def comp (f : CobordismClass S T) (g : CobordismClass T U) : CobordismClass S U :=
  Quot.lift₂ (fun M N => CobordismClass.mk (M.exists_isGluing N).choose)
    (fun M N N' h => Quot.sound ((M.exists_isGluing N).choose_spec.isDiffeomorphic_congr
      (.refl M) h (M.exists_isGluing N').choose_spec))
    (fun M M' N h => Quot.sound ((M.exists_isGluing N).choose_spec.isDiffeomorphic_congr
      h (.refl N) (M'.exists_isGluing N).choose_spec)) f g

/-- The class of a gluing is the composite of the classes. -/
theorem comp_mk {M : DecoratedCobordism S T} {N : DecoratedCobordism T U}
    {X : DecoratedCobordism S U} (h : M.IsGluing N X) :
    comp (.mk M) (.mk N) = CobordismClass.mk X :=
  Quot.sound ((M.exists_isGluing N).choose_spec.isDiffeomorphic h)

/-- Two decorated cobordisms have the same class exactly when they are diffeomorphic. -/
theorem mk_eq_mk_iff {M M' : DecoratedCobordism S T} :
    CobordismClass.mk M = CobordismClass.mk M' ↔ M.IsDiffeomorphic M' :=
  Quot.eq.trans (Equivalence.eqvGen_iff
    ⟨DecoratedCobordism.IsDiffeomorphic.refl, fun h => h.symm, fun h h' => h.trans h'⟩)

instance : Category (Cob r) where
  Hom S T := CobordismClass (r := r) S T
  id S := .mk (DecoratedCobordism.exists_isMappingCylinder_refl S).choose
  comp := comp
  id_comp := by
    rintro S T ⟨M⟩
    obtain ⟨X, hX⟩ := (DecoratedCobordism.exists_isMappingCylinder_refl S).choose.exists_isGluing M
    exact (comp_mk hX).trans (Quot.sound (refl_gluing
      (DecoratedCobordism.exists_isMappingCylinder_refl S).choose_spec hX))
  comp_id := by
    rintro S T ⟨M⟩
    obtain ⟨I, hI, h⟩ := DecoratedCobordism.exists_isMappingCylinder_refl_isGluing_right T
    have e : CobordismClass.mk (DecoratedCobordism.exists_isMappingCylinder_refl T).choose =
        .mk I := Quot.sound
      ((DecoratedCobordism.exists_isMappingCylinder_refl T).choose_spec.isDiffeomorphic hI)
    exact (congrArg (comp (.mk M)) e).trans (comp_mk (h S M))
  assoc := by
    rintro S T U V ⟨M⟩ ⟨N⟩ ⟨P⟩
    obtain ⟨X, hX⟩ := M.exists_isGluing N
    obtain ⟨Y, hY⟩ := N.exists_isGluing P
    obtain ⟨Z, hZ⟩ := X.exists_isGluing P
    exact ((congrArg (comp · (.mk P)) (comp_mk hX)).trans (comp_mk hZ)).trans
      ((congrArg (comp (.mk M)) (comp_mk hY)).trans (comp_mk (hX.assoc hY hZ))).symm

/-- The morphism of the category which a decorated cobordism represents. -/
def hom (M : DecoratedCobordism S T) : of S ⟶ of T :=
  CobordismClass.mk M

/-- Every morphism is the class of a decorated cobordism. -/
theorem exists_hom (f : of S ⟶ of T) : ∃ M : DecoratedCobordism S T, hom M = f :=
  Quot.exists_rep f

/-- **The composition of the category is the gluing.** -/
theorem hom_comp_hom_eq_iff {M : DecoratedCobordism S T} {N : DecoratedCobordism T U}
    {X : DecoratedCobordism S U} :
    hom M ≫ hom N = hom X ↔ ∃ X', M.IsGluing N X' ∧ X'.IsDiffeomorphic X := by
  obtain ⟨X', hX'⟩ := M.exists_isGluing N
  constructor
  · exact fun h => ⟨X', hX', mk_eq_mk_iff.1 ((comp_mk hX').symm.trans h)⟩
  · rintro ⟨Y, hY, h⟩
    exact (comp_mk hY).trans (Quot.sound h)

/-- **The identities of the category are the identity cylinders.** -/
theorem hom_eq_id {I : DecoratedCobordism S S}
    (hI : I.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    hom I = 𝟙 (of S) :=
  Quot.sound (hI.isDiffeomorphic (DecoratedCobordism.exists_isMappingCylinder_refl S).choose_spec)

variable {C : Type*} [Category C]

/-- A pair of maps which respects the relations of `CGP.IsCobordismFunctor` gives a functor on the
category of decorated cobordisms. -/
def functor {obj : DecoratedSurface r → C}
    {map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T → (obj S ⟶ obj T)}
    (h : IsCobordismFunctor obj map) : Cob r ⥤ C where
  obj := obj
  map := Quot.lift map h.map_congr
  map_id S := h.map_id S _ (DecoratedCobordism.exists_isMappingCylinder_refl S).choose_spec
  map_comp := by
    rintro S T U ⟨M⟩ ⟨N⟩
    exact h.map_comp M N _ (M.exists_isGluing N).choose_spec

/-- A functor on the category of decorated cobordisms respects the relations. -/
theorem isCobordismFunctor (F : Cob r ⥤ C) :
    IsCobordismFunctor (fun S => F.obj (of S)) (fun M => F.map (hom M)) where
  map_congr _ _ h := congrArg F.map (Quot.sound h)
  map_id S _ hI := (congrArg F.map (hom_eq_id hI)).trans (F.map_id S)
  map_comp M N _ h := (congrArg F.map (comp_mk h).symm).trans (F.map_comp (hom M) (hom N))

/-- **The functors on the category of decorated cobordisms are the pairs of maps of
`CGP.IsCobordismFunctor`.** -/
def functorEquiv : (Cob r ⥤ C) ≃
    {F : (obj : DecoratedSurface r → C) ×
        (∀ S T : DecoratedSurface r, DecoratedCobordism S T → (obj S ⟶ obj T)) //
      IsCobordismFunctor F.1 fun {S T} => F.2 S T} where
  toFun F := ⟨⟨fun S => F.obj (of S), fun _ _ M => F.map (hom M)⟩, isCobordismFunctor F⟩
  invFun F := functor F.2
  left_inv F := Functor.hext (fun _ => rfl) (by
    rintro S T ⟨M⟩
    rfl)
  right_inv _ := rfl

end Cob

end Checks
