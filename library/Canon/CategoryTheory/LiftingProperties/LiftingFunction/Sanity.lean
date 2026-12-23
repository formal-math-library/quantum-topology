import Canon.CategoryTheory.LiftingProperties.LiftingFunction

namespace CategoryTheory

open Limits

universe w v u

section LiftingFunction

open SmallObject

variable {C : Type u} [Category.{v} C] {I : Type w} {A B : I → C} (j : ∀ a, A a ⟶ B a)
  {X Y : C} (f : X ⟶ Y) [HasColimitsOfShape (Discrete (FunctorObjIndex j f)) C]

/-- A lifting function for `f` against `J` solves every lifting problem of a member of `J`
against `f`: every `j a` has the left lifting property against `f`. -/
theorem SmallObject.hasLiftingProperty_of_liftingFunction (φ : LiftingFunction j f) (a : I) :
    HasLiftingProperty (j a) f where
  sq_hasLift {t b} sq := ⟨⟨{
    l := Sigma.ι (functorObjTgtFamily j f) ⟨a, t, b, sq.w⟩ ≫ φ.l
    fac_left := by
      simpa [genericLiftingProblem] using
        Sigma.ι (functorObjSrcFamily j f) ⟨a, t, b, sq.w⟩ ≫= φ.fac_left
    fac_right := by
      simpa [genericLiftingProblem] using
        Sigma.ι (functorObjTgtFamily j f) ⟨a, t, b, sq.w⟩ ≫= φ.fac_right }⟩⟩

/-- Conversely, if every member of `J` has the left lifting property against `f`, then `f` has a
lifting function against `J`. -/
theorem SmallObject.nonempty_liftingFunction [∀ a, HasLiftingProperty (j a) f] :
    Nonempty (LiftingFunction j f) :=
  ⟨{ l := Sigma.desc fun x ↦ (CommSq.mk x.w).lift
     fac_left := by dsimp [genericLiftingProblem]; ext x; simp
     fac_right := by dsimp [genericLiftingProblem]; ext x; simp }⟩

end LiftingFunction

section CoherentRlpCat

namespace CoherentRlpCatExample

/-- The single generating arrow `∅ ⟶ *` in `Type`, as a category of arrows over `Discrete Unit`. -/
def J : Discrete Unit ⥤ Arrow (Type) :=
  Discrete.functor fun _ ↦ Arrow.mk (TypeCat.ofHom (fun e : Empty ↦ e.elim) : Empty ⟶ Unit)

/-- The arrow `Bool ⟶ *`. -/
def f : Bool ⟶ Unit := TypeCat.ofHom fun _ ↦ ()

/-- `f` with the chosen lifts that are constantly `true`. -/
def P : J.CoherentRlpCat where
  arrow := Arrow.mk f
  lifts :=
    { lift _ _ := TypeCat.ofHom fun _ ↦ true
      fac_left _ _ := ConcreteCategory.hom_ext _ _ fun e ↦ e.elim
      fac_right _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
      naturality _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl }

/-- The automorphism `(not, id)` of the arrow `f`. -/
def notArrow : Arrow.mk f ⟶ Arrow.mk f :=
  Arrow.homMk (TypeCat.ofHom not) (𝟙 _) (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The morphism of arrows `(not, id) : f ⟶ f` is not a morphism of `J⧄`: it does not carry the
chosen lift `true` to the chosen lift `true`. -/
theorem not_exists_hom_eq_notArrow : ¬ ∃ h : P ⟶ P, h.hom = notArrow := by
  rintro ⟨h, e⟩
  have hc := h.comm ⟨()⟩
    (Arrow.homMk (TypeCat.ofHom fun e : Empty ↦ e.elim) (TypeCat.ofHom fun _ ↦ ())
      (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim))
  rw [e] at hc
  exact Bool.noConfusion (ConcreteCategory.congr_hom hc ())

/-- The identity arrow `* ⟶ *`, with the chosen lift of a square its bottom edge. -/
def idUnit_prep : J.CoherentRlpCat where
  arrow := Arrow.mk (𝟙 (Unit : Type))
  lifts :=
    { lift _ sq := sq.right
      fac_left _ sq := by simpa using sq.w.symm
      fac_right _ _ := Category.comp_id _
      naturality _ _ := Arrow.comp_right _ _ }

/-- The section `true` of `Bool ⟶ *`, as a morphism of arrows `(* ⟶ *) ⟶ (Bool ⟶ *)`. -/
def sectionArrow_prep : idUnit_prep.arrow ⟶ P.arrow :=
  Arrow.homMk (TypeCat.ofHom fun _ ↦ true) (𝟙 _) (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The section `(true, id) : (* ⟶ *) ⟶ (Bool ⟶ *)` is a morphism of `J⧄` for `J = {∅ ⟶ *}`
between two different objects: both chosen lifts are the constant map `true`. It is not an
isomorphism (`homQP_prepWitness_left_not_surjective`).
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.3.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25.
Catalogue: ht-def-the-category-j-perp-of-maps-with-a-chosen-lifting-function-a. -/
def homQP_prepWitness : Functor.CoherentRlpCat.Hom idUnit_prep P where
  hom := sectionArrow_prep
  comm _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- `homQP_prepWitness` is not an isomorphism of arrows: its top edge `* ⟶ Bool` misses
`false`. -/
theorem homQP_prepWitness_left_not_surjective :
    ¬ Function.Surjective (ConcreteCategory.hom homQP_prepWitness.hom.left) := by
  intro h
  obtain ⟨_, e⟩ := h false
  exact Bool.noConfusion e

/-- The square from `∅ ⟶ *` to `Bool ⟶ *` (the only one: empty top edge, identity bottom edge). -/
def sqToP_sep : J.obj ⟨()⟩ ⟶ P.arrow :=
  Arrow.homMk (TypeCat.ofHom fun e : Empty ↦ e.elim) (TypeCat.ofHom fun _ ↦ ())
    (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim)

/-- The endomorphisms of `P = (Bool ⟶ *, chosen lifts constantly true)` in `J⧄`, for
`J = {∅ ⟶ *}`: a morphism of arrows `α : f ⟶ f` underlies a morphism of `J⧄` exactly when its
top edge fixes `true`, the value of the chosen lift. So of the four morphisms of arrows
`f ⟶ f` (the maps `Bool → Bool` over `*`), exactly two lie in `J⧄`.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.3.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25.
Catalogue: ht-def-the-category-j-perp-of-maps-with-a-chosen-lifting-function-a. -/
theorem exists_hom_eq_iff_left_true_sep (α : P.arrow ⟶ P.arrow) :
    (∃ h : Functor.CoherentRlpCat.Hom P P, h.hom = α) ↔
      ConcreteCategory.hom α.left true = true := by
  constructor
  · rintro ⟨h, rfl⟩
    exact (ConcreteCategory.congr_hom (h.comm ⟨()⟩ sqToP_sep) ()).symm
  · intro hα
    exact ⟨⟨α, fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ hα.symm⟩, rfl⟩

/-- The clause `comm` of `Hom` separates: the morphism of arrows `(not, id) : f ⟶ f` is a
well-formed value of the field `hom` at the object `P` of `J⧄`, and yet there is no `Hom P P`
with that underlying morphism, because `not` does not carry the chosen lift `true` to itself.
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.3.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25.
Catalogue: ht-def-the-category-j-perp-of-maps-with-a-chosen-lifting-function-a. -/
theorem notArrow_left_true_and_not_hom_sep :
    ConcreteCategory.hom notArrow.left true = false ∧
      ¬ ∃ h : Functor.CoherentRlpCat.Hom P P, h.hom = notArrow :=
  ⟨rfl, fun hex ↦ Bool.noConfusion ((exists_hom_eq_iff_left_true_sep notArrow).mp hex)⟩

/-- The section `false` of `Bool ⟶ *`, as a morphism of arrows `(* ⟶ *) ⟶ (Bool ⟶ *)`. -/
def falseSectionArrow_sep : idUnit_prep.arrow ⟶ P.arrow :=
  Arrow.homMk (TypeCat.ofHom fun _ ↦ false) (𝟙 _) (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The clause `comm` of `Hom` separates between two different objects as well: the section
`(false, id) : (* ⟶ *) ⟶ (Bool ⟶ *)` is a morphism of arrows, but not a morphism of `J⧄` from
`idUnit_prep` (chosen lift the bottom edge) to `P` (chosen lift `true`), while the section
`(true, id)` is one (`homQP_prepWitness`).
Original citation: Riehl, Categorical Homotopy Theory, Definition 12.6.3.
See more: Riehl, Algebraic model structures, arXiv:0910.2733, Definition 2.25.
Catalogue: ht-def-the-category-j-perp-of-maps-with-a-chosen-lifting-function-a. -/
theorem falseSection_not_hom_sep :
    ¬ ∃ h : Functor.CoherentRlpCat.Hom idUnit_prep P, h.hom = falseSectionArrow_sep := by
  rintro ⟨h, e⟩
  have hc := h.comm ⟨()⟩
    (Arrow.homMk (TypeCat.ofHom fun e : Empty ↦ e.elim) (𝟙 _)
      (ConcreteCategory.hom_ext _ _ fun e ↦ e.elim))
  rw [e] at hc
  exact Bool.noConfusion (ConcreteCategory.congr_hom hc ())

end CoherentRlpCatExample

variable {C : Type u} [Category.{v} C] {D : Type*} [Category D] (J : D ⥤ Arrow C)

/-- Every identity arrow carries a lifting function against any category of arrows `J`: the
chosen lift of a square is its bottom edge. -/
theorem Functor.CoherentRlpCat.exists_arrow_eq_id (X : C) :
    ∃ P : J.CoherentRlpCat, P.arrow = Arrow.mk (𝟙 X) :=
  ⟨{ arrow := Arrow.mk (𝟙 X)
     lifts :=
      { lift _ sq := sq.right
        fac_left _ sq := by simpa using sq.w.symm
        fac_right _ sq := Category.comp_id _
        naturality _ _ := Arrow.comp_right _ _ } }, rfl⟩

/-- The forgetful functor `J⧄ ⥤ Arrow C` is faithful: a morphism of `J⧄` is a morphism of arrows
with a property, not extra data. -/
theorem Functor.CoherentRlpCat.forget_faithful : (CoherentRlpCat.forget (J := J)).Faithful :=
  ⟨fun h ↦ CoherentRlpCat.Hom.ext h⟩

end CoherentRlpCat

section Factorization

variable {C : Type u} [Category.{v} C]

namespace MorphismProperty

namespace FunctorialFactorizationData

variable {W₁ W₂ : MorphismProperty C}

variable (F : FunctorialFactorizationData W₁ W₂)

/-- The left factor followed by the right factor is the original arrow: `Rf ∘ Lf = f`. -/
theorem L_obj_hom_comp_R_obj_hom (f : Arrow C) : (F.L.obj f).hom ≫ (F.R.obj f).hom = f.hom :=
  F.fac_app

/-- The functorial factorization `f = f ≫ 𝟙` with intermediate object the codomain. -/
def codFactorization : FunctorialFactorizationData (⊤ : MorphismProperty C) ⊤ where
  Z := Arrow.rightFunc
  i := Arrow.leftToRight
  p := 𝟙 _
  hi _ := MorphismProperty.top_apply _
  hp _ := MorphismProperty.top_apply _

/-- For the factorization `f = f ≫ 𝟙`, the left factor of `f` is `f` and the right factor is the
identity of its codomain. -/
theorem codFactorization_L_R (f : Arrow C) :
    ((codFactorization (C := C)).L.obj f).hom = f.hom ∧
      ((codFactorization (C := C)).R.obj f).hom = 𝟙 f.right :=
  ⟨rfl, rfl⟩

/-- For the factorization `f = f ≫ 𝟙` of `not : Bool ⟶ Bool` in `Type`, the left factor is
`not` itself, so it sends `true` to `false`. Catches a left factor functor that returns the right
factor (here `𝟙 Bool`, sending `true` to `true`).
Catalogue: ht-not-left-right-factor-functors-l-r-and-intermediate-object-funct. -/
theorem codFactorization_L_obj_not_apply_true :
    id (α := Bool) (ConcreteCategory.hom ((codFactorization (C := Type)).L.obj
      (Arrow.mk (TypeCat.ofHom not : Bool ⟶ Bool))).hom true) = false := by
  decide

end FunctorialFactorizationData

end MorphismProperty

end Factorization

end CategoryTheory
