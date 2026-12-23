import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.StrictNerve
import Canon.Lemmas.HigherFusion.FusionTwo.ZeroResolution

/-!
# Multifusion 2-categories identified with the zero category

A multifusion 2-category whose unit has only zero endomorphisms has only zero 1-morphisms.  So it
has one compatible monoidal equivalence to the zero 2-category, which is thus a terminal object
among the multifusion 2-categories identified with the zero category.

## Main definitions

* `ComplementaryLemmas.ZeroTwoCategory.toZero D`: the strict functor to the zero linear Gray category.
* `ComplementaryLemmas.ZeroTwoCategory.point Y`: the zero 2-category with an identification `Y`.

## Main results

* `ComplementaryLemmas.ZeroTwoCategory.nonempty_isTerminal`: it is a terminal object.
* `ComplementaryLemmas.ZeroTwoCategory.isWeakEquivalence_from_nerve`: so the space is contractible.
-/

universe w

open CategoryTheory Bicategory Limits Simplicial HigherFusion HigherFusion.ZeroModel

noncomputable section

namespace ComplementaryLemmas.ZeroTwoCategory

open LinearGrayCat

variable (k : Type w) [Field k]

theorem heq_functorToZero {A : Type*} [Category* A] {i j i' j' : Fin 1}
    {x y : (grayCat k).hom i j} {x' y' : (grayCat k).hom i' j'} (P : A ⥤ (x ⟶ y))
    (Q : A ⥤ (x' ⟶ y')) : HEq P Q := by
  obtain rfl := Subsingleton.elim i i'
  obtain rfl := Subsingleton.elim j j'
  obtain rfl := eq_obj k x x'
  obtain rfl := eq_obj k y y'
  exact heq_of_eq (CategoryTheory.Functor.ext (fun _ => (subsingleton_hom k _ _).elim _ _)
    fun _ _ _ => (subsingleton_hom₂ k _ _).elim _ _)

theorem heq_homToZero {i j : Fin 1} {x y x' y' : (grayCat k).hom i j} {f g : x ⟶ y}
    {f' g' : x' ⟶ y'} (θ : f ⟶ g) (θ' : f' ⟶ g') : HEq θ θ' := by
  obtain rfl := eq_obj k x x'
  obtain rfl := eq_obj k y y'
  obtain rfl := (subsingleton_hom k _ _).elim f f'
  obtain rfl := (subsingleton_hom k _ _).elim g g'
  exact heq_of_eq ((subsingleton_hom₂ k _ _).elim _ _)

/-- The object of the zero linear Gray category. -/
def star (i j : Fin 1) : (grayCat k).hom i j := (⟨⟨⟨⟩⟩⟩ : LocallyDiscrete (Discrete PUnit.{1}))

/-- The strict functor from a linear Gray category to the zero one. -/
def toZero (D : LinearGrayCat.{w, 0} k (Fin 1)) : D ⟶ grayCat k where
  obj i j _ := star k i j
  fn i j :=
    { map := fun _ _ => (CategoryTheory.Functor.const _).obj (𝟙 (star k i j))
      linear := fun _ _ => ⟨⟨(subsingleton_hom₂ k _ _).elim _ _⟩,
        ⟨fun _ _ => (subsingleton_hom₂ k _ _).elim _ _⟩⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => (subsingleton_hom k _ _).elim _ _
      map_whiskerLeft := fun _ _ _ _ => (subsingleton_hom₂ k _ _).elim _ _
      map_whiskerRight := fun _ _ => (subsingleton_hom₂ k _ _).elim _ _ }
  obj_unit _ := eq_obj k _ _
  obj_tensor _ _ := eq_obj k _ _
  fn_left _ _ _ := heq_functorToZero k _ _
  fn_right _ _ _ := heq_functorToZero k _ _
  fn_interchange _ _ := heq_homToZero k _ _

variable {k} {C : CentralCat.{w, 0} k (Fin 1) (UnitEnd k)} (X : Identification (𝟭 (UnitEnd k)) C)

open MonoidalCategory in
include X in
/-- The 1-morphisms of a 2-category identified with the zero category are zero. -/
theorem isZero_hom_of_identification {x y : C.toGrayCat.hom 0 0} (f : x ⟶ y) : IsZero f := by
  obtain ⟨_, _, _, _⟩ := X.centre_linear
  have h₁ : IsZero (𝟙 (C.toGrayCat.unit 0)) :=
    (X.centre.map_isZero (isZero_hom k (𝟙_ (UnitEnd k)))).of_iso (Functor.Monoidal.εIso X.centre)
  obtain ⟨_, _⟩ := (C.toGrayCat.left x).linear (C.toGrayCat.unit 0) (C.toGrayCat.unit 0)
  have h₂ : IsZero (𝟙 (C.toGrayCat.tensor x (C.toGrayCat.unit 0))) :=
    (C.toGrayCat.left x).map_id (C.toGrayCat.unit 0) ▸
      ((C.toGrayCat.left x).map _ _).map_isZero h₁
  have h {a b : C.toGrayCat.hom 0 0} (e : a = b) (ha : IsZero (𝟙 a)) : IsZero (𝟙 b) := e ▸ ha
  exact (LinearTwoCat.isZero_comp_right f (h (C.toGrayCat.tensor_unit x) h₂)).of_iso
    (Bicategory.leftUnitor f).symm

include X in
/-- The strict functor from such a 2-category to the zero one is an equivalence. -/
theorem isEquivalence_toZero : (Functor.fn (toZero k C.toGrayCat) 0 0).IsEquivalence := by
  refine ⟨fun x y => ?_, fun y => ⟨C.toGrayCat.unit 0, ?_⟩⟩
  · have := X.isMultifusion.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums.homBiproducts x y
    obtain ⟨f, -⟩ : ∃ f : x ⟶ y, IsZero f := ⟨_, isZero_zero (x ⟶ y)⟩
    exact
      { faithful := ⟨fun {f _} _ _ _ => (isZero_hom_of_identification X f).eq_of_src _ _⟩
        full := ⟨fun _ => ⟨0, (subsingleton_hom₂ k _ _).elim _ _⟩⟩
        essSurj := ⟨fun _ => ⟨f, ⟨eqToIso ((subsingleton_hom k _ _).elim _ _)⟩⟩⟩ }
  · obtain rfl := eq_obj k (star k 0 0) y
    exact ⟨.id _⟩

/-- A strict equivalence to a linear Gray category with one 2-morphism is compatible with all
identifications. -/
theorem nonempty_strictHom {X Y : StrictIdentified.{w, 0} (k := k) (𝟭 (UnitEnd k))}
    (Φ : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat)
    (hΦ : (Functor.fn Φ 0 0).IsEquivalence)
    (h : ∀ {i j} {x y : Y.toCentralCat.toGrayCat.hom i j} (f g : x ⟶ y), f = g)
    (h' : ∀ {i j} {x y : Y.toCentralCat.toGrayCat.hom i j} {f g : x ⟶ y} (η θ : f ⟶ g), η = θ) :
    Nonempty (StrictIdentified.Hom X Y) :=
  ⟨{toHom :=
      { functor := Φ
        compat :=
          { iso := fun _ => NatIso.ofComponents (fun _ => eqToIso (h _ _)) fun _ => h' _ _
            isMonoidal := fun _ => ⟨h' _ _, fun _ _ => h' _ _⟩
            halfBraiding := fun _ _ _ _ => h' _ _ } }
    isEquivalence := hΦ
    centreIso := NatIso.ofComponents (fun _ => eqToIso (h _ _)) fun _ => h' _ _
    isMonoidal := ⟨h' _ _, fun _ _ => h' _ _⟩
    square := fun _ => h' _ _}⟩

variable (Y : Identification (𝟭 (UnitEnd k)) (central k))

/-- The zero 2-category, identified with the zero category. -/
abbrev point : IdentifiedMultifusion.{w, 0} (k := k) (𝟭 (UnitEnd k)) := ⟨central k, Y⟩

/-- The zero 2-category is terminal among those identified with the zero category. -/
theorem nonempty_isTerminal : Nonempty (IsTerminal (point Y)) := by
  have h (X : IdentifiedMultifusion.{w, 0} (k := k) (𝟭 (UnitEnd k))) :
      Nonempty (Unique (X ⟶ point Y)) := by
    let e := IdentifiedMultifusion.adjunction.homEquiv X
      (point Y : StrictIdentified.{w, 0} (k := k) (𝟭 (UnitEnd k)))
    obtain ⟨f⟩ := nonempty_strictHom (X := IdentifiedMultifusion.toStrict.obj X) (Y := point Y)
      (toZero k _) (isEquivalence_toZero (IdentifiedMultifusion.toStrict.obj X).identification)
      (subsingleton_hom k _ _).elim (subsingleton_hom₂ k _ _).elim
    exact ⟨⟨⟨e f⟩, fun g => (e.apply_symm_apply g).symm.trans (congrArg e
      (StrictIdentified.Hom.ext' (CentralCat.Hom.ext'
        (Subsingleton.elim (α := _ ⟶ grayCat k) _ _) fun _ _ => heq_homToZero k _ _)
          fun _ => heq_homToZero k _ _))⟩⟩
  exact ⟨IsTerminal.ofUniqueHom (fun X => (h X).some.default) fun X f => (h X).some.uniq f⟩

include Y in
/-- The 2-categories identified with the zero category form a contractible space. -/
theorem isWeakEquivalence_from_nerve : HigherCat.IsWeakEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from
      (nerve (IdentifiedMultifusion.{w, 0} (k := k) (𝟭 (UnitEnd k))))) := by
  obtain ⟨hY⟩ := nonempty_isTerminal Y
  let α : 𝟭 _ ⟶ (CategoryTheory.Functor.const _).obj (point Y) :=
    { app := fun X => hY.from X
      naturality := fun _ _ _ => hY.hom_ext _ _ }
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ (SSet.const (nerveEquiv.symm (point Y)))
    (HigherCat.homotopyClass_nerveMap_eq α).symm
    (congrArg _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))

end ComplementaryLemmas.ZeroTwoCategory
