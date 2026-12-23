/-
Cobordisms of linked balls have one class exactly if they are isotopic.
-/
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.Associativity
import Canon.Lemmas.AdditionalLemmas.LinkedBalls.Proofs.UnitLaws
import Canon.Lemmas.FurtherNotions.LinkedBalls.FramedCylinders
import Canon.Lemmas.FurtherNotions.LinkedBalls.RelativeBoundary

/-!
# The morphisms of the category of linked balls

The category of linked balls is given by generators and relations, and so is that of linked balls
with framed links.  The morphisms are the cobordisms up to isotopy: every morphism is the class of a
cobordism (`FurtherNotions.LinkedBalls.exists_homMk_eq`) and two cobordisms have one class exactly if an
isotopy carries one to the other.

## Main results

* `AdditionalLemmas.LinkedBalls.map_toPath_eq_iff`, `AdditionalLemmas.LinkedBalls.map_toPath_comp_eq_iff`:
  equal classes are isotopic cobordisms, and composition of classes is gluing, with and without
  framings.
* `AdditionalLemmas.LinkedBalls.framed_map_toPath_eq_iff`,
  `AdditionalLemmas.LinkedBalls.framed_map_toPath_comp_eq_iff`: the same for framed cobordisms.
* `AdditionalLemmas.LinkedBalls.homMk_eq_iff`, `AdditionalLemmas.LinkedBalls.homMk_comp_homMk_eq_iff`: the
  same for cobordisms without framings.
* `AdditionalLemmas.LinkedBalls.homMk_eq_iff_exists_isRegionDiffeomorph`: equal classes are cobordisms
  that a diffeomorphism of regions relative to both spheres identifies.
-/

open scoped Manifold ContDiff
open CategoryTheory FoamCat FurtherNotions.LinkedBalls

noncomputable section

namespace AdditionalLemmas.LinkedBalls

section Classes

variable {V : Type 1} [Quiver V] {ball : V → BallLink} {framed : Bool}
  {N : ∀ A : V, Set (TangentBundle (𝓡∂ 4) (ball A).space)}
  {cob : ∀ {A B : V}, (A ⟶ B) → BallCobordism (ball A) (ball B) framed}

variable (cob) in
/-- The arrows from `A` to `B` up to isotopy. -/
def IsotopyClass (A B : V) : Type _ :=
  Quot fun a b : A ⟶ B => (cob a).Equivalent (cob b)

/-- Isotopy classes are equal exactly for isotopic cobordisms. -/
theorem isotopyClass_eq_iff {A B : V} {a b : A ⟶ B} :
    (Quot.mk _ a : IsotopyClass cob A B) = Quot.mk _ b ↔ (cob a).Equivalent (cob b) :=
  ⟨fun h => Quotient.exact (s := ⟨fun a b : A ⟶ B => (cob a).Equivalent (cob b),
    fun a => Equivalent.refl (cob a) false, Equivalent.symm, Equivalent.trans⟩) h,
    fun h => Quot.sound h⟩

variable (hV : IsQuiverOfCobordisms N cob)
include hV

/-- Composition with an arrow, on isotopy classes. -/
def compClass {A B C : V} (b : B ⟶ C) : IsotopyClass cob A B → IsotopyClass cob A C :=
  Quot.lift (fun a => Quot.mk _ (hV.exists_isComposite a b).choose) fun a a' h =>
    isotopyClass_eq_iff.2 (equivalent_of_isComposite h (Equivalent.refl (cob b) false)
      (hV.exists_isComposite a b).choose_spec (hV.exists_isComposite a' b).choose_spec)

/-- The isotopy classes of the arrows from `A`, as a functor on the category of linked balls. -/
def classFunctor (A : V) : Quotient (BallRel cob) ⥤ Type _ :=
  CategoryTheory.Quotient.lift (BallRel cob) (Paths.lift
    { obj := fun B : V => IsotopyClass cob A B
      map := fun {_ _} b => ↾compClass hV b })
    fun B C p q r => by
      cases r with
      | isotopic h =>
        ext ⟨k⟩
        exact isotopyClass_eq_iff.2 (equivalent_of_isComposite (Equivalent.refl (cob k) false)
          (Equivalent.of_rel h) (hV.exists_isComposite k _).choose_spec
          (hV.exists_isComposite k _).choose_spec)
      | composite h =>
        ext ⟨k⟩
        exact isotopyClass_eq_iff.2 (equivalent_of_isComposite_isComposite
          (hV.exists_isComposite k _).choose_spec (hV.exists_isComposite _ _).choose_spec h
          (hV.exists_isComposite k _).choose_spec)
      | cylinder h =>
        ext ⟨k⟩
        exact isotopyClass_eq_iff.2
          (equivalent_of_isComposite_cylinder h (hV.exists_isComposite k _).choose_spec)

/-- **Classes are isotopy classes.**  Two cobordisms of linked balls, with or without framings, have
one class exactly if an isotopy of the outer ball that fixes its sphere carries one to the other. -/
theorem map_toPath_eq_iff {A B : V} {a b : A ⟶ B} :
    (Quotient.functor (BallRel cob)).map a.toPath = (Quotient.functor (BallRel cob)).map b.toPath ↔
      (cob a).Equivalent (cob b) := by
  refine ⟨fun h => ?_, hV.map_toPath_eq_of_equivalent⟩
  obtain ⟨c, hc⟩ := hV.exists_isCylinder A
  have e := ConcreteCategory.congr_hom (congrArg (classFunctor hV A).map h) (Quot.mk _ c)
  exact Equivalent.trans (Equivalent.symm (equivalent_of_cylinder_isComposite hc
    (hV.exists_isComposite c a).choose_spec)) (Equivalent.trans (isotopyClass_eq_iff.1 e)
      (equivalent_of_cylinder_isComposite hc (hV.exists_isComposite c b).choose_spec))

/-- **Composition of classes** is gluing, with or without framings: the product of two classes is
that of a cobordism exactly if the cobordism is isotopic to a composite. -/
theorem map_toPath_comp_eq_iff {A B C : V} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C} :
    (Quotient.functor (BallRel cob)).map a.toPath ≫ (Quotient.functor (BallRel cob)).map b.toPath =
        (Quotient.functor (BallRel cob)).map c.toPath ↔
      ∃ k : A ⟶ C, (cob k).IsComposite (cob a) (cob b) ∧ (cob k).Equivalent (cob c) := by
  refine ⟨fun e => ?_, fun ⟨k, hk, e⟩ =>
    (map_toPath_comp_eq_of_isComposite hk).trans ((map_toPath_eq_iff hV).2 e)⟩
  obtain ⟨k, hk⟩ := hV.exists_isComposite a b
  exact ⟨k, hk, (map_toPath_eq_iff hV).1 ((map_toPath_comp_eq_of_isComposite hk).symm.trans e)⟩

end Classes

variable {X Y Z : BallLink}

/-- The linked balls with a framing of the link and their framed cobordisms. -/
theorem isQuiverOfCobordisms_framedBallLink :
    IsQuiverOfCobordisms (fun A : FramedBallLink => A.1.2)
      fun {A B : FramedBallLink} (f : A ⟶ B) => f.1 where
  inner_eq f := f.2.1
  outer_eq f := f.2.2
  exists_eq f h h' := ⟨⟨f, h, h'⟩, rfl⟩
  exists_isComposite f g :=
    let ⟨c, hc⟩ := exists_isComposite_of_outer_eq (f.2.2.trans g.2.1.symm)
    ⟨⟨c, hc.framings_eq.1.trans f.2.1, hc.framings_eq.2.2.trans g.2.2⟩, hc⟩
  exists_isCylinder A :=
    let ⟨c, h, h', hc⟩ := exists_framed_isCylinder A.2
    ⟨⟨c, h, h'⟩, hc⟩

/-- **Classes of framed cobordisms.**  In the category of linked balls with framed links two framed
cobordisms, with one framing of each link, have one class exactly if an isotopy of the outer ball
that fixes its sphere carries one to the other, with its framing. -/
theorem framed_map_toPath_eq_iff {A B : FramedBallLink} {f g : A ⟶ B} :
    (Quotient.functor _ : _ ⥤ BallCat true).map f.toPath =
        (Quotient.functor _ : _ ⥤ BallCat true).map g.toPath ↔ f.1.Equivalent g.1 :=
  map_toPath_eq_iff isQuiverOfCobordisms_framedBallLink

/-- Two framed cobordisms with one framing of each link have the same class in the category of
linked balls with framed links exactly if they are equivalent. -/
theorem heq_homMk_iff {f g : BallCobordism X Y true} (hi : f.inner = g.inner)
    (ho : f.outer = g.outer) : HEq (BallCat.homMk f) (BallCat.homMk g) ↔ f.Equivalent g := by
  have key : ∀ {N : Set (TangentBundle (𝓡∂ 4) X.space)} {N' : Set (TangentBundle (𝓡∂ 4) Y.space)}
      (hN : X.IsFraming N) (hN' : Y.IsFraming N') (h : g.inner = N) (h' : g.outer = N'),
      HEq ((Quotient.functor _ : _ ⥤ BallCat true).map (@Quiver.Hom.toPath FramedBallLink _
        ⟨⟨X, N⟩, hN⟩ ⟨⟨Y, N'⟩, hN'⟩ ⟨g, h, h'⟩)) (BallCat.homMk g) := by
    rintro _ _ hN hN' rfl rfl
    exact HEq.rfl
  have h := key f.isFraming'.1 f.isFraming'.2.1 hi.symm ho.symm
  exact ⟨fun e => framed_map_toPath_eq_iff.1 (eq_of_heq (e.trans h.symm)), fun e =>
    (heq_of_eq (framed_map_toPath_eq_iff.2 e)).trans h⟩

/-- **Composition of framed classes** is gluing: the product of the classes of two framed cobordisms
is that of a third exactly if this is isotopic to a composite. -/
theorem framed_map_toPath_comp_eq_iff {A B C : FramedBallLink} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} :
    (Quotient.functor _ : _ ⥤ BallCat true).map f.toPath ≫
          (Quotient.functor _ : _ ⥤ BallCat true).map g.toPath =
        (Quotient.functor _ : _ ⥤ BallCat true).map h.toPath ↔
      ∃ k : A ⟶ C, k.1.IsComposite f.1 g.1 ∧ k.1.Equivalent h.1 :=
  map_toPath_comp_eq_iff isQuiverOfCobordisms_framedBallLink

/-- **Classes are isotopy classes.**  Two cobordisms of linked balls have one class exactly if an
isotopy of the outer ball that fixes its sphere carries one to the other. -/
theorem homMk_eq_iff {f g : BallCobordism X Y} :
    BallCat.homMk f = BallCat.homMk g ↔ f.Equivalent g :=
  map_toPath_eq_iff isQuiverOfCobordisms_ballLink

/-- **Classes relative to both spheres.**  Two cobordisms of linked balls have one class exactly if
a diffeomorphism of their regions that is the identity on both spheres carries one oriented surface
to the other. -/
theorem homMk_eq_iff_exists_isRegionDiffeomorph {f g : BallCobordism X Y} :
    BallCat.homMk f = BallCat.homMk g ↔ ∃ D, IsRegionDiffeomorph f g D :=
  homMk_eq_iff.trans (equivalent_iff_exists_isRegionDiffeomorph.trans (by simp))

/-- **Composition of classes** is gluing: the product of two classes is that of a cobordism exactly
if the cobordism is isotopic to a composite. -/
theorem homMk_comp_homMk_eq_iff {f : BallCobordism X Y} {g : BallCobordism Y Z}
    {h : BallCobordism X Z} : BallCat.homMk f ≫ BallCat.homMk g = BallCat.homMk h ↔
      ∃ k : BallCobordism X Z, BallCobordism.IsComposite k f g ∧ k.Equivalent h :=
  map_toPath_comp_eq_iff isQuiverOfCobordisms_ballLink

end AdditionalLemmas.LinkedBalls

end
