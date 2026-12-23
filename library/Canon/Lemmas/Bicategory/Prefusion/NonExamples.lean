import Canon.Lemmas.Bicategory.GradedWords.CopiesPresemisimple
import Canon.Lemmas.Bicategory.OrderedMonoidSemistrict
import Canon.Lemmas.Bicategory.Presemisimple.ThinZero

/-!
# Semistrict monoidal 2-categories that lack one clause of a prefusion 2-category

Two families of linear 2-categories are studied, which carry semistrict monoidal structures
with all the properties of a prefusion 2-category but one.

* The copies of the 2-category of words indexed by infinitely many labels have infinitely many
  classes of simple objects.
* The 2-category with one object, one 1-morphism and one 2-morphism has a zero object as unit.

## Main results

* `GradedWords.Copies.not_finite_simple`: infinitely many labels give infinitely many classes of
  simple objects.
* `OrderedMonoidGray.punit_isPresemisimple`: the zero 2-category is presemisimple.
-/

universe u v w w'

open CategoryTheory Bicategory Limits

namespace GradedWords.Copies

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]
  {Q : Type w} {R : Type w'}

/-- When the labelling takes infinitely many values there are infinitely many classes of
equivalent simple objects. -/
theorem not_finite_simple {φ : Q → R} (hφ : (Set.range φ).Infinite) :
    ¬Finite (Quot fun X Y : {X : Copies G k φ // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) := by
  intro hfin
  let F : (Quot fun X Y : {X : Copies G k φ // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) → R :=
    Quot.lift (fun X => φ X.1.as) fun X Y ⟨e⟩ => eq_of_equivalence e
  refine hφ ((Set.finite_range F).subset ?_)
  rintro _ ⟨q, rfl⟩
  exact ⟨Quot.mk _ ⟨⟨q⟩, isSimple _⟩, rfl⟩

end GradedWords.Copies

namespace OrderedMonoidGray

variable (k : Type w) [Field k]

/-- The zero groups of 2-morphisms of the 2-category with one object and one 1-morphism. -/
abbrev punitPreadditiveHom (a b : LocallyDiscrete PUnit.{1}) : Preadditive (a ⟶ b) :=
  LocallyDiscrete.preadditiveHom a b

attribute [local instance] punitPreadditiveHom in
/-- The zero vector spaces of 2-morphisms of the 2-category with one object and one
1-morphism. -/
abbrev punitLinearHom (a b : LocallyDiscrete PUnit.{1}) : Linear k (a ⟶ b) :=
  LocallyDiscrete.linearHom k a b

attribute [local instance] punitPreadditiveHom punitLinearHom

/-- The 2-category with one object and one 1-morphism is linear. -/
theorem punit_locallyLinear : LocallyLinear k (LocallyDiscrete PUnit.{1}) :=
  LocallyDiscrete.locallyLinear k

/-- Its category of 1-morphisms is semisimple. -/
theorem punit_isSemisimpleCategory (a b : LocallyDiscrete PUnit.{1}) :
    IsSemisimpleCategory (a ⟶ b) :=
  LocallyDiscrete.isSemisimpleCategory_hom a b ⟨cell le_rfl⟩

/-- Its category of 1-morphisms is finite semisimple: there are no simple 1-morphisms. -/
theorem punit_isFiniteSemisimpleCategory (a b : LocallyDiscrete PUnit.{1}) :
    IsFiniteSemisimpleCategory (a ⟶ b) k :=
  { punit_isSemisimpleCategory a b with
    finiteDimensional_hom := fun f g =>
      haveI : Subsingleton (f ⟶ g) := inferInstance
      Module.Finite.of_finite
    finite_simpleClasses := by
      have : IsEmpty {x : Quotient (isIsomorphicSetoid (a ⟶ b)) // Simple x.out} :=
        ⟨fun x => @Simple.not_isZero _ _ _ _ x.2 (LocallyDiscrete.isZero_hom _)⟩
      infer_instance }

/-- The 2-category with one object and one 1-morphism is presemisimple: its object is the empty
direct sum. -/
theorem punit_isPresemisimple :
    haveI := punit_locallyLinear k
    Presemisimple k (LocallyDiscrete PUnit.{1}) :=
  haveI := punit_locallyLinear k
  haveI hA : IsLocallyAdditive (LocallyDiscrete PUnit.{1}) :=
    { homBiproducts := fun a b => (punit_isSemisimpleCategory a b).toHasFiniteBiproducts
      whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
      add_whiskerRight := LocallyLinear.add_whiskerRight (k := k) }
  Presemisimple.mk_of_isLocallySemisimple
    { toIsLocallyAdditive := hA, isSemisimpleCategory := punit_isSemisimpleCategory }
    (fun {a b} f => .mk (LocallyDiscrete.nonempty_adjunction f (cell le_rfl : b ⟶ a)).some)
    (fun {a b} f => .mk (LocallyDiscrete.nonempty_adjunction (cell le_rfl : b ⟶ a) f).some)
    (fun _ => exists_isDirectSum_of_isZero (LocallyDiscrete.isZero_hom _))
    (fun {X} hX => absurd (LocallyDiscrete.isZeroObject X) hX.1)

/-- Its only object is not simple. -/
theorem punit_not_isSimple (X : LocallyDiscrete PUnit.{1}) : ¬IsSimple X :=
  fun h => h.1 (LocallyDiscrete.isZeroObject X)

/-- Left multiplication in the trivial monoid is monotone. -/
theorem punit_mulLeftMono : MulLeftMono PUnit.{1} :=
  ⟨fun _ _ _ _ => trivial⟩

/-- Right multiplication in the trivial monoid is monotone. -/
theorem punit_mulRightMono : MulRightMono PUnit.{1} :=
  ⟨fun _ _ _ _ => trivial⟩

/-- The semistrict monoidal structure of the 2-category with one object and one 1-morphism. -/
abbrev punitSemistrict : SemistrictMonoidal (LocallyDiscrete PUnit.{1}) :=
  haveI := punit_mulLeftMono
  haveI := punit_mulRightMono
  semistrict PUnit.{1}

/-- The classes of its simple objects are finite in number. -/
theorem punit_finite_simple :
    Finite (Quot fun X Y : {X : LocallyDiscrete PUnit.{1} // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) :=
  haveI : IsEmpty {X : LocallyDiscrete PUnit.{1} // IsSimple X} :=
    ⟨fun X => punit_not_isSimple X.1 X.2⟩
  Finite.of_surjective (Quot.mk _) Quot.mk_surjective

end OrderedMonoidGray
