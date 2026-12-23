import Canon.CategoryTheory.Bicategory.Monoidal.Spherical
import Canon.Lemmas.Bicategory.Linearisation
import Canon.Lemmas.Bicategory.Presemisimple.ZeroObject
import Canon.Lemmas.CategoryTheory.Bicategory.VecCopiesAdditive

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SphericalSanity

section NumSimpleClasses

variable {B : Type u} [Bicategory.{w, v} B]

/-- The inverse of an equivalence of objects. -/
def equivSymm {a b : B} (e : Bicategory.Equivalence a b) : Bicategory.Equivalence b a :=
  Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm

/-- The composite of two equivalences of objects. -/
def equivTrans {a b c : B} (e : Bicategory.Equivalence a b) (e' : Bicategory.Equivalence b c) :
    Bicategory.Equivalence a c :=
  Bicategory.Equivalence.mkOfAdjointifyCounit
    (e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
      α_ _ _ _) ≪≫ (α_ _ _ _).symm)
    (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom ≪≫
      λ_ e'.hom) ≪≫ e'.counit)

/-- Equivalence of objects, pulled back along any map into `B`, is an equivalence relation. -/
theorem equivalence_nonempty_equivalence {ι : Type*} (F : ι → B) :
    _root_.Equivalence fun X Y : ι => Nonempty (Bicategory.Equivalence (F X) (F Y)) :=
  ⟨fun X => ⟨Bicategory.Equivalence.id (F X)⟩, fun ⟨e⟩ => ⟨equivSymm e⟩,
    fun ⟨e⟩ ⟨e'⟩ => ⟨equivTrans e e'⟩⟩

/-- Degenerate case: if every simple object in the component of `A` is equivalent to `A`, then
`n(A) = 1`. -/
theorem numSimpleClassesInComponent_eq_one (A : {X : B // IsSimple X})
    (h : ∀ Y : {X : B // IsSimple X}, (Quot.mk SameComponent Y : SimpleComponents B) =
      Quot.mk _ A → Nonempty (Bicategory.Equivalence A.1 Y.1)) :
    numSimpleClassesInComponent A = 1 := by
  rw [numSimpleClassesInComponent, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun q q' => ?_⟩, ⟨Quot.mk _ ⟨A, rfl⟩⟩⟩
  induction q using Quot.ind with | mk Y => ?_
  induction q' using Quot.ind with | mk Y' => ?_
  obtain ⟨e⟩ := h Y.1 Y.2
  obtain ⟨e'⟩ := h Y'.1 Y'.2
  exact Quot.sound ⟨equivTrans (equivSymm e) e'⟩

/-- In a finite presemisimple 2-category `n(A) ≥ 1`: the classes in the component of `A`
are finitely many (among finitely many classes of simples) and include that of `A`. -/
theorem one_le_numSimpleClassesInComponent {k : Type*} [Field k]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
    [IsFinitePresemisimple k B] (A : {X : B // IsSimple X}) :
    1 ≤ numSimpleClassesInComponent A := by
  have := IsFinitePresemisimple.finite_equivalenceClasses (k := k) (C := B)
  have : Finite (Quot fun X Y : {Y : {X : B // IsSimple X} //
      (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ A} =>
      Nonempty (Bicategory.Equivalence X.1.1 Y.1.1)) := by
    refine Finite.of_injective (β := Quot fun X Y : {X : B // IsSimple X} =>
      Nonempty (Bicategory.Equivalence X.1 Y.1)) (Quot.map (fun Y => Y.1) fun _ _ r => r) ?_
    intro q q' hq
    induction q using Quot.ind
    induction q' using Quot.ind
    exact Quot.sound
      ((equivalence_nonempty_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact hq))
  have : Nonempty (Quot fun X Y : {Y : {X : B // IsSimple X} //
      (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ A} =>
      Nonempty (Bicategory.Equivalence X.1.1 Y.1.1)) := ⟨Quot.mk _ ⟨A, rfl⟩⟩
  exact Nat.card_pos

/-- If the simple objects `X`, `Y` are inequivalent but joined by a nonzero 1-morphism,
and every simple object of their component is equivalent to one of them, then `n(X) = 2`. -/
theorem numSimpleClassesInComponent_eq_two {X Y : {X : B // IsSimple X}} (f : X.1 ⟶ Y.1)
    (hf : ¬Limits.IsZero f) (hXY : IsEmpty (Bicategory.Equivalence X.1 Y.1))
    (h : ∀ Z : {X : B // IsSimple X}, (Quot.mk SameComponent Z : SimpleComponents B) =
      Quot.mk _ X → Nonempty (Bicategory.Equivalence X.1 Z.1) ∨
        Nonempty (Bicategory.Equivalence Y.1 Z.1)) :
    numSimpleClassesInComponent X = 2 := by
  have hY : (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ X :=
    (Quot.sound ⟨f, hf⟩).symm
  rw [numSimpleClassesInComponent, Nat.card_eq_two_iff]
  refine ⟨Quot.mk _ ⟨X, rfl⟩, Quot.mk _ ⟨Y, hY⟩, fun hq => ?_, ?_⟩
  · obtain ⟨e⟩ := (equivalence_nonempty_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact hq)
    exact hXY.false e
  · ext q
    induction q using Quot.ind with | mk Z => ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    rcases h Z.1 Z.2 with he | he
    · exact Or.inl (Quot.sound (he.map equivSymm))
    · exact Or.inr (Quot.sound (he.map equivSymm))

end NumSimpleClasses

section Components

/-- Two simple objects of the same component have the same `n`. -/
theorem numSimpleClassesInComponent_congr {B : Type u} [Bicategory.{w, v} B]
    {X Y : {X : B // IsSimple X}}
    (h : (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y) :
    numSimpleClassesInComponent X = numSimpleClassesInComponent Y := by
  rw [numSimpleClassesInComponent, numSimpleClassesInComponent, h]

/-- Two inequivalent simple objects in one component. In the linearisation over `ℚ` of
the orbit category of `ℤ/2` (objects the free orbit and the point, 1-morphisms the equivariant
maps, 2-morphisms the scalars between equal 1-morphisms) both objects are simple, there is a
1-morphism from the free orbit to the point which is not zero, and the two objects are not
equivalent, no 1-morphism going back: `n = 2` at each of them. -/
theorem numSimpleClassesInComponent_orbit :
    (∃ f : (⟨OrbitZ2.free⟩ : Linearisation ℚ OrbitZ2) ⟶ ⟨OrbitZ2.point⟩, ¬Limits.IsZero f) ∧
    IsEmpty ((⟨OrbitZ2.free⟩ : Linearisation ℚ OrbitZ2) ≌ ⟨OrbitZ2.point⟩) ∧
    numSimpleClassesInComponent (⟨⟨OrbitZ2.free⟩, OrbitZ2.isSimple _⟩ :
      {X : Linearisation ℚ OrbitZ2 // IsSimple X}) = 2 ∧
    numSimpleClassesInComponent (⟨⟨OrbitZ2.point⟩, OrbitZ2.isSimple _⟩ :
      {X : Linearisation ℚ OrbitZ2 // IsSimple X}) = 2 := by
  let f : (⟨OrbitZ2.free⟩ : Linearisation ℚ OrbitZ2) ⟶ ⟨OrbitZ2.point⟩ := ⟨()⟩
  have h : numSimpleClassesInComponent (⟨⟨OrbitZ2.free⟩, OrbitZ2.isSimple _⟩ :
      {X : Linearisation ℚ OrbitZ2 // IsSimple X}) = 2 :=
    numSimpleClassesInComponent_eq_two (Y := ⟨⟨OrbitZ2.point⟩, OrbitZ2.isSimple _⟩) f
      (Linearisation.not_isZero f) OrbitZ2.isEmpty_equivalence fun Z _ => by
        obtain ⟨⟨_ | _⟩, _⟩ := Z
        · exact Or.inl ⟨Bicategory.Equivalence.id _⟩
        · exact Or.inr ⟨Bicategory.Equivalence.id _⟩
  exact ⟨⟨f, Linearisation.not_isZero f⟩, OrbitZ2.isEmpty_equivalence, h,
    (numSimpleClassesInComponent_congr (Quot.sound ⟨f, Linearisation.not_isZero f⟩)).symm.trans h⟩

/-- In the copies of the 2-category of vector spaces over `ℚ` indexed by `I` and glued
along `r`, `n = 1` at every object: the simple objects of the component of `i` are the objects
related to `i`, and they are equivalent to `i`. -/
theorem numSimpleClassesInComponent_vecCopies {I : Type} (r : Setoid I) (i : VecCopies ℚ r) :
    numSimpleClassesInComponent
      (⟨i, VecCopies.isSimple i⟩ : {X : VecCopies ℚ r // IsSimple X}) = 1 :=
  numSimpleClassesInComponent_eq_one _ fun Y hY => by
    have e : _root_.Equivalence fun X Y : {X : VecCopies ℚ r // IsSimple X} =>
        r X.1.as Y.1.as :=
      ⟨fun _ => r.refl _, fun h => r.symm h, fun h h' => r.trans h h'⟩
    exact ⟨VecCopies.equivalenceOfRel (r.symm (e.eqvGen_iff.1
      ((Quot.eqvGen_exact hY).mono fun _ _ h => VecCopies.exists_not_isZero_iff.1 h)))⟩

/-- Two distinct simple objects in two components. Two copies of the 2-category of
vector spaces over `ℚ` that are not glued have two classes of simple objects, every 1-morphism
from one copy to the other is zero, and `n = 1` at each: the simple objects of the other
component are not counted. -/
theorem numSimpleClassesInComponent_vecCopies_bot :
    Nat.card (Quot fun X Y : {X : VecCopies ℚ (⊥ : Setoid Bool) // IsSimple X} =>
      Nonempty (X.1 ≌ Y.1)) = 2 ∧
    (∀ V : (⟨false⟩ : VecCopies ℚ (⊥ : Setoid Bool)) ⟶ ⟨true⟩, Limits.IsZero V) ∧
    numSimpleClassesInComponent (⟨⟨false⟩, VecCopies.isSimple _⟩ :
      {X : VecCopies ℚ (⊥ : Setoid Bool) // IsSimple X}) = 1 ∧
    numSimpleClassesInComponent (⟨⟨true⟩, VecCopies.isSimple _⟩ :
      {X : VecCopies ℚ (⊥ : Setoid Bool) // IsSimple X}) = 1 := by
  refine ⟨?_, fun V => ?_, numSimpleClassesInComponent_vecCopies _ _,
    numSimpleClassesInComponent_vecCopies _ _⟩
  · have e : _root_.Quotient (⊥ : Setoid Bool) ≃ Bool :=
      { toFun := _root_.Quotient.lift id fun a b h =>
          (congrFun (congrFun Setoid.bot_def a) b).mp h
        invFun := _root_.Quotient.mk _
        left_inv := by rintro ⟨a⟩; rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr VecCopies.simpleClassEquiv, Nat.card_congr e, Nat.card_eq_fintype_card,
      Fintype.card_bool]
  · by_contra hV
    exact Bool.false_ne_true ((congrFun (congrFun Setoid.bot_def false) true).mp
      (VecCopies.exists_not_isZero_iff.1 ⟨V, hV⟩))

/-- Two distinct simple objects that are equivalent. In two glued copies of the
2-category of vector spaces over `ℚ` the two objects are equivalent, and `n = 1`: `n` counts
the simple objects of the component up to equivalence. -/
theorem numSimpleClassesInComponent_vecCopies_top :
    (⟨false⟩ : VecCopies ℚ (⊤ : Setoid Bool)) ≠ ⟨true⟩ ∧
    Nonempty ((⟨false⟩ : VecCopies ℚ (⊤ : Setoid Bool)) ≌ ⟨true⟩) ∧
    numSimpleClassesInComponent (⟨⟨false⟩, VecCopies.isSimple _⟩ :
      {X : VecCopies ℚ (⊤ : Setoid Bool) // IsSimple X}) = 1 :=
  ⟨fun h => Bool.false_ne_true (congrArg VecCopies.as h),
    ⟨VecCopies.equivalenceOfRel ((congrFun (congrFun Setoid.top_def false) true).mpr trivial)⟩,
    numSimpleClassesInComponent_vecCopies _ _⟩

end Components

end CategoryTheory.Bicategory.SphericalSanity
