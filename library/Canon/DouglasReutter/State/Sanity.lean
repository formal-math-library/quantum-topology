import Canon.DouglasReutter.State
import Canon.Lemmas.Bicategory.GradedWords.CopiesPrefusion
import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.Bicategory.GradedWords.Prefusion
import Canon.Lemmas.Bicategory.GradedWords.TwistedSpherical
import Canon.Lemmas.Bicategory.Prefusion.NonExamples
import Canon.Lemmas.Bicategory.Semistrict.SphericalTrace
import Canon.Lemmas.Bicategory.Semistrict.TraceNondegenerate
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Tests for simplicial skeletons, states and associator state spaces

The tests use the prefusion 2-category of words of graded finite sets
(`GradedWords.semistrict c`, for a bicharacter `c` of a finite group `G`): it has one object,
its 1-morphisms are the words, composed by concatenation, and its simple 1-morphisms are, up
to isomorphism, the lines `GradedWords.line g` of the elements `g` of `G`.  With its pivotal
structure (`GradedWords.pivotal c`) the pairing of the associator state spaces is the trace of
the product of two matrices.  In every prefusion 2-category it is perfect.  In every spherical prefusion 2-category the pairing is the same
when the front 2-spherical trace is used in place of the back one.

The tests of the pairing with values use the words of sets graded by `ℤ/7` and by `ℤ/4` over
the complex numbers, which are proved to be prefusion 2-categories.  For the pivotal structure
twisted by the character `j ↦ i ^ j` of `ℤ/4` a line of odd degree has dimension `-1`, and so
the pairing there is minus the product of the entries.

A second family of tests uses a 2-category with several objects: the copies of the 2-category
of words along a homomorphism `φ` of monoids (`GradedWords.Copies.semistrict φ b`), whose
objects are the elements of a monoid `Q`, multiplied by the tensor product, and in which a
1-morphism between two objects is a word that is zero unless the objects have the same image
under `φ`.  For a finite group `Q` and a finite group of degrees this is a prefusion
2-category.  For `φ` the identity and the trivial group of degrees these are the 2-vector
spaces graded by `Q`: there the objects on the edges of a state multiply along every triangle,
and a simplicial skeleton consists of all the objects and of one line for each pair of objects.
When `φ` is constant all objects are equivalent, and a simplicial skeleton leaves all but one
of them out, with all their 1-morphisms.

The 2-category with one object and one 1-morphism has a zero object only: its simplicial
skeleton is empty and no edge can be labelled in it.
-/

namespace DouglasReutter.StateSanity

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex GradedWords

universe u v

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

section Skeleton

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)

/-- The simplicial skeleton of the 2-category of words: the object, and the lines as the
chosen simple 1-morphisms. -/
def lineSkeleton : Skeleton (semistrict c) where
  obj := Set.univ
  hom _ _ _ := Set.range fun g : G => (line g : Word G k)
  isSimple_of_mem _ := isSimple_deloop _
  simple_of_mem := by
    rintro A X Y f ⟨g, rfl⟩
    exact simple_line g
  mem_obj_of_mem_hom _ := ⟨trivial, trivial, trivial⟩
  existsUnique_obj A _ := ⟨A, ⟨trivial, ⟨Bicategory.Equivalence.id A⟩⟩, fun _ _ => rfl⟩
  existsUnique_hom := by
    intro A X Y f _ _ _ hf
    obtain ⟨g, ⟨e⟩⟩ := exists_line_iso_of_simple (f : Word G k)
    refine ⟨(line g : Word G k), ⟨⟨g, rfl⟩, ⟨e.symm⟩⟩, ?_⟩
    rintro _ ⟨⟨g', rfl⟩, ⟨e'⟩⟩
    rw [eq_of_line_iso_line (e ≪≫ e')]

/-- The 2-category of words has a simplicial skeleton. -/
theorem nonempty_skeleton : Nonempty (Skeleton (semistrict c)) :=
  ⟨lineSkeleton c⟩

/-- Every simplicial skeleton of the 2-category of words contains its object. -/
theorem skeleton_obj_eq_univ (ω : Skeleton (semistrict c)) : ω.obj = Set.univ := by
  ext A
  obtain ⟨X, ⟨hX, -⟩, -⟩ := ω.existsUnique_obj A (isSimple_deloop A)
  exact ⟨fun _ => trivial, fun _ => hX⟩

/-- A simplicial skeleton of the 2-category of words contains exactly one 1-morphism
isomorphic to the line of a given degree. -/
theorem skeleton_existsUnique_iso_line (ω : Skeleton (semistrict c)) (A X Y : Deloop G k)
    (g : G) : ∃! f : Word G k, f ∈ ω.hom A X Y ∧ Nonempty ((line g : Word G k) ≅ f) := by
  have h : ∀ Z : Deloop G k, Z ∈ ω.obj := fun Z => by
    rw [skeleton_obj_eq_univ]
    trivial
  exact ω.existsUnique_hom (A := A) (X := X) (Y := Y) (line g : Word G k) (h A) (h X) (h Y)
    (simple_line g)

/-- The set of all simple words is no simplicial skeleton: it contains two different words
isomorphic to the line of degree `0`. -/
theorem not_exists_skeleton_hom_eq_simple (A X Y : Deloop G k) :
    ¬∃ ω : Skeleton (semistrict c), ω.hom A X Y = {f : Word G k | Simple f} := by
  rintro ⟨ω, hω⟩
  obtain ⟨f, -, hf⟩ := skeleton_existsUnique_iso_line c ω A X Y 0
  have h1 : (line 0 : Word G k) = f :=
    hf _ ⟨hω ▸ simple_line (k := k) (0 : G), ⟨Iso.refl _⟩⟩
  have h2 : (lineAt 0 1 : Word G k) = f :=
    hf _ ⟨hω ▸ simple_of_Ix_eq_singleton (Ix_lineAt 0 1), ⟨(lineAtIso 0 1).symm⟩⟩
  exact lineAt_ne_line (k := k) (0 : G) one_ne_zero (h2.trans h1.symm)

/-- The empty set of 1-morphisms is no simplicial skeleton. -/
theorem not_exists_skeleton_hom_eq_empty (A X Y : Deloop G k) :
    ¬∃ ω : Skeleton (semistrict c), ω.hom A X Y = ∅ := by
  rintro ⟨ω, hω⟩
  obtain ⟨f, ⟨hf, -⟩, -⟩ := skeleton_existsUnique_iso_line c ω A X Y 0
  rw [hω] at hf
  exact hf

/-- A chosen 1-morphism of a simplicial skeleton of the 2-category of words is isomorphic to
a line: the zero word and the sums of two lines are not chosen. -/
theorem exists_line_iso_of_mem_skeleton (ω : Skeleton (semistrict c)) {A X Y : Deloop G k}
    {f : Word G k} (hf : f ∈ ω.hom A X Y) : ∃ g : G, Nonempty ((line g : Word G k) ≅ f) :=
  haveI : Simple f := ω.simple_of_mem hf
  exists_line_iso_of_simple f

/-- The zero word is not chosen by a simplicial skeleton. -/
theorem zero_notMem_skeleton (ω : Skeleton (semistrict c)) (A X Y : Deloop G k) :
    (Word.of [∅] : Word G k) ∉ ω.hom A X Y := fun h =>
  haveI : Simple (Word.of [∅] : Word G k) := ω.simple_of_mem h
  Simple.not_isZero (Word.of [∅] : Word G k) isZero_empty

end Skeleton

section State

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (c : Bichar G k)
  {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The state of the 2-category of words with the line of degree `φ t` on every triangle
`t`. -/
def lineState (φ : K.OrdTriangle → G) : State (semistrict c) K where
  obj _ := MonoidalSingleObj.star _
  hom t := (line (φ t) : Word G k)
  isSimple_obj _ := isSimple_deloop _
  simple_hom t := simple_line (φ t)

/-- The states of the lines take their values in the simplicial skeleton of the lines. -/
theorem lineState_isIn (φ : K.OrdTriangle → G) : (lineState c φ).IsIn (lineSkeleton c) :=
  ⟨fun _ => trivial, fun t => ⟨φ t, rfl⟩⟩

/-- A state with values in the simplicial skeleton of the lines is the state of the lines of
a function on the triangles. -/
theorem exists_eq_lineState_of_isIn (Γ : State (semistrict c) K)
    (hΓ : Γ.IsIn (lineSkeleton c)) :
    ∃ φ : K.OrdTriangle → G, ∀ t, (Γ.hom t : Word G k) = line (φ t) := by
  choose φ hφ using hΓ.2
  exact ⟨φ, fun t => (hφ t).symm⟩

/-- The function on the triangles is determined by the state of its lines. -/
theorem lineState_hom_injective {φ ψ : K.OrdTriangle → G}
    (h : ∀ t, ((lineState c φ).hom t : Word G k) = (lineState c ψ).hom t) : φ = ψ :=
  funext fun t => eq_of_line_iso_line (k := k) (eqToIso (h t))

/-- The 1-morphism of a state of the 2-category of words on a triangle is isomorphic to a
line: it is not the zero word. -/
theorem exists_line_iso_hom (Γ : State (semistrict c) K) (t : K.OrdTriangle) :
    ∃ g : G, Nonempty ((line g : Word G k) ≅ (Γ.hom t : Word G k)) :=
  haveI : Simple (Γ.hom t : Word G k) := Γ.simple_hom t
  exists_line_iso_of_simple _

/-- No state of the 2-category of words has the zero word on a triangle. -/
theorem hom_ne_zero_word (Γ : State (semistrict c) K) (t : K.OrdTriangle) :
    (Γ.hom t : Word G k) ≠ Word.of [∅] := fun h =>
  haveI : Simple (Γ.hom t : Word G k) := Γ.simple_hom t
  Simple.not_isZero (Γ.hom t : Word G k) (h ▸ isZero_empty)

/-- The 1-morphism `[(012)3]` of a state of the 2-category of words at a tetrahedron is the
concatenation of the words of the triangles `(012)` and `(023)`. -/
theorem leftAssoc_eq_append (Γ : State (semistrict c) K) (κ : K.OrdTetrahedron) :
    ((Γ.assocLabels κ).1 : Word G k) = (Γ.hom κ.face3 : Word G k).append (Γ.hom κ.face1) :=
  rfl

/-- The 1-morphism `[0(123)]` of a state of the 2-category of words at a tetrahedron is the
concatenation of the words of the triangles `(123)` and `(013)`. -/
theorem rightAssoc_eq_append (Γ : State (semistrict c) K) (κ : K.OrdTetrahedron) :
    ((Γ.assocLabels κ).2 : Word G k) = (Γ.hom κ.face0 : Word G k).append (Γ.hom κ.face2) :=
  rfl

/-- The two state labels of a state of the 2-category of words at a tetrahedron are the
concatenation of the words of the triangles `(012)` and `(023)` and the concatenation of the
words of the triangles `(123)` and `(013)`. -/
theorem assocLabels_eq_append (Γ : State (semistrict c) K) (κ : K.OrdTetrahedron) :
    (Γ.assocLabels κ : Word G k × Word G k) =
      ((Γ.hom κ.face3 : Word G k).append (Γ.hom κ.face1),
        (Γ.hom κ.face0 : Word G k).append (Γ.hom κ.face2)) :=
  rfl

/-- The only multi-index of the 1-morphism `[(012)3]` of a state of lines. -/
theorem Ix_leftAssoc_lineState (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron) :
    Ix (((lineState c φ).assocLabels κ).1 : Word G k).letters =
      {[(φ κ.face3, 0), (φ κ.face1, 0)]} :=
  Ix_append_eq_singleton (Ix_line (k := k) (φ κ.face3)) (Ix_line (k := k) (φ κ.face1))

/-- The only multi-index of the 1-morphism `[0(123)]` of a state of lines. -/
theorem Ix_rightAssoc_lineState (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron) :
    Ix (((lineState c φ).assocLabels κ).2 : Word G k).letters =
      {[(φ κ.face0, 0), (φ κ.face2, 0)]} :=
  Ix_append_eq_singleton (Ix_line (k := k) (φ κ.face0)) (Ix_line (k := k) (φ κ.face2))

/-- The associator state space of either sign of a state of lines at a tetrahedron is a line
when the degrees of the triangles `(012)` and `(023)` have the same sum as those of `(123)` and
`(013)`, and is zero otherwise. -/
theorem finrank_assocSpace_lineState (s : Bool) (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron) :
    Module.finrank k ((lineState c φ).AssocSpace s κ) =
      if φ κ.face3 + φ κ.face1 = φ κ.face0 + φ κ.face2 then 1 else 0 := by
  cases s
  · change Module.finrank k (((lineState c φ).assocLabels κ).2 ⟶
    ((lineState c φ).assocLabels κ).1) = _
    rw [finrank_hom_of_Ix_eq_singleton (Ix_rightAssoc_lineState c φ κ)
      (Ix_leftAssoc_lineState c φ κ)]
    simp [eq_comm]
  · change Module.finrank k (((lineState c φ).assocLabels κ).1 ⟶
    ((lineState c φ).assocLabels κ).2) = _
    rw [finrank_hom_of_Ix_eq_singleton (Ix_leftAssoc_lineState c φ κ)
      (Ix_rightAssoc_lineState c φ κ)]
    simp

/-- The entries of an element of the positive associator state space of a state of lines
vanish outside the multi-index of `[(012)3]` on the left and that of `[0(123)]` on the
right: its elements are 2-morphisms from `[(012)3]` to `[0(123)]`. -/
theorem assocSpace_true_lineState_toFun_eq_zero (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (α : (lineState c φ).AssocSpace true κ) (x y : List (G × ℕ))
    (h : ¬(x = [(φ κ.face3, 0), (φ κ.face1, 0)] ∧ y = [(φ κ.face0, 0), (φ κ.face2, 0)])) :
    α.toFun x y = 0 := by
  by_contra hne
  obtain ⟨hx, hy, -⟩ := α.supp x y hne
  erw [Ix_leftAssoc_lineState c φ κ, Finset.mem_singleton] at hx
  erw [Ix_rightAssoc_lineState c φ κ, Finset.mem_singleton] at hy
  exact h ⟨hx, hy⟩

/-- The entries of an element of the negative associator state space of a state of lines
vanish outside the multi-index of `[0(123)]` on the left and that of `[(012)3]` on the
right: its elements are 2-morphisms from `[0(123)]` to `[(012)3]`. -/
theorem assocSpace_false_lineState_toFun_eq_zero (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (α : (lineState c φ).AssocSpace false κ) (x y : List (G × ℕ))
    (h : ¬(x = [(φ κ.face0, 0), (φ κ.face2, 0)] ∧ y = [(φ κ.face3, 0), (φ κ.face1, 0)])) :
    α.toFun x y = 0 := by
  by_contra hne
  obtain ⟨hx, hy, -⟩ := α.supp x y hne
  erw [Ix_rightAssoc_lineState c φ κ, Finset.mem_singleton] at hx
  erw [Ix_leftAssoc_lineState c φ κ, Finset.mem_singleton] at hy
  exact h ⟨hx, hy⟩

/-- The composite of an element of the positive associator state space of a state of lines
followed by an element of the negative one is the product of their entries times the identity
2-morphism of `[(012)3]`. -/
theorem assocSpace_true_comp_false_lineState (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (α : (lineState c φ).AssocSpace true κ) (β : (lineState c φ).AssocSpace false κ) :
    α ≫ β =
      (α.toFun [(φ κ.face3, 0), (φ κ.face1, 0)] [(φ κ.face0, 0), (φ κ.face2, 0)] *
        β.toFun [(φ κ.face0, 0), (φ κ.face2, 0)] [(φ κ.face3, 0), (φ κ.face1, 0)]) •
        𝟙 (((lineState c φ).assocLabels κ).1) := by
  revert α β
  change ∀ (α : ((lineState c φ).assocLabels κ).1 ⟶ ((lineState c φ).assocLabels κ).2)
    (β : ((lineState c φ).assocLabels κ).2 ⟶ ((lineState c φ).assocLabels κ).1), α ≫ β = _
  intro α β
  apply hom_ext_of_Ix_eq_singleton (Ix_leftAssoc_lineState c φ κ) (Ix_leftAssoc_lineState c φ κ)
  rw [comp_toFun, Ix_rightAssoc_lineState, Finset.sum_singleton, smul_toFun, id_toFun,
    if_pos ⟨rfl, by rw [Ix_leftAssoc_lineState]; exact Finset.mem_singleton_self _⟩, mul_one]

/-- The composite of an element of the negative associator state space of a state of lines
followed by an element of the positive one is the product of their entries times the identity
2-morphism of `[0(123)]`. -/
theorem assocSpace_false_comp_true_lineState (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (β : (lineState c φ).AssocSpace false κ) (α : (lineState c φ).AssocSpace true κ) :
    β ≫ α =
      (β.toFun [(φ κ.face0, 0), (φ κ.face2, 0)] [(φ κ.face3, 0), (φ κ.face1, 0)] *
        α.toFun [(φ κ.face3, 0), (φ κ.face1, 0)] [(φ κ.face0, 0), (φ κ.face2, 0)]) •
        𝟙 (((lineState c φ).assocLabels κ).2) := by
  revert β α
  change ∀ (β : ((lineState c φ).assocLabels κ).2 ⟶ ((lineState c φ).assocLabels κ).1)
    (α : ((lineState c φ).assocLabels κ).1 ⟶ ((lineState c φ).assocLabels κ).2), β ≫ α = _
  intro β α
  apply hom_ext_of_Ix_eq_singleton (Ix_rightAssoc_lineState c φ κ)
    (Ix_rightAssoc_lineState c φ κ)
  rw [comp_toFun, Ix_leftAssoc_lineState, Finset.sum_singleton, smul_toFun, id_toFun,
    if_pos ⟨rfl, by rw [Ix_rightAssoc_lineState]; exact Finset.mem_singleton_self _⟩, mul_one]

end State

section CopiesSkeleton

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (b : Bichar G k)
  {Q : Type} [Monoid Q] {R : Type} [MulOneClass R] (φ : Q →* R)

/-- The simplicial skeleton of the copies of the 2-category of words along the identity of a
monoid `Q`: all the objects, and between `A □ X` and `Y` the lines of the degrees. -/
def copiesSkeleton : Skeleton (Copies.semistrict (MonoidHom.id Q) b) where
  obj := Set.univ
  hom _ _ _ := {f | ∃ g : G, f.obj = line g}
  isSimple_of_mem _ := Copies.isSimple _
  simple_of_mem := by
    rintro A X Y f ⟨g, hg⟩
    exact (Copies.simple_iff f).2 (hg ▸ simple_line g)
  mem_obj_of_mem_hom _ := ⟨trivial, trivial, trivial⟩
  existsUnique_obj A _ := by
    refine ⟨A, ⟨trivial, ⟨Bicategory.Equivalence.id A⟩⟩, ?_⟩
    rintro X ⟨-, ⟨e⟩⟩
    have h : A.as = X.as := Copies.eq_of_equivalence (x := A) (y := X) e
    exact (Copies.ext h).symm
  existsUnique_hom := by
    intro A X Y f _ _ _ hf
    obtain ⟨g, ⟨e⟩⟩ := Copies.exists_line_iso_of_simple f
    have h := Copies.eq_of_not_isZero (Simple.not_isZero f)
    refine ⟨Copies.ofEq h (line g), ⟨⟨g, rfl⟩, ⟨Copies.isoMk e.symm⟩⟩, ?_⟩
    rintro f' ⟨⟨g', hg'⟩, ⟨e'⟩⟩
    apply Copies.Hom₁.ext
    have e'' : (line g : Word G k) ≅ line g' :=
      e ≪≫ (Copies.forget _ _).mapIso e' ≪≫ eqToIso hg'
    rw [hg', eq_of_line_iso_line e'']

/-- Two objects of a simplicial skeleton of the copies of the 2-category of words along a
homomorphism that have the same label are equal: a class of equivalent simple objects has one
representative only. -/
theorem eq_of_mem_skeleton_obj (ω : Skeleton (Copies.semistrict (G := G) (k := k) φ b))
    {x y : Copies G k φ} (hx : x ∈ ω.obj) (hy : y ∈ ω.obj) (h : φ x.as = φ y.as) : x = y := by
  obtain ⟨z, -, hz⟩ := ω.existsUnique_obj x (Copies.isSimple x)
  rw [hz x ⟨hx, ⟨Bicategory.Equivalence.id x⟩⟩, hz y ⟨hy, ⟨Copies.equivalenceOfEq h⟩⟩]

/-- A simplicial skeleton of the copies of the 2-category of words along a homomorphism
contains an object of every label that occurs. -/
theorem exists_mem_skeleton_obj (ω : Skeleton (Copies.semistrict (G := G) (k := k) φ b))
    (x : Copies G k φ) : ∃ y ∈ ω.obj, φ y.as = φ x.as := by
  obtain ⟨z, ⟨hz, ⟨e⟩⟩, -⟩ := ω.existsUnique_obj x (Copies.isSimple x)
  exact ⟨z, hz, (Copies.eq_of_equivalence e).symm⟩

/-- When two different objects have the same label, so that they are equivalent, the set of
all objects is not the set of objects of a simplicial skeleton. -/
theorem not_exists_skeleton_obj_eq_univ (hφ : ¬Function.Injective φ) :
    ¬∃ ω : Skeleton (Copies.semistrict (G := G) (k := k) φ b), ω.obj = Set.univ := by
  rintro ⟨ω, hω⟩
  refine hφ fun x y h => ?_
  exact congrArg Copies.as (eq_of_mem_skeleton_obj b φ ω (x := ⟨x⟩) (y := ⟨y⟩)
    (hω ▸ trivial) (hω ▸ trivial) h)

/-- A simplicial skeleton of the copies along the identity of `Q`, where different objects
are not equivalent, contains every object. -/
theorem skeleton_obj_eq_univ_of_id (ω : Skeleton (Copies.semistrict (MonoidHom.id Q) b)) :
    ω.obj = Set.univ := by
  ext x
  obtain ⟨y, hy, h⟩ := exists_mem_skeleton_obj b (MonoidHom.id Q) ω x
  exact ⟨fun _ => trivial, fun _ => (Copies.ext h : y = x) ▸ hy⟩

/-- A simplicial skeleton of the copies along the identity of `Q` chooses no 1-morphism from
`A □ X` to `Y` unless `Y` is the product of `A` and `X`. -/
theorem skeleton_hom_eq_empty (ω : Skeleton (Copies.semistrict (MonoidHom.id Q) b))
    {A X Y : Copies G k (MonoidHom.id Q)} (h : A.as * X.as ≠ Y.as) : ω.hom A X Y = ∅ := by
  ext f
  refine ⟨fun hf => ?_, fun hf => absurd hf (Set.notMem_empty f)⟩
  have := ω.simple_of_mem hf
  exact absurd (Copies.eq_of_not_isZero (Simple.not_isZero f)) h

/-- A simplicial skeleton of the copies along the identity of `Q` chooses exactly one
1-morphism from `A □ X` to the product of `A` and `X` that is isomorphic to the line of a given
degree. -/
theorem skeleton_existsUnique_iso_line_of_id (ω : Skeleton (Copies.semistrict (MonoidHom.id Q) b))
    (A X : Copies G k (MonoidHom.id Q)) (g : G) :
    ∃! f : (Copies.semistrict (MonoidHom.id Q) b).tensorObj A X ⟶ ⟨A.as * X.as⟩,
      f ∈ ω.hom A X ⟨A.as * X.as⟩ ∧ Nonempty ((line g : Word G k) ≅ f.obj) := by
  have hmem : ∀ Z : Copies G k (MonoidHom.id Q), Z ∈ ω.obj := fun Z => by
    rw [skeleton_obj_eq_univ_of_id]
    trivial
  obtain ⟨f, ⟨hf, ⟨e⟩⟩, huniq⟩ := ω.existsUnique_hom (A := A) (X := X) (Y := ⟨A.as * X.as⟩)
    (Copies.ofEq rfl (line g)) (hmem A) (hmem X) (hmem _) (Copies.simple_ofEq_line _ g)
  refine ⟨f, ⟨hf, ⟨(Copies.forget _ _).mapIso e⟩⟩, ?_⟩
  rintro f' ⟨hf', ⟨e'⟩⟩
  exact huniq f' ⟨hf', ⟨Copies.isoMk e'⟩⟩

/-- The chosen 1-morphisms of a simplicial skeleton of the copies along the identity of `Q`
are as many as the triples of two elements of `Q` and a degree: one from `A □ X` to the product
of `A` and `X` for each degree. -/
theorem card_skeleton_hom_of_id (ω : Skeleton (Copies.semistrict (MonoidHom.id Q) b)) :
    Nat.card (Σ A X Y : Copies G k (MonoidHom.id Q), ω.hom A X Y) = Nat.card (Q × Q × G) := by
  have hdeg : ∀ p : Σ A X Y : Copies G k (MonoidHom.id Q), ω.hom A X Y,
      ∃ g : G, Nonempty ((line g : Word G k) ≅ p.2.2.2.1.obj) := fun p =>
    have := ω.simple_of_mem p.2.2.2.2
    Copies.exists_line_iso_of_simple p.2.2.2.1
  choose d hd using hdeg
  have hmem : ∀ Z : Copies G k (MonoidHom.id Q), Z ∈ ω.obj := fun Z => by
    rw [skeleton_obj_eq_univ_of_id]
    trivial
  refine Nat.card_congr (Equiv.ofBijective (fun p => (p.1.as, p.2.1.as, d p)) ⟨?_, ?_⟩)
  · rintro ⟨A, X, Y, f, hf⟩ ⟨A', X', Y', f', hf'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hA, hX, hg⟩ := h
    obtain rfl : A = A' := Copies.ext hA
    obtain rfl : X = X' := Copies.ext hX
    have hs := ω.simple_of_mem hf
    have hs' := ω.simple_of_mem hf'
    have hY : A.as * X.as = Y.as := Copies.eq_of_not_isZero (Simple.not_isZero f)
    have hY' : A.as * X.as = Y'.as := Copies.eq_of_not_isZero (Simple.not_isZero f')
    obtain rfl : Y = Y' := Copies.ext (hY.symm.trans hY')
    obtain ⟨e⟩ := hd ⟨A, X, Y, f, hf⟩
    obtain ⟨e'⟩ := hd ⟨A, X, Y, f', hf'⟩
    obtain ⟨f₀, -, huniq⟩ := ω.existsUnique_hom f (hmem A) (hmem X) (hmem Y) hs
    obtain rfl : f = f' := (huniq f ⟨hf, ⟨Iso.refl f⟩⟩).trans
      (huniq f' ⟨hf', ⟨Copies.isoMk (e.symm ≪≫ eqToIso (by rw [hg]) ≪≫ e')⟩⟩).symm
    rfl
  · rintro ⟨a, x, g⟩
    obtain ⟨f, ⟨hf, ⟨e⟩⟩, -⟩ := skeleton_existsUnique_iso_line_of_id b ω ⟨a⟩ ⟨x⟩ g
    refine ⟨⟨⟨a⟩, ⟨x⟩, ⟨a * x⟩, f, hf⟩, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact eq_of_line_iso_line ((hd ⟨⟨a⟩, ⟨x⟩, ⟨a * x⟩, f, hf⟩).some ≪≫ e.symm)

/-- The 2-vector spaces graded by `ℤ/2`, as the copies of the 2-category of words of degree
zero over `ℚ` along the identity of `ℤ/2`: a simplicial skeleton consists of the two objects
and of four 1-morphisms, one from `g □ h` to `g + h` for each pair. -/
theorem card_skeleton_hom_zmod_two
    (ω : Skeleton (Copies.semistrict (MonoidHom.id (Multiplicative (ZMod 2)))
      (Bichar.trivial PUnit ℚ))) :
    Nat.card (Σ A X Y : Copies PUnit ℚ (MonoidHom.id (Multiplicative (ZMod 2))), ω.hom A X Y) =
      4 := by
  rw [card_skeleton_hom_of_id, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  rfl

end CopiesSkeleton

section ZeroObject

open OrderedMonoidGray

attribute [local instance] punitPreadditiveHom

/-- The only object of the 2-category with one object and one 1-morphism is a zero object, so a
simplicial skeleton of this 2-category has no objects and no 1-morphisms. -/
theorem punit_skeleton_eq_empty (ω : Skeleton punitSemistrict) :
    ω.obj = ∅ ∧ ∀ A X Y : LocallyDiscrete PUnit.{1}, ω.hom A X Y = ∅ :=
  ⟨Set.eq_empty_iff_forall_notMem.2 fun A hA => punit_not_isSimple A (ω.isSimple_of_mem hA),
    fun _ _ _ => Set.eq_empty_iff_forall_notMem.2 fun f hf =>
      @Simple.not_isZero _ _ _ f (ω.simple_of_mem hf) (LocallyDiscrete.isZero_hom f)⟩

/-- The 2-category with one object and one 1-morphism has the empty simplicial skeleton. -/
theorem nonempty_skeleton_punit : Nonempty (Skeleton punitSemistrict) :=
  ⟨{  obj := ∅
      hom := fun _ _ _ => ∅
      isSimple_of_mem := False.elim
      simple_of_mem := False.elim
      mem_obj_of_mem_hom := False.elim
      existsUnique_obj := fun A hA => absurd hA (punit_not_isSimple A)
      existsUnique_hom := fun _ h => h.elim }⟩

/-- A zero object labels no edge: a complex with an edge has no state in the 2-category with
one object and one 1-morphism. -/
theorem isEmpty_state_punit {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    (e : K.OrdEdge) : IsEmpty (State punitSemistrict K) :=
  ⟨fun Γ => punit_not_isSimple _ (Γ.isSimple_obj e)⟩

end ZeroObject

section EquivalentObjects

/-- The simplicial skeleton of two equivalent copies of the 2-category of words: one of the two
objects, and the line from its square to it. -/
def foldSkeleton :
    Skeleton (Copies.semistrict (1 : Multiplicative (ZMod 2) →* PUnit.{1})
      (Bichar.trivial PUnit ℚ)) where
  obj := {⟨1⟩}
  hom A X Y := {f | A = ⟨1⟩ ∧ X = ⟨1⟩ ∧ Y = ⟨1⟩ ∧ ∃ g : PUnit, f.obj = line g}
  isSimple_of_mem _ := Copies.isSimple _
  simple_of_mem := by
    rintro A X Y f ⟨-, -, -, g, hg⟩
    exact (Copies.simple_iff f).2 (hg ▸ simple_line g)
  mem_obj_of_mem_hom h := ⟨h.1, h.2.1, h.2.2.1⟩
  existsUnique_obj A _ :=
    ⟨⟨1⟩, ⟨rfl, ⟨Copies.equivalenceOfEq rfl⟩⟩, fun _ h => h.1⟩
  existsUnique_hom := by
    intro A X Y f hA hX hY hf
    obtain ⟨g, ⟨e⟩⟩ := Copies.exists_line_iso_of_simple f
    refine ⟨Copies.ofEq rfl (line g), ⟨⟨hA, hX, hY, g, rfl⟩, ⟨Copies.isoMk e.symm⟩⟩, ?_⟩
    rintro f' ⟨⟨-, -, -, g', hg'⟩, -⟩
    apply Copies.Hom₁.ext
    rw [hg', Subsingleton.elim g' g]

/-- Two equivalent copies of the 2-category of words have a simplicial skeleton, although there are
simple 1-morphisms between objects of which only one is chosen: a simplicial skeleton has to choose
among the simple 1-morphisms between chosen objects only. -/
theorem nonempty_skeleton_fold :
    Nonempty (Skeleton (Copies.semistrict (1 : Multiplicative (ZMod 2) →* PUnit.{1})
      (Bichar.trivial PUnit ℚ))) :=
  ⟨foldSkeleton⟩

/-- The simplicial skeleton of two equivalent copies leaves one object out. -/
theorem foldSkeleton_notMem :
    (⟨Multiplicative.ofAdd 1⟩ : Copies PUnit ℚ (1 : Multiplicative (ZMod 2) →* PUnit.{1})) ∉
      foldSkeleton.obj := fun h =>
  absurd (congrArg Copies.as (Set.mem_singleton_iff.1 h)) (by decide)

/-- The three objects of a chosen 1-morphism of a simplicial skeleton of two equivalent copies
are one and the same: they are chosen, and only one of two equivalent objects is. -/
theorem eq_of_mem_skeleton_hom_fold
    (ω : Skeleton (Copies.semistrict (1 : Multiplicative (ZMod 2) →* PUnit.{1})
      (Bichar.trivial PUnit ℚ)))
    {A X Y : Copies PUnit ℚ (1 : Multiplicative (ZMod 2) →* PUnit.{1})}
    {f : (Copies.semistrict (1 : Multiplicative (ZMod 2) →* PUnit.{1})
      (Bichar.trivial PUnit ℚ)).tensorObj A X ⟶ Y}
    (hf : f ∈ ω.hom A X Y) : A = X ∧ X = Y := by
  obtain ⟨hA, hX, hY⟩ := ω.mem_obj_of_mem_hom hf
  exact ⟨eq_of_mem_skeleton_obj _ _ ω hA hX rfl, eq_of_mem_skeleton_obj _ _ ω hX hY rfl⟩

end EquivalentObjects

section CopiesPrefusion

variable {G : Type u} [DecidableEq G] [AddCommGroup G] [Finite G] {k : Type v} [Field k]
  (b : Bichar G k) {Q : Type} [Group Q] [Finite Q]

/-- The copies of the 2-category of words over a finite group of degrees along the identity of
a finite group `Q` form a prefusion 2-category, and it has a simplicial skeleton whose objects
are all the elements of `Q`. -/
theorem isPrefusion_copies_and_exists_skeleton :
    (Copies.semistrict (MonoidHom.id Q) b).IsPrefusion k ∧
      ∃ ω : Skeleton (Copies.semistrict (MonoidHom.id Q) b), ω.obj = Set.univ :=
  ⟨Copies.isPrefusion _ b, copiesSkeleton b, rfl⟩

end CopiesPrefusion

section CopiesState

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] (b : Bichar G k)
  {Q : Type} [Monoid Q] {R : Type} [MulOneClass R] (φ : Q →* R)
  {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- In a state of the copies of the 2-category of words along a homomorphism, the labels of
the objects of the edges `(x, y)` and `(y, z)` of a triangle `x < y < z` multiply, in this
order, to the label of the object of the edge `(x, z)`: there is no simple 1-morphism between
objects with different labels. -/
theorem map_obj_mul_obj (Γ : State (Copies.semistrict (G := G) (k := k) φ b) K)
    (t : K.OrdTriangle) :
    φ ((Γ.obj t.edge2).as * (Γ.obj t.edge0).as) = φ (Γ.obj t.edge1).as :=
  have := Γ.simple_hom t
  Copies.eq_of_not_isZero (Simple.not_isZero (Γ.hom t))

/-- In a state of the copies along the identity of `Q`, the objects of the edges `(x, y)` and
`(y, z)` of a triangle `x < y < z` multiply, in this order, to the object of the edge
`(x, z)`. -/
theorem obj_mul_obj (Γ : State (Copies.semistrict (MonoidHom.id Q) b) K) (t : K.OrdTriangle) :
    (Γ.obj t.edge2).as * (Γ.obj t.edge0).as = (Γ.obj t.edge1).as :=
  map_obj_mul_obj b (MonoidHom.id Q) Γ t

/-- The state of the copies along the identity of `Q` given by a function `a` on the edges
with `a (x, y) * a (y, z) = a (x, z)` on every triangle `x < y < z` and a function `g` on the
triangles: the object `a e` on the edge `e` and the line of degree `g t` on the triangle
`t`. -/
def cocycleState (a : K.OrdEdge → Q) (ha : ∀ t : K.OrdTriangle, a t.edge2 * a t.edge0 = a t.edge1)
    (g : K.OrdTriangle → G) : State (Copies.semistrict (MonoidHom.id Q) b) K where
  obj e := ⟨a e⟩
  hom t := Copies.ofEq (ha t) (line (g t))
  isSimple_obj _ := Copies.isSimple _
  simple_hom _ := Copies.simple_ofEq_line _ _

/-- The states of the functions on the edges and on the triangles take their values in the
simplicial skeleton of all the objects and the lines. -/
theorem cocycleState_isIn (a : K.OrdEdge → Q)
    (ha : ∀ t : K.OrdTriangle, a t.edge2 * a t.edge0 = a t.edge1) (g : K.OrdTriangle → G) :
    (cocycleState b a ha g).IsIn (copiesSkeleton b) :=
  ⟨fun _ => trivial, fun t => ⟨g t, rfl⟩⟩

end CopiesState

section Coboundary

variable {Q : Type} [Group Q] {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The state of the 2-vector spaces graded by a group `Q` with the object `(u x)⁻¹ * u y` on
the edge `(x, y)`, for a function `u` on the vertices, and the line on every triangle. -/
def coboundaryState (u : V → Q) :
    State (Copies.semistrict (MonoidHom.id Q) (Bichar.trivial PUnit ℚ)) K :=
  cocycleState (Bichar.trivial PUnit ℚ) (fun e => (u e.1.1)⁻¹ * u e.1.2)
    (fun t => by
      change (u t.1.1)⁻¹ * u t.1.2.1 * ((u t.1.2.1)⁻¹ * u t.1.2.2) = (u t.1.1)⁻¹ * u t.1.2.2
      rw [mul_assoc, mul_inv_cancel_left])
    fun _ => 0

/-- The order of the two factors and the roles of the three edges of a triangle cannot be
exchanged: there are a state `Γ` of the 2-vector spaces graded by the symmetric group on three
letters and a triangle `x < y < z` for which the objects `[xy]`, `[yz]`, `[xz]` of the edges
satisfy `[yz] * [xy] ≠ [xz]` and `[xy] * [xz] ≠ [yz]`. -/
theorem exists_state_mul_ne :
    ∃ (Γ : State (Copies.semistrict (MonoidHom.id (Equiv.Perm (Fin 3)))
        (Bichar.trivial PUnit ℚ)) (⊤ : PreAbstractSimplicialComplex ℕ))
      (t : (⊤ : PreAbstractSimplicialComplex ℕ).OrdTriangle),
      (Γ.obj t.edge0).as * (Γ.obj t.edge2).as ≠ (Γ.obj t.edge1).as ∧
        (Γ.obj t.edge2).as * (Γ.obj t.edge1).as ≠ (Γ.obj t.edge0).as := by
  refine ⟨coboundaryState fun n => if n = 0 then 1 else if n = 1 then finRotate 3
    else Equiv.swap 0 1, ⟨(0, 1, 2), by decide, by decide, ⟨0, by simp⟩⟩, ?_, ?_⟩
  · change ((finRotate 3)⁻¹ * Equiv.swap 0 1) * ((1 : Equiv.Perm (Fin 3))⁻¹ * finRotate 3) ≠
      (1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 1
    decide
  · change ((1 : Equiv.Perm (Fin 3))⁻¹ * finRotate 3) *
      ((1 : Equiv.Perm (Fin 3))⁻¹ * Equiv.swap 0 1) ≠ (finRotate 3)⁻¹ * Equiv.swap 0 1
    decide

end Coboundary

section Tetrahedron

variable {k : Type v} [Field k] (c : Bichar (ZMod 7) k)

/-- The tetrahedron with the vertices `0 < 1 < 2 < 3` of the complex of all non-empty finite
sets of natural numbers. -/
def tet : (⊤ : PreAbstractSimplicialComplex ℕ).OrdTetrahedron :=
  ⟨(0, 1, 2, 3), by decide, by decide, by decide, ⟨0, by simp⟩⟩

/-- The function `(x, y, z) ↦ x * y + y * z - x * z` on the triangles, with values in the
integers modulo `7`: on the faces `(012)`, `(023)`, `(123)`, `(013)` of the tetrahedron its
values are `2`, `6`, `5`, `3`, and `2 + 6 = 5 + 3`. -/
def cocycle (t : (⊤ : PreAbstractSimplicialComplex ℕ).OrdTriangle) : ZMod 7 :=
  (t.1.1 : ZMod 7) * t.1.2.1 + (t.1.2.1 : ZMod 7) * t.1.2.2 - (t.1.1 : ZMod 7) * t.1.2.2

/-- The function `(x, y, z) ↦ x` on the triangles, with values in the integers modulo `7`: on
the faces `(012)`, `(023)`, `(123)`, `(013)` of the tetrahedron its values are `0`, `0`, `1`,
`0`, and `0 + 0 ≠ 1 + 0`. -/
def firstVertex (t : (⊤ : PreAbstractSimplicialComplex ℕ).OrdTriangle) : ZMod 7 :=
  (t.1.1 : ZMod 7)

/-- The 1-morphism `[(012)3]` of the state of the lines of `cocycle` at the tetrahedron is
the concatenation of the lines of the degrees `2` of `(012)` and `6` of `(023)`. -/
theorem leftAssoc_cocycle :
    (((lineState c cocycle).assocLabels tet).1 : Word (ZMod 7) k) =
      (line 2 : Word (ZMod 7) k).append (line 6) := by
  rw [leftAssoc_eq_append]
  have h3 : cocycle tet.face3 = 2 := by decide
  have h1 : cocycle tet.face1 = 6 := by decide
  change (line (cocycle tet.face3) : Word (ZMod 7) k).append (line (cocycle tet.face1)) = _
  rw [h3, h1]

/-- The 1-morphism `[0(123)]` of the state of the lines of `cocycle` at the tetrahedron is
the concatenation of the lines of the degrees `5` of `(123)` and `3` of `(013)`. -/
theorem rightAssoc_cocycle :
    (((lineState c cocycle).assocLabels tet).2 : Word (ZMod 7) k) =
      (line 5 : Word (ZMod 7) k).append (line 3) := by
  rw [rightAssoc_eq_append]
  have h0 : cocycle tet.face0 = 5 := by decide
  have h2 : cocycle tet.face2 = 3 := by decide
  change (line (cocycle tet.face0) : Word (ZMod 7) k).append (line (cocycle tet.face2)) = _
  rw [h0, h2]

/-- The two state labels of the state of the lines of `cocycle` at the tetrahedron: the
concatenation of the lines of the degrees `2` and `6` and the concatenation of the lines of
the degrees `5` and `3`. -/
theorem assocLabels_cocycle :
    ((lineState c cocycle).assocLabels tet : Word (ZMod 7) k × Word (ZMod 7) k) =
      ((line 2 : Word (ZMod 7) k).append (line 6), (line 5 : Word (ZMod 7) k).append (line 3)) :=
  Prod.ext (leftAssoc_cocycle c) (rightAssoc_cocycle c)

/-- The two state labels of the state of the lines of `cocycle` at the tetrahedron are
different 1-morphisms. -/
theorem leftAssoc_ne_rightAssoc_cocycle :
    (((lineState c cocycle).assocLabels tet).1 : Word (ZMod 7) k) ≠
      ((lineState c cocycle).assocLabels tet).2 := by
  rw [leftAssoc_cocycle, rightAssoc_cocycle]
  intro e
  have e' : [({(2, 0)} : Finset (ZMod 7 × ℕ)), {(6, 0)}] = [{(5, 0)}, {(3, 0)}] :=
    congrArg Word.letters e
  revert e'
  decide

/-- The associator state spaces of the state of the lines of `cocycle` at the tetrahedron
are lines. -/
theorem finrank_assocSpace_cocycle (s : Bool) :
    Module.finrank k ((lineState c cocycle).AssocSpace s tet) = 1 := by
  rw [finrank_assocSpace_lineState, if_pos (by decide)]

/-- The associator state spaces of the state of the lines of `firstVertex` at the tetrahedron
are zero. -/
theorem finrank_assocSpace_firstVertex (s : Bool) :
    Module.finrank k ((lineState c firstVertex).AssocSpace s tet) = 0 := by
  rw [finrank_assocSpace_lineState, if_neg (by decide)]

/-- An element of the positive associator state space of the state of the lines of `cocycle`
at the tetrahedron has an entry only at the multi-index `(2, 6)` of `[(012)3]` and the
multi-index `(5, 3)` of `[0(123)]`, and this entry takes every value; an element of the
negative associator state space has the entry `0` there. -/
theorem assocSpace_true_cocycle_entry (r : k) :
    (∃ α : (lineState c cocycle).AssocSpace true tet,
        α.toFun [(2, 0), (6, 0)] [(5, 0), (3, 0)] = r) ∧
      ∀ β : (lineState c cocycle).AssocSpace false tet,
        β.toFun [(2, 0), (6, 0)] [(5, 0), (3, 0)] = 0 := by
  constructor
  · have hl : Ix (((lineState c cocycle).assocLabels tet).1 : Word (ZMod 7) k).letters =
        {[(2, 0), (6, 0)]} := Ix_leftAssoc_lineState c cocycle tet
    have hr : Ix (((lineState c cocycle).assocLabels tet).2 : Word (ZMod 7) k).letters =
        {[(5, 0), (3, 0)]} := Ix_rightAssoc_lineState c cocycle tet
    exact ⟨(entryEquiv hl hr (by decide)).symm r, (entryEquiv hl hr (by decide)).apply_symm_apply r⟩
  · intro β
    exact assocSpace_false_lineState_toFun_eq_zero c cocycle tet β _ _ (by decide)

/-- An element of the negative associator state space of the state of the lines of `cocycle`
at the tetrahedron has an entry only at the multi-index `(5, 3)` of `[0(123)]` and the
multi-index `(2, 6)` of `[(012)3]`, and this entry takes every value; an element of the
positive associator state space has the entry `0` there. -/
theorem assocSpace_false_cocycle_entry (r : k) :
    (∃ β : (lineState c cocycle).AssocSpace false tet,
        β.toFun [(5, 0), (3, 0)] [(2, 0), (6, 0)] = r) ∧
      ∀ α : (lineState c cocycle).AssocSpace true tet,
        α.toFun [(5, 0), (3, 0)] [(2, 0), (6, 0)] = 0 := by
  constructor
  · have hl : Ix (((lineState c cocycle).assocLabels tet).1 : Word (ZMod 7) k).letters =
        {[(2, 0), (6, 0)]} := Ix_leftAssoc_lineState c cocycle tet
    have hr : Ix (((lineState c cocycle).assocLabels tet).2 : Word (ZMod 7) k).letters =
        {[(5, 0), (3, 0)]} := Ix_rightAssoc_lineState c cocycle tet
    exact ⟨(entryEquiv hr hl (by decide)).symm r, (entryEquiv hr hl (by decide)).apply_symm_apply r⟩
  · intro α
    exact assocSpace_true_lineState_toFun_eq_zero c cocycle tet α _ _ (by decide)

end Tetrahedron

section Pairing

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k] [IsAlgClosed k]
  (c : Bichar G k) (h : (semistrict c).IsPrefusion k)
  {V : Type} [LinearOrder V] {K : PreAbstractSimplicialComplex V}

/-- The pairing of the associator state spaces of a state of the pivotal 2-category of words
at a tetrahedron is the trace of the product of the two matrices. -/
theorem pairing_words (Γ : State (semistrict c) K) (κ : K.OrdTetrahedron)
    (α : Γ.AssocSpace false κ) (β : Γ.AssocSpace true κ) :
    Γ.pairing h (pivotal c) κ α β =
      ∑ x ∈ Ix (Word.letters ((Γ.assocLabels κ).1)), ∑ y ∈ Ix (Word.letters ((Γ.assocLabels κ).2)),
        β.toFun x y * α.toFun y x :=
  tracePairing_apply c h ((Γ.assocLabels κ).2) ((Γ.assocLabels κ).1) α β

/-- The pairing of the associator state spaces of a state of lines at a tetrahedron is the
product of the entry of the element of `V⁻` and the entry of the element of `V⁺`. -/
theorem pairing_lineState (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (α : (lineState c φ).AssocSpace false κ) (β : (lineState c φ).AssocSpace true κ) :
    (lineState c φ).pairing h (pivotal c) κ α β =
      α.toFun [(φ κ.face0, 0), (φ κ.face2, 0)] [(φ κ.face3, 0), (φ κ.face1, 0)] *
        β.toFun [(φ κ.face3, 0), (φ κ.face1, 0)] [(φ κ.face0, 0), (φ κ.face2, 0)] := by
  rw [pairing_words, Ix_leftAssoc_lineState, Ix_rightAssoc_lineState, Finset.sum_singleton,
    Finset.sum_singleton, mul_comm]

/-- The pairing of the associator state spaces of a state of lines is nondegenerate: it
vanishes on two elements only when one of them is zero. -/
theorem pairing_lineState_eq_zero_iff (φ : K.OrdTriangle → G) (κ : K.OrdTetrahedron)
    (α : (lineState c φ).AssocSpace false κ) (β : (lineState c φ).AssocSpace true κ) :
    (lineState c φ).pairing h (pivotal c) κ α β = 0 ↔ α = 0 ∨ β = 0 := by
  rw [pairing_lineState, mul_eq_zero]
  revert α β
  change ∀ (α : ((lineState c φ).assocLabels κ).2 ⟶ ((lineState c φ).assocLabels κ).1)
    (β : ((lineState c φ).assocLabels κ).1 ⟶ ((lineState c φ).assocLabels κ).2),
    α.toFun _ _ = 0 ∨ β.toFun _ _ = 0 ↔ α = 0 ∨ β = 0
  intro α β
  refine or_congr ⟨fun h0 => ?_, fun h0 => ?_⟩ ⟨fun h0 => ?_, fun h0 => ?_⟩
  · exact hom_ext_of_Ix_eq_singleton (Ix_rightAssoc_lineState c φ κ)
      (Ix_leftAssoc_lineState c φ κ) (h0.trans (zero_toFun _ _).symm)
  · rw [h0, zero_toFun]
  · exact hom_ext_of_Ix_eq_singleton (Ix_leftAssoc_lineState c φ κ)
      (Ix_rightAssoc_lineState c φ κ) (h0.trans (zero_toFun _ _).symm)
  · rw [h0, zero_toFun]

/-- At the tetrahedron, the pairing of the associator state spaces of the state of the lines
of `cocycle` takes the value `r * s` on elements of `V⁻` and `V⁺` with the entries `r`
and `s`, for all `r` and `s`. -/
theorem pairing_cocycle (c : Bichar (ZMod 7) k) (h : (semistrict c).IsPrefusion k) (r s : k) :
    ∃ (α : (lineState c cocycle).AssocSpace false tet)
      (β : (lineState c cocycle).AssocSpace true tet),
      α.toFun [(5, 0), (3, 0)] [(2, 0), (6, 0)] = r ∧
        β.toFun [(2, 0), (6, 0)] [(5, 0), (3, 0)] = s ∧
        (lineState c cocycle).pairing h (pivotal c) tet α β = r * s := by
  obtain ⟨α, hα⟩ := (assocSpace_false_cocycle_entry c r).1
  obtain ⟨β, hβ⟩ := (assocSpace_true_cocycle_entry c s).1
  refine ⟨α, β, hα, hβ, ?_⟩
  rw [pairing_lineState]
  exact congrArg₂ (· * ·) hα hβ

end Pairing

section ComplexPairing

/-- The words of sets graded by `ℤ/7` over `ℂ` form a prefusion 2-category, whatever the
bicharacter, and the pairing at the tetrahedron for the state of the lines of `cocycle` takes
the value `r * s` on elements of `V⁻` and `V⁺` with the entries `r` and `s`; no hypothesis on
the 2-category is left. -/
theorem pairing_cocycle_complex (c : Bichar (ZMod 7) ℂ) (r s : ℂ) :
    ∃ (α : (lineState c cocycle).AssocSpace false tet)
      (β : (lineState c cocycle).AssocSpace true tet),
      α.toFun [(5, 0), (3, 0)] [(2, 0), (6, 0)] = r ∧
        β.toFun [(2, 0), (6, 0)] [(5, 0), (3, 0)] = s ∧
        (lineState c cocycle).pairing (isPrefusion c) (pivotal c) tet α β = r * s :=
  pairing_cocycle c (isPrefusion c) r s

/-- For the words of sets graded by `ℤ/7` over `ℂ` the pairing at the tetrahedron is not zero on
the lines of `cocycle` and is zero on the lines of `firstVertex`, whose spaces vanish. -/
theorem pairing_complex_ne_zero (c : Bichar (ZMod 7) ℂ) :
    (lineState c cocycle).pairing (isPrefusion c) (pivotal c) tet ≠ 0 ∧
      (lineState c firstVertex).pairing (isPrefusion c) (pivotal c) tet = 0 := by
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨α, β, -, -, hαβ⟩ := pairing_cocycle_complex c 1 1
    rw [h0, LinearMap.zero_apply, LinearMap.zero_apply, one_mul] at hαβ
    exact zero_ne_one hαβ
  · refine LinearMap.ext fun α => LinearMap.ext fun β => ?_
    rw [pairing_lineState, Hom.eq_zero_of_deg_ne α (by decide), zero_mul, LinearMap.zero_apply,
      LinearMap.zero_apply]

/-- The function on the triangles `x < y < z` with the value `1` for `x = 0`, `z = 3` and `0`
otherwise, in the integers modulo `4`: on the faces `(012)`, `(023)`, `(123)`, `(013)` of the
tetrahedron its values are `0`, `1`, `0`, `1`. -/
def outerEdge (t : (⊤ : PreAbstractSimplicialComplex ℕ).OrdTriangle) : ZMod 4 :=
  if t.1.1 = 0 ∧ t.1.2.2 = 3 then 1 else 0

/-- The fourth power of every value of `j ↦ i ^ j` on `ℤ/4` is `1`. -/
theorem stdAddChar_zmod_four_pow (g : ZMod 4) : (ZMod.stdAddChar g : ℂ) ^ 4 = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, show 4 • g = 0 from by revert g; decide,
    AddChar.map_zero_eq_one]

/-- With the pivotal structure twisted by the character `j ↦ i ^ j` of `ℤ/4` the pairing at the
tetrahedron, on the lines of `outerEdge`, is minus the product of the entries: it is the
trace, which weights the line of degree `1` with its dimension `-1`. -/
theorem pairing_twisted (c : Bichar (ZMod 4) ℂ)
    (α : (lineState c outerEdge).AssocSpace false tet)
    (β : (lineState c outerEdge).AssocSpace true tet) :
    (lineState c outerEdge).pairing (isPrefusion c)
        (pivotalT c ZMod.stdAddChar stdAddChar_zmod_four_pow) tet α β =
      -(α.toFun [(0, 0), (1, 0)] [(0, 0), (1, 0)] *
        β.toFun [(0, 0), (1, 0)] [(0, 0), (1, 0)]) := by
  have h1 : ZMod.stdAddChar (-1 : ZMod 4) * ZMod.stdAddChar (-1 : ZMod 4) = (-1 : ℂ) := by
    have hsq : ((ZMod.stdAddChar (-1 : ZMod 4) : ℂ) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul]
      exact stdAddChar_zmod_four_pow _
    have hne : (ZMod.stdAddChar (-1 : ZMod 4) : ℂ) ^ 2 ≠ 1 := by
      rw [sq, ← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 4))]
      exact fun h => absurd (ZMod.injective_stdAddChar h) (by decide)
    rw [← sq]
    exact (sq_eq_one_iff.1 hsq).resolve_left hne
  have hl : Ix (((lineState c outerEdge).assocLabels tet).1 : Word (ZMod 4) ℂ).letters =
      {[(0, 0), (1, 0)]} := Ix_leftAssoc_lineState c outerEdge tet
  have hr : Ix (((lineState c outerEdge).assocLabels tet).2 : Word (ZMod 4) ℂ).letters =
      {[(0, 0), (1, 0)]} := Ix_rightAssoc_lineState c outerEdge tet
  have key := tracePairingT_apply c ZMod.stdAddChar stdAddChar_zmod_four_pow (isPrefusion c)
    (((lineState c outerEdge).assocLabels tet).2) (((lineState c outerEdge).assocLabels tet).1) α β
  rw [hl, hr, Finset.sum_singleton, Finset.sum_singleton] at key
  rw [show deg [((0 : ZMod 4), 0), (1, 0)] = 1 from rfl, h1, neg_one_mul, mul_comm] at key
  exact key

end ComplexPairing

section Spherical

universe w' w u₁

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}
  {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)
  {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (Γ : State M K)
  (κ : K.OrdTetrahedron)

/-- The pairing of the associator state spaces sends `α` in `V⁻` and `β` in `V⁺` to the back
2-spherical trace, as a scalar, of the composite of `β` followed by `α`, a 2-endomorphism of
`[(012)3]`. -/
theorem pairing_apply (α : Γ.AssocSpace false κ) (β : Γ.AssocSpace true κ) :
    Γ.pairing h S κ α β = h.endUnitEquiv (S.backTrace (β ≫ α)) :=
  rfl

/-- In a spherical 2-category the pairing of the associator state spaces is also the front
2-spherical trace, as a scalar, of the composite: the choice of the back trace in the
definition does not matter. -/
theorem pairing_eq_frontTrace (hS : S.IsSpherical) (α : Γ.AssocSpace false κ)
    (β : Γ.AssocSpace true κ) :
    Γ.pairing h S κ α β = h.endUnitEquiv (S.frontTrace (β ≫ α)) := by
  rw [hS.frontTrace_eq_backTrace]
  rfl

/-- The pairing of the associator state spaces of every prefusion 2-category is perfect, as the
copairing of the state sum requires. -/
theorem pairing_isPerfPair : (Γ.pairing h S κ).IsPerfPair :=
  h.isPerfPair_tracePairing S _ _

omit [IsAlgClosed k] in
include h in
/-- The associator state spaces of a state of a prefusion 2-category are finite-dimensional vector
spaces over the ground field, and composition of 2-morphisms is a bilinear map from `V⁺` and `V⁻`
to the 2-endomorphisms of `[(012)3]`. -/
theorem assocSpace_vectorSpace :
    (∀ s : Bool, FiniteDimensional k (Γ.AssocSpace s κ)) ∧
      ∃ μ : Γ.AssocSpace true κ →ₗ[k] Γ.AssocSpace false κ →ₗ[k] End (Γ.assocLabels κ).1,
        ∀ α β, μ α β = α ≫ β :=
  ⟨fun _ => (h.isFiniteSemisimpleCategory _ _).finiteDimensional_hom _ _,
    Linear.comp (S := k) _ _ _, fun _ _ => rfl⟩

include h S in
/-- The two associator state spaces of a state at a tetrahedron have the same dimension. -/
theorem finrank_assocSpace_eq :
    Module.finrank k (Γ.AssocSpace false κ) = Module.finrank k (Γ.AssocSpace true κ) :=
  have := pairing_isPerfPair h S Γ κ
  have := (assocSpace_vectorSpace h Γ κ).1 false
  Module.finrank_of_isPerfPair (Γ.pairing h S κ)

end Spherical

end DouglasReutter.StateSanity
