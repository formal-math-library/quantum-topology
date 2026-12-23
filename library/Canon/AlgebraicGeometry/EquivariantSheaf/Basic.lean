/-
Equivariant sheaves on torus-stable affine covers and their bounded derived category.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram.Modules
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram.Projections
import Canon.CategoryTheory.Linear.RightModules.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Equivariant coherent sheaves on a torus-stable affine cover

The modules on a diagram of graded rings that are, on the opens inside each given open `U`, one
cokernel of a map of finite sums of twisted structure sheaves are the equivariant coherent sheaves,
and the bounded derived category of equivariant coherent sheaves is that of complexes of modules with
bounded coherent cohomology.  All this is defined on every diagram of graded rings; the sheaves of a
variety are those on the diagram of a stable affine cover that contains the intersections of its
members.
The twist by `m` is the tensor product with the character `t ↦ t ^ m`; it moves the part of weight
`j` to weight `j + m` and is the shift `{-m}` of Cautis and Kamnitzer.

## Main definitions

* `GradedRingDiagram.IsCoherent`: equivariant coherent sheaves.
* `GradedRingDiagram.BoundedCoherentDerived`: the bounded derived category of these.
* `GradedRingDiagram.twist`, `GradedRingDiagram.derivedTwist`: the twist by a character.
-/

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

instance : Abelian X.Modules := inferInstanceAs (Abelian (Linear.RightModule ℂ X.Site))

instance : HasDerivedCategory.{1} X.Modules := HasDerivedCategory.standard _

variable {X}

/-- A module is coherent: for every open `U` there are finitely many sections `x i` of weights
`w i` on `U` and finitely many relations `c · j` among them such that, on every open `V` inside
`U` and in every weight, the `x i` generate and the relations generate all relations.  So on the
opens inside `U` it is one cokernel of twisted free modules of finite rank; where the functions on
a smaller open are a localisation of those on `U`, so are its sections.

See more: standard textbooks
Convention: equivariant coherent sheaves are given on a stable affine cover with all intersections by their finitely presented graded modules of sections, compatible with restriction. -/
def IsCoherent (M : X.Modules) : Prop :=
  ∀ U : P, ∃ (a b : ℕ) (w : Fin a → ℤ) (v : Fin b → ℤ)
    (x : ∀ i, M.obj.obj (⟨U, w i⟩ : X.Site))
    (c : ∀ i j, (⟨U, w i⟩ : X.Site) ⟶ ⟨U, v j⟩),
    ∀ A : X.Site, U ≤ A.pos →
      (∀ y : M.obj.obj A, ∃ f : ∀ i, (⟨U, w i⟩ : X.Site) ⟶ A,
        ∑ i, M.obj.map (f i) (x i) = y) ∧
      ∀ f : ∀ i, (⟨U, w i⟩ : X.Site) ⟶ A,
        ∑ i, M.obj.map (f i) (x i) = 0 ↔
          ∃ g : ∀ j, (⟨U, v j⟩ : X.Site) ⟶ A, ∀ i, f i = ∑ j, c i j ≫ g j

variable (X) in
/-- The objects of the derived category with bounded coherent cohomology: zero cohomology outside
a finite range of degrees, and coherent cohomology in each degree.

See more: standard textbooks
Convention: X may be any diagram of graded rings; on that of a stable affine cover of a smooth variety, closed under intersection, these are the complexes of modules quasi-isomorphic to bounded complexes of equivariant coherent sheaves. -/
def isBoundedCoherent : ObjectProperty (DerivedCategory X.Modules) := fun A =>
  (∃ a b : ℤ, ∀ i, i < a ∨ b < i →
    IsZero ((DerivedCategory.homologyFunctor X.Modules i).obj A)) ∧
  ∀ i, IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj A)

variable (X) in
/-- **The bounded derived category of equivariant coherent sheaves**: the full subcategory of the
derived category of all modules on the cover whose objects have bounded coherent cohomology.

See more: standard textbooks
Convention: the full subcategory of the derived category of all modules on the cover with bounded coherent cohomology, a standard form of the bounded derived category of coherent sheaves. X may be any diagram of graded rings; a smooth variety gives that of a stable affine cover closed under intersection. -/
abbrev BoundedCoherentDerived : Type 1 := (isBoundedCoherent X).FullSubcategory

/-- An object of the bounded derived category, as an object of the derived category of all
modules. -/
def BoundedCoherentDerived.toDerivedCategory (A : BoundedCoherentDerived X) :
    DerivedCategory X.Modules := A.obj

namespace Site

/-- Lowering every weight by `m`. -/
def shiftWeight (m : ℤ) : X.Site ⥤ X.Site where
  obj A := ⟨A.pos, A.wt - m⟩
  map {A B} f := ⟨f.1, by
    obtain ⟨h₁, h₂⟩ := f.2
    exact ⟨by simpa using h₁, h₂⟩⟩
  map_id A := rfl
  map_comp f g := rfl

/-- The functor keeps the function of a morphism. -/
theorem shiftWeight_map_val (m : ℤ) {A B : X.Site} (f : A ⟶ B) :
    (((shiftWeight m).map f).1 : X.ring B.pos) = f.1 :=
  Subtype.coe_mk f.1 (show f.1 ∈ homSubmodule (⟨A.pos, A.wt - m⟩ : X.Site) ⟨B.pos, B.wt - m⟩ from
    ⟨(sub_sub_sub_cancel_right B.wt A.wt m).symm ▸ f.2.1, f.2.2⟩)

instance (m : ℤ) : (shiftWeight (X := X) m).Additive where
  map_add {A B f g} := Subtype.ext <| by
    refine (shiftWeight_map_val m (f + g)).trans ?_
    exact (congrArg₂ (· + ·) (shiftWeight_map_val m f) (shiftWeight_map_val m g)).symm

instance (m : ℤ) : (shiftWeight (X := X) m).Linear ℂ where
  map_smul {A B} f r := Subtype.ext <| by
    refine (shiftWeight_map_val m (r • f)).trans ?_
    exact (congrArg (r • ·) (shiftWeight_map_val m f)).symm

end Site

variable (X)

/-- **The twist by a character** of an equivariant sheaf: its tensor product with `t ↦ t ^ m`. The
part of weight `j` of the twist of `M` is the part of weight `j - m` of `M`.

See more: standard textbooks
Convention: t acts on the part of weight j by t ^ j. The twist by m is the tensor product with the character t ↦ t ^ m, so it raises weights by m; the grading shift {m} of Cautis and Kamnitzer, which lowers weights by m, is the twist by -m. -/
def twist (m : ℤ) : X.Modules ⥤ X.Modules := Linear.RightModule.restrict (Site.shiftWeight m)

instance (m : ℤ) : (X.twist m).Additive :=
  inferInstanceAs (Linear.RightModule.restrict (k := ℂ) (Site.shiftWeight (X := X) m)).Additive

instance (m : ℤ) : PreservesFiniteLimits (X.twist m) :=
  inferInstanceAs (PreservesFiniteLimits
    (Linear.RightModule.restrict (k := ℂ) (Site.shiftWeight (X := X) m)))

instance (m : ℤ) : PreservesFiniteColimits (X.twist m) :=
  inferInstanceAs (PreservesFiniteColimits
    (Linear.RightModule.restrict (k := ℂ) (Site.shiftWeight (X := X) m)))

/-- **The twist by a character** on the derived category: the tensor product with `t ↦ t ^ m` in
every degree.

See more: standard textbooks
Convention: t acts on the part of weight j by t ^ j. The twist by m is the tensor product with the character t ↦ t ^ m, so it raises weights by m; the grading shift {m} of Cautis and Kamnitzer, which lowers weights by m, is the twist by -m. -/
def derivedTwist (m : ℤ) : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (X.twist m).mapDerivedCategory

end AlgebraicGeometry.GradedRingDiagram

end
