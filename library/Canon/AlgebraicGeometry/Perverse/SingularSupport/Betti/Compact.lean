import Canon.AlgebraicGeometry.Perverse.SingularSupport.Betti
import Canon.AlgebraicGeometry.Perverse.SingularSupport.SheafFamily
import Canon.AlgebraicGeometry.Stack.Artin.Geometric
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

universe w v u

open ComplementaryLemmas CategoryTheory Limits Opposite SatakeTheory

noncomputable section

namespace AlgebraicGeometry

namespace MicrolocalSheafTheory

/-- A conical Zariski-closed subset `N ⊆ T*Y` of the cotangent bundle of an algebraic stack
`Y = [U/R]`, recorded by its pullback `N_U ⊆ T*U` to the atlas: `N_U` is closed and conical, and it
descends to `T*[U/R]`, i.e. its pullbacks along source and target agree in `T*R`. -/
abbrev _root_.ComplementaryLemmas.ArtinStack.ConicalSubset {k : Type u} [Field k]
    (𝒳 : ArtinStack (Spec (.of k))) : Type u :=
  {N : Set (CotangentVector (ArtinStack.atlas 𝒳)) // IsClosed N ∧ IsConical N ∧
    codiffImage (ArtinStack.source 𝒳) N = codiffImage (ArtinStack.target 𝒳) N}

variable {k : Type u} [Field k] (P : MicrolocalSheafTheory.{w, v, u} k) [SheafFamily P]
  (𝒳 : ArtinStack (Spec (.of k)))

/-- `Shv(Y)` for an algebraic stack `Y = [U/R]` over a sheaf theory `Shv` on schemes: the limit
`lim_S Shv(S)` over the affine schemes `S → Y`, with the `!`-pullbacks as transition functors. It is
the limit of the ∞-categories `Shv(S)`; recorded is its homotopy category, a triangulated category.
The affine schemes over `Y` are taken with a lift to the atlas `U`; by descent along smooth
coverings this gives the same limit, whatever the presentation.
See more: agkrrv-restricted-variation, §F.1.1–F.1.2.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
def SheavesOnStack : Type (u + 1) :=
  StableHomotopy (isStableCategory_stackSheaves P 𝒳)

namespace SheavesOnStack

instance : Category (P.SheavesOnStack 𝒳) :=
  inferInstanceAs (Category (StableHomotopy (isStableCategory_stackSheaves P 𝒳)))

instance : CategoryTheory.Limits.HasZeroObject (P.SheavesOnStack 𝒳) :=
  inferInstanceAs (CategoryTheory.Limits.HasZeroObject
    (StableHomotopy (isStableCategory_stackSheaves P 𝒳)))

instance : Preadditive (P.SheavesOnStack 𝒳) :=
  inferInstanceAs (Preadditive (StableHomotopy (isStableCategory_stackSheaves P 𝒳)))

instance : HasShift (P.SheavesOnStack 𝒳) ℤ :=
  inferInstanceAs (HasShift (StableHomotopy (isStableCategory_stackSheaves P 𝒳)) ℤ)

instance (n : ℤ) : (shiftFunctor (P.SheavesOnStack 𝒳) n).Additive :=
  inferInstanceAs (shiftFunctor (StableHomotopy (isStableCategory_stackSheaves P 𝒳)) n).Additive

instance : CategoryTheory.Pretriangulated (P.SheavesOnStack 𝒳) :=
  inferInstanceAs (CategoryTheory.Pretriangulated
    (StableHomotopy (isStableCategory_stackSheaves P 𝒳)))

variable {P 𝒳}

/-- The `!`-pullback `f^! : Shv(Y) → Shv(S)` along an affine chart `f : S → U → Y`.
See more: agkrrv-restricted-variation, §F.1.1–F.1.2.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
def upperShriek {S : Over (Spec (.of k))} [hS : IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳) :
    P.SheavesOnStack 𝒳 ⥤ P.Shv S :=
  StableHomotopy.map _ (SheafFamily.isStable (P := P) ⟨S, hS⟩)
    (familyLimit.eval _ (AffineChart.toAffine 𝒳) ⟨⟨S, hS⟩, f⟩) ⋙
      (SheafFamily.homotopyCategory (P := P) ⟨S, hS⟩).functor

/-- The `!`-pullback `φ^! : Shv(Z) → Shv(Y)` along a map `φ : Y → Z` of algebraic stacks.
See more: agkrrv-restricted-variation, §F.1.1–F.1.2.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
def pullback {𝒴 : ArtinStack (Spec (.of k))} (φ : 𝒳.Hom 𝒴) :
    P.SheavesOnStack 𝒴 ⥤ P.SheavesOnStack 𝒳 :=
  StableHomotopy.map _ _ (stackSheaves.pullback P φ)

/-- `Shv(Y)^constr`: the objects `F` whose `!`-pullback `f^!F` along every smooth affine chart
`f : S → U → Y` is constructible, i.e. compact in `Shv(S)`.
See more: agkrrv-restricted-variation, §F.7.1.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
def constructible : ObjectProperty (P.SheavesOnStack 𝒳) := fun F =>
  ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳), Smooth f.left →
    IsHomCoproductCompact ((upperShriek f).obj F)

/-- `Shv_N(Y) ⊆ Shv(Y)` for a conical Zariski-closed `N ⊆ T*Y`: the objects `F` with
`SingSupp(f^!F) ⊆ f°N` for every smooth affine chart `f`.
See more: agkrrv-restricted-variation, §F.7.1.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
def withSingSupp (N : ArtinStack.ConicalSubset 𝒳) : ObjectProperty (P.SheavesOnStack 𝒳) := fun F =>
  ∀ (S : Over (Spec (.of k))) [IsAffine S.left] (f : S ⟶ ArtinStack.atlas 𝒳), Smooth f.left →
    P.singSupp ((upperShriek f).obj F) ⊆ codiffImage f N.1

/-- `Shv_N(Y)^access ⊆ Shv_N(Y)` for `Y` quasi-compact: the part of `Shv_N(Y)` that is generated
under colimits by `Shv_N(Y)^constr = Shv_N(Y) ∩ Shv(Y)^constr`, i.e. the objects of `Shv_N(Y)` lying
in every iso-closed triangulated subcategory closed under coproducts that contains
`Shv_N(Y)^constr`.
See more: agkrrv-restricted-variation, §F.7.1.
Catalogue: rt-def-accessible-singular-support-category-quasi-compact-stack. -/
def accessible (_hY : 𝒳.IsQuasiCompact) (N : ArtinStack.ConicalSubset 𝒳) :
    ObjectProperty (P.SheavesOnStack 𝒳) :=
  withSingSupp N ⊓ sInf {Q | constructible ⊓ withSingSupp N ≤ Q ∧
    Q.IsClosedUnderIsomorphisms ∧ Q.IsTriangulated ∧
    ∀ J : Type u, Q.IsClosedUnderColimitsOfShape (Discrete J)}

/-- The compact generators of `Shv(Y)`: the objects isomorphic to `f_!(F_S)` for a smooth affine
chart `f : S → U → Y` and `F_S ∈ Shv(S)^c` compact, i.e. those that corepresent the functor
`Hom(F_S, f^!(-))`.
See more: agkrrv-restricted-variation, §F.1.1–F.1.2.
Catalogue: rt-con-compact-generators-shv-explicit-description-algebraic-stacks. -/
def compactGenerators : ObjectProperty (P.SheavesOnStack 𝒳) := fun G =>
  ∃ (S : Over (Spec (.of k))) (_ : IsAffine S.left) (f : S ⟶ ArtinStack.atlas 𝒳) (F : P.Shv S),
    Smooth f.left ∧ IsHomCoproductCompact F ∧
      Nonempty ((upperShriek f ⋙ coyoneda.obj (op F)).CorepresentableBy G)

end SheavesOnStack

end MicrolocalSheafTheory

end AlgebraicGeometry
