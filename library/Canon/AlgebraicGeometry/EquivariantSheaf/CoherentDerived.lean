/-
Twists, pullbacks and tensor products of complexes of equivariant coherent sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.BoundedDerived
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherentDerived.Equivalence
import Mathlib.CategoryTheory.EssentialImage

/-!
# Twists, pullbacks and tensor products of complexes of coherent sheaves

A bounded complex of coherent sheaves is also a complex of modules on the cover.  This makes `D(X)`
a full subcategory of the derived category of all modules, in which pullbacks and tensor products
are derived by resolutions; they preserve `D(X)`.

## Main definitions

* `FurtherTheory.EquivariantSheaf.toModules`: the inclusion of `D(X)`.
* `FurtherTheory.EquivariantSheaf.twist`: the twist `{k}`.
* `FurtherTheory.EquivariantSheaf.ofSheaf`: a coherent sheaf as a complex.
* `FurtherTheory.EquivariantSheaf.pullback`, `FurtherTheory.EquivariantSheaf.tensor`: the derived
  pullback and tensor product.
-/

open CategoryTheory AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram (IsCoherent Map Site derivedPullback derivedTensor
  isBoundedCoherent isBoundedCoherent_derivedTwist)

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q]

section Inclusion

variable (X : GradedRingDiagram P) [IsSmoothVariety X]

/-- A bounded complex of coherent sheaves as a complex of modules on the cover. -/
def toModules : BoundedDerived X ⥤ DerivedCategory X.Modules :=
  DerivedCategory.Bounded.ι ⋙ (isCoherent X).ι.mapDerivedCategory

instance : (toModules X).Full := (full_and_faithful_boundedCoh X).1

instance : (toModules X).Faithful := (full_and_faithful_boundedCoh X).2

/-- The complexes of modules that come from `D(X)` are those with bounded coherent cohomology. -/
theorem essImage_toModules : (toModules X).essImage = isBoundedCoherent X :=
  essImage_boundedCoh X

variable {X}

theorem mem_essImage_toModules {K : DerivedCategory X.Modules} (hK : isBoundedCoherent X K) :
    (toModules X).essImage K :=
  (congrFun (essImage_toModules X) K).symm ▸ hK

theorem isBoundedCoherent_toModules (K : BoundedDerived X) :
    isBoundedCoherent X ((toModules X).obj K) :=
  congrFun (essImage_toModules X) _ ▸ (toModules X).obj_mem_essImage K

variable (X) in
/-- Coherent sheaves as complexes in the degree `n`. -/
def single (n : ℤ) : Coh X ⥤ BoundedDerived X :=
  ObjectProperty.lift _ (DerivedCategory.singleFunctor (Coh X) n) fun M =>
    ⟨⟨n, inferInstanceAs (DerivedCategory.IsGE ((DerivedCategory.singleFunctor _ n).obj M) n)⟩,
      ⟨n, inferInstanceAs (DerivedCategory.IsLE ((DerivedCategory.singleFunctor _ n).obj M) n)⟩⟩

end Inclusion

variable {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} [IsSmoothVariety X] [IsSmoothVariety Y]

/-- Lowering the weights by `k`, on complexes of modules. -/
abbrev lowerWeight (k : ℤ) : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (Linear.RightModule.restrict (k := ℂ) (Site.shiftWeight (X := X) (-k))).mapDerivedCategory

theorem mem_essImage_twist (k : ℤ) (K : BoundedDerived X) :
    (toModules X).essImage ((toModules X ⋙ lowerWeight k).obj K) :=
  mem_essImage_toModules (isBoundedCoherent_derivedTwist (isBoundedCoherent_toModules K) (-k))

/-- **The twist `{k}`** of complexes of equivariant sheaves: the part of weight `j` of `F{k}` is the
part of weight `j + k` of `F`, so that a section `f` of `F`, as a section `f'` of `F{k}`, has
`t • f' = t ^ (-k) (t • f)`.

See more: cautis-kamnitzer-knot-homology-derived p.5 -/
def twist (k : ℤ) : BoundedDerived X ⥤ BoundedDerived X :=
  Functor.essImage.liftFunctor (toModules X ⋙ lowerWeight k) (toModules X) (mem_essImage_twist k)

/-- **A coherent sheaf as an object of `D(X)`**: the complex `F[-n]{k}`, which has `F{k}` in the
degree `n` and zero in the others.

See more: standard textbooks -/
def ofSheaf (F : X.Modules) (hF : IsCoherent F) (n k : ℤ) : BoundedDerived X :=
  (twist k).obj ((single X n).obj ⟨F, hF⟩)

theorem mem_essImage_pullback (φ : Map X Y) (K : BoundedDerived Y) :
    (toModules X).essImage ((toModules Y ⋙ derivedPullback φ).obj K) :=
  mem_essImage_toModules (isBoundedCoherent_derivedPullback φ (isBoundedCoherent_toModules K))

/-- **The derived pullback** along an equivariant morphism.

See more: cautis-kamnitzer-knot-homology-derived p.9 -/
def pullback (φ : Map X Y) : BoundedDerived Y ⥤ BoundedDerived X :=
  Functor.essImage.liftFunctor (toModules Y ⋙ derivedPullback φ) (toModules X)
    (mem_essImage_pullback φ)

theorem mem_essImage_tensor (K L : BoundedDerived X) : (toModules X).essImage
    ((toModules X ⋙ (derivedTensor X).flip.obj ((toModules X).obj L)).obj K) :=
  mem_essImage_toModules (isBoundedCoherent_derivedTensor (isBoundedCoherent_toModules K)
    (isBoundedCoherent_toModules L))

/-- **The derived tensor product** with a complex `L`, as a functor of the other factor.

See more: cautis-kamnitzer-knot-homology-derived p.9 -/
def tensor (L : BoundedDerived X) : BoundedDerived X ⥤ BoundedDerived X :=
  Functor.essImage.liftFunctor (toModules X ⋙ (derivedTensor X).flip.obj ((toModules X).obj L))
    (toModules X) (mem_essImage_tensor · L)

end FurtherTheory.EquivariantSheaf

end
