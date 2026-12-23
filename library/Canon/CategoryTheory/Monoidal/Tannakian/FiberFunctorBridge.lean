import Canon.CategoryTheory.Monoidal.Tannakian.FiberFunctor
import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Dimension

universe w v u

namespace CategoryTheory

open MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- A fibre functor over `k` with values in `k` (Fontaine's carrier) as a fibre functor with
values in the tensor category `FGModuleCat k` (Ginzburg's carrier): the same functor and
structure, the scalar law `F (c • f) = algebraMap k k c • F f` read as `k`-linearity.

See more: none; library plumbing between the two carriers; quotes nothing.
Catalogue: none; auxiliary to rt-def-fibre-functor. -/
def FiberFunctorOver.toWithValues (F : FiberFunctorOver k k C) :
    FiberFunctorWithValues k C (FGModuleCat.{w} k) where
  toFunctor := F.toFunctor
  braided := F.braided
  additive := F.additive
  linear := ⟨fun f c => F.map_smul c f⟩
  faithful := F.faithful
  preservesFiniteLimits := F.preservesFiniteLimits
  preservesFiniteColimits := F.preservesFiniteColimits

/-- A fibre functor with values in `FGModuleCat k` (Ginzburg's carrier) as a fibre functor over
`k` with values in `k` (Fontaine's carrier): `k`-linearity read as the scalar law through
`algebraMap k k`.

See more: none; library plumbing between the two carriers; quotes
nothing.
Catalogue: none; auxiliary to rt-def-fibre-functor. -/
def FiberFunctorWithValues.toOver (F : FiberFunctorWithValues k C (FGModuleCat.{w} k)) :
    FiberFunctorOver k k C where
  toFunctor := F.toFunctor
  braided := F.braided
  additive := F.additive
  map_smul c f := F.toFunctor.map_smul c f
  faithful := F.faithful
  preservesFiniteLimits := F.preservesFiniteLimits
  preservesFiniteColimits := F.preservesFiniteColimits

/-- A fibre functor with values in `FGModuleCat k` with its braiding forgotten: an exact faithful
`k`-linear tensor functor `C ⥤ Vec`, a fibre functor in the sense of Etingof–Nikshych–Ostrik.

See more: none; library plumbing from Ginzburg's carrier to `CategoryTheory.FiberFunctor`; quotes
nothing.
Catalogue: none; auxiliary to rt-def-fibre-functor. -/
def FiberFunctorWithValues.toFiberFunctor (F : FiberFunctorWithValues k C (FGModuleCat.{w} k)) :
    FiberFunctor k C where
  toFunctor := F.toFunctor
  monoidal := inferInstance
  linear := F.linear
  faithful := F.faithful
  preservesFiniteLimits := F.preservesFiniteLimits
  preservesFiniteColimits := F.preservesFiniteColimits

end CategoryTheory
