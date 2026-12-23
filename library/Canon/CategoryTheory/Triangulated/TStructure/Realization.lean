import Canon.Algebra.Homology.DerivedCategory.Filtered
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Triangulated.TStructure.Heart
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

universe w v u v' u'

open CategoryTheory Limits

namespace FilteredDerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- The graded-piece functor `Gr^p_F : DFA ⥤ DA`, `(K, F) ↦ F^p K / F^{p+1} K` for a finite
decreasing filtration `F`: the functor `CochainComplex.gr p` followed by the localisation
`DerivedCategory.Q`, descended to the filtered derived category (filtered quasi-isomorphisms
are by definition those inducing quasi-isomorphisms on every `Gr^p`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, formula (3.1.2.1).
Catalogue: rt-con-associated-graded-functor. -/
noncomputable def gr (p : ℤ) : FilteredDerivedCategory C ⥤ DerivedCategory C :=
  Localization.Construction.lift
    ((CochainComplex.IsFiniteFiltration C).ι ⋙ CochainComplex.gr p ⋙ DerivedCategory.Q)
    (fun _ _ _ hf => (DerivedCategory.isIso_Q_map_iff_quasiIso C _).2 (hf p))

end FilteredDerivedCategory

namespace DerivedCategory.Bounded

variable (H : Type u') [Category.{v'} H] [Abelian H] [HasDerivedCategory.{w} H]

/-- The functor `A ↦ A[-n]` from `H` to the bounded derived category `Dᵇ(H)`: the complex with
`A` in degree `n` and zero elsewhere (`DerivedCategory.singleFunctor H n`, which lands in `Dᵇ(H)`).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.14.
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
noncomputable def singleFunctor (n : ℤ) : H ⥤ DerivedCategory.Bounded H :=
  ObjectProperty.lift _ (DerivedCategory.singleFunctor H n)
    (fun _ => ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩)

end DerivedCategory.Bounded

namespace CategoryTheory.Triangulated.TStructure

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (t : TStructure D) (H : Type u') [Category.{v'} H] [Abelian H] [t.Heart H]
  [HasDerivedCategory.{w} H]

/-- The canonical isomorphisms `^pH^i (real K) ≅ H^i(K)` (`K` in `Dᵇ(H)`, `i ∈ ℤ`) for a
realization functor `real : Dᵇ(H) ⥤ D` of the heart `H` of `t`, commuting with the shifts,
where `^pH^i X = τ≥0 τ≤0 (X[i])` and `H^i(K)` is the cohomology of the complex `K`, an object
of `H` viewed in `D`. The data: the identification `heartIso : real(A[0]) ≅ A` of `real` on the
heart, and natural isomorphisms `iso i` for every `i`; the law `iso_single` singles out the
canonical ones in every degree: on `A[-n] = A[0]⟦-n⟧`, `iso n` is the composite of
`τ≥0 τ≤0 A ≅ A` (`A` in the heart), `heartIso`, `real(A[0]⟦-n⟧)⟦n⟧ ≅ real(A[0])` (through
`real.commShiftIso`) and `H^n(A[0]⟦-n⟧) ≅ H^0(A[0]) ≅ A`. By naturality (every bounded `K` is
joined to `H^n(K)[-n]` by morphisms inducing isomorphisms on `H^n`), this determines every
`iso n` from `heartIso`. `real` is a parameter: its construction (3.1.10) needs a filtered
triangulated category over `D`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §3.1.14.
Catalogue: rt-con-canonical-isomorphisms-between-cohomology-functors-h-i-real. -/
structure RealizationCohomologyIso (real : DerivedCategory.Bounded H ⥤ D) [real.CommShift ℤ]
    where
  /-- `real` restricted to the heart (complexes concentrated in degree `0`) is the inclusion. -/
  heartIso : DerivedCategory.Bounded.singleFunctor H 0 ⋙ real ≅ t.ιHeart
  /-- `^pH^i (real K) ≅ H^i(K)`, naturally in `K`. -/
  iso (i : ℤ) : real ⋙ shiftFunctor D i ⋙ t.truncGELE 0 0 ≅
    DerivedCategory.Bounded.ι ⋙ DerivedCategory.homologyFunctor H i ⋙ t.ιHeart
  /-- Normalisation in degree `n`: on `A[0]⟦-n⟧`, `iso n` is induced by `heartIso`, the
  shift-commutation of `real` and `H^n(A[0]⟦-n⟧) ≅ H^0(A[0]) ≅ A`. -/
  iso_single (n : ℤ) (A : H) :
    inv ((t.truncLEι 0).app (t.ιHeart.obj A)) ≫
      (t.truncGEπ 0).app ((t.truncLE 0).obj (t.ιHeart.obj A)) ≫
      (t.truncGELE 0 0).map (heartIso.inv.app A ≫
        (shiftFunctorCompIsoId D (-n) n (neg_add_cancel n)).inv.app _ ≫
        (shiftFunctor D n).map ((real.commShiftIso (-n)).inv.app
          ((DerivedCategory.Bounded.singleFunctor H 0).obj A))) ≫
        (iso n).hom.app ((shiftFunctor _ (-n)).obj
          ((DerivedCategory.Bounded.singleFunctor H 0).obj A)) =
      t.ιHeart.map ((DerivedCategory.singleFunctorCompHomologyFunctorIso H 0).inv.app A ≫
        ((DerivedCategory.homologyFunctor H 0).shiftIso (-n) n 0 (neg_add_cancel n)).inv.app
          ((DerivedCategory.singleFunctor H 0).obj A) ≫
        (DerivedCategory.homologyFunctor H n).map
          ((DerivedCategory.Bounded.ι.commShiftIso (-n)).inv.app
            ((DerivedCategory.Bounded.singleFunctor H 0).obj A)))

end CategoryTheory.Triangulated.TStructure
