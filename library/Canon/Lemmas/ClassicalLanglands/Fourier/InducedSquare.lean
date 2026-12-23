import Canon.Lemmas.Algebra.Homology.DerivedCategory.DescendSquare
import Canon.Lemmas.ClassicalLanglands.Fourier.FibrationPushforward
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerAbelian
import Canon.Lemmas.SatakeTheory.RankOne.Algebra.Homology.DerivedCategory.QuasiIsoSquare
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Equivalences out of derived categories of D-modules on an abelian variety

Let `π : S ⟶ B` be flat and affine, `T` a functor from complexes of quasi-coherent D-modules on an
abelian variety `A` to complexes of quasi-coherent modules on `S`, `M` one from complexes of
quasi-coherent modules on `A` to those on `B`, and `e : M (K) ⟶ π_* T (K)` a natural map. If
`M` induces an equivalence, `e` and its mate are quasi-isomorphisms at induced complexes and
inverse images along `π` generate, then `T` induces an equivalence of derived categories.

## Main results

* `ClassicalLanglands.isEquivalence_descend_of_induced`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe w₁ w₂ w₃ w₄ u

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry
open SatakeTheory.RankOne (IsQuasiIsoSquare)

namespace ClassicalLanglands

/-- A square of functors out of complexes of D-modules, written with the zero maps of sheaves. -/
theorem isQuasiIsoSquare_dModule {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {B S : Scheme.{u}} {l₀ : (Scheme.Modules.qcProp X.left).FullSubcategory ⥤ DModule X}
    {r₀ : DModule X ⥤ (Scheme.Modules.qcProp X.left).FullSubcategory} [l₀.Additive] [r₀.Additive]
    {l₁ : (Scheme.Modules.qcProp B).FullSubcategory ⥤ (Scheme.Modules.qcProp S).FullSubcategory}
    {r₁ : (Scheme.Modules.qcProp S).FullSubcategory ⥤ (Scheme.Modules.qcProp B).FullSubcategory}
    [l₁.Additive] [r₁.Additive] (adj₀ : l₀ ⊣ r₀) (adj₁ : l₁ ⊣ r₁)
    {M : CochainComplex (Scheme.Modules.qcProp X.left).FullSubcategory ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp B).FullSubcategory ℤ}
    {T : CochainComplex (DModule X) ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp S).FullSubcategory ℤ}
    (e : r₀.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ r₁.mapHomologicalComplex (ComplexShape.up ℤ))
    (hmate : ∀ K, QuasiIso ((adj₁.mapComplexes.homEquiv _ _).symm
      (M.map (Y := (r₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
        (adj₀.mapComplexes.unit.app K) ≫ e.app _)))
    (he : ∀ K, QuasiIso (e.app ((l₀.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))) :
    IsQuasiIsoSquare adj₀ adj₁ e :=
  ⟨hmate, he⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [Smooth A.hom]
  {B S : Scheme.{u}} {π : S ⟶ B} [IsAffineHom π] [Flat π]
  [HasDerivedCategory.{w₁} (Scheme.Modules.qcProp A.left).FullSubcategory]
  [HasDerivedCategory.{w₂} (DModule A)]
  [HasDerivedCategory.{w₃} (Scheme.Modules.qcProp B).FullSubcategory]
  [HasDerivedCategory.{w₄} (Scheme.Modules.qcProp S).FullSubcategory]

/-- A functor of complexes of D-modules compatible with one of complexes of modules that induces
an equivalence induces an equivalence, if inverse images along `π` generate. -/
theorem isEquivalence_descend_of_induced
    {M : CochainComplex (Scheme.Modules.qcProp A.left).FullSubcategory ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp B).FullSubcategory ℤ}
    [CochainComplex.MapsQuasiIsos M] [(CochainComplex.descend M).IsEquivalence]
    {T : CochainComplex (DModule A) ℤ ⥤
      CochainComplex (Scheme.Modules.qcProp S).FullSubcategory ℤ}
    [CochainComplex.MapsQuasiIsos T] [T.CommShift ℤ] [CochainComplex.MapsConeTriangles T]
    {e : (forgetQuasicoherent A).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ M ⟶
      T ⋙ (Scheme.Modules.qcPushforward π).mapHomologicalComplex (ComplexShape.up ℤ)}
    (h : IsQuasiIsoSquare (induceQuasicoherentAdjunction A)
      (Scheme.Modules.qcPullbackPushforwardAdjunction π) e)
    (hπ : ObjectProperty.TriangulatedGenerates
      (Scheme.Modules.qcPullback π).mapDerivedCategory.essImage) :
    (CochainComplex.descend T).IsEquivalence :=
  h.isEquivalence_descend (triangulatedGenerates_induced_abelianVariety A) hπ

end ClassicalLanglands

end
