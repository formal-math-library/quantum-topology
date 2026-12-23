import Canon.ClassicalLanglands.AbelianVariety.Dual
import Canon.ClassicalLanglands.QuasiCoherentDerived
import Canon.ClassicalLanglands.QuasiCoherentFamily
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.CoCartesian
import Canon.InfinityCat.EquivalentOver
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.KrullDimension

/-!
# The Fourier–Mukai equivalence for abelian varieties

The integral functor whose kernel is the Poincaré bundle of an abelian variety and its dual.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj Simplicial

namespace AlgebraicGeometry

open Scheme

/-- Mukai's equivalence.  An abelian variety `A` of dimension `g` over an algebraically closed
field of characteristic zero has a dual `(B, P)`, with `P` trivial on `A × 0`, and the derived
infinity-categories of quasi-coherent sheaves on quasi-compact separated `k`-schemes form a
coCartesian family.
The integral functor `Φ : D(A) → D(B)` with kernel `P` is a `k`-linear equivalence of stable
infinity-categories, the reverse functor `Ψ` satisfies `Ψ Φ ≅ [-1]^*[-g]`, bounded complexes
with coherent cohomology correspond, and `Φ` turns convolution into the tensor product.

Catalogue: qt-thm-w-gl-mukai-equivalence
First proved or stated (we believe): Mukai (1981), Duality between D(X) and D(X̂) with its application to Picard sheaves. -/
theorem mukai_equivalence (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (A : Over (Spec (CommRingCat.of k))) [GrpObj A] [IsAbelianVariety A] (g : ℕ)
    (hg : topologicalKrullDim A.left = g) :
    (∃ (B : Over (Spec (CommRingCat.of k))) (_ : GrpObj B) (P : RigidifiedLineBundle η[A] B),
      IsDualAbelianVariety A B P ∧ P.IsTensorLaw ∧ IsAbelianVariety B ∧
        Nonempty ((Scheme.Modules.pullback (lift (𝟙 A) (toUnit A ≫ η[B])).left).obj P.bundle.1 ≅
          SheafOfModules.unit A.left.ringCatSheaf)) ∧
    (∃ (E : SSet.{u + 1})
      (L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E)
      (q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))),
      IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q) ∧
    ∀ (B : Over (Spec (CommRingCat.of k))) [GrpObj B] [IsAbelianVariety B]
      (P : RigidifiedLineBundle η[A] B), IsDualAbelianVariety A B P → P.IsTensorLaw →
    ∀ (E : SSet.{u + 1})
      (L : nerve (KFlatTuple (quasicompactSeparated (Spec (CommRingCat.of k)))) ⟶ E)
      (q : E ⟶ operatorBase (quasicompactSeparated (Spec (CommRingCat.of k)))),
      IsDerivedQCohFamily (quasicompactSeparated (Spec (CommRingCat.of k))) L q →
      InfinityCat.IsCoCartesianFibration q ∧
      let S : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨𝟙_ (Over (Spec (CommRingCat.of k))),
          ⟨inferInstanceAs (QuasiCompact (𝟙 _)), inferInstanceAs (IsSeparated (𝟙 _))⟩⟩
      let X : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨A, ⟨inferInstanceAs (QuasiCompact A.hom), inferInstanceAs (IsSeparated A.hom)⟩⟩
      let Y : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨B, ⟨inferInstanceAs (QuasiCompact B.hom), inferInstanceAs (IsSeparated B.hom)⟩⟩
      let XY : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨A ⊗ B, ⟨inferInstanceAs (QuasiCompact (Limits.pullback.fst A.hom B.hom ≫ A.hom)),
          inferInstanceAs (IsSeparated (Limits.pullback.fst A.hom B.hom ≫ A.hom))⟩⟩
      let XX : (quasicompactSeparated (Spec (CommRingCat.of k))).FullSubcategory :=
        ⟨A ⊗ A, ⟨inferInstanceAs (QuasiCompact (Limits.pullback.fst A.hom A.hom ≫ A.hom)),
          inferInstanceAs (IsSeparated (Limits.pullback.fst A.hom A.hom ≫ A.hom))⟩⟩
      let p₁ : XY ⟶ X := ObjectProperty.homMk (fst A B)
      let p₂ : XY ⟶ Y := ObjectProperty.homMk (snd A B)
      let r₁ : XX ⟶ X := ObjectProperty.homMk (fst A A)
      let r₂ : XX ⟶ X := ObjectProperty.homMk (snd A A)
      let m : XX ⟶ X := ObjectProperty.homMk μ[A]
      let neg : X ⟶ X := ObjectProperty.homMk ι[A]
      let a : X ⟶ S := ObjectProperty.homMk (toUnit A)
      let b : Y ⟶ S := ObjectProperty.homMk (toUnit B)
      ∃ (Φ : (derivedQCoh q X : SSet.{u + 1}) ⟶ derivedQCoh q Y)
        (Ψ : (derivedQCoh q Y : SSet.{u + 1}) ⟶ derivedQCoh q X),
        (∃ c, IsSheafInDegree q L (X := XY) P.bundle.1 0 c ∧ IsIntegralFunctor q p₁ p₂ c Φ ∧
          IsIntegralFunctor q p₂ p₁ c Ψ) ∧
        InfinityCat.IsEquivalence Φ ∧
        SSet.IsStableCategory (derivedQCoh q X : SSet.{u + 1}) ∧
        SSet.IsStableCategory (derivedQCoh q Y : SSet.{u + 1}) ∧
        IsBaseLinear q a b Φ ∧
        (∃ N T, IsDerivedPullback q neg N ∧ IsShiftFunctor q L (-(g : ℤ)) T ∧
          InfinityCat.AreNaturallyEquivalentOver
            (SSet.stdSimplex.isTerminalObj₀.from (derivedQCoh q X : SSet.{u + 1}))
            (Φ ≫ Ψ) (N ≫ T)) ∧
        (∀ x, HasBoundedCoherentCohomology q L x ↔
          HasBoundedCoherentCohomology q L (Φ.app _ x)) ∧
        ∃ (G : (derivedQCoh q X : SSet.{u + 1}) ⊗ (derivedQCoh q X : SSet.{u + 1}) ⟶
            derivedQCoh q XX)
          (R : (derivedQCoh q XX : SSet.{u + 1}) ⟶ derivedQCoh q X)
          (T : (derivedQCoh q Y : SSet.{u + 1}) ⊗ (derivedQCoh q Y : SSet.{u + 1}) ⟶
            derivedQCoh q Y),
          IsExternalTensor q r₁ r₂ G ∧ IsDerivedPushforward q m R ∧ IsDerivedTensor q Y T ∧
            InfinityCat.AreNaturallyEquivalentOver
              (SSet.stdSimplex.isTerminalObj₀.from (derivedQCoh q Y : SSet.{u + 1}))
              (G ≫ R ≫ Φ) ((Φ ⊗ₘ Φ) ≫ T) := sorry

end AlgebraicGeometry
