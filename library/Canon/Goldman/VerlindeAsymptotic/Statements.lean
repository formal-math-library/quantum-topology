/-
The symplectic volume of the moduli space of flat connections as the leading Verlinde asymptotic:
statement.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.ClassicalLanglands.BasicLineBundle
import Canon.Goldman.LiouvilleMeasure
import Canon.Lie.Complexification
import Canon.Lie.ComplexificationDifferential
import Canon.Lie.RootLength
import Canon.Manifold.FrameVolume
import Canon.RepresentationTheory.WittenZeta
import Canon.StatementNotions.AmpleGeneratorProduct
import Canon.StatementNotions.ChernForm
import Canon.StatementNotions.PairingForm
import Canon.Surface.Basic
import Canon.Verlinde.Basic
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.SerreConstruction
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# The symplectic volume as the leading term of the Verlinde numbers

For a compact simply connected group `G` with its basic inner product and a closed surface with a
complex structure, the dimensions of the spaces of sections of the powers of the basic line bundle
on the stack of bundles grow like the symplectic volume of the space of flat connections times a
power of the level, and this volume is Witten's sum.

The objects whose existence is a theorem, the complexified group, the moduli space and the line
bundle, are asserted in the conclusion.  The form `ω = (1/4π²) ∫ ⟨a ∧ b⟩` is the pairing of a
fundamental cycle with the inner product divided by `4π²`, and its volume form is that of its
Liouville measure.
-/

open scoped Manifold ContDiff ENNReal TensorProduct DirectSum
open MeasureTheory CategoryTheory Limits AlgebraicGeometry ClassicalLanglands StatementNotions

noncomputable section

namespace Goldman

/-- **The symplectic volume of the moduli space of flat connections is the leading Verlinde
asymptotic.**  Let `G` be compact, connected and simply connected, `B` the inner product on its
Lie algebra in which long roots have square length `2` on each simple ideal, `e` an orthonormal
basis, `S` a closed oriented surface of genus `g ≥ 2` and `X` a complex curve with `X(ℂ) ≅ S`.
Let `n = (g - 1) dim G`.  Then:

* `G` has a complexification `Spec A`, whose Lie algebra carries the bilinear extension `b` of
  `-B`, and the complexified Lie algebra of `G` is the sum of the simple Lie algebras of Cartan
  data `C j`;
* the semistable bundles have a normal projective moduli space, whose complex points are
  `Hom(π₁ S, G)/G`; there the classes with centraliser `Z(G)` form a smooth manifold `M` of
  dimension `2n` that is open and dense, with the two-form `ω = (1/4π²) ∫ ⟨a ∧ b⟩`;
* the stack of bundles has a basic line bundle `L`, which is the external product of the ample
  generators of the simple factors of `G`, so for simple `G` the ample generator of the group of
  line bundles; some positive power of it descends to an ample line bundle on the moduli space, and
  a line bundle to which `L^k` descends has over `M` the Chern form `k ω`;
* the sections of `L^k` form a space of dimension `h k = ∏ j, number (C j) k g`, and equal those of
  a line bundle on the moduli space to which `L^k` descends;
* the Liouville measure `ν` of `ω` on that manifold has finite mass `Vol`, equal to
  `#Z(G) · Vol(G) ^ (2g-2) · (2π) ^ (-2n) · ∑ (dim V) ^ (2-2g)`, and
  `h k = Vol · k ^ n + O(k ^ (n-1))`.

Catalogue: qt-thm-w-symplectic-volume-of-the-flat-connection-moduli
Convention: the Verlinde number at level `k` multiplies over simple factors; `Hom/G` is the moduli space by a homeomorphism under which `kω` is the Chern form of the line bundles that `L^k` descends to; `ν` is zero off irreducible classes; a complex structure is a curve `X` with `X(ℂ)` homeomorphic to `S`.
First proved or stated (we believe): Witten (1991), On quantum gauge theories in two dimensions. -/
theorem symplecticVolume_eq_verlinde_leading
    {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (g : ℕ) (x : S)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
    [SimplyConnectedSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [MeasurableSpace G] [BorelSpace G] [LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G]
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (e : Fin (Module.finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G)
    (H : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G))
    (X : Over (Spec (CommRingCat.of ℂ))) [IsSmoothProjectiveCurve X.hom]
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) (hsymm : B.IsSymm)
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef)
    (hinv : ∀ h : G, B.comp (LieGroup.adRepresentation 𝓘(ℝ, E) G h)
      (LieGroup.adRepresentation 𝓘(ℝ, E) G h) = B)
    (he : ∀ i j, B (e i) (e j) = (Pi.single i 1 : Fin _ → ℝ) j)
    (hB : H.IsLongRootNormalized (-(B.baseChange ℂ)))
    (hX : Nonempty (analyticPoints X ≃ₜ S)) :
    let π := (FundamentalGroup S x)ᵐᵒᵖ
    let U := centralLocus π G
    let n := (g - 1) * Module.finrank ℝ E
    let m := 2 * g - 2
    let V := EuclideanSpace ℝ (Fin (2 * n))
    let R := Γ(Spec (CommRingCat.of ℂ), ⊤)
    let B' := (4 * Real.pi ^ 2)⁻¹ • B
    letI : TopologicalSpace (CharacterVariety.HomConj π G) := homConjTopology π G
    ∃ (A : Type) (_ : CommRing A) (_ : HopfAlgebra ℂ A) (_ : Algebra.FiniteType ℂ A)
      (ι : G →* WithConv (A →ₐ[ℂ] ℂ)) (δ : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ]
        HopfAlgebra.PointDerivation ℂ A)
      (b : LinearMap.BilinForm ℂ (HopfAlgebra.PointDerivation ℂ A)),
    let G' : Over (Spec (CommRingCat.of ℂ)) :=
      (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))
    let ss : ObjectProperty (Bun X G') := Bun.IsSemistable
    HopfAlgebra.IsComplexification ι ∧ HopfAlgebra.IsDifferential 𝓘(ℝ, E) ι δ ∧
      Submodule.span ℂ (Set.range δ) = ⊤ ∧ (∀ Z W, b (δ Z) (δ W) = -(B Z W : ℂ)) ∧
    ∃ (r : ℕ) (I : Fin r → ℕ) (C : ∀ j, QuantumGroup.CartanDatum (Fin (I j))),
      (∀ j, (C j).IsFiniteType ∧ (C j).IsIndecomposable) ∧
      Nonempty ((ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) ≃ₗ⁅ℂ⁆
        ⨁ j, Matrix.ToLieAlgebra ℂ (C j).cartan) ∧
    ∃ (𝓜 : Over (Spec (CommRingCat.of ℂ))) (q : ss.ι ⋙ Bun.toBase ⟶ (Functor.const _).obj 𝓜)
      (Φ : analyticPoints 𝓜 ≃ₜ CharacterVariety.HomConj π G)
      (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : ChartedSpace V M)
      (_ : IsManifold 𝓘(ℝ, V) ∞ M) (p : U → M) (j : M → analyticPoints 𝓜)
      (w : ∀ y : M, TangentSpace 𝓘(ℝ, V) y [⋀^Fin 2]→L[ℝ] ℝ)
      (L : StackModule (Bun.toBase (C := X) (G := G'))) (h : ℕ → ℕ),
      IsModuliSpace ⟨𝓜, q⟩ ∧ IsProjectiveOverComplex 𝓜.hom ∧ IsIntegral 𝓜.left ∧
      (∀ p : 𝓜.left, IsIntegrallyClosed (𝓜.left.presheaf.stalk p)) ∧
      IsOpen (CharacterVariety.HomConj.mk '' U) ∧ Dense (CharacterVariety.HomConj.mk '' U) ∧
      (∀ φ : U, Φ (j (p φ)) = CharacterVariety.HomConj.mk φ.1) ∧
      IsPairingForm 𝓘(ℝ, E) 𝓘(ℝ, V) oS B' p w ∧
      Bun.IsBasicLineBundle X b L ∧ IsProductOfAmpleGenerators L ∧
      (r ≤ 1 → IsAmpleGenerator ss L) ∧
      (∀ k, Module.Finite R (L.tensorPow k).sections ∧
        Module.finrank R (L.tensorPow k).sections = h k ∧ h k = ∏ j, Verlinde.number (C j) k g) ∧
      (∃ k > 0, ∃ N, IsAmple N ∧ Nonempty (StackModule.ofScheme q.app (Cocone.w ⟨𝓜, q⟩) N ≅
        (L.tensorPow k).pullback ss.ι)) ∧
      (∀ (k : ℕ) (N : 𝓜.left.Modules), N.IsInvertible →
        ∀ i : StackModule.ofScheme q.app (Cocone.w ⟨𝓜, q⟩) N ≅ (L.tensorPow k).pullback ss.ι,
          (L.tensorPow k).IdentifiesSections ss.ι q.app (Cocone.w ⟨𝓜, q⟩) N i ∧
            HasChernForm 𝓘(ℝ, V) j N (k • w)) ∧
      Finite (Subgroup.center G) ∧ Representation.wittenZeta G m < ⊤ ∧
      (∃ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c) ∧
      ∀ c : π × π →₀ ℤ, IsFundamentalGroupCycle oS x c →
        ∃ ν, (∀ ν', IsLiouvilleMeasure 𝓘(ℝ, E) B' c U ν' ↔ ν' = ν) ∧
          ν Set.univ < ⊤ ∧
          ν Set.univ = (Nat.card (Subgroup.center G) : ℝ≥0∞) *
            Manifold.frameVolume (I := 𝓘(ℝ, E)) (fun i => mulInvariantVectorField (e i)) Set.univ
              ^ m * (ENNReal.ofReal ((2 * Real.pi) ^ (2 * n)))⁻¹ *
            Representation.wittenZeta G m ∧
          (fun k : ℕ => h k - (ν Set.univ).toReal * (k : ℝ) ^ n) =O[Filter.atTop]
            fun k : ℕ => (k : ℝ) ^ ((n : ℤ) - 1) :=
  sorry

end Goldman
