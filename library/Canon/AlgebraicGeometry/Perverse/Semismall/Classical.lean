import Canon.AlgebraicGeometry.Perverse.Semismall
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)} {sY : Y ⟶ Spec (.of ℂ)}

/-- The map `f(ℂ) : X(ℂ) → Y(ℂ)` of complex points of a morphism `f` over `ℂ`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
noncomputable def complexPointsMap (f : X ⟶ Y) (hf : f ≫ sY = sX) :
    ComplexPoints X sX → ComplexPoints Y sY :=
  fun p => ⟨p.1 ≫ f, by rw [Category.assoc, hf, p.2]⟩

theorem eval_complexPointsMap (f : X ⟶ Y) (hf : f ≫ sY = sX) {U : Y.Opens} (g : Γ(Y, U))
    (p : ComplexPoints X sX) (h : ⊤ ≤ (complexPointsMap f hf p).1 ⁻¹ᵁ U) :
    ComplexPoints.eval g (complexPointsMap f hf p) h = ComplexPoints.eval (f.app U g) p h := by
  simp only [ComplexPoints.eval, complexPointsMap, Scheme.Hom.comp_appLE]
  rfl

theorem continuous_complexPointsMap (f : X ⟶ Y) (hf : f ≫ sY = sX) :
    Continuous (complexPointsMap f hf) := by
  refine continuous_generateFrom_iff.2 ?_
  rintro W ⟨U, g, V, hV, rfl⟩
  apply TopologicalSpace.GenerateOpen.basic
  refine ⟨f ⁻¹ᵁ U, f.app U g, V, hV, ?_⟩
  ext p
  exact ⟨fun ⟨h, hp⟩ => ⟨h, by rwa [eval_complexPointsMap] at hp⟩,
    fun ⟨h, hp⟩ => ⟨h, (congrArg (· ∈ V) (eval_complexPointsMap f hf g p h)).mpr hp⟩⟩

/-- `f(ℂ)` as a morphism of topological spaces.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
noncomputable def complexPointsHom (f : X ⟶ Y) (hf : f ≫ sY = sX) :
    TopCat.of (ComplexPoints X sX) ⟶ TopCat.of (ComplexPoints Y sY) :=
  TopCat.ofHom ⟨complexPointsMap f hf, continuous_complexPointsMap f hf⟩

/-- The restriction `f⁻¹(S)(ℂ) → S(ℂ)` of `f(ℂ)` over a subset `S ⊆ Y`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
noncomputable def stratumMap (f : X ⟶ Y) (hf : f ≫ sY = sX) (S : Set Y) :
    (complexPointsMap f hf ⁻¹' analyticPreimage sY S) → analyticPreimage sY S :=
  fun p => ⟨complexPointsMap f hf p.1, p.2⟩

/-- A map `π : Z → B` is a topologically locally trivial fibration: every `b : B` has an open
neighbourhood `U` with a homeomorphism `π⁻¹ U ≃ U × F` over `U`, for some space `F`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
def IsTopLocallyTrivial {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B] (π : Z → B) :
    Prop :=
  ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ (F : Type) (_ : TopologicalSpace F)
    (φ : (π ⁻¹' U) ≃ₜ (U × F)), ∀ z, ((φ z).1 : B) = π z

/-- A subset `S ⊆ Y` is nonsingular: it is the image of an immersion `Z ⟶ Y` from a scheme `Z`
smooth over `ℂ` (so `S` with its reduced structure is smooth over `ℂ`).
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
def IsNonsingularSubset (sY : Y ⟶ Spec (.of ℂ)) (S : Set Y) : Prop :=
  ∃ (Z : Scheme.{0}) (i : Z ⟶ Y), IsImmersion i ∧ Set.range i = S ∧ Smooth (i ≫ sY)

namespace Hom

/-- A stratification for `f : X ⟶ Y` over `ℂ`: a decomposition of `Y` into finitely many
disjoint locally closed subsets `S_k` (the strata) such that `f⁻¹(S_k)(ℂ) → S_k(ℂ)` is a
topologically locally trivial fibration in the classical topology. Strata may be empty.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (p. 55).
Catalogue: rt-def-relevant-stratum. -/
structure StratificationFor (f : X ⟶ Y) (hf : f ≫ sY = sX) where
  /-- The index set of the strata. -/
  ι : Type
  finite : Finite ι
  /-- The strata. -/
  stratum : ι → Set Y
  isLocallyClosed : ∀ i, IsLocallyClosed (stratum i)
  pairwise_disjoint : Pairwise fun i j => Disjoint (stratum i) (stratum j)
  iUnion_eq : ⋃ i, stratum i = Set.univ
  nonsingular : ∀ i, IsNonsingularSubset sY (stratum i)
  locallyTrivial : ∀ i, IsTopLocallyTrivial (stratumMap f hf (stratum i))

/-- The standing hypotheses on `f : X ⟶ Y` over `ℂ` under which the source states
Proposition 4.2.1 and fixes `S_k`, `d_k`:
`X` is connected and nonsingular (smooth over `ℂ`, through its structure map `sX`), and `f` is
proper and surjective. The source also asks that `X` and `Y` be varieties and that `X` be
`n`-dimensional; these are not asked here.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, Proposition 4.2.1.
Catalogue: rt-def-relevant-stratum. -/
structure DCMRegime (f : X ⟶ Y) (sX : X ⟶ Spec (.of ℂ)) : Prop where
  /-- `f` is proper. -/
  isProper : IsProper f
  /-- `f` is surjective. -/
  surjective : Surjective f
  /-- `X` is connected. -/
  connected : ConnectedSpace X
  /-- `X` is nonsingular: smooth over `ℂ`. -/
  smooth : Smooth sX

/-- A stratum `S` of a stratification `𝒮` for `f` is relevant, with `d = dim f⁻¹(y)` for
`y ∈ S`: `f` and `X` are in the standing regime `DCMRegime` of Proposition 4.2.1 (the
source's standing hypotheses: `f` proper surjective, `X` connected nonsingular), `S` is a
nonempty member of `𝒮`, every fibre of `f` over `S` has dimension `d`, and
`dim S + 2 d = dim X`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, Definition 4.2.3 (with the hypotheses of Proposition 4.2.1).
Catalogue: rt-def-relevant-stratum. -/
def StratificationFor.IsRelevant {f : X ⟶ Y} {hf : f ≫ sY = sX} (𝒮 : StratificationFor f hf)
    (S : Set Y) (d : ℕ) : Prop :=
  DCMRegime f sX ∧
  S ∈ Set.range 𝒮.stratum ∧ S.Nonempty ∧ (∀ y ∈ S, topologicalKrullDim (f ⁻¹' {y}) = d) ∧
    topologicalKrullDim S + ((2 * d : ℕ) : WithBot ℕ∞) = topologicalKrullDim X

end Hom

end AlgebraicGeometry.Scheme

namespace TopCat

open AlgebraicGeometry

variable (k : Type) [Field k] {X Y : Scheme.{0}} {sX : X ⟶ Spec (.of ℂ)}
  {sY : Y ⟶ Spec (.of ℂ)} {f : X ⟶ Y} {hf : f ≫ sY = sX}

/-- The local system `L_S = (R^{2d} f(ℂ)_* k)|_{S(ℂ)}` of a relevant stratum `S` of a
stratification `𝒮` for `f`, `d` its fibre dimension (the source's ⸤dim S-dimensional⸥ components
on p. 57 are the `d`-dimensional ones of p. 58). Coefficients are any field `k` (the source: `ℚ`);
the cohomological form `R^{2d}` stands for the source's top homology of the fibres. Not proved here: `f` is proper (through `_h`, which carries `DCMRegime`), so proper base change gives
the stalk at `y` as `H^{2d}(f⁻¹ y; k)`, dual to the top homology `H_{2d}(f⁻¹ y)`, with basis the
`d`-dimensional components.
Not claimed: local constancy, the basis of components, or the permutation monodromy `ρ_S`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2, prose (before Theorem 4.2.7).
Catalogue: rt-con-monodromy-local-system-relevant-stratum. -/
noncomputable def relevantLocalSystem (𝒮 : Scheme.Hom.StratificationFor f hf) (S : Set Y)
    (d : ℕ) (_h : 𝒮.IsRelevant S d) :
    (TopCat.of (Scheme.analyticPreimage sY S)).Sheaf (ModuleCat.{0} k) :=
  (fiberCohomology k (Scheme.complexPointsHom f hf) (2 * d)).restrictSubset _

end TopCat

namespace LieAlgebra

variable (L : Type) [LieRing L] [LieAlgebra ℂ L]

/-- The `ℚ`-Lie algebra structure of a complex Lie algebra, by restriction of scalars along
`ℚ → ℂ`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.2, prose (p. 60).
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
noncomputable abbrev ratLieAlgebraOfComplex : LieAlgebra ℚ L :=
  { Module.compHom L (algebraMap ℚ ℂ) with
    lie_smul := fun q x y => lie_smul (algebraMap ℚ ℂ q) x y }

section Fibration

attribute [local instance] ratLieAlgebraOfComplex

variable [Module.Finite ℂ L] [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℂ L]
  [T2Space L]

/-- The adjoint-quotient fibration `q : 𝔤_rs → 𝔤_rs / G_ad` of a finite-dimensional complex Lie
algebra with its Euclidean topology (the unique Hausdorff topology of a topological vector space
on `L`); the `ℚ`-structure is restricted from `ℂ`. Not claimed: the Chevalley homeomorphism
`𝔱_rs / W ≃ 𝔤_rs / G_ad` (so this is the source's `q : 𝔤_rs → 𝔱_rs / W` only up to that),
`adjointGroup L = Int(𝔤)`, or that `q` is a fibration with fibre `G / T`; `q` on all of `𝔤`
(`x ↦` the class of its semisimple part in `𝔱 / W`) is not rendered.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.2, prose.
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
noncomputable def adjointQuotientFibration :
    TopCat.of (regularSemisimpleLocus L) ⟶ TopCat.of (AdjointQuotient L) :=
  adjointQuotientMap L

/-- For `L` semisimple: the monodromy representation
`π₁(𝔤_rs / G_ad, b) → GL(H^j(G / T; k))` of the adjoint-quotient fibration, given a parallel
transport `T` of `R^j q_* k`. Only one degree `j` is rendered, not `H^*`. In `FundamentalGroup`,
`γ * δ` is the loop `δ` followed by `γ`.
Not claimed: that a transport exists or is unique, or that the stalk at `b` is `H^j(G / T; k)`.
See more: de Cataldo–Migliorini, The decomposition theorem, perverse sheaves and the topology of
algebraic maps, §4.2.2, prose (the printed notion is the monodromy representation `ρ`
of `q`, with no transport supplied).
Catalogue: rt-con-monodromy-representation-adjoint-quotient-fibration. -/
noncomputable def adjointQuotientFibrationMonodromy [LieAlgebra.IsSemisimple ℂ L] (k : Type)
    [Field k] (j : ℕ) (T : (TopCat.fiberCohomology k (adjointQuotientFibration L) j).Transport)
    (b : AdjointQuotient L) :
    Representation k (FundamentalGroup (AdjointQuotient L) b)
      ((TopCat.fiberCohomology k (adjointQuotientFibration L) j).presheaf.stalk b) :=
  T.monodromy b

end Fibration

end LieAlgebra
