import Canon.AlgebraicTopology.Spectrum.HInfinity.Basic
import Canon.AlgebraicTopology.ComplexOriented.Cobordism
import Mathlib.CategoryTheory.Monoidal.Mon

universe u uB uE w

open CategoryTheory MonoidalCategory Bundle Topology CoordinateFree

noncomputable section

namespace Bundle

variable {B₁ B₂ : Type*} (F₁ : Type*) (E₁ : B₁ → Type*) (F₂ : Type*) (E₂ : B₂ → Type*)
  [∀ b, AddCommMonoid (E₁ b)] [∀ b, Module ℝ (E₁ b)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [TopologicalSpace B₁] [TopologicalSpace B₂]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]

/-- A *B-structure* on the real vector bundle `W` (fibres `E₁ x` over `X = B₁`) relative to the
bundle `ξ` (fibres `E₂ b` over `B = B₂`): a map of vector bundles `W → ξ` covering a continuous
`f : X → B` that is a linear isomorphism `W_x ≅ ξ_{f x}` on every fibre, i.e. a lift `f` of the
classifying map of `W` to `B` together with an isomorphism `W ≅ f*ξ`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §4.1, unnumbered (before
Lemma 4.3).
Catalogue: ht-def-thom-class-2. -/
structure BStructure extends VectorBundleMap ℝ F₁ E₁ F₂ E₂ where
  /-- Each fibre map `W_x → ξ_{f x}` is a linear isomorphism. -/
  bijective_fiberMap : ∀ x, Function.Bijective (fiberMap x)

variable {F₁ E₁ F₂ E₂}

/-- The map of Thom spaces `X^W → B^ξ` of a B-structure: `∞ ↦ ∞`, `⟨x, w⟩ ↦ ⟨f x, g_x w⟩`.
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §4.1, unnumbered (before
Lemma 4.3).
Catalogue: ht-def-thom-class-2. -/
def BStructure.thomSpaceMap (g : BStructure F₁ E₁ F₂ E₂) : ThomSpace F₁ E₁ → ThomSpace F₂ E₂ :=
  Option.map g.toFun

end Bundle

namespace Bundle.BStructure

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

set_option hygiene false in
local notation "𝕌" => (IndexingSet.univ : IndexingSet U)

variable {X B : Type uB} [TopologicalSpace X] [TopologicalSpace B]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] {E₁ : X → Type uE} {E₂ : B → Type uE}
  [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℝ (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommGroup (E₂ b)] [∀ b, Module ℝ (E₂ b)]
  [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

/-- The *M-Thom class* `Φ_M(W) : X^{W-V} → M` of a bundle `W` with a B-structure `g`, `M = B^{ξ-V}`
the Thom spectrum of `ξ - V` (`V ∈ U`): the unique map of spectra `Σ^∞_V X^W → Σ^∞_V B^ξ` whose
composite with the unit `S^{V'-V} ∧ X^W → (Σ^∞_V X^W)_{V'}` is the unit of `Σ^∞_V B^ξ` after
`1 ∧ X^W → B^ξ` (the Thom-space map of `g`, continuous by `hg`).
See more: Ando–Hopkins–Strickland, The sigma orientation is an H∞ map, §4.1, unnumbered (before
Lemma 4.3).
Catalogue: ht-def-thom-class-2. -/
def thomClass (g : BStructure F₁ E₁ F₂ E₂) (hg : Continuous g.thomSpaceMap) {V : 𝕌}
    (XW : ThomSpectrum F₁ E₁ V) (M : ThomSpectrum F₂ E₂ V) : XW.spectrum ⟶ M.spectrum :=
  (XW.universal M.spectrum
    { map := fun W h => (M.unit.map W h).comp ((ContinuousMap.id _).prodMap ⟨_, hg⟩)
      map_infty := fun W h _ => M.unit.map_infty W h _
      map_base := fun W h p => M.unit.map_base W h p
      map_structureMap := fun W W' h h' p a x =>
        M.unit.map_structureMap W W' h h' p a (g.thomSpaceMap x) }).exists.choose

end Bundle.BStructure

namespace PeriodicComplexCobordism

variable {SH : Type*} [Category SH] [Preadditive SH] [MonoidalCategory SH] [BraidedCategory SH]
  [HasShift SH ℤ]

/-- A commutative ring spectrum `E` is *even* (Behrens) if `MUP_n E = π_n(MUP ∧ E)`, the group
`[𝟙⟦n⟧, L(MUP) ⊗ E]`, vanishes for every odd `n ∈ ℤ`; `L` is a localization of unitary spectra
at the stable equivalences of `S`, `MUP` the library's periodic complex cobordism. The arguments
`_sphereIso : L(𝕊) ≅ 𝟙` and `_suspIso : L ∘ Σ ≅ ⟦1⟧ ∘ L` tie the unit and the shift of `SH` to
the sphere and the suspension of `S`, so that `[𝟙⟦n⟧, −]` is `π_n`; the tensor product of `SH`
is not tied to a smash product (the library has none for unitary spectra).
See more: Behrens, Topological modular and automorphic forms, p. 25, unnumbered.
Catalogue: ht-def-even-ring-spectrum-2. -/
def IsEvenRingSpectrum (S : SymmetricSpectrum.HomotopySetting.{w} UnitarySpectrum.{0})
    (L : UnitarySpectrum.{0} ⥤ SH) [L.IsLocalization S.stableEquivalence]
    (_sphereIso : L.obj S.sphere ≅ 𝟙_ SH)
    (_suspIso : S.susp ⋙ L ≅ L ⋙ shiftFunctor SH (1 : ℤ)) (E : SH) [MonObj E]
    [IsCommMonObj E] : Prop :=
  ∀ n : ℤ, Odd n →
    ∀ f : (𝟙_ SH)⟦n⟧ ⟶ L.obj ringSpectrum.toMatrixGroupSpectrum ⊗ E, f = 0

end PeriodicComplexCobordism
