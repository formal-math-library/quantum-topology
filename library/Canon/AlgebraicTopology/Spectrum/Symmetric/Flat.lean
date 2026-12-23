import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelCofibration
import Canon.AlgebraicTopology.Spectrum.Symmetric.SpanierWhiteheadDuality
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableHomotopyCategory.Explicit

universe w v u u' v'

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra DirectSum

namespace Action

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] (G : Type w) [Group G]

/-- A *`G`-cofibration* of based `G`-objects (based `G`-spaces or based `G`-simplicial sets for
`C = TopCat, SSet`): a based map with the left lifting property against every based map whose
underlying `G`-map is a strong `G`-fibration and a strong `G`-equivalence (a strong `G`-acyclic
fibration).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.1, sixth bullet.
Catalogue: ht-def-g-cofibration-4. -/
def basedEquivariantCofibrations [CategoryWithWeakEquivalences C] [CategoryWithFibrations C]
    [∀ H : Subgroup G, HasLimitsOfShape (SingleObj H) C] :
    MorphismProperty (Under (𝟙_ (Action C G))) :=
  ((strongFibrations C G ⊓ strongWeakEquivalences C G).inverseImage (Under.forget _)).llp

end Action

namespace SSet.SymmetricSpectrum

section Latching

variable [∀ n, (truncation.{u} n).IsRightAdjoint]

/-- The relative latching map `ν_{n+1}(f) : X_{n+1} ∪_{L_{n+1}X} L_{n+1}Y → Y_{n+1}` of
`f : X → Y`, a based `Σ_{n+1}`-map; `L_{n+1}X = (sk_n X)_{n+1}`, `sk_n X` the left adjoint of the
truncation `τ_{≤n}` applied to `τ_{≤n}X`, with latching map level `n + 1` of the counit.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, fifth bullet.
Catalogue: ht-def-flat-cofibration-4. -/
noncomputable def relativeLatchingMap {X Y : SSet.SymmetricSpectrum.{u}} (f : X ⟶ Y) (n : ℕ) :
    pushout ((evaluation (n + 1)).map ((Adjunction.ofIsRightAdjoint (truncation n)).counit.app X))
      ((evaluation (n + 1)).map ((truncation n).leftAdjoint.map ((truncation n).map f))) ⟶
      (evaluation (n + 1)).obj Y :=
  pushout.desc ((evaluation (n + 1)).map f)
    ((evaluation (n + 1)).map ((Adjunction.ofIsRightAdjoint (truncation n)).counit.app Y)) (by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (evaluation (n + 1)).map
        ((Adjunction.ofIsRightAdjoint (truncation n)).counit.naturality f).symm)

/-- A *flat cofibration* of symmetric spectra of simplicial sets: every relative latching map
`νₙ(f) : Xₙ ∪_{LₙX} LₙY → Yₙ` is a `Σₙ`-cofibration, i.e. a monomorphism of based
`Σₙ`-simplicial sets. For `n = 0`, `L₀ = ∗` and `ν₀(f) = f₀`.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, fifth bullet.
Catalogue: ht-def-flat-cofibration-4. -/
def flatCofibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  Mono ((evaluation 0).map f) ∧ ∀ n, Mono (relativeLatchingMap f n)

end Latching

/-- The symmetric suspension spectrum `Σ^∞K = F₀K = S ∧ K` of a pointed simplicial set `K`: the
free symmetric spectrum on `K` in level `0`, left adjoint to `X ↦ X₀`.
See more: Hovey–Shipley–Smith, Symmetric spectra, §2.2, unnumbered, p. 16, prose (following
Definition 2.2.5).
Catalogue: ht-def-suspension-spectrum-3. -/
noncomputable def freeSuspensionSpectrum [toSymmetricSequence.{u}.IsRightAdjoint]
    (K : PointedSSet.{u}) : SSet.SymmetricSpectrum.{u} :=
  (free 0).obj K

namespace InjectiveOmegaReplacement

variable (ω : InjectiveOmegaReplacement.{u})

/-- `SHC^♭`, the full subcategory of `SHC` on the flat symmetric spectra.
See more: Schwede, Symmetric spectra, p. 244, prose (part of the proof of Theorem 3.1).
Catalogue: ht-con-derived-smash-product-2. -/
abbrev FlatStableHomotopyCategory : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : ω.StableHomotopyCategory => IsFlat X

/-- The derived smash product on the whole stable homotopy category: the composite
`SHC × SHC → SHC^♭ × SHC^♭ → SHC^♭ → SHC` of the flat resolution `(−)^♭` on both factors, the
derived smash product `∧^L` of `SHC^♭` and the inclusion `SHC^♭ → SHC`. The flat resolution
`res` is the flat-resolution equivalence: `res ⋙ ι ≅ 𝟭` and `ι ⋙ res ≅ 𝟭` for the inclusion `ι`.
The flat smash product `smash` is constrained objectwise only: on flat `A`, `B` its value is
isomorphic to `γ(A ∧ B)`, the localization of the point-set smash product, and nothing is
required on morphisms. So `derivedSmash` is determined on objects up to isomorphism, not as the
functor of Proposition II.3.5, which also fixes `smash` on morphisms.
See more: Schwede, Symmetric spectra, p. 244, prose (part of the proof of Theorem 3.1).
Catalogue: ht-con-derived-smash-product-2. -/
noncomputable def derivedSmash
    (res : {F : ω.StableHomotopyCategory ⥤ ω.FlatStableHomotopyCategory //
      Nonempty (F ⋙ ObjectProperty.ι _ ≅ 𝟭 _) ∧ Nonempty (ObjectProperty.ι _ ⋙ F ≅ 𝟭 _)})
    (smash : {F : ω.FlatStableHomotopyCategory × ω.FlatStableHomotopyCategory ⥤
      ω.FlatStableHomotopyCategory // ∀ (A B : ω.FlatStableHomotopyCategory)
        [(bimorphisms A.obj B.obj).IsCorepresentable], Nonempty ((F.obj (A, B)).obj ≅
          ω.localizationFunctor.obj (SSet.SymmetricSpectrum.smash A.obj B.obj))}) :
    ω.StableHomotopyCategory × ω.StableHomotopyCategory ⥤ ω.StableHomotopyCategory :=
  res.1.prod res.1 ⋙ smash.1 ⋙ ObjectProperty.ι _

end InjectiveOmegaReplacement

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

variable {D : Type u'} [Category.{v'} D] [Preadditive D]

/-- A *finite spectrum*: a compact object `X` of the stable homotopy category `D`, i.e. for every
family `Y : ι → D` with a coproduct the canonical map `⨁ᵢ (X ⟶ Y i) → (X ⟶ ∐ Y)`,
`(gᵢ) ↦ ∑ gᵢ ≫ ιᵢ`, is bijective.
See more: Schwede, Symmetric spectra, Theorem 7.4.
Catalogue: ht-def-finite-spectrum-2. -/
def IsFiniteSpectrum (X : D) : Prop :=
  ∀ (ι : Type v') [DecidableEq ι] (Y : ι → D) [HasCoproduct Y], Function.Bijective
    (toAddMonoid fun i => Preadditive.rightComp X (Sigma.ι Y i) : (⨁ i, (X ⟶ Y i)) →+ _)

end SymmetricSpectrum
