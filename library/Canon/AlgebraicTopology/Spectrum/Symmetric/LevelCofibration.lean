import Canon.AlgebraicTopology.ModelCategory.TopCat.Cofibration
import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.TopologicalModel

universe u

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra

namespace SSet.SymmetricSpectrum

open SSet.modelCategoryQuillen in
/-- A level fibration of symmetric spectra of simplicial sets: every `fₙ : Xₙ → Yₙ` is a Kan
fibration (forgetting the `Σₙ`-action, i.e. a weak `Σₙ`-fibration).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(3).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, second bullet.
Catalogue: ht-def-level-fibration. -/
def levelFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, Fibration (Hom.app f n)

open SSet.modelCategoryQuillen in
/-- A level trivial fibration of symmetric spectra of simplicial sets: every `fₙ` is a Kan
fibration and a weak equivalence of simplicial sets.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(3).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, second bullet.
Catalogue: ht-def-level-fibration. -/
def levelTrivialFibrations : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, Fibration (Hom.app f n) ∧ SSet.IsWeakEquivalence (Hom.app f n)

/-- A symmetric spectrum `A` of simplicial sets is projective if the unique map `∗ → A` is a
projective cofibration, i.e. has the left lifting property against every level trivial
fibration (the class `stableCofibrations` of HSS Def. 3.4.1, which has the same defining clause).
See more: Schwede, Symmetric spectra, Chapter III, p. 363, unnumbered (prose following
Definition 4.5).
Catalogue: ht-def-projective-symmetric-spectrum. -/
def IsProjective (A : SSet.SymmetricSpectrum.{u}) : Prop :=
  stableCofibrations (fromTrivial A)

end SSet.SymmetricSpectrum

namespace SymmetricSpectrum

/-- A level fibration of symmetric spectra of spaces: every `fₙ : Xₙ → Yₙ` is a Serre fibration
(`Sing fₙ` a Kan fibration), forgetting the `Σₙ`-action.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(3).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, second bullet.
Catalogue: ht-def-level-fibration. -/
def levelFibrations : MorphismProperty SymmetricSpectrum.{u} :=
  SSet.SymmetricSpectrum.levelFibrations.inverseImage singFunctor

/-- A level trivial fibration of symmetric spectra of spaces: a level fibration every level of
which is a weak homotopy equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(3).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, second bullet.
Catalogue: ht-def-level-fibration. -/
def levelTrivialFibrations : MorphismProperty SymmetricSpectrum.{u} :=
  levelFibrations ⊓ levelEquivalences

/-- Level `n` of a symmetric spectrum of spaces as a based `Σₙ`-space, an object of
`Under (𝟙_ (Action TopCat Σₙ))`: the space `Xₙ` with the action `X.act n` and the basepoint
`X.base n`; on maps, `fₙ`. `Σₙ` is lifted to the universe of the levels (`ULift`), since
`Action.basedCellCofibrations` asks the group and the spaces to live in one universe.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, fourth bullet.
Catalogue: ht-def-level-cofibration-2. -/
def basedLevel (n : ℕ) :
    SymmetricSpectrum.{u} ⥤ Under (𝟙_ (Action TopCat.{u} (ULift.{u} (Equiv.Perm (Fin n))))) where
  obj X := Under.mk (Y := ⟨TopCat.of (X.X n),
      { toFun := fun γ => TopCat.ofHom (X.act n γ.down : C(X.X n, X.X n))
        map_one' := TopCat.ext fun x => by
          simp only [ULift.one_down, map_one, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
            Homeomorph.one_apply, End.one_def, TopCat.hom_id, ContinuousMap.id_apply]
        map_mul' := fun γ δ => TopCat.ext fun x => by
          simp only [ULift.mul_down, map_mul, ConcreteCategory.hom_ofHom, ContinuousMap.coe_mk,
            Homeomorph.mul_apply, End.mul_def, TopCat.hom_comp, ContinuousMap.comp_apply] }⟩)
    { hom := TopCat.ofHom (ContinuousMap.const _ (X.base n))
      comm := fun γ => TopCat.ext fun _ => (X.act_base n γ.down).symm }
  map f := Under.homMk
    { hom := TopCat.ofHom (Hom.app f n)
      comm := fun γ => TopCat.ext fun x => Hom.act f n γ.down x }
    (Action.Hom.ext (TopCat.ext fun _ => Hom.base f n))

/-- A level cofibration of symmetric spectra of spaces: every `fₙ : Xₙ → Yₙ` is a
`Σₙ`-cofibration of based `Σₙ`-spaces (`Action.basedCellCofibrations`: a retract of a based
`Σₙ`-map whose underlying `Σₙ`-map is a relative `Σₙ`-cell complex).
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, fourth bullet.
Catalogue: ht-def-level-cofibration-2. -/
def levelCofibrations : MorphismProperty SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, Action.basedCellCofibrations ((basedLevel n).map f)

/-- A projective cofibration of symmetric spectra of spaces: a map with the left lifting property
against every level trivial fibration.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 5.1.1, part 1.
See more: Schwede, Symmetric spectra, Chapter III, Definition 4.5, sixth bullet.
Catalogue: ht-def-projective-cofibration. -/
def projectiveCofibrations : MorphismProperty SymmetricSpectrum.{u} :=
  levelTrivialFibrations.llp

/-- A symmetric spectrum `A` of spaces is projective if `∗ → A` is a projective cofibration:
every map from `A` to the target of a level trivial fibration lifts along it (`∗` is initial, so
the lifting squares for `∗ → A` are exactly these).
See more: Schwede, Symmetric spectra, Chapter III, p. 363, unnumbered (prose following
Definition 4.5).
Catalogue: ht-def-projective-symmetric-spectrum. -/
def IsProjective (A : SymmetricSpectrum.{u}) : Prop :=
  ∀ ⦃E B : SymmetricSpectrum.{u}⦄ (p : E ⟶ B), levelTrivialFibrations p →
    ∀ g : A ⟶ B, ∃ h : A ⟶ E, h ≫ p = g

end SymmetricSpectrum
