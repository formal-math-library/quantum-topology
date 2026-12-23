import Canon.AlgebraicTopology.Spectrum.Diagram.Stable
import Canon.Topology.Category.CompactlyGenerated.SmashWH.Quillen

/-!
# The level model structure on `D`-spectra relative to `N`

For a monoid `S` of `D`-spaces and objects `ι n` of `D`, only the values of a `D`-spectrum at the
`ι n` are tested.

* `MatrixGroupSpectrum.levelEquivalences`, `MatrixGroupSpectrum.levelFibrations`,
  `MatrixGroupSpectrum.qCofibrations`: the weak equivalences, fibrations and cofibrations. The
  morphism sets of the homotopy category are `DiagramSpectra.levelHom`.
* `DiagramSpectra.generatingQCofibrations`, `DiagramSpectra.generatingAcyclicQCofibrations`: the
  generating maps, images of the generating maps of based spaces under the free functors.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe w

namespace MatrixGroupSpectrum

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)] [MonoidalCategory D]
  {S : DiagramSpectra.DMonoid D} (ι : Discrete ℕ ⥤ D)

/-- The weak equivalences of the level model structure on `D`-spectra: the maps `f` whose value
`f(n) : X(n) → Y(n)` is a weak homotopy equivalence for every `n` of `N`.

See more: mmss-diagram-spectra p.24
Convention: `D` any monoidal category with topological hom-sets; `S` and `ι` arbitrary. -/
def levelEquivalences : MorphismProperty (DiagramSpectra.Spectra S) :=
  DiagramSpectra.levelEquivalences ι

/-- The fibrations of the level model structure on `D`-spectra: the maps `f` whose value
`f(n) : X(n) → Y(n)` is a Serre fibration for every `n` of `N`.

See more: mmss-diagram-spectra p.24
Convention: `D` any monoidal category with topological hom-sets; `S` and `ι` arbitrary. -/
def levelFibrations : MorphismProperty (DiagramSpectra.Spectra S) := fun _ _ f =>
  ∀ n : ℕ, KTopStar.serreFibrations (f.app.app (ι.obj ⟨n⟩))

/-- The cofibrations of the level model structure on `D`-spectra: the maps with the left lifting
property against those that are both level equivalences and level fibrations relative to `N`.

See more: mmss-diagram-spectra p.24
Convention: `D` any monoidal category with topological hom-sets; `S` and `ι` arbitrary. -/
def qCofibrations : MorphismProperty (DiagramSpectra.Spectra S) :=
  (levelEquivalences ι ⊓ levelFibrations ι).llp

end MatrixGroupSpectrum

namespace DiagramSpectra

variable {D : Type w} [Category.{0} D] [∀ d e : D, TopologicalSpace (d ⟶ e)] [MonoidalCategory D]
  {S : DMonoid D} (ι : Discrete ℕ ⥤ D)

/-- `f` is the image of `i` under the left adjoint of evaluation at `d`: its ends corepresent the
based maps from the ends of `i` into the value at `d`, compatibly with `f` and `i`. -/
def IsFreeMap (d : D) {A B : KTopStar.TObj.{0}} (i : A ⟶ B) {X Y : Spectra S} (f : X ⟶ Y) : Prop :=
  ∃ (eX : ∀ M : Spectra S, (X ⟶ M) ≃ (A ⟶ M.space.obj d))
    (eY : ∀ M : Spectra S, (Y ⟶ M) ≃ (B ⟶ M.space.obj d)),
    (∀ (M M' : Spectra S) (g : X ⟶ M) (h : M ⟶ M'), eX M' (g ≫ h) = eX M g ≫ h.app.app d) ∧
    (∀ (M M' : Spectra S) (g : Y ⟶ M) (h : M ⟶ M'), eY M' (g ≫ h) = eY M g ≫ h.app.app d) ∧
    ∀ (M : Spectra S) (g : Y ⟶ M), eX M (f ≫ g) = i ≫ eY M g

/-- The generating cofibrations of the level model structure: the maps `F_n i`, for `n` of `N`
and `i` one of the inclusions `(∂Dᵏ)₊ → (Dᵏ)₊`, where `F_n` is left adjoint to evaluation at `n`.

See more: mmss-diagram-spectra p.24
Convention: `F_n i` is given by its universal property, so the class is closed under isomorphism. -/
def generatingQCofibrations : MorphismProperty (Spectra S) := fun _ _ f =>
  ∃ (n : ℕ) (A B : KTopStar.TObj.{0}) (i : A ⟶ B),
    KTopStar.generatingCofibrations i ∧ IsFreeMap (ι.obj ⟨n⟩) i f

/-- The generating acyclic cofibrations of the level model structure: the maps `F_n j`, for `n` of
`N` and `j` one of the inclusions `(Dᵏ)₊ → (Dᵏ × I)₊` at the end `0`.

See more: mmss-diagram-spectra p.24
Convention: `F_n j` is given by its universal property, so the class is closed under isomorphism. -/
def generatingAcyclicQCofibrations : MorphismProperty (Spectra S) := fun _ _ f =>
  ∃ (n : ℕ) (A B : KTopStar.TObj.{0}) (j : A ⟶ B),
    KTopStar.generatingAcyclicCofibrations j ∧ IsFreeMap (ι.obj ⟨n⟩) j f

end DiagramSpectra
