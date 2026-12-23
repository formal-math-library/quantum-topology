import Canon.AlgebraicTopology.LoopSpace.Recognition
import Canon.AlgebraicTopology.Spectrum.Symmetric.StableEquivalence
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.Topology.CWComplex.Classical.Basic

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial TypeCat

universe u

/-- A spectrum (Hatcher): Hausdorff CW complexes `Kₙ`, `n ∈ ℤ`, based at a 0-cell, with based maps
`ΣKₙ → Kₙ₊₁`, i.e. maps `Kₙ × I → Kₙ₊₁` sending `Kₙ × {0, 1}` and `{∗} × I` to the basepoint.
Original citation: Hatcher, Algebraic Topology, §4.F.
See more: Guillou, Equivariant homotopy and cohomology, Definition 2.2.1.
Catalogue: ht-def-spectrum-4. -/
structure CWSpectrum where
  K : ℤ → Type u
  [top : ∀ n, TopologicalSpace (K n)]
  [t2 : ∀ n, T2Space (K n)]
  [cw : ∀ n, Topology.CWComplex (Set.univ : Set (K n))]
  base : ∀ n, K n
  base_cell : ∀ n, ∃ i : Topology.CWComplex.cell (C := (Set.univ : Set (K n))) 0,
    Topology.CWComplex.map (C := (Set.univ : Set (K n))) 0 i 0 = base n
  σ : ∀ n, C(K n × unitInterval, K (n + 1))
  σ_base : ∀ n t, σ n (base n, t) = base (n + 1)
  σ_zero : ∀ n x, σ n (x, 0) = base (n + 1)
  σ_one : ∀ n x, σ n (x, 1) = base (n + 1)

attribute [instance] CWSpectrum.top CWSpectrum.t2 CWSpectrum.cw

namespace SSet

/-- A (Bousfield–Friedlander) spectrum: pointed simplicial sets `Xₙ`, `n ≥ 0`, with based maps
`σₙ : S¹ ∧ Xₙ → Xₙ₊₁`, written `Xₙ ⊗ Δ[1] ⟶ Xₙ₊₁` killing `∗ ⊗ Δ[1]` and `Xₙ ⊗ ∂Δ[1]`.
The print suspends on the left; this convention is right-handed, and the printed structure map
`Δ[1] ⊗ Xₙ ⟶ Xₙ₊₁` is the symmetry `Δ[1] ⊗ Xₙ ≅ Xₙ ⊗ Δ[1]` followed by `σₙ`, which kills
`Δ[1] ⊗ ∗` and `∂Δ[1] ⊗ Xₙ` (see `SSet.Spectrum.braiding_σ_kills` and
`SSet.Spectrum.swap_kills_iff`).
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.1.
Catalogue: ht-def-spectrum-5. -/
structure Spectrum where
  X : ℕ → SSet.{u}
  base : ∀ n, 𝟙_ SSet.{u} ⟶ X n
  σ : ∀ n, X n ⊗ Δ[1] ⟶ X (n + 1)
  σ_base : ∀ n, (base n ▷ Δ[1]) ≫ σ n = toUnit _ ≫ base (n + 1)
  σ_boundary : ∀ n, (X n ◁ (∂Δ[1]).ι) ≫ σ n = toUnit _ ≫ base (n + 1)

namespace Spectrum

/-- A map of spectra: based levelwise maps `fₙ` with `σₙ ≫ fₙ₊₁ = (fₙ ∧ S¹) ≫ σₙ`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.1.
Catalogue: ht-def-spectrum-5. -/
@[ext]
structure Hom (E F : Spectrum.{u}) where
  app : ∀ n, E.X n ⟶ F.X n
  base : ∀ n, E.base n ≫ app n = F.base n
  σ : ∀ n, E.σ n ≫ app (n + 1) = (app n ▷ Δ[1]) ≫ F.σ n

/-- The category `Sp^N` of spectra, with levelwise identities and composition.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.1.
Catalogue: ht-def-spectrum-5. -/
instance instCategory : Category Spectrum.{u} where
  Hom := Hom
  id _ := ⟨fun _ => 𝟙 _, fun _ => Category.comp_id _,
    fun _ => by rw [Category.comp_id, id_whiskerRight, Category.id_comp]⟩
  comp f g := ⟨fun n => f.app n ≫ g.app n, fun n => by rw [← Category.assoc, f.base, g.base],
    fun n => by rw [← Category.assoc, f.σ, Category.assoc, g.σ, ← Category.assoc,
      comp_whiskerRight]⟩

/-- The adjoint `σ̃ₙ : Xₙ → ΩXₙ₊₁ = Map_{S∗}(S¹, Xₙ₊₁)` of the structure map, `x ↦ σₙ ∘ (x ⊗ Δ[1])`.
Circle coordinate on the right.
Definition 1.4.1 prints the adjoint `Xₙ → Map_{S∗}(S¹, Xₙ₊₁)` of `S¹ ∧ Xₙ → Xₙ₊₁`; see
`SSet.Spectrum.braiding_adjointStructureMap` for the reading with the circle on the left.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.4.1.
Catalogue: ht-def-homotopy-category-of-spectra-2. -/
noncomputable def adjointStructureMap (X : Spectrum.{u}) (n : ℕ) :
    X.X n ⟶ SSet.SymmetricSpectrum.loopLevel (X.X (n + 1)) (X.base (n + 1)) where
  app k := ↾fun x => ⟨((SSet.yonedaEquiv (n := k.unop)).symm x ▷ Δ[1]) ≫ X.σ n, by
    rw [whisker_exchange_assoc, X.σ_boundary, ← Category.assoc, comp_toUnit]⟩
  naturality k k' θ := by
    ext x; apply Subtype.ext
    change ((SSet.yonedaEquiv (n := k'.unop)).symm ((X.X n).map θ x) ▷ Δ[1]) ≫ X.σ n =
      (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ ((SSet.yonedaEquiv (n := k.unop)).symm x ▷ Δ[1]) ≫
        X.σ n
    rw [← comp_whiskerRight_assoc, SSet.yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop]

/-- An Ω-spectrum: every `Xₙ` is a Kan complex and every `σ̃ₙ : Xₙ → ΩXₙ₊₁` is a weak equivalence.
Weak equivalence is the Kan-test form `SSet.IsWeakEquivalence`; agreement with the printed
realization form, given in p. 10's prose before Proposition 1.3.4, is Quillen's theorem, not
proved here. The printed definition of an Ω-spectrum is
Hovey–Shipley–Smith, Definition 1.4.1.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.4.1.
Catalogue: ht-def-homotopy-category-of-spectra-2. -/
def IsOmegaSpectrum : ObjectProperty Spectrum.{u} := fun X =>
  ∀ n, KanComplex (X.X n) ∧ IsWeakEquivalence (adjointStructureMap X n)

/-- Level equivalences of spectra: maps `f` with every `fₙ` a weak equivalence.
Definition 1.3.5 is printed for symmetric spectra only; it is transferred here to Sp^N, as the
source presupposes; weak equivalence is the Kan-test form `SSet.IsWeakEquivalence`.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.3.5 (transferred).
Catalogue: ht-def-homotopy-category-of-spectra-2. -/
def levelEquivalences : MorphismProperty Spectrum.{u} := fun _ _ f =>
  ∀ n, IsWeakEquivalence (Hom.app f n)

/-- `ΩSp^N`, the full subcategory of `Sp^N` on the Ω-spectra.
This is the printed `ΩSp^N` through the Kan-test form of weak equivalence
(`SSet.IsWeakEquivalence`, as in `IsOmegaSpectrum`) and the right-handed convention of `Spectrum`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-homotopy-category-of-spectra-2. -/
abbrev OmegaSpectrum : Type (u + 1) := IsOmegaSpectrum.{u}.FullSubcategory

/-- The level equivalences between Ω-spectra, the class inverted to form `Ho(ΩSp^N)`; the form of
weak equivalence is the Kan-test form `SSet.IsWeakEquivalence`, inherited from `levelEquivalences`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-homotopy-category-of-spectra-2. -/
def omegaLevelEquivalences : MorphismProperty OmegaSpectrum.{u} :=
  levelEquivalences.inverseImage IsOmegaSpectrum.ι

/-- `Ho(ΩSp^N)`: `ΩSp^N` with the level equivalences formally inverted.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-homotopy-category-of-spectra-2. -/
abbrev OmegaHomotopyCategory : Type (u + 1) := omegaLevelEquivalences.{u}.Localization

end Spectrum

namespace SymmetricSpectrum

/-- The underlying spectrum functor `U : Sp^Σ → Sp^N`: `(UX)ₙ = Xₙ` with the same basepoints and
structure maps, forgetting the `Σₙ`-actions; on maps it keeps the levels.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.2.7.
Catalogue: ht-def-underlying-spectrum-of-a-symmetric-spectrum. -/
def underlying : SSet.SymmetricSpectrum.{u} ⥤ Spectrum.{u} where
  obj X := ⟨X.X, X.base, X.σ, X.σ_base, X.σ_boundary⟩
  map f := ⟨Hom.app f, Hom.base f, Hom.σ f⟩

/-- Level equivalences of symmetric spectra: maps `f` with every `fₙ` a weak equivalence.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 1.3.5.
See more: Hovey–Shipley–Smith, Symmetric spectra, Definition 3.3.1(1).
See more: Schwede, Symmetric spectra, Definition 4.5, first bullet.
Catalogue: ht-def-level-equivalence. -/
def levelEquivalences : MorphismProperty SSet.SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, IsWeakEquivalence (Hom.app f n)

/-- `ΩSp^Σ`, the full subcategory of `Sp^Σ` on the symmetric Ω-spectra, the `X` with `UX` an
Ω-spectrum (the existing `IsOmegaSpectrum`, levelwise Kan with `σ̃ₙ` weak equivalences).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-symmetric-spectrum-and-its-homotopy-category. -/
abbrev OmegaSymmetricSpectrum : Type (u + 1) :=
  ObjectProperty.FullSubcategory IsOmegaSpectrum.{u}

/-- The level equivalences between symmetric Ω-spectra.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-symmetric-spectrum-and-its-homotopy-category. -/
def omegaLevelEquivalences : MorphismProperty OmegaSymmetricSpectrum.{u} :=
  levelEquivalences.inverseImage (ObjectProperty.ι IsOmegaSpectrum.{u})

/-- `Ho(ΩSp^Σ)`: `ΩSp^Σ` with the level equivalences formally inverted.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-symmetric-spectrum-and-its-homotopy-category. -/
abbrev OmegaHomotopyCategory : Type (u + 1) := omegaLevelEquivalences.{u}.Localization

/-- `U` restricted to `ΩSp^Σ → ΩSp^N` (`X` is a symmetric Ω-spectrum iff `UX` is an Ω-spectrum).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-symmetric-spectrum-and-its-homotopy-category. -/
def underlyingOmega : OmegaSymmetricSpectrum.{u} ⥤ Spectrum.OmegaSpectrum.{u} :=
  Spectrum.IsOmegaSpectrum.lift (ObjectProperty.ι IsOmegaSpectrum.{u} ⋙ underlying)
    fun X => X.property

/-- `Ho(U) : Ho(ΩSp^Σ) → Ho(ΩSp^N)`, induced by `U` (which preserves level equivalences).
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 10, prose.
Catalogue: ht-def-symmetric-spectrum-and-its-homotopy-category. -/
noncomputable def homotopyFunctor :
    OmegaHomotopyCategory.{u} ⥤ Spectrum.OmegaHomotopyCategory.{u} :=
  Localization.Construction.lift (underlyingOmega ⋙ Spectrum.omegaLevelEquivalences.Q)
    fun _ _ _ hf => Spectrum.omegaLevelEquivalences.Q_inverts _ hf

end SymmetricSpectrum

end SSet

namespace SymmetricSpectrum

/-- A map of symmetric spectra of spaces: based continuous `fₙ : Xₙ → Yₙ`, `Σₙ`-equivariant, with
`fₙ₊₁ ∘ σₙ = σₙ ∘ (fₙ ∧ S¹)`.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 7, prose (following Definition 1.2.2).
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-morphism-of-symmetric-spectra. -/
@[ext]
structure Hom (E F : SymmetricSpectrum.{u}) where
  app : ∀ n, C(E.X n, F.X n)
  base : ∀ n, app n (E.base n) = F.base n
  act : ∀ n γ x, app n (E.act n γ x) = F.act n γ (app n x)
  σ : ∀ n x t, app (n + 1) (E.σ n x t) = F.σ n (app n x) t

/-- The category `Sp^Σ` of symmetric spectra of spaces, with levelwise identities and composition.
See more: Hovey–Shipley–Smith, Symmetric spectra, p. 7, prose (following Definition 1.2.2).
See more: Schwede, Symmetric spectra, Definition 1.1.
Catalogue: ht-def-morphism-of-symmetric-spectra. -/
instance instCategory : Category SymmetricSpectrum.{u} where
  Hom := Hom
  id _ := ⟨fun _ => ContinuousMap.id _, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  comp f g := ⟨fun n => (g.app n).comp (f.app n),
    fun n => (congrArg (g.app n) (f.base n)).trans (g.base n),
    fun n γ x => (congrArg (g.app n) (f.act n γ x)).trans (g.act n γ _),
    fun n x t => (congrArg (g.app (n + 1)) (f.σ n x t)).trans (g.σ n _ t)⟩

/-- Level equivalences of symmetric spectra of spaces: every `fₙ` a weak homotopy equivalence.
See more: Schwede, Symmetric spectra, Definition 4.5, first bullet.
Catalogue: ht-def-level-equivalence. -/
def levelEquivalences : MorphismProperty SymmetricSpectrum.{u} := fun _ _ f =>
  ∀ n, (Hom.app f n).IsWeakHomotopyEquiv

end SymmetricSpectrum
