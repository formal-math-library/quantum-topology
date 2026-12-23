import Canon.AlgebraicTopology.CofibrationCategory.HomotopyCategory
import Canon.AlgebraicTopology.ModelCategory.CofibrantlyGenerated
import Canon.AlgebraicTopology.Spectrum.Diagram.Basic
import Canon.AlgebraicTopology.Spectrum.Diagram.DayConvolution
import Mathlib.AlgebraicTopology.RelativeCellComplex.Basic
import Mathlib.Topology.Category.TopCat.Sphere
/-!
# Level equivalences of diagram spaces

Level equivalences, level fibrations and cofibrations of diagrams of spaces, the homotopy category
that they give, cell structures on maps of such diagrams, and the underlying prespectrum of a
diagram spectrum.
-/

universe w v v₁ u u₁

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {C : Type u} [Category.{v} C] {E : Type u₁} [Category.{v₁} E] {D : Type w}
  (ev : D → E ⥤ C) (P : Set D)

/-- The maps sent to weak equivalences by `ev c` for every `c ∈ P`, for any evaluation functors
`ev`. The level equivalences of `D`-spaces are `relativeLevelEquivalences`. -/
def levelEquivalencesOn [CategoryWithWeakEquivalences C] : MorphismProperty E :=
  levelWeakEquivalences fun c : P => ev c

/-- The maps sent to fibrations by `ev c` for every `c ∈ P`. -/
def levelFibrationsOn [CategoryWithFibrations C] : MorphismProperty E :=
  levelFibrations fun c : P => ev c

/-- The maps with the left lifting property against those in both `levelEquivalencesOn` and
`levelFibrationsOn`. -/
def qCofibrationsOn [CategoryWithWeakEquivalences C] [CategoryWithFibrations C] :
    MorphismProperty E :=
  levelProjectiveCofibrations fun c : P => ev c

/-- The images of the maps in `I` under the left adjoints `F c` of `ev c`, for `c ∈ P`. -/
def generatingMapsOn (F : D → C ⥤ E) (_adj : ∀ d, F d ⊣ ev d) (I : MorphismProperty C) :
    MorphismProperty E :=
  fun _ _ f => ∃ c ∈ P, I.strictMap (F c) f

/-- The level homotopy category `Ho_ℓ DT` (relative to `P`): the homotopy category `HoCat` of
`D`-spaces with the level equivalences relative to `P` as weak equivalences; `[X, Y]` is its
hom-set.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §6, unnumbered, prose
(p. 21).
Catalogue: ht-con-homotopy-category-of-a-model-category. -/
abbrev LevelHomotopyCategory [CategoryWithWeakEquivalences C] :=
  @HoCat E _ ⟨levelEquivalencesOn ev P⟩

/-- An FI-CW complex structure on a map `f` of `D`-spaces (Piacenza): a sequential relative cell
complex whose `n`-th step attaches `n`-cells `F_d(∂𝔻ⁿ → 𝔻ⁿ)`, `d ∈ D`, so cells are attached in
order of dimension. It is data; an FI-CW complex is one on `⊥ ⟶ X`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §6, unnumbered, prose
(p. 21).
Catalogue: ht-def-cw-complex-2. -/
abbrev FICWComplex (ev : D → E ⥤ TopCat.{u}) (F : D → TopCat.{u} ⥤ E) (_adj : ∀ d, F d ⊣ ev d)
    {X Y : E} (f : X ⟶ Y) :=
  RelativeCellComplex.{u} (fun (n : ℕ) (d : D) => (F d).map (TopCat.diskBoundaryInclusion n)) f

section CylinderHomotopyClass

open MonoidalCategory

variable {D : Type w} [Category.{v₁} D] {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The honest homotopy classes `π(X, Y)` of maps `X ⟶ Y` of `D`-spaces `X Y : D ⥤ V`, for an
interval `P : Precylinder (𝟙_ V)`: the quotient of the set of maps `X ⟶ Y` by the cylinder
homotopies `X ∧ I ⟶ Y` (`NatTrans.CylinderHomotopy P`), maps up to homotopy before localisation
(`Quot` quotients by the generated equivalence relation).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §6, unnumbered, prose
(p. 21).
Catalogue: ht-con-homotopy-category-of-a-model-category. -/
def CylinderHomotopyClass (P : Precylinder (𝟙_ V)) (X Y : D ⥤ V) : Type _ :=
  Quot fun f g : X ⟶ Y => Nonempty (NatTrans.CylinderHomotopy P f g)

end CylinderHomotopyClass

end HomotopicalAlgebra

namespace MatrixGroupSpectrum

open HomotopicalAlgebra

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The space evaluation `X ↦ Xₙ` on the category `D^S` of `D`-spectra over the sphere
`D`-monoid (`MatrixGroupSpectrum ℝ G`): the functor `Ev_n : D^S ⥤ T` of the source followed by
the forgetful functor from based spaces to spaces; the `G n`-action is forgotten as well.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §8, unnumbered, prose
(p. 24).
Convention: the values are the underlying spaces of the based spaces `Ev_n X`, on which their weak equivalences and fibrations are read; a left adjoint of this functor is `F_n` after adjoining a disjoint basepoint, so the generating maps `F_n i₊` of the level model structure are its images of the unbased cells.
Catalogue: ht-con-the-category-d-s-of-d-spectra-over-the-sphere-d-monoid-s. -/
def spaceEval (n : ℕ) : MatrixGroupSpectrum.{u} ℝ G ⥤ TopCat.{u} where
  obj X := TopCat.of (X.X n)
  map φ := TopCat.ofHom ⟨φ.f n, φ.continuous_f n⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction along `N ⊆ D` (`{1} ⊆ G n`): the underlying prespectrum `N^S = P` of a
`D`-spectrum, with the same spaces and structure maps; for `D = Σ, I` it is the end of the chain
`I^S → Σ^S → P` (`OrthogonalSpectrum.toSymmetric` first).
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, (8.1), unnumbered
(p. 24).
Catalogue: ht-con-the-chain-of-domain-categories-n-i-w-and-their-sphere-spectr. -/
def toPrespectrum : MatrixGroupSpectrum.{u} ℝ G ⥤ MatrixGroupSpectrum.{u} ℝ natGroup :=
  restrict fun _ => bot_le

end MatrixGroupSpectrum
