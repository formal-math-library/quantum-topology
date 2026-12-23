import Canon.AlgebraicTopology.Spectrum.SModule.Homology
import Canon.AlgebraicTopology.Spectrum.SModule.ModelStructure

universe w u v

open HomotopicalAlgebra CategoryTheory CategoryTheory.Limits

noncomputable section

namespace CoordinateFree

variable {E : Type u}
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

set_option hygiene false in
local notation "𝕌" =>
  (IndexingSet.univ : IndexingSet E)

variable {T : Monad (Spectrum.{u, v} 𝕌)}
  {W : LSmashStructure T}

namespace LSmashStructure.SAlgebra

variable {A : W.SAlgebra}
  {P Q : ℤ → A.Mod}
  (κ : ∀ d, P d ⟶ Q d)

/-- The property of being a *finite cell `A`-module*: some map to the module from an initial
`A`-module `*` carries a relative cell structure, built from the maps `κ d`, whose set of cells
is finite.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §6, after
Proposition 6.5 (cell and CW R-modules); §1, before Theorem 1.3 (cells, cellular maps); Rognes,
Spectral Sequences.
Catalogue: ht-def-finite-cell-and-finite-cw-r-modules-the-categories-f-r-and-f. -/
def IsFiniteCellModule : ObjectProperty A.Mod := fun X =>
  ∃ (pt : A.Mod) (e : pt ⟶ X),
    Nonempty (IsInitial pt) ∧ ∃ c : RelCellStructure.{w} κ e, Finite c.Cells

/-- Finite cell `A`-modules with all `A`-module maps between them, as a full subcategory of
`𝓜_A`; this is the category `fℭA`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Blumberg–Mandell, The localization sequence for the algebraic K-theory of topological
K-theory, arXiv:math/0606513; Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy
theory, §6, after Proposition 6.5 (cell and CW R-modules); §1, before Theorem 1.3 (cells, cellular
maps).
Catalogue: ht-def-finite-cell-and-finite-cw-r-modules-the-categories-f-r-and-f. -/
abbrev FiniteCellMod :=
  (IsFiniteCellModule.{w} κ).FullSubcategory

/-- A *finite CW `A`-module* is an `A`-module together with a chosen cell structure over an initial
`A`-module, such that the cells are finite in number and every cell is attached only to cells of
smaller dimension.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §6, after
Proposition 6.5 (cell and CW R-modules); §1, before Theorem 1.3 (cells, cellular maps); Rognes,
Spectral Sequences.
Catalogue: ht-def-finite-cell-and-finite-cw-r-modules-the-categories-f-r-and-f. -/
structure FiniteCWMod where
  /-- The underlying `A`-module. -/
  obj : A.Mod
  /-- The `A`-module `*` from which the cells are built up. -/
  base : A.Mod
  /-- The base is an initial object. -/
  isInitial : IsInitial base
  /-- The structure map from the base to the underlying module. -/
  incl : base ⟶ obj
  /-- The chosen cell structure on the map from the base. -/
  str : RelCellStructure.{w} κ incl
  /-- Cells are attached only to cells of lower dimension. -/
  isCW : str.IsCW
  /-- The set of cells is finite. -/
  finite : Finite str.Cells

/-- Finite CW `A`-modules form a category `fℭ𝒲A`, whose morphisms are the cellular maps of
`A`-modules.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §VI.3.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §6, after
Proposition 6.5 (cell and CW R-modules); §1, before Theorem 1.3 (cells, cellular maps); Rognes,
Spectral Sequences.
Catalogue: ht-def-finite-cell-and-finite-cw-r-modules-the-categories-f-r-and-f. -/
instance :
    Category (FiniteCWMod.{w} κ) where
  Hom X Y := {f : X.obj ⟶ Y.obj // X.str.IsCellular Y.str f}
  id X := ⟨𝟙 X.obj, fun _ Z hZ =>
    ⟨Z, 𝟙 Z.obj, hZ, by rw [Category.comp_id, Category.id_comp]⟩⟩
  comp f g := ⟨f.1 ≫ g.1, fun d Z hZ => by
    rcases f.2 d Z hZ with ⟨Z', a, hZ', ea⟩
    rcases g.2 d Z' hZ' with ⟨Z'', b, hZ'', eb⟩
    refine ⟨Z'', a ≫ b, hZ'', ?_⟩
    rw [Category.assoc, eb, reassoc_of% ea]⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Two `A`-modules `X` and `Y` are *homotopy equivalent* when there are `A`-module maps
`X → Y` and `Y → X` whose two composites are homotopic to the identities. The homotopies are those
of `Mod.Homotopy A`, so they run through maps of `A`-modules.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §7, before
Theorem 7.11; §6, after Theorem 6.4 (homotopy of R-modules).
Catalogue: ht-def-wedge-summand. -/
def Mod.HomotopyEquivalent
    (X Y : A.Mod) : Prop :=
  ∃ (f : X ⟶ Y) (g : Y ⟶ X),
    Nonempty (Mod.Homotopy A (f ≫ g) (𝟙 X)) ∧ Nonempty (Mod.Homotopy A (g ≫ f) (𝟙 Y))

/-- `X` is, up to homotopy, a *wedge summand* of `Y`: for some cell `A`-module `X'`, the module `Y`
is homotopy equivalent to a coproduct `X ∨ X'`.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §7, before
Theorem 7.11; §6, after Theorem 6.4 (homotopy of R-modules).
Catalogue: ht-def-wedge-summand. -/
def IsWedgeSummand
    (X Y : A.Mod) : Prop :=
  ∃ (X' pt : A.Mod) (e : pt ⟶ X'),
    Nonempty (IsInitial pt) ∧ Nonempty (RelCellStructure.{w} κ e) ∧
      ∃ c : BinaryCofan X X', Nonempty (IsColimit c) ∧ Mod.HomotopyEquivalent Y c.pt

/-- An `A`-module `X` is *semi-finite* if some finite cell `A`-module has it as a wedge summand
up to homotopy. No commutativity of `A` is assumed.
Original citation: Elmendorf, Kriz, Mandell, May, Rings, modules, and algebras in stable homotopy theory, §III.7.
See more: Elmendorf–Kriz–Mandell–May, Modern foundations for stable homotopy theory, §7, before
Theorem 7.11; §6, after Theorem 6.4 (homotopy of R-modules).
Catalogue: ht-def-semi-finite-r-module. -/
def IsSemiFinite
    (X : A.Mod) : Prop :=
  ∃ Y : A.Mod,
    IsFiniteCellModule.{w} κ Y ∧ IsWedgeSummand.{w} κ X Y

end LSmashStructure.SAlgebra

end CoordinateFree
