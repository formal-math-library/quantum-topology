import Canon.AlgebraicTopology.Spectrum.Diagram.LevelModel
import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells

universe u

open CategoryTheory Limits HomotopicalAlgebra TopCat

namespace MatrixGroupSpectrum

variable {G : ∀ n : ℕ, Submonoid (Matrix (Fin n) (Fin n) ℝ)}

/-- The dimension `m - n ∈ ℤ` of the cell `F_n Dᵐ₊` indexed by `p = (n, m)`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered
(opening paragraph, p. 34).
Catalogue: ht-def-cw-d-spectrum. -/
def cellDim (p : ℕ × ℕ) : ℤ :=
  (p.2 : ℤ) - p.1

/-- The dimension of the cell indexed by `(n, m)` is `m - n`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered
(opening paragraph, p. 34).
Catalogue: ht-def-cw-d-spectrum. -/
@[simp] lemma cellDim_mk (n m : ℕ) : cellDim (n, m) = (m : ℤ) - n := rfl

/-- The `FI`-cells of dimension `k`: for `(n, m)` with `m - n = k`, the image
`F_n(∂𝔻ᵐ → 𝔻ᵐ) = F_n(Sᵐ⁻¹₊ → Dᵐ₊)` of the boundary inclusion under the free functor `F n`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered
(opening paragraph, p. 34).
Catalogue: ht-def-cw-d-spectrum. -/
noncomputable def cellsOfDim (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (k : ℤ)
    (p : {p : ℕ × ℕ // cellDim p = k}) :
    (F p.1.1).obj (∂𝔻 p.1.2) ⟶ (F p.1.1).obj (𝔻 p.1.2) :=
  (F p.1.1).map (diskBoundaryInclusion p.1.2)

/-- A CW structure on a `D`-spectrum `X` (for free functors `F n ⊣ Evₙ`): skeleta `Xᵏ`, `k ∈ ℤ`,
with `X = colimₖ Xᵏ`, where `Xᵏ⁺¹` is obtained from `Xᵏ` by attaching cells `F_n Dᵐ₊` of dimension
`m - n = k + 1` along their boundaries, and at every level `q` the skeleta `Xᵏ_q` are a point for
all small enough `k`; so every cell is attached to cells of lower dimension.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered
(opening paragraph, p. 34).
Catalogue: ht-def-cw-d-spectrum. -/
structure CWStructure (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G)
    (_adj : ∀ n, F n ⊣ spaceEval n) (X : MatrixGroupSpectrum.{u} ℝ G) where
  /-- The skeleton `Xᵏ`: the cells of dimension at most `k`. -/
  skeleton : ℤ ⥤ MatrixGroupSpectrum.{u} ℝ G
  /-- The inclusions `Xᵏ → X`. -/
  incl : skeleton ⟶ (Functor.const ℤ).obj X
  /-- `X` is the colimit of its skeleta. -/
  isColimit : IsColimit (Cocone.mk X incl)
  /-- `Xᵏ⁺¹` is `Xᵏ` with cells of dimension `k + 1` attached. -/
  attachCells (k : ℤ) :
    AttachCells.{u} (cellsOfDim F (k + 1)) (skeleton.map (homOfLE (by omega : k ≤ k + 1)))
  /-- At each level the filtration starts from a point. -/
  trivial_below (q : ℕ) : ∃ k : ℤ, ∀ k' ≤ k, Subsingleton ((skeleton.obj k').X q)

/-- A CW `D`-spectrum: a `D`-spectrum that admits a CW structure, i.e. an `FI`-cell complex built
from cells `F_n Dᵐ₊` of dimension `m - n` (see `CWStructure` for the precise conditions). Here
this is the existence of a `CWStructure` on `X` relative to the functors `F n` and adjunctions
`adj`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §11, unnumbered
(opening paragraph, p. 34).
Catalogue: ht-def-cw-d-spectrum. -/
def IsCW (F : ℕ → TopCat.{u} ⥤ MatrixGroupSpectrum.{u} ℝ G) (adj : ∀ n, F n ⊣ spaceEval n)
    (X : MatrixGroupSpectrum.{u} ℝ G) : Prop :=
  Nonempty (CWStructure F adj X)

end MatrixGroupSpectrum
