import Canon.CategoryTheory.Monoidal.Fusion.Witt

noncomputable section

universe v u

namespace CategoryTheory

open MonoidalCategory

/-- A *strict modular invariant* for `(S, T)` with unit index `i₀`: an integral matrix `Z` that
commutes with `S` and `T` (`Matrix.IsModularInvariant`), has nonnegative entries, and has
`Z i₀ i₀ = 1`. This is EGNO's definition: a matrix commuting with `S` and `T`, with
nonnegative integer entries and entry `1` at the unit object. The index `i₀` stands for
the unit object; nothing here ties it to `S` or `T`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.11, p. 272, prose, unnumbered.
Catalogue: qt-def-modular-invariant-2. -/
def _root_.Matrix.IsStrictModularInvariant {ι : Type*} [Fintype ι] (S T : Matrix ι ι ℂ) (i₀ : ι)
    (Z : Matrix ι ι ℤ) : Prop :=
  Matrix.IsModularInvariant S T Z ∧ (∀ i j, 0 ≤ Z i j) ∧ Z i₀ i₀ = 1

namespace RibbonCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C] [Linear ℂ C]
  [IsAbsolutelySimple ℂ (𝟙_ C)] [Fintype (SimpleClass C)]

/-- A *strict modular invariant* of a modular category: a modular invariant (commuting with `S̃`
and `T = diag θ⁻¹`) with nonnegative entries whose diagonal entry at the class of `𝟙` is `1`.
The unit clause asks `Z o o = 1` for every class `o` whose representative is isomorphic to
`𝟙`; it is vacuous where no class contains `𝟙`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §8.27.11, p. 272, prose, unnumbered.
Catalogue: qt-def-modular-invariant-2. -/
def IsStrictModularInvariant (Z : Matrix (SimpleClass C) (SimpleClass C) ℤ) : Prop :=
  IsModularInvariant Z ∧ (∀ i j, 0 ≤ Z i j) ∧
    ∀ o : SimpleClass C, Nonempty (o.1.out ≅ 𝟙_ C) → Z o o = 1

end RibbonCategory

end CategoryTheory
