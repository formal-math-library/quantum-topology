import Canon.AlgebraicTopology.Spectrum.Excisive

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

/-- A spectrum object with prescribed diagonal and loop squares: objects `E(n)` of `C` and chosen
equivalences `E(n) ≃ ΩE(n+1)`, each a cartesian square `E(n) → ∗, ∗ → E(n+1)` with final corners
`{0}`, `{1}`, with a vertex of `spectrumObjects C` (the `ℤ × ℤ` model of `Sp(C)`) whose diagonal
square at `(n, n)` is the chosen one.
See more: Lurie, Higher Algebra, Remark 1.4.1.11.
Catalogue: qt-con-spectrum-object-assembled-from-a-representable-cohomology-th. -/
structure SpectrumObjectWithLoopSquares (C : SSet.{u}) (E : ℤ → C _⦋0⦌) where
  /-- The chosen equivalence `E(n) ≃ ΩE(n+1)`, a square `cube 2 ⟶ C`. -/
  loopSquare : ℤ → (cube 2 ⟶ C)
  /-- The corner `∅` of the `n`-th square is `E(n)`. -/
  loopSquare_empty (n : ℤ) : (loopSquare n).app (op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩) = E n
  /-- The corner `{0, 1}` of the `n`-th square is `E(n+1)`. -/
  loopSquare_univ (n : ℤ) :
    (loopSquare n).app (op ⦋0⦌) (nerveEquiv.symm ⟨Finset.univ⟩) = E (n + 1)
  /-- The corners `{0}` and `{1}` are final. -/
  isFinal (n : ℤ) (i : Fin 2) :
    IsHomTerminal C ((loopSquare n).app (op ⦋0⦌) (nerveEquiv.symm ⟨{i}⟩))
  /-- The square exhibits `E(n)` as the loop object `ΩE(n+1)`. -/
  isCartesian (n : ℤ) : IsCartesianCube (loopSquare n)
  /-- The assembled object `E` of `Sp(C)`. -/
  spectrum : ((ihom (nerve (ULift.{u} (ℤ × ℤ)))).obj C) _⦋0⦌
  /-- The assembled object lies in `Sp(C)`. -/
  mem : spectrum ∈ (spectrumObjects C).obj (op ⦋0⦌)
  /-- The diagonal square of `E` at `(n, n)` is the chosen square. -/
  restrict (n : ℤ) : nerveMap (diagSquare n).monotone.functor ≫ homOfVertex spectrum = loopSquare n

/-- Auxiliary: the earlier name of `SpectrumObjectWithLoopSquares`, the same structure.
See more: Lurie, Higher Algebra, Remark 1.4.1.11 (auxiliary; the printed notion is the spectrum
object assembled from a representable cohomology theory).
Catalogue: qt-con-spectrum-object-assembled-from-a-representable-cohomology-th. -/
abbrev SpectrumAssembly (C : SSet.{u}) (E : ℤ → C _⦋0⦌) : Type u :=
  SpectrumObjectWithLoopSquares C E

end SSet
