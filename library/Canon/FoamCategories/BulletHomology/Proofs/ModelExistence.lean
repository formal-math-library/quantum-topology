/-
Models of the homology of every forward diagram from the functor of the factorizations.
-/
import Canon.Lemmas.FurtherTheory.FoamComparison.Forward

/-!
# Models at all large stages

* `FoamCat.exists_isColouredModel_of_forward`: the models of
  `FurtherTheory.FoamComparison.exists_isColouredModel_of_forward`, their shifts unnamed.
-/

open CategoryTheory FurtherTheory.FoamComparison

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- **Models of every diagram with forward crossings**, in degrees moved by two integers that
depend on the diagram alone. -/
theorem exists_isColouredModel_of_forward (hn : 2 ≤ n) (D : LinkDiagram n)
    (hfwd : ∀ p x y over q, ((p, .cross x y over, q) : LinkLayer n) ∈ D.1 →
        x.forward = true ∧ y.forward = true) :
    ∃ (s₀ : ℕ) (a b : ℤ), ∀ s, s₀ ≤ s → ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
      (d : B → ℤ) (G : ℤ → _ ⥤ ModuleCat.{0} k), IsColouredModel D a b s d G := by
  obtain ⟨s₀, h⟩ := FurtherTheory.FoamComparison.exists_isColouredModel_of_forward (k := k) hn D (by
    rintro ⟨p, f | z | z | ⟨x, y, over⟩, q⟩ hl
    exacts [f.elim, trivial, trivial, hfwd p x y over q hl])
  exact ⟨s₀, _, _, h⟩

end FoamCat

end
