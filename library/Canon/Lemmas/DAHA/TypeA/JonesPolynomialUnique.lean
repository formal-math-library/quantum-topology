/-
The DAHA-Jones polynomial of a torus knot when all its words have one value.
-/
import Canon.DAHA.TypeA.JonesPolynomial
import Canon.Lemmas.DAHA.TypeA.ModularColumn

/-!
# Uniqueness of the DAHA-Jones polynomial

If there is one Macdonald polynomial and all words with one first column give it one value, that
value is the one DAHA-Jones polynomial, and conversely.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ} {a b : ℤ} {μ : YoungDiagram} {x : K}

/-- One value of all words gives exactly one DAHA-Jones polynomial. -/
theorem isJonesPolynomial_iff_of_forall
    (hu : ∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P) (hco : IsCoprime a b)
    (hne : ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P → evalRho v P ≠ 0)
    (h : ∀ P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P → ∀ g : FreeGroup (Fin 2),
      (modularImage g).1 0 0 = a → (modularImage g).1 1 0 = b →
        evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P = x) (F : K) :
    IsJonesPolynomial n r v a b μ F ↔ F = x := by
  refine ⟨fun ⟨P, g, hP, _, ⟨h0, h1⟩, hF⟩ => hF ▸ h P hP g h0 h1, ?_⟩
  rintro rfl
  obtain ⟨P, hP, -⟩ := hu
  obtain ⟨M, ha, hb⟩ := hco.exists_SL2_col 0
  obtain ⟨g, rfl⟩ := modularImage_surjective M
  exact ⟨P, g, hP, hne P hP, ⟨ha, hb⟩, h P hP g ha hb⟩

/-- A unique DAHA-Jones polynomial is the value of every word. -/
theorem value_eq_of_isJonesPolynomial_iff
    (hu : ∃! P, IsMacdonaldPolynomial (n := n) (r ^ 2) v μ P)
    (h : ∀ F, IsJonesPolynomial n r v a b μ F ↔ F = x) {P : Laurent K n}
    (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) :
    evalRho v P ≠ 0 ∧ ∀ g : FreeGroup (Fin 2),
      (modularImage g).1 0 0 = a → (modularImage g).1 1 0 = b →
        evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent P)) / evalRho v P = x := by
  obtain ⟨Q, g', hQ, hne, -⟩ := (h x).2 rfl
  obtain rfl := hu.unique hP hQ
  exact ⟨hne, fun g h0 h1 => (h _).1 ⟨P, g, hP, hne, ⟨h0, h1⟩, rfl⟩⟩

end DAHA.TypeA
