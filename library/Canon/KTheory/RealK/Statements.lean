import Canon.KTheory.RealK

/-!
# Periodicity of the groups of momentum space
-/

noncomputable section

namespace KTheory

/-- Bott periodicity of the table of topological phases: the real groups `KR^{-q}` of `ℝ^d`
depend only on `q - d` modulo `8`, and the complex ones only on `q - d` modulo `2`.

Catalogue: qt-thm-w-mod-8-and-mod-2-periodicity-of-the-topological-p
First proved or stated (we believe): Bott (1959), The stable homotopy of the classical groups [original periodicity]; Atiyah (1966), K-theory and reality [periodicity in Real K-theory]; Kitaev (2009), Periodic table for topological insulators and superconductors [application to phases]. -/
theorem momentum_periodicity (q d q' d' : ℕ) :
    (((q : ℤ) - d ≡ (q' : ℤ) - d' [ZMOD 8]) →
      Nonempty (momentumKR q d ≃+ momentumKR q' d')) ∧
    (((q : ℤ) - d ≡ (q' : ℤ) - d' [ZMOD 2]) →
      Nonempty (momentumK q d ≃+ momentumK q' d')) := sorry

end KTheory

end
