/-
Proof that the grid complex of a grid diagram is a filtered chain complex.
-/
import Canon.Grid.Complex.Statements
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.ComplexGauge

/-!
# Proof that the grid complex is a filtered chain complex

The statement is `Grid.Diagram.isFilteredComplex_differential` (Propositions 2.9, 2.10 and 4.20
of Manolescu, Ozsváth, Szabó and Thurston).
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

-- Coercions of linear equivalences are elaborated here as in the statements file, whose imports
-- do not contain the later shortcut instance for them.
attribute [local instance 2000] LinearEquiv.instEquivLike

/-- The grid complex is a filtered chain complex, over the field with two elements and, for every
sign assignment, over the integers; the complexes of two sign assignments are isomorphic.

Route: Proposition 2.9 cites Lemma 2.5 for the Maslov grading, here `Grid.Diagram.maslov_src`,
and the formula for the change of the Alexander function across a rectangle, here
`Grid.Diagram.alexander_src_sub_tgt`; they give `Grid.Diagram.differential_mem_maslovPiece` and
`Grid.Diagram.differential_mem_alexanderFiltration`.  Proposition 2.10 pairs off the two
decompositions of a domain into two empty rectangles and cancels the thin annuli; this is
`Grid.sum_juxt_of_add_self`, giving
`Grid.Diagram.differential_comp_differential_of_two_eq_zero`.  Proposition 4.20 repeats the
pairing with the axioms of a sign assignment, `Grid.SignAssignment.sum_juxt`, giving
`Grid.Diagram.differential_comp_differential`, and cites Theorem 4.2 for the function `f` of
the isomorphism `x ↦ f(x) · x`, here `Grid.SignAssignment.exists_gauge` and
`Grid.Diagram.signEquiv`.  Departures: Lemma 2.5 and the formula for the Alexander function are
proved by expanding the pair counts bilinearly instead of cutting the torus open at a corner of
the rectangle and using winding numbers; the uniqueness half of Theorem 4.2 is proved from the
Coxeter presentation of the symmetric group (`Equiv.Perm.exists_sign_gauge_of_flat`) followed by
decompositions of L-shaped domains, not by the explicit formula of the source; the remaining
laws of a filtered complex, which the source leaves to the reader (the grid complex is the direct
sum of its Maslov pieces, the filtration is increasing and exhaustive, every level is the sum of
its homogeneous parts, the variables shift the grading and the filtration), are checked in
`Grid.Diagram.isFilteredComplex_of_comp_eq_zero`;
the differential of the statement is the signed count of rectangles of these lemmas, over the
field with two elements by `Grid.Diagram.gridDifferential_of_two_eq_zero` and for a sign
assignment by `Grid.Diagram.gridDifferential_sign`. -/
theorem isFilteredComplex_differential_proved (G : Diagram n) :
    ((∀ (d : ℤ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
          c ∈ G.maslovPiece (ZMod 2) d →
            G.gridDifferential (ZMod 2) (fun _ => 1) c ∈ G.maslovPiece (ZMod 2) (d - 1)) ∧
        (∀ (s : G.Component → ℚ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)),
          c ∈ G.alexanderFiltration (ZMod 2) s →
            G.gridDifferential (ZMod 2) (fun _ => 1) c ∈ G.alexanderFiltration (ZMod 2) s) ∧
        G.gridDifferential (ZMod 2) (fun _ => 1) ∘ₗ
            G.gridDifferential (ZMod 2) (fun _ => 1) = 0 ∧
        IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
          (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup) (G.alexanderFiltration (ZMod 2))
          (G.gridDifferential (ZMod 2) fun _ => 1)) ∧
      (∀ S : SignAssignment n,
        (∀ (d : ℤ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ),
          c ∈ G.maslovPiece ℤ d → G.gridDifferential ℤ S.sign c ∈ G.maslovPiece ℤ (d - 1)) ∧
        (∀ (s : G.Component → ℚ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ),
          c ∈ G.alexanderFiltration ℤ s →
            G.gridDifferential ℤ S.sign c ∈ G.alexanderFiltration ℤ s) ∧
        G.gridDifferential ℤ S.sign ∘ₗ G.gridDifferential ℤ S.sign = 0 ∧
        IsFilteredComplex (fun i : Fin n => Pi.single (G.comp i) (1 : ℚ))
          (fun d => (G.maslovPiece ℤ d).toAddSubgroup) (G.alexanderFiltration ℤ)
          (G.gridDifferential ℤ S.sign)) ∧
      ∀ S₁ S₂ : SignAssignment n,
        ∃ e : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ) ≃ₗ[MvPolynomial (Fin n) ℤ]
            (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ),
          (∀ c, e (G.gridDifferential ℤ S₁.sign c) = G.gridDifferential ℤ S₂.sign (e c)) ∧
          (∀ (d : ℤ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ),
            e c ∈ G.maslovPiece ℤ d ↔ c ∈ G.maslovPiece ℤ d) ∧
          ∀ (s : G.Component → ℚ) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) ℤ),
            e c ∈ G.alexanderFiltration ℤ s ↔ c ∈ G.alexanderFiltration ℤ s := by
  have e2 : G.gridDifferential (ZMod 2) (fun _ => 1) = G.differential (ZMod 2) (fun _ => 1) :=
    G.gridDifferential_of_two_eq_zero (ZMod 2) _ (by decide)
  have eS : ∀ S : SignAssignment n, G.gridDifferential ℤ S.sign = G.differential ℤ S.sign :=
    fun S => G.gridDifferential_sign ℤ S
  simp only [e2, eS]
  have h2 := G.differential_comp_differential_of_two_eq_zero (ZMod 2) (by decide) (fun _ => 1)
  refine ⟨⟨fun d c hc => G.differential_mem_maslovPiece _ _ hc,
    fun s c hc => G.differential_mem_alexanderFiltration _ _ hc, h2,
    G.isFilteredComplex_of_comp_eq_zero _ _ h2⟩, fun S => ?_,
    fun S₁ S₂ => G.exists_linearEquiv_differential S₁ S₂⟩
  have hS := G.differential_comp_differential ℤ S
  exact ⟨fun d c hc => G.differential_mem_maslovPiece _ _ hc,
    fun s c hc => G.differential_mem_alexanderFiltration _ _ hc, hS,
    G.isFilteredComplex_of_comp_eq_zero _ _ hS⟩

end Diagram

end Grid
