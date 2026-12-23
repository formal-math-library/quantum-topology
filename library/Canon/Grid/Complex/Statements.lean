/-
Statement: the grid complex of a grid diagram is a filtered chain complex.
-/
import Canon.Grid.Complex
import Canon.Grid.Filtered
import Canon.Grid.SignAssignment
import Mathlib.Data.ZMod.Basic

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- The grid complex is a filtered chain complex (Propositions 2.9, 2.10 and 4.20 of Manolescu,
Ozsváth, Szabó and Thurston).

Let `G` be a grid diagram of grid number `n`. The grid complex over a ring `k` is the free module
`Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k` on the grid states, with its Maslov pieces
`G.maslovPiece k d` and its Alexander filtration levels `G.alexanderFiltration k s`.

* Over the field with two elements, the differential `G.gridDifferential (ZMod 2) fun _ => 1`
  maps the piece of Maslov grading `d` into the piece of Maslov grading `d - 1`, maps every level
  of the Alexander filtration into itself, and has square zero; so these data form a filtered
  chain complex over the polynomial ring, the variable of column `i` having as degree the basis
  vector of the component of the link through the `O` of that column.
* Over the integers the same four assertions hold for the signed differential
  `G.gridDifferential ℤ S.sign` of every sign assignment `S`.
* For two sign assignments `S₁` and `S₂` there is an automorphism of the module over the
  polynomial ring that intertwines the two signed differentials; it can be chosen to map every
  Maslov piece and every level of the Alexander filtration onto itself.

Catalogue: qt-prop-the-grid-complex-is-a-filtered-chain-complex
First proved or stated (we believe): Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology (over F₂); Manolescu, Ozsváth, Szabó, Thurston (2006), On combinatorial link Floer homology (over ℤ). -/
theorem isFilteredComplex_differential (G : Diagram n) :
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
            e c ∈ G.alexanderFiltration ℤ s ↔ c ∈ G.alexanderFiltration ℤ s := sorry

end Diagram

end Grid
