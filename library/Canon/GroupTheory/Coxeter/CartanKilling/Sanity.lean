import Canon.GroupTheory.Coxeter.CartanKilling
import Mathlib.SetTheory.Cardinal.Finite

namespace CartanKillingType.Sanity

open CartanKillingType

set_option backward.isDefEq.respectTransparency false in
/-- The Coxeter matrix of `A₁ × A₂`: node `0` isolated, nodes `1 — 2` joined. -/
def matrixA₁A₂ : CoxeterMatrix (Fin 3) where
  M := !![1, 2, 2;
          2, 1, 3;
          2, 3, 1]

/-- The Coxeter system of `G₂` is of type `I₂(6)`.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
theorem isOfType_G₂_I_six : CoxeterMatrix.G₂.toCoxeterSystem.IsOfType (I 6) :=
  ⟨by simp [IsAdmissible], Equiv.refl _, CoxeterMatrix.ext <| Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> rfl⟩

/-- A Coxeter system with no simple reflections (the trivial group) has no Cartan–Killing type.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
theorem not_isOfType_of_isEmpty {B W : Type*} [Group W] [IsEmpty B] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (T : CartanKillingType) : ¬ cs.IsOfType T := by
  rintro ⟨hT, e, -⟩
  have : IsEmpty (Fin T.rank) := e.symm.isEmpty
  have h0 : T.rank = 0 := Nat.eq_zero_of_not_pos fun hpos => this.false ⟨0, hpos⟩
  cases T <;> simp_all [IsAdmissible, rank]

/-- The Coxeter system of the `B₂` matrix (the square) is of type `C₂` but not of type `B₂`:
in the source `C_n` starts at `n = 2` and `B_n` at `n = 3`.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
theorem isOfType_C_two_and_not_B_two :
    (CoxeterMatrix.B 2).toCoxeterSystem.IsOfType (C 2) ∧
      ¬ (CoxeterMatrix.B 2).toCoxeterSystem.IsOfType (B 2) :=
  ⟨⟨le_refl 2, Equiv.refl _, CoxeterMatrix.ext <| Matrix.ext fun _ _ => rfl⟩,
    fun h => absurd h.1 (by simp [IsAdmissible])⟩

/-- In a Coxeter system of type `D₄` exactly three pairs of simple reflections have `m = 3`
(six ordered pairs): the Coxeter graph is the tree with a central node of valence three.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
theorem card_pairs_three_of_isOfType_D_four {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (h : cs.IsOfType (D 4)) :
    Nat.card {p : B × B // M p.1 p.2 = 3} = 6 := by
  obtain ⟨-, e, he⟩ := h
  rw [Nat.card_congr (Equiv.subtypeEquiv (e.prodCongr e)
    (q := fun q => (D 4).coxeterMatrix q.1 q.2 = 3) fun p => by
      simp [← he, CoxeterMatrix.reindex_apply])]
  rw [Nat.card_eq_fintype_card]
  decide

/-- The Coxeter system of `A₁ × A₂` is not of type `G₂`, although its group is isomorphic to
`W(G₂)` as an abstract group.
Catalogue: rt-def-cartan-killing-types-finite-coxeter-groups. -/
theorem not_isOfType_A₁A₂_G₂ : ¬ matrixA₁A₂.toCoxeterSystem.IsOfType G₂ := by
  rintro ⟨-, e, -⟩
  exact absurd (Fin.equiv_iff_eq.mp ⟨e⟩) (by decide)

end CartanKillingType.Sanity
