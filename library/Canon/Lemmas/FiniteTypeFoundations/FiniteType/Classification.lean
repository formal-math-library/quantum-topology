/-
Classification by linking matrices from the realisations of matrices.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.Brackets
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.PivotMoves

/-!
# Classification by linking matrices

Suppose that cobordisms realise symmetric matrices on arcs and circles, that two realisations of
one matrix are joined by a relation, say surgeries along Y-graphs, and that a matrix and its
pivot have a common realisation. Then a Lagrangian class with a realisation whose circles form a
unimodular block is joined to every other with the same linking matrix.

## Main results

* `FiniteTypeFoundations.reflTransGen_of_realises`: the realisations of equivalent matrices.
* `FiniteTypeFoundations.reflTransGen_of_hasLinking`: the classification.
-/

open Matrix Relation

noncomputable section

namespace FiniteTypeFoundations

variable {ι : Type*}

/-- A pivot keeps the symmetry. -/
theorem pivotElim_isSymm {k : ℕ} {Q : Matrix (ι ⊕ Fin (k + 1)) (ι ⊕ Fin (k + 1)) ℤ}
    (hQ : Q.IsSymm) (j : Fin (k + 1)) : (pivotElim Q j).IsSymm :=
  IsSymm.ext fun x y => by
    simp [pivotElim, hQ.apply, mul_right_comm]

variable {α : Type*} {r : α → α → Prop}
  {Realises : (Σ k, Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ) → α → Prop}

/-- **Realisations of matrices related by pivots reach each other**, when realisations of one
matrix do, every symmetric matrix is realised and a pivot has a common realisation with its
matrix. -/
theorem reflTransGen_of_realises
    (hone : ∀ Q x y, Q.2.IsSymm → Realises Q x → Realises Q y → ReflTransGen r x y)
    (hreal : ∀ {k : ℕ} (Q : Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ), Q.IsSymm →
      ∃ x, Realises ⟨k, Q⟩ x)
    (hpivot : ∀ {k : ℕ} (Q : Matrix (ι ⊕ Fin (k + 1)) (ι ⊕ Fin (k + 1)) ℤ) (j : Fin (k + 1)),
      Q.IsSymm → IsUnit (Q (.inr j) (.inr j)) → (∀ x, (Q x (.inr j)).natAbs ≤ 1) →
        ∃ x, Realises ⟨k + 1, Q⟩ x ∧ Realises ⟨k, pivotElim Q j⟩ x)
    {A B : Σ k, Matrix (ι ⊕ Fin k) (ι ⊕ Fin k) ℤ} (h : EqvGen (PivotMove ι) A B)
    (hA : A.2.IsSymm) {x y : α} (hx : Realises A x) (hy : Realises B y) :
    ReflTransGen r x y := by
  suffices key : (A.2.IsSymm ↔ B.2.IsSymm) ∧ (A.2.IsSymm → ∀ x y, Realises A x → Realises B y →
      ReflTransGen r x y ∧ ReflTransGen r y x) from (key.2 hA x y hx hy).1
  clear hA hx hy x y
  induction h with
  | rel A B h =>
    obtain ⟨Q, j, hQ, hj, hrow⟩ := h
    refine ⟨iff_of_true hQ (pivotElim_isSymm hQ j), fun _ x y hx hy => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hpivot Q j hQ hj hrow
    exact ⟨(hone _ x z hQ hx hz).trans (hone _ z y (pivotElim_isSymm hQ j) hz' hy),
      (hone _ y z (pivotElim_isSymm hQ j) hy hz').trans (hone _ z x hQ hz hx)⟩
  | refl A => exact ⟨Iff.rfl, fun hA x y hx hy => ⟨hone A x y hA hx hy, hone A y x hA hy hx⟩⟩
  | symm A B _ ih =>
    exact ⟨ih.1.symm, fun hB x y hx hy => (ih.2 (ih.1.2 hB) y x hy hx).symm⟩
  | trans A B C _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hA x y hx hy => ?_⟩
    obtain ⟨z, hz⟩ := hreal B.2 (ih.1.1 hA)
    obtain ⟨h₁, h₂⟩ := ih.2 hA x z hx hz
    obtain ⟨h₃, h₄⟩ := ih'.2 (ih.1.1 hA) z y hz hy
    exact ⟨h₁.trans h₃, h₄.trans h₂⟩

variable {g f : ℕ}

/-- **Classes with one linking matrix reach each other**, given realisations of matrices by
classes and presentations with unimodular circles. -/
theorem reflTransGen_of_hasLinking {r : CobordismClass g f → CobordismClass g f → Prop}
    {Realises : (Σ k, Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ) →
      CobordismClass g f → Prop}
    (hone : ∀ Q x y, Q.2.IsSymm → Realises Q x → Realises Q y → ReflTransGen r x y)
    (hreal : ∀ {k : ℕ} (Q : Matrix (ArcIndex g f ⊕ Fin k) (ArcIndex g f ⊕ Fin k) ℤ), Q.IsSymm →
      ∃ x, Realises ⟨k, Q⟩ x)
    (hpivot : ∀ {k : ℕ} (Q : Matrix (ArcIndex g f ⊕ Fin (k + 1)) (ArcIndex g f ⊕ Fin (k + 1)) ℤ)
      (j : Fin (k + 1)), Q.IsSymm → IsUnit (Q (.inr j) (.inr j)) →
      (∀ x, (Q x (.inr j)).natAbs ≤ 1) →
        ∃ x, Realises ⟨k + 1, Q⟩ x ∧ Realises ⟨k, pivotElim Q j⟩ x)
    (hpres : ∀ (c : LagrangianClass g f) (L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ),
      c.HasLinking L → ∃ (k : ℕ) (U : Matrix (ArcIndex g f) (ArcIndex g f) ℤ)
        (C : Matrix (ArcIndex g f) (Fin k) ℤ) (N : Matrix (Fin k) (Fin k) ℤ),
        U.IsSymm ∧ N.IsSymm ∧ IsUnit N.det ∧ U - C * N⁻¹ * Cᵀ = L ∧
          Realises ⟨k, fromBlocks U C Cᵀ N⟩ c.1)
    {a b : LagrangianClass g f} {L : Matrix (ArcIndex g f) (ArcIndex g f) ℤ}
    (ha : a.HasLinking L) (hb : b.HasLinking L) : ReflTransGen r a.1 b.1 := by
  obtain ⟨k, U, C, N, hU, hN, hdet, hL, hQ⟩ := hpres a L ha
  obtain ⟨k', U', C', N', hU', hN', hdet', hL', hQ'⟩ := hpres b L hb
  have h₁ := eqvGen_pivotMove_empty hU C hN hdet
  have h₂ := eqvGen_pivotMove_empty hU' C' hN' hdet'
  rw [hL] at h₁
  rw [hL'] at h₂
  exact reflTransGen_of_realises hone hreal hpivot (h₁.trans _ _ _ (h₂.symm _ _))
    (IsSymm.fromBlocks hU rfl hN) hQ hQ'

end FiniteTypeFoundations

end
