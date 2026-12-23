import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.SymmetricMonoidal

open CategoryTheory Simplicial SimplexCategory

namespace FinBasedSet

/-- Let `P` assign a based map `⟨b⟩ → ⟨a⟩` to every monotone map `[a] → [b]` and follow the
printed rule: the edge `j + 1` of `[b]` goes to `k + 1` exactly when `k + 1` is the least vertex
sent to `j + 1`. Then `P`, our reading of that rule, fails the composition law in Lean. Take `δ₁ : [1] → [2]` and `σ₁ : [2] → [1]`,
whose composite is the identity. The identity sends the edge `1` to `1`, while the composite of
the two based maps sends it to the basepoint. -/
theorem printedEdgeRule_not_functorial
    (P : ∀ {a b : ℕ}, (Fin (a + 1) →o Fin (b + 1)) → Option (Fin b) → Option (Fin a))
    (hP : ∀ {a b : ℕ} (g : Fin (a + 1) →o Fin (b + 1)) (j : Fin b) (k : Fin a),
      P g (some j) = some k ↔ g k.succ = j.succ ∧ ∀ i, g i = j.succ → k.succ ≤ i) :
    ¬ ∀ {a b c : ℕ} (g : Fin (a + 1) →o Fin (b + 1)) (h : Fin (b + 1) →o Fin (c + 1))
      (x : Option (Fin c)), P (h.comp g) x = P g (P h x) := by
  intro hF
  have e := hF (δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom (σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌).toOrderHom
    (some 0)
  have e1 : P ((σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌).toOrderHom.comp
      (δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom) (some 0) = some 0 :=
    (hP _ 0 0).2 ⟨by decide, by decide⟩
  have e2 : P (σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌).toOrderHom (some 0) = some 0 :=
    (hP _ 0 0).2 ⟨by decide, by decide⟩
  have e3 : P (δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom (some 0) = none := by
    rcases hk : P (δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌).toOrderHom (some 0) with _ | k
    · rfl
    · obtain rfl := Fin.fin_one_eq_zero k
      exact absurd ((hP _ 0 0).1 hk).1 (by decide)
  rw [e1, e2, e3] at e
  exact Option.some_ne_none _ e

end FinBasedSet

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
