import Canon.GPPV.Statements
import Canon.Lemmas.Plumbing.BlowUpLabel
import Canon.Lemmas.Plumbing.ZhatRelabel

/-!
# Proof of the invariance of `Ẑ_b` under blow-ups

A blow-up changes the quadratic form by a summand `-1`; the sum over the last entry of a vector is
the recursion of the vertex coefficients for a new leaf, and has one term for a subdivided edge.
-/

namespace Plumbing.Graph

/-- **Invariance of `Ẑ_b` under negative definite blow-ups.**

Route: the source states the invariance without proof. The blown up matrix is congruent to that
of `Γ` plus `-1` (`Plumbing.Graph.mulVec_snoc_of_blowUp`, `Plumbing.Graph.zhatExponent_of_blowUp`);
the sum over the last entry is the recursion `Plumbing.vertexCoeff_succ` for a leaf and a single
term for an edge (`Plumbing.Graph.zhatCoeff_eq_of_blowUp_leaf`,
`Plumbing.Graph.zhatCoeff_eq_of_blowUp_edge`); labels correspond through restriction
(`Plumbing.Graph.sameSpinCLabel_of_isBlowUpLabel`), and renumbering is
`Plumbing.Graph.zhatCoeff_relabel`. -/
theorem zhatCoeff_eq_of_isBlowUp_proved :
    (∀ (s : ℕ) (Γ : Graph s) (Γ' : Graph (s + 1)), Γ.graph.IsTree → Γ.IsNegativeDefinite →
      Γ.IsBlowUp Γ' →
      Γ'.graph.IsTree ∧ Γ'.IsNegativeDefinite ∧
      ∀ b, Γ.IsSpinCLabel b →
        (∃ b', Γ.IsBlowUpLabel Γ' b b') ∧
        ∀ b', Γ.IsBlowUpLabel Γ' b b' →
          (∀ b'', Γ.IsBlowUpLabel Γ' b b'' → Γ'.SameSpinCLabel b' b'') ∧
          ∀ e : ℚ, Γ'.zhatCoeff (-b') e = Γ.zhatCoeff (-b) e) ∧
    ∀ (s t : ℕ) (Γ : Graph s) (Γ' : Graph t) (b : Fin s → ℤ) (b' : Fin t → ℤ),
      BlowUpEquivalent Γ b Γ' b' → ∀ e : ℚ, Γ'.zhatCoeff (-b') e = Γ.zhatCoeff (-b) e := by
  refine ⟨fun s Γ Γ' ht hneg hblow => ⟨hblow.isTree ht, hblow.isNegativeDefinite hneg,
    fun b hb => ⟨hblow.exists_isBlowUpLabel hb, fun b' hb' =>
      ⟨fun b'' hb'' => hb'.sameSpinCLabel hb'', hb'.zhatCoeff_eq hneg⟩⟩⟩, ?_⟩
  intro s t Γ Γ' b b' h
  induction h with
  | relabel Γ b σ _ _ _ => intro e; exact zhatCoeff_relabel Γ σ (-b) e
  | sameLabel Γ b b' _ _ _ hb => intro e; exact zhatCoeff_congr hb.neg e
  | blowUp Γ Γ' b b' _ hneg _ _ hb => intro e; exact hb.zhatCoeff_eq hneg e
  | symm _ ih => intro e; exact (ih e).symm
  | trans _ _ ih ih' => intro e; exact (ih' e).trans (ih e)

end Plumbing.Graph
