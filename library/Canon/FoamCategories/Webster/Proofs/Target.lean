/-
Webster's theorem from the exchange of a first cup and cap.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.StraightZigzag
import Canon.FoamCategories.Webster.Proofs.TargetInputs
import Canon.FoamCategories.Webster.Statements
import Canon.Lemmas.FloerLinks.Webster.TargetReduction

/-!
# Webster's theorem from its last move

All hypotheses of `FloerLinks.Webster.webster_categorification_of_moves` hold in finite type
once a first cup may be exchanged with a first cap beside it, straight zigzags being shifts.

## Main results

* `FurtherProofs.Webster.webster_categorification_of_cupCap`
-/

universe u v

open CategoryTheory MonoidalCategory
open scoped LaurentPolynomial

noncomputable section

namespace FurtherProofs.Webster

open FoamCat.Webster FloerLinks.Webster KLR QuantumGroup

/-- **Webster's categorification theorem, given the first cup–cap exchange.** -/
theorem webster_categorification_of_cupCap {I : Type u} [Fintype I] [DecidableEq I]
    (C : CartanDatum I)
    (hS : C.IsSimple) (hN : C.IsNormalized) (k : Type v) [Field k]
    (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsParameterPolynomials C Q)]
    (w : List I) (hw : C.IsLongestWord w) (D : ℕ) [NeZero D] (hD : (D : ℤ) = C.index)
    (hcupcap : HasFirstCupCap C k Q w D) :
    ((∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s),
        (∃ Φ, IsDiagramFunctor C D Q w T Φ) ∧
          ∀ Φ, IsDiagramFunctor C D Q w T Φ → IsExactGraded C Q D Φ) ∧
      ∀ (V : Type u) [Category.{u} V] [MonoidalCategory V] [RightRigidCategory V]
        (obj : (I → ℕ) → V), Function.Bijective obj →
        (∀ {n m : ℕ} (r : Fin n → (I → ℕ) × Bool) (s : Fin m → (I → ℕ) × Bool)
            (f : Tangle obj r s), ∃ T : Diagram r s, T.Draws obj f) ∧
        (∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
            (T T' : Diagram r s) Φ Φ', IsDiagramFunctor C D Q w T Φ →
            IsDiagramFunctor C D Q w T' Φ' → T.Isotopic obj T' → Nonempty (Φ ≅ Φ')) ∧
        ∀ {n m p : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool}
          {t : Fin p → (I → ℕ) × Bool} (T : Diagram r s) (T' : Diagram s t) (U : Diagram r t)
          Φ Φ' Ψ, IsDiagramFunctor C D Q w T Φ → IsDiagramFunctor C D Q w T' Φ' →
          IsDiagramFunctor C D Q w U Ψ → U.Isotopic obj (T.append T') →
          Nonempty (Ψ ≅ Φ ⋙ Φ')) ∧
    (∃ S : STData C hS.1 hN w, Nonempty (Colouring C hS.1 hN S.q w)) ∧
    ∀ (S : STData C hS.1 hN w) (col : Colouring C hS.1 hN S.q w),
      ((∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool),
          (∀ X : Cat C Q D (labels C w r), ∃! x, IsClass Q D col X x) ∧
          (∀ x : Completion col r, ∃ X, IsClass Q D col X x) ∧
          ∀ (X Y Z : Cat C Q D (labels C w r)) (a : X ⟶ Y) (b : Y ⟶ Z)
            (c : Z ⟶ (shiftAll C Q D (labels C w r) 0 1).obj X) x y z,
            IsExactTriangle C Q D a b c → IsClass Q D col X x → IsClass Q D col Y y →
            IsClass Q D col Z z → y = x + z) ∧
        ∀ {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} (T : Diagram r s)
          Φ, IsDiagramFunctor C D Q w T Φ → ∀ X x, IsClass Q D col X x →
          IsClass Q D col (Φ.obj X) (rtMap col T x)) ∧
      ∀ {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s) Φ (hΦ : IsDiagramFunctor C D Q w L Φ),
        let H (i j : ℤ) := linkHomology C w Q D L hΦ i j
        (∀ i j, Module.Finite k (H i j)) ∧
        (∀ i, {j | ¬Subsingleton (H i j)}.Finite) ∧ (∀ j, {i | ¬Subsingleton (H i j)}.Finite) ∧
        (∀ j, ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank k (H i j) : ℤ) =
          QSeries.coeff (linkInvariant col L) j) ∧
        (L.IsColouredBy {μ | col.IsMinuscule μ} →
          {p : ℤ × ℤ | ¬Subsingleton (H p.1 p.2)}.Finite) :=
  have hM := hasCrossingEquivalences_and_diagramMoves hS.1 hw hD hcupcap
    (hasStraightZigzags hN hS.1 hw hD)
  webster_categorification_of_moves C Q D hS hN w hw hD
    (hasUpperResolutions_of_isFiniteType hS.1) hM.1 hM.2
    fun S col => hasClassProperties_of_moves hw hD hM.1 hM.2 S col

end FurtherProofs.Webster

end
