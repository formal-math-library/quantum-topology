/-
A consistent set with prescriptions at the standard morphisms beside the marked plane.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedPrescriptions

/-!
# The standard prescriptions

A consistent set of prescriptions at edges out of families without marked plane extends to one
with given morphisms at the four morphisms of the action, at the two that forget the marked plane
and at a morphism from three planes to one plane without mark.

* `PiecesPseudo.exists_isConsistent_standard`: the extended set.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.PiecesPseudo

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {k : Type w} [CommRing k] {A : Bool → Pr.{w, w, w+1} k}
  (P : PiecesPseudo k coveringClass.{w + 1} markedPiece.{w + 1} A)
  (hV : P.toMarkedPseudo.HasMarkedProjections)

/-- A prescription out of a family with a marked plane is at none of the edges out of families
without one. -/
theorem edge_ne_of_unmarked {q : (FamPseudoOn.markedMap hV).Prescription} {m n : ℕ}
    {c : Fin m → Bool} {d : Fin n → Bool} (hq : q.1 ≠ piecesVertex c)
    (f : coveringClass.{w + 1}.pieces markedPiece c ⟶ coveringClass.pieces markedPiece d) :
    q.2.2.1.edge ≠ (piecesEdge f).edge := fun e =>
  hq (q.2.2.1.src_eq.symm.trans ((congrArg _ e).trans (piecesEdge f).src_eq))

/-- **The standard prescriptions.** -/
theorem exists_isConsistent_standard {Std₀ : Set (FamPseudoOn.markedMap hV).Prescription}
    (h₀ : (FamPseudoOn.markedMap hV).IsConsistent Std₀)
    (hU : ∀ q ∈ Std₀, ∀ (n : ℕ) (c : Fin n → Bool), (∃ i, c i = true) → q.1 ≠ piecesVertex c)
    {h : ∀ i i', i < i' → (![0, 0, 1] : Fin 3 → Fin 2) i = ![0, 0, 1] i' →
      ∀ x y, dotMaps i x ≠ dotMaps i' y}
    {R₁ : piecesValue A pairColour ⟶ piecesValue A oneColour}
    (a₁ : (P.val pairColour oneColour).obj ⟨markedHom keepsMarks_attach⟩ ⟶ R₁)
    {R₂ : piecesValue A tripleColour ⟶ piecesValue A pairColour}
    (a₂ : (P.val tripleColour pairColour).obj ⟨markedHom keepsMarks_mulBeside⟩ ⟶ R₂)
    {R₃ : piecesValue A tripleColour ⟶ piecesValue A pairColour}
    (a₃ : (P.val tripleColour pairColour).obj ⟨markedHom (keepsMarks_dotBeside h)⟩ ⟶ R₃)
    {R₄ : piecesValue A oneColour ⟶ piecesValue A pairColour}
    (a₄ : (P.val oneColour pairColour).obj ⟨markedHom keepsMarks_emptyBeside⟩ ⟶ R₄)
    {g : coveringClass.{w + 1}.pieces markedPiece pairColour ⟶
      coveringClass.pieces markedPiece (fun _ : Fin 1 => false)}
    {R₅ : piecesValue A pairColour ⟶ piecesValue A (fun _ : Fin 1 => false)}
    (a₅ : (P.val pairColour fun _ => false).obj ⟨g⟩ ⟶ R₅)
    {g' : coveringClass.{w + 1}.pieces markedPiece tripleColour ⟶
      coveringClass.pieces markedPiece (fun _ : Fin 2 => false)}
    {R₆ : piecesValue A tripleColour ⟶ piecesValue A (fun _ : Fin 2 => false)}
    (a₆ : (P.val tripleColour fun _ => false).obj ⟨g'⟩ ⟶ R₆)
    {u : coveringClass.{w + 1}.pieces markedPiece tripleColour ⟶
      coveringClass.pieces markedPiece (fun _ : Fin 1 => false)}
    {R₇ : piecesValue A tripleColour ⟶ piecesValue A (fun _ : Fin 1 => false)}
    (a₇ : (P.val tripleColour fun _ => false).obj ⟨u⟩ ⟶ R₇) :
    ∃ Std, (FamPseudoOn.markedMap hV).IsConsistent Std ∧ Std₀ ⊆ Std ∧
      P.prescription hV _ R₁ a₁ ∈ Std ∧ P.prescription hV _ R₂ a₂ ∈ Std ∧
      P.prescription hV _ R₃ a₃ ∈ Std ∧ P.prescription hV _ R₄ a₄ ∈ Std ∧
      P.prescription hV _ R₅ a₅ ∈ Std ∧ P.prescription hV _ R₆ a₆ ∈ Std ∧
      P.prescription hV _ R₇ a₇ ∈ Std := by
  have u₁ : ∀ q ∈ Std₀, q.1 ≠ piecesVertex pairColour := fun q hq => hU q hq _ _ ⟨0, rfl⟩
  have u₂ : ∀ q ∈ Std₀, q.1 ≠ piecesVertex tripleColour := fun q hq => hU q hq _ _ ⟨0, rfl⟩
  have u₃ : ∀ q ∈ Std₀, q.1 ≠ piecesVertex oneColour := fun q hq => hU q hq _ _ ⟨0, rfl⟩
  have h₁ := P.isConsistent_insert hV h₀ _ R₁ a₁ (by decide)
    fun q hq => edge_ne_of_unmarked P hV (u₁ q hq) _
  have h₂ := P.isConsistent_insert hV h₁ _ R₂ a₂ (by decide) <| by
    rintro q (rfl | hq)
    exacts [piecesEdge_ne (by decide), edge_ne_of_unmarked P hV (u₂ q hq) _]
  have h₃ := P.isConsistent_insert hV h₂ _ R₃ a₃ (by decide) <| by
    rintro q (rfl | rfl | hq)
    exacts [fun e => markedHom_mulBeside_ne_dotBeside h (piecesEdge_edge_injective e),
      piecesEdge_ne (by decide), edge_ne_of_unmarked P hV (u₂ q hq) _]
  have h₄ := P.isConsistent_insert hV h₃ _ R₄ a₄ (by decide) <| by
    rintro q (rfl | rfl | rfl | hq)
    exacts [piecesEdge_ne (by decide), piecesEdge_ne (by decide), piecesEdge_ne (by decide),
      edge_ne_of_unmarked P hV (u₃ q hq) _]
  have h₅ := P.isConsistent_insert hV h₄ g R₅ a₅ (by decide) <| by
    rintro q (rfl | rfl | rfl | rfl | hq)
    exacts [piecesEdge_ne (by decide), piecesEdge_ne (by decide), piecesEdge_ne (by decide),
      piecesEdge_ne (by decide), edge_ne_of_unmarked P hV (u₁ q hq) _]
  have h₆ := P.isConsistent_insert hV h₅ g' R₆ a₆ (by decide) <| by
    rintro q (rfl | rfl | rfl | rfl | rfl | hq)
    exacts [piecesEdge_ne (by decide), piecesEdge_ne (by decide), piecesEdge_ne (by decide),
      piecesEdge_ne (by decide), piecesEdge_ne (by decide), edge_ne_of_unmarked P hV (u₂ q hq) _]
  have h₇ := P.isConsistent_insert hV h₆ u R₇ a₇ (by decide) <| by
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | hq)
    exacts [piecesEdge_ne (by decide), piecesEdge_ne (by decide), piecesEdge_ne (by decide),
      piecesEdge_ne (by decide), piecesEdge_ne (by decide), piecesEdge_ne (by decide),
      edge_ne_of_unmarked P hV (u₂ q hq) _]
  exact ⟨_, h₇, fun q hq => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr (Or.inr (Or.inr (Or.inl rfl))),
    Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl), Or.inl rfl⟩

end FactorizationHomology.Bridge.PiecesPseudo

end
