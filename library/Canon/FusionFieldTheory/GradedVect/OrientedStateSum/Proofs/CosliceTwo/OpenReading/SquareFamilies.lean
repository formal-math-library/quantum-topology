/-
The cells of squares in families pulled back along maps of preorders.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.Families

/-!
# Squares in a subfamily

A family over a preorder whose simplices are those of a second family along a monotone map has
the same brackets and the same cells of squares.  The cell of a square whose first part is
carried to another edge is the cell followed by the whiskering.

## Main results

* `FusionFieldTheory.CosliceTwo.SimplexFamily.chainBracket_reindex`: brackets in a subfamily.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.squareCell_reindex`: **squares in a subfamily.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.squareCell_horCell`: moving the first part.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo.SimplexFamily

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {P Q : Type} [Preorder P] [Preorder Q]
  (G : SimplexFamily W P) {G' : SimplexFamily W Q} {r : Q →o P}
  (hG : ∀ N (e : Fin (N + 1) →o Q), G'.simplex N e = G.simplex N (r.comp e))

include hG in
/-- An edge of a subfamily. -/
theorem edge_reindex {p q : Q} (hpq : p ≤ q) : G'.edge hpq = G.edge (r.monotone hpq) :=
  (hG 1 _).trans (congrArg (G.simplex 1)
    (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))

variable {a b c o : MarkedBicat h} {f : MarkedArr h a b} {g : MarkedArr h b c}

/-- Brackets in a subfamily are those of the family. -/
theorem chainBracket_reindex {p q s : Q} (hpq : p ≤ q) (hqs : q ≤ s)
    (α : h.isPinned.Cell (G.edge (r.monotone hpq)) f.edge)
    (β : h.isPinned.Cell (G.edge (r.monotone hqs)) g.edge) :
    G'.chainBracket hpq hqs (eqToHom (congrArg HoPoint.mk (edge_reindex G hG hpq)) ≫ α)
        (eqToHom (congrArg HoPoint.mk (edge_reindex G hG hqs)) ≫ β) =
      eqToHom (congrArg HoPoint.mk (edge_reindex G hG (hpq.trans hqs))) ≫
        G.chainBracket (r.monotone hpq) (r.monotone hqs) α β := by
  have e : G'.simplex 2 (threeChain hpq hqs) =
      G.simplex 2 (threeChain (r.monotone hpq) (r.monotone hqs)) :=
    (hG 2 _).trans (congrArg (G.simplex 2)
      (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl)))
  have k := bracket_congr e (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
    (eqToHom (congrArg HoPoint.mk (G.edgeOf_simplex (threeChain (r.monotone hpq) (r.monotone hqs))
      (by decide : (0 : Fin 3) ≤ 1))) ≫ α)
    (eqToHom (congrArg HoPoint.mk (G.edgeOf_simplex (threeChain (r.monotone hpq) (r.monotone hqs))
      (by decide : (1 : Fin 3) ≤ 2))) ≫ β)
  simp only [chainBracket]
  refine Eq.trans ?_ ((congrArg (eqToHom (congrArg HoPoint.mk (G'.edgeOf_simplex
    (threeChain hpq hqs) (by decide : (0 : Fin 3) ≤ 2)).symm) ≫ ·) k).trans
      ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm))
  exact congrArg (_ ≫ ·) (congrArg₂ (bracket _ _)
    ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm)
    ((eqToHom_trans_assoc _ _ _).trans (eqToHom_trans_assoc _ _ _).symm))

/-- A cell of a family as a cell of a subfamily. -/
abbrev reindexIso {p q : Q} (hpq : p ≤ q) {d : HoPoint (h.isPinned.segal 1)}
    (α : (⟨G.edge (r.monotone hpq)⟩ : HoPoint _) ≅ d) : (⟨G'.edge hpq⟩ : HoPoint _) ≅ d :=
  eqToIso (congrArg HoPoint.mk (edge_reindex G hG hpq)) ≪≫ α

/-- An identification of a cell of a family is one of the cell of a subfamily. -/
theorem reindexIso_eqToIso {p q : Q} (hpq : p ≤ q) {d : HoPoint (h.isPinned.segal 1)}
    (e : HoPoint.mk (G.edge (r.monotone hpq)) = d) (e' : HoPoint.mk (G'.edge hpq) = d) :
    reindexIso (h := h) G hG hpq (eqToIso e) = eqToIso e' :=
  eqToIso_trans _ _

/-- An identification followed by a cell, as a cell of a subfamily. -/
theorem reindexIso_eqToIso_trans {p q : Q} (hpq : p ≤ q) {d d' : HoPoint (h.isPinned.segal 1)}
    (e : HoPoint.mk (G.edge (r.monotone hpq)) = d) (φ : d ≅ d')
    (e' : HoPoint.mk (G'.edge hpq) = d) :
    reindexIso (h := h) G hG hpq (eqToIso e ≪≫ φ) = eqToIso e' ≪≫ φ :=
  (Iso.trans_assoc _ _ _).symm.trans (congrArg (· ≪≫ φ) (eqToIso_trans _ _))

variable {t : MarkedArr h a b} {f₀ : MarkedArr h a o} {g₀ : MarkedArr h b o}

/-- **Squares in a subfamily are those of the family.** -/
theorem squareCell_reindex {p q p' q' : Q} (hpq : p ≤ q) (hqq' : q ≤ q') (hpp' : p ≤ p')
    (hp'q' : p' ≤ q') (α : (⟨G.edge (r.monotone hpq)⟩ : HoPoint _) ≅ f₀.point)
    (τ : (⟨G.edge (r.monotone hqq')⟩ : HoPoint _) ≅ (idArr o).point)
    (θ : (⟨G.edge (r.monotone hpp')⟩ : HoPoint _) ≅ t.point)
    (β : (⟨G.edge (r.monotone hp'q')⟩ : HoPoint _) ≅ g₀.point) :
    G'.squareCell hpq hqq' hpp' hp'q' (reindexIso (h := h) G hG hpq α)
        (reindexIso (h := h) G hG hqq' τ)
        (reindexIso (h := h) G hG hpp' θ) (reindexIso (h := h) G hG hp'q' β) =
      G.squareCell (r.monotone hpq) (r.monotone hqq') (r.monotone hpp') (r.monotone hp'q')
        α τ θ β := by
  have h₁ := chainBracket_reindex G hG hpp' hp'q' θ.hom β.hom
  have h₂ := chainBracket_reindex G hG hpq hqq' α.hom τ.hom
  have hs : (G'.sideIso hpq hqq' (reindexIso (h := h) G hG hpq α)
      (reindexIso (h := h) G hG hqq' τ)).hom =
        eqToHom (congrArg HoPoint.mk (edge_reindex G hG (hpq.trans hqq'))) ≫
          (G.sideIso (r.monotone hpq) (r.monotone hqq') α τ).hom := by
    simp only [sideIso, chainIso, Iso.trans_hom, asIso_hom, eqToIso.hom]
    rw [h₂, Category.assoc]
  refine (cancel_epi (G'.sideIso hpq hqq' (reindexIso (h := h) G hG hpq α)
    (reindexIso (h := h) G hG hqq' τ)).hom).1 ?_
  rw [sideIso_comp_squareCell]
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [h₁, hs, Category.assoc]
  exact congrArg (_ ≫ ·) (G.sideIso_comp_squareCell (r.monotone hpq) (r.monotone hqq')
    (r.monotone hpp') (r.monotone hp'q') α τ θ β).symm

/-- Squares with equal sides have equal cells. -/
theorem squareCell_congr {p q p' q' : P} {hpq : p ≤ q} {hqq' : q ≤ q'} {hpp' : p ≤ p'}
    {hp'q' : p' ≤ q'} {α α' : (⟨G.edge hpq⟩ : HoPoint _) ≅ f₀.point}
    {τ τ' : (⟨G.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point}
    {θ θ' : (⟨G.edge hpp'⟩ : HoPoint _) ≅ t.point}
    {β β' : (⟨G.edge hp'q'⟩ : HoPoint _) ≅ g₀.point} (hα : α = α') (hτ : τ = τ') (hθ : θ = θ')
    (hβ : β = β') :
    G.squareCell hpq hqq' hpp' hp'q' α τ θ β = G.squareCell hpq hqq' hpp' hp'q' α' τ' θ' β' := by
  subst hα hτ hθ hβ
  rfl

/-- **Moving the first part of a square whiskers its cell.** -/
theorem squareCell_horCell {t' : MarkedArr h a b} {p q p' q' : P} (hpq : p ≤ q) (hqq' : q ≤ q')
    (hpp' : p ≤ p') (hp'q' : p' ≤ q') (α : (⟨G.edge hpq⟩ : HoPoint _) ≅ f₀.point)
    (τ : (⟨G.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point)
    (θ : (⟨G.edge hpp'⟩ : HoPoint _) ≅ t.point) (β : (⟨G.edge hp'q'⟩ : HoPoint _) ≅ g₀.point)
    (φ : t.point ≅ t'.point) :
    G.squareCell hpq hqq' hpp' hp'q' α τ θ β ≫ horCell φ.hom (𝟙 g₀.point) =
      G.squareCell hpq hqq' hpp' hp'q' α τ (θ ≪≫ φ) β := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  change G.chainBracket hpp' hp'q' θ.hom β.hom ≫ _ =
    G.chainBracket hpp' hp'q' (θ.hom ≫ φ.hom) β.hom
  rw [chainBracket_horCell, Category.comp_id]

end FusionFieldTheory.CosliceTwo.SimplexFamily
