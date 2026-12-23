/-
Squares with a degenerate side in the homotopy bicategory of a marked space, and their pasting.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Bicategory
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.FusionFieldTheory.Proofs.Extension.UnitSlabs

/-!
# Pasting squares with a degenerate side

A family of simplices of a marked space over a preorder `P` reads a pair of elements as an edge
and a triple as a triangle. For `p ≤ p'`, `p ≤ q ≤ q'` and `p' ≤ q'`, with the edge from `q` to
`q'` an identity, the edge from `p` to `q` is, by the two triangles of the square, a cell to the
composite of the edge from `p` to `p'` and the one from `p'` to `q'`. These cells paste along
squares with a common side and commute with cells between families.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SimplexFamily`: families of simplices over a preorder.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.squareCell`: the cell of a square.
* `FusionFieldTheory.CosliceTwo.SimplexFamily.squareCell_comp`: **squares paste to whiskering.**
* `FusionFieldTheory.CosliceTwo.SimplexFamily.squareCell_natural`: cells between squares.
-/



open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {P : Type} [Preorder P]

variable (W P) in
/-- A family of simplices of `W` over the monotone maps into `P`. -/
structure SimplexFamily where
  /-- The simplex of a monotone map. -/
  simplex : ∀ N : ℕ, (Fin (N + 1) →o P) → levelPoint W N
  /-- The simplices commute with the operators. -/
  levelMap_simplex : ∀ {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (c : Fin (N + 1) →o P),
    levelMap θ (simplex N c) = simplex M (c.comp θ.toOrderHom)

namespace SimplexFamily

/-- The chain of two elements. -/
def twoChain {p q : P} (hpq : p ≤ q) : Fin 2 →o P where
  toFun := ![p, q]
  monotone' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- The chain of three elements. -/
def threeChain {p q r : P} (hpq : p ≤ q) (hqr : q ≤ r) : Fin 3 →o P where
  toFun := ![p, q, r]
  monotone' i j hij := by
    fin_cases i <;> fin_cases j <;> simp_all [hpq.trans hqr]

/-- The chain of four elements. -/
def fourChain {p q r s : P} (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s) : Fin 4 →o P where
  toFun := ![p, q, r, s]
  monotone' i j hij := by
    fin_cases i <;> fin_cases j <;>
      simp_all [hpq.trans hqr, hqr.trans hrs, (hpq.trans hqr).trans hrs]

variable (F : SimplexFamily W P) {N : ℕ}

/-- The edge of two elements. -/
abbrev edge {p q : P} (hpq : p ≤ q) : levelPoint W 1 :=
  F.simplex 1 (twoChain hpq)

/-- An edge of a simplex is the edge of its two vertices. -/
theorem edgeOf_simplex (c : Fin (N + 1) →o P) {i j : Fin (N + 1)} (hij : i ≤ j) :
    edgeOf W (F.simplex N c) i j = F.edge (c.monotone hij) := by
  refine (F.levelMap_simplex _ c).trans (congrArg (F.simplex 1)
    (OrderHom.ext _ _ (funext fun x => ?_)))
  fin_cases x <;> simp [SimplexCategory.mkOfLe, twoChain, sup_of_le_right hij] <;> rfl

variable {a b c d : MarkedBicat h} {p q r s : P}
  {f f' : MarkedArr h a b} {g : MarkedArr h b c} {k : MarkedArr h c d}

/-- The cell from the long edge of three elements to a composite. -/
def chainBracket (hpq : p ≤ q) (hqr : q ≤ r) (α : h.isPinned.Cell (F.edge hpq) f.edge)
    (β : h.isPinned.Cell (F.edge hqr) g.edge) :
    h.isPinned.Cell (F.edge (hpq.trans hqr)) (compArr f g).edge :=
  eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
      (by decide : (0 : Fin 3) ≤ 2)).symm) ≫
    bracket (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
        (by decide : (0 : Fin 3) ≤ 1))) ≫ α)
      (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
        (by decide : (1 : Fin 3) ≤ 2))) ≫ β)

/-- The bracket of invertible cells is invertible. -/
theorem isIso_chainBracket (hpq : p ≤ q) (hqr : q ≤ r) (α : h.isPinned.Cell (F.edge hpq) f.edge)
    (β : h.isPinned.Cell (F.edge hqr) g.edge) (hα : IsIso α) (hβ : IsIso β) :
    IsIso (F.chainBracket hpq hqr α β) := by
  rw [chainBracket]
  have : IsIso (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
      (by decide : (0 : Fin 3) ≤ 1))) ≫ α) := IsIso.comp_isIso' inferInstance hα
  have : IsIso (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
      (by decide : (1 : Fin 3) ≤ 2))) ≫ β) := IsIso.comp_isIso' inferInstance hβ
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2))
    (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
        (by decide : (0 : Fin 3) ≤ 1))) ≫ α)
    (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex (threeChain hpq hqr)
        (by decide : (1 : Fin 3) ≤ 2))) ≫ β)
  infer_instance

/-- Brackets absorb cells after them. -/
theorem chainBracket_horCell (hpq : p ≤ q) (hqr : q ≤ r)
    (α : h.isPinned.Cell (F.edge hpq) f.edge) (β : h.isPinned.Cell (F.edge hqr) g.edge)
    {g' : MarkedArr h b c} (φ : f.point ⟶ f'.point) (ψ : g.point ⟶ g'.point) :
    F.chainBracket hpq hqr α β ≫ horCell φ ψ = F.chainBracket hpq hqr (α ≫ φ) (β ≫ ψ) := by
  simp only [chainBracket, Category.assoc]
  refine congrArg (_ ≫ ·) ((bracket_horCell _ _ _ _).trans ?_)
  exact congrArg₂ (bracket _ _) (Category.assoc _ _ _) (Category.assoc _ _ _)

/-- A simplex gives the brackets of its triangles. -/
theorem bracket_simplex (c' : Fin (N + 1) →o P) {i j l : Fin (N + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (α : h.isPinned.Cell (F.edge (c'.monotone hij)) f.edge)
    (β : h.isPinned.Cell (F.edge (c'.monotone hjl)) g.edge) :
    bracket hij hjl (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex c' hij)) ≫ α)
        (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex c' hjl)) ≫ β) =
      eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex c' (hij.trans hjl))) ≫
        F.chainBracket (c'.monotone hij) (c'.monotone hjl) α β := by
  have e : triangleOf W (F.simplex N c') i j l =
      F.simplex 2 (threeChain (c'.monotone hij) (c'.monotone hjl)) :=
    (F.levelMap_simplex _ c').trans (congrArg (F.simplex 2) (OrderHom.ext _ _ (funext fun x => by
      fin_cases x <;>
        simp [SimplexCategory.mkOfLeComp, threeChain, sup_of_le_right hij,
          sup_of_le_right hjl] <;> rfl)))
  let C₃ := threeChain (c'.monotone hij) (c'.monotone hjl)
  have e₀ := (F.edgeOf_simplex c' hij).trans
    (F.edgeOf_simplex C₃ (by decide : (0 : Fin 3) ≤ 1)).symm
  have e₁ := (F.edgeOf_simplex c' hjl).trans
    (F.edgeOf_simplex C₃ (by decide : (1 : Fin 3) ≤ 2)).symm
  have e₂ := (F.edgeOf_simplex c' (hij.trans hjl)).trans
    (F.edgeOf_simplex C₃ (by decide : (0 : Fin 3) ≤ 2)).symm
  have key : paste h.isPinned hij hjl (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2)
      (eqToHom (congrArg HoPoint.mk e₀)) (eqToHom (congrArg HoPoint.mk e₁)) =
        eqToHom (congrArg HoPoint.mk e₂) := by
    have e' := e.trans (triangleOf_self (F.simplex 2 C₃)).symm
    refine (paste_eq_face h.isPinned (eqToHom (congrArg HoPoint.mk e')) ?_ ?_).trans ?_ <;>
      exact Extension.face_eqToHom h.isPinned _ e' _ _
  simp only [chainBracket]
  rw [eqToHom_trans_assoc]
  refine Eq.trans ?_ (congrArg (· ≫ _) key)
  refine Eq.trans ?_ (paste_bracket _ _ _ _).symm
  refine congrArg₂ (bracket _ _) ?_ ?_ <;> exact (eqToHom_trans_assoc _ _ _).symm

/-- The two brackets of four elements differ by the associator. -/
theorem chainBracket_assoc (hpq : p ≤ q) (hqr : q ≤ r) (hrs : r ≤ s)
    (α : h.isPinned.Cell (F.edge hpq) f.edge) (β : h.isPinned.Cell (F.edge hqr) g.edge)
    (γ : h.isPinned.Cell (F.edge hrs) k.edge) :
    F.chainBracket (hpq.trans hqr) hrs (F.chainBracket hpq hqr α β) γ ≫ (assocIso f g k).hom =
      F.chainBracket hpq (hqr.trans hrs) α (F.chainBracket hqr hrs β γ) := by
  let C₄ := fourChain hpq hqr hrs
  have h01 : (0 : Fin 4) ≤ 1 := by decide
  have h12 : (1 : Fin 4) ≤ 2 := by decide
  have h23 : (2 : Fin 4) ≤ 3 := by decide
  have key := bracket_bracket_associator h01 h12 h23
    (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₄ h01)) ≫ α)
    (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₄ h12)) ≫ β)
    (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₄ h23)) ≫ γ)
  have e₁ := F.bracket_simplex C₄ h01 h12 α β
  have e₂ := F.bracket_simplex C₄ h12 h23 β γ
  rw [e₁, e₂] at key
  have e₃ := F.bracket_simplex C₄ (h01.trans h12) h23 (F.chainBracket hpq hqr α β) γ
  have e₄ := F.bracket_simplex C₄ h01 (h12.trans h23) α (F.chainBracket hqr hrs β γ)
  exact (cancel_epi (eqToHom (congrArg HoPoint.mk
    (F.edgeOf_simplex C₄ (h01.trans (h12.trans h23)))))).1
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e₃).symm.trans (key.trans e₄)))

/-- The bracket of invertible cells, as an isomorphism. -/
def chainIso (hpq : p ≤ q) (hqr : q ≤ r) (α : (⟨F.edge hpq⟩ : HoPoint _) ≅ f.point)
    (β : (⟨F.edge hqr⟩ : HoPoint _) ≅ g.point) :
    (⟨F.edge (hpq.trans hqr)⟩ : HoPoint (h.isPinned.segal 1)) ≅ (compArr f g).point :=
  @asIso _ _ _ _ (F.chainBracket hpq hqr α.hom β.hom)
    (F.isIso_chainBracket hpq hqr α.hom β.hom inferInstance inferInstance)

section Square

variable {o : MarkedBicat h} {p' q' : P}

/-- An edge followed by a degenerate one is the edge. -/
def sideIso {f : MarkedArr h a o} (hpq : p ≤ q) (hqq' : q ≤ q')
    (α : (⟨F.edge hpq⟩ : HoPoint _) ≅ f.point)
    (τ : (⟨F.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point) :
    (⟨F.edge (hpq.trans hqq')⟩ : HoPoint (h.isPinned.segal 1)) ≅ f.point :=
  F.chainIso hpq hqq' α τ ≪≫ rightUnitorIso f

/-- **The cell of a square with a degenerate side.** -/
def squareCell {f : MarkedArr h a o} {t : MarkedArr h a b} {g : MarkedArr h b o} (hpq : p ≤ q)
    (hqq' : q ≤ q') (hpp' : p ≤ p') (hp'q' : p' ≤ q')
    (α : (⟨F.edge hpq⟩ : HoPoint _) ≅ f.point)
    (τ : (⟨F.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point)
    (θ : (⟨F.edge hpp'⟩ : HoPoint _) ≅ t.point) (β : (⟨F.edge hp'q'⟩ : HoPoint _) ≅ g.point) :
    f.point ⟶ (compArr t g).point :=
  (F.sideIso hpq hqq' α τ).inv ≫ (F.chainIso hpp' hp'q' θ β).hom

/-- The cell of a square after its side. -/
theorem sideIso_comp_squareCell {f : MarkedArr h a o} {t : MarkedArr h a b} {g : MarkedArr h b o}
    (hpq : p ≤ q) (hqq' : q ≤ q') (hpp' : p ≤ p') (hp'q' : p' ≤ q')
    (α : (⟨F.edge hpq⟩ : HoPoint _) ≅ f.point)
    (τ : (⟨F.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point)
    (θ : (⟨F.edge hpp'⟩ : HoPoint _) ≅ t.point) (β : (⟨F.edge hp'q'⟩ : HoPoint _) ≅ g.point) :
    (F.sideIso hpq hqq' α τ).hom ≫ F.squareCell hpq hqq' hpp' hp'q' α τ θ β =
      F.chainBracket hpp' hp'q' θ.hom β.hom := by
  rw [squareCell, Iso.hom_inv_id_assoc]
  rfl

variable {a₀ a₁ a₂ : MarkedBicat h} {p₀ p₁ p₂ q₀ q₁ q₂ : P}
  {f₀ : MarkedArr h a₀ o} {f₁ : MarkedArr h a₁ o} {f₂ : MarkedArr h a₂ o}
  {t₁ : MarkedArr h a₀ a₁} {t₂ : MarkedArr h a₁ a₂}

/-- **Squares paste to whiskering.** The cell of two squares with a common side is the first
followed by the second whiskered by the first part of the surface. -/
theorem squareCell_comp (h₀ : p₀ ≤ q₀) (h₁ : p₁ ≤ q₁) (h₂ : p₂ ≤ q₂) (hp₁ : p₀ ≤ p₁)
    (hp₂ : p₁ ≤ p₂) (hq₁ : q₀ ≤ q₁) (hq₂ : q₁ ≤ q₂)
    (α₀ : (⟨F.edge h₀⟩ : HoPoint _) ≅ f₀.point) (α₁ : (⟨F.edge h₁⟩ : HoPoint _) ≅ f₁.point)
    (α₂ : (⟨F.edge h₂⟩ : HoPoint _) ≅ f₂.point)
    (τ₁ : (⟨F.edge hq₁⟩ : HoPoint _) ≅ (idArr o).point)
    (τ₂ : (⟨F.edge hq₂⟩ : HoPoint _) ≅ (idArr o).point)
    (θ₁ : (⟨F.edge hp₁⟩ : HoPoint _) ≅ t₁.point) (θ₂ : (⟨F.edge hp₂⟩ : HoPoint _) ≅ t₂.point) :
    F.squareCell h₀ (hq₁.trans hq₂) (hp₁.trans hp₂) h₂ α₀
          (F.chainIso hq₁ hq₂ τ₁ τ₂ ≪≫ leftUnitorIso (idArr o)) (F.chainIso hp₁ hp₂ θ₁ θ₂) α₂ ≫
        (assocIso t₁ t₂ f₂).hom =
      F.squareCell h₀ hq₁ hp₁ h₁ α₀ τ₁ θ₁ α₁ ≫
        horCell (𝟙 t₁.point) (F.squareCell h₁ hq₂ hp₂ h₂ α₁ τ₂ θ₂ α₂) := by
  let τ₀ := F.chainIso hq₁ hq₂ τ₁ τ₂ ≪≫ leftUnitorIso (idArr o)
  let U := F.sideIso h₀ hq₁ α₀ τ₁
  have hU : (F.sideIso h₀ (hq₁.trans hq₂) α₀ τ₀).hom =
      (F.sideIso (h₀.trans hq₁) hq₂ U τ₂).hom := by
    change F.chainBracket h₀ (hq₁.trans hq₂) α₀.hom
        (F.chainBracket hq₁ hq₂ τ₁.hom τ₂.hom ≫ (leftUnitorIso (idArr o)).hom) ≫ _ =
      F.chainBracket (h₀.trans hq₁) hq₂
        (F.chainBracket h₀ hq₁ α₀.hom τ₁.hom ≫ (rightUnitorIso f₀).hom) τ₂.hom ≫ _
    refine congrArg (· ≫ _) ?_
    conv_lhs => rw [← Category.comp_id α₀.hom]
    rw [← chainBracket_horCell, ← chainBracket_assoc, Category.assoc, markedTriangle,
      chainBracket_horCell, Category.comp_id]
  refine (cancel_epi (F.sideIso h₀ (hq₁.trans hq₂) α₀ τ₀).hom).1 ?_
  rw [reassoc_of% F.sideIso_comp_squareCell h₀ (hq₁.trans hq₂) (hp₁.trans hp₂) h₂ α₀ τ₀
    (F.chainIso hp₁ hp₂ θ₁ θ₂) α₂]
  change F.chainBracket (hp₁.trans hp₂) h₂ (F.chainBracket hp₁ hp₂ θ₁.hom θ₂.hom) α₂.hom ≫ _ = _
  rw [chainBracket_assoc, hU]
  change _ = (F.chainBracket (h₀.trans hq₁) hq₂ U.hom τ₂.hom ≫ (rightUnitorIso f₀).hom) ≫ _ ≫ _
  rw [Category.assoc, ← reassoc_of% rightUnitorIso_naturality, reassoc_of% chainBracket_horCell,
    Category.comp_id, F.sideIso_comp_squareCell h₀ hq₁ hp₁ h₁ α₀ τ₁ θ₁ α₁]
  have hρ : (assocIso t₁ f₁ (idArr o)).hom ≫ horCell (𝟙 t₁.point) (rightUnitorIso f₁).hom =
      (rightUnitorIso (compArr t₁ f₁)).hom :=
    (Bicategory.rightUnitor_comp (B := MarkedBicat h) (f := t₁) (g := f₁)).symm
  rw [← hρ, Category.assoc, reassoc_of% chainBracket_assoc, reassoc_of% chainBracket_horCell,
    chainBracket_horCell, Category.comp_id, Category.comp_id]
  refine congrArg (F.chainBracket _ _ _) ?_
  exact (F.sideIso_comp_squareCell h₁ hq₂ hp₂ h₂ α₁ τ₂ θ₂ α₂).symm

end Square

/-- Cells between two families that commute with the operators. -/
structure CellFamily (h : IsMarked σ) (F F' : SimplexFamily W P) where
  /-- The cell of a monotone map. -/
  cell : ∀ N (e : Fin (N + 1) →o P), h.isPinned.Cell (F.simplex N e) (F'.simplex N e)
  /-- The cells commute with the operators. -/
  face_cell : ∀ {N M : ℕ} (θ : ⦋M⦌ ⟶ ⦋N⦌) (e : Fin (N + 1) →o P),
    h.isPinned.face θ (F.levelMap_simplex θ e) (F'.levelMap_simplex θ e) (cell N e) =
      cell M (e.comp θ.toOrderHom)

namespace CellFamily

variable {F} {F' : SimplexFamily W P} (m : CellFamily h F F')

/-- The cell between two edges. -/
abbrev at_ {p q : P} (hpq : p ≤ q) : h.isPinned.Cell (F.edge hpq) (F'.edge hpq) :=
  m.cell 1 (twoChain hpq)

/-- Cells between families commute with brackets. -/
theorem at_comp_chainBracket (hpq : p ≤ q) (hqr : q ≤ r)
    (α : h.isPinned.Cell (F'.edge hpq) f.edge) (β : h.isPinned.Cell (F'.edge hqr) g.edge) :
    m.at_ (hpq.trans hqr) ≫ F'.chainBracket hpq hqr α β =
      F.chainBracket hpq hqr (m.at_ hpq ≫ α) (m.at_ hqr ≫ β) := by
  let C₃ := threeChain hpq hqr
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have side : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {u v : Fin 3} (huv : u ≤ v) (hθ : C₃.comp θ.toOrderHom =
      twoChain (C₃.monotone huv)) (hx : levelMap θ (F.simplex 2 C₃) = edgeOf W (F.simplex 2 C₃) u v)
      (hy : levelMap θ (F'.simplex 2 C₃) = edgeOf W (F'.simplex 2 C₃) u v),
      h.isPinned.face θ hx hy (m.cell 2 C₃) =
        eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₃ huv)) ≫ m.at_ (C₃.monotone huv) ≫
          eqToHom (congrArg HoPoint.mk (F'.edgeOf_simplex C₃ huv).symm) := by
    intro θ u v huv hθ hx hy
    apply HoPoint.arrow_injective
    rw [IsPinned.arrow_face, HoPoint.arrow_eqToHom_comp_comp_eqToHom]
    refine (IsPinned.arrow_face h.isPinned θ (F.levelMap_simplex θ C₃) (F'.levelMap_simplex θ C₃)
      _).symm.trans ((congrArg HoPoint.arrow (m.face_cell θ C₃)).trans ?_)
    rw [hθ]
  have hk : paste h.isPinned h01 h12 h01 h12
      (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₃ h01)) ≫ m.at_ (C₃.monotone h01) ≫
        eqToHom (congrArg HoPoint.mk (F'.edgeOf_simplex C₃ h01).symm))
      (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₃ h12)) ≫ m.at_ (C₃.monotone h12) ≫
        eqToHom (congrArg HoPoint.mk (F'.edgeOf_simplex C₃ h12).symm)) =
      eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₃ (h01.trans h12))) ≫
        m.at_ (C₃.monotone (h01.trans h12)) ≫
          eqToHom (congrArg HoPoint.mk (F'.edgeOf_simplex C₃ (h01.trans h12)).symm) := by
    let w : h.isPinned.Cell (triangleOf W (F.simplex 2 C₃) 0 1 2)
        (triangleOf W (F'.simplex 2 C₃) 0 1 2) :=
      eqToHom (congrArg HoPoint.mk (triangleOf_self _)) ≫ m.cell 2 C₃ ≫
        eqToHom (congrArg HoPoint.mk (triangleOf_self _).symm)
    have hw : HoPoint.arrow w = HoPoint.arrow (m.cell 2 C₃) :=
      HoPoint.arrow_eqToHom_comp_comp_eqToHom _ _ _
    have red : ∀ {θ : ⦋1⦌ ⟶ ⦋2⦌} {x y : levelPoint W 1}
        (hx : levelMap θ (F.simplex 2 C₃) = x) (hy : levelMap θ (F'.simplex 2 C₃) = y) hx' hy',
        h.isPinned.face θ (x' := x) (y' := y) hx' hy' w =
          h.isPinned.face θ hx hy (m.cell 2 C₃) := fun hx hy hx' hy' =>
      HoPoint.arrow_injective (by rw [IsPinned.arrow_face, IsPinned.arrow_face, hw])
    have hxy : ∀ (ω : levelPoint W 2) {θ : ⦋1⦌ ⟶ ⦋2⦌} {x : levelPoint W 1},
        levelMap θ (triangleOf W ω 0 1 2) = x → levelMap θ ω = x := fun ω θ x hx =>
      (congrArg (levelMap θ) (triangleOf_self ω).symm).trans hx
    have h₂ := IsPinned.levelMap_δ_two (W := W) (N := 2)
    refine (paste_eq_face h.isPinned w ?_ ?_).trans ?_
    · exact (red (hxy _ (h₂ _ 0 1 2)) (hxy _ (h₂ _ 0 1 2)) _ _).trans
        (side (SimplexCategory.δ (2 : Fin 3)) h01
          (OrderHom.ext _ _ (funext fun x => by fin_cases x <;> rfl)) _ _)
    · exact (red (hxy _ (IsPinned.levelMap_δ_zero _ h01 h12))
        (hxy _ (IsPinned.levelMap_δ_zero _ h01 h12)) _ _).trans
        (side (SimplexCategory.δ (0 : Fin 3)) h12
          (OrderHom.ext _ _ (funext fun x => by fin_cases x <;> rfl)) _ _)
    · exact (red (hxy _ (IsPinned.levelMap_δ_one _ h01 h12))
        (hxy _ (IsPinned.levelMap_δ_one _ h01 h12)) _ _).trans
        (side (SimplexCategory.δ (1 : Fin 3)) (h01.trans h12)
          (OrderHom.ext _ _ (funext fun x => by fin_cases x <;> rfl)) _ _)
  simp only [chainBracket]
  refine (cancel_epi (eqToHom (congrArg HoPoint.mk (F.edgeOf_simplex C₃ (h01.trans h12))))).1 ?_
  refine Eq.trans ?_ ((eqToHom_trans_assoc _ _ _).trans
    ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _))).symm
  refine Eq.trans ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) ((Category.assoc _ _ _).trans hk.symm)))) ?_
  refine (paste_bracket _ _ _ _).trans (congrArg₂ (bracket _ _) ?_ ?_) <;>
  · refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((eqToHom_trans_assoc _ _ _).trans
      ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _))))

/-- **Cells between families carry cells of squares to cells of squares.** -/
theorem squareCell_natural {o : MarkedBicat h} {p' q' : P} {f f' : MarkedArr h a o}
    {t t' : MarkedArr h a b} {g g' : MarkedArr h b o} (hpq : p ≤ q) (hqq' : q ≤ q')
    (hpp' : p ≤ p') (hp'q' : p' ≤ q') (α : (⟨F.edge hpq⟩ : HoPoint _) ≅ f.point)
    (τ : (⟨F.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point)
    (θ : (⟨F.edge hpp'⟩ : HoPoint _) ≅ t.point) (β : (⟨F.edge hp'q'⟩ : HoPoint _) ≅ g.point)
    (α' : (⟨F'.edge hpq⟩ : HoPoint _) ≅ f'.point)
    (τ' : (⟨F'.edge hqq'⟩ : HoPoint _) ≅ (idArr o).point)
    (θ' : (⟨F'.edge hpp'⟩ : HoPoint _) ≅ t'.point)
    (β' : (⟨F'.edge hp'q'⟩ : HoPoint _) ≅ g'.point)
    (u : f.point ⟶ f'.point) (v : t.point ⟶ t'.point) (w : g.point ⟶ g'.point)
    (hu : α.hom ≫ u = m.at_ hpq ≫ α'.hom) (hτ : τ.hom = m.at_ hqq' ≫ τ'.hom)
    (hv : θ.hom ≫ v = m.at_ hpp' ≫ θ'.hom) (hw : β.hom ≫ w = m.at_ hp'q' ≫ β'.hom) :
    F.squareCell hpq hqq' hpp' hp'q' α τ θ β ≫ horCell v w =
      u ≫ F'.squareCell hpq hqq' hpp' hp'q' α' τ' θ' β' := by
  refine (cancel_epi (F.sideIso hpq hqq' α τ).hom).1 ?_
  rw [reassoc_of% F.sideIso_comp_squareCell, chainBracket_horCell, hv, hw,
    ← at_comp_chainBracket]
  have hs : (F.sideIso hpq hqq' α τ).hom ≫ u =
      m.at_ (hpq.trans hqq') ≫ (F'.sideIso hpq hqq' α' τ').hom := by
    change (F.chainBracket hpq hqq' α.hom τ.hom ≫ (rightUnitorIso f).hom) ≫ u =
      _ ≫ F'.chainBracket hpq hqq' α'.hom τ'.hom ≫ _
    rw [Category.assoc, ← rightUnitorIso_naturality, reassoc_of% chainBracket_horCell,
      Category.comp_id, hu, hτ, ← Category.assoc, at_comp_chainBracket]
  rw [reassoc_of% hs, F'.sideIso_comp_squareCell]

end CellFamily

end SimplexFamily

end FusionFieldTheory.CosliceTwo
