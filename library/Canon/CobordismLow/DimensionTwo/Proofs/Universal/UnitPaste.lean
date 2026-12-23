import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Adjunction
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Pasting with the unit of an adjunction

Let three composable edges be given, with a triangle below and one above.  Below, an invertible
cell onto the first edge and a cell onto the last two which, read on their composite, is the unit
of an adjunction after an invertible cell to an identity; above, an invertible cell out of the
last edge.  Pasting with these is a bijection from the cells out of the first two edges into the
first edge above onto the cells between the long edges.

## Main results

* `CobordismLow.DimensionTwo.DualPart.bijective_paste_unit_comp_paste`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ}

/-- **Pasting with a unit.**  With an adjunction whose unit is `η₀` up to invertible cells,
pasting is a bijection on the cells out of the first two edges. -/
theorem bijective_paste_unit_comp_paste {L : levelPoint W 3} {P Q : levelPoint W 2}
    (h₀ : markAt σ Q 0 = markAt σ L 0) {b₁ b₂ : MarkedBicat h} {f : b₁ ⟶ b₂} {g : b₂ ⟶ b₁}
    (i₁₂ : h.isPinned.Cell (edgeOf W L 1 2) f.edge) [IsIso i₁₂]
    (i₂₃ : h.isPinned.Cell (edgeOf W L 2 3) g.edge) [IsIso i₂₃]
    (A : h.isPinned.Cell (edgeOf W P 0 1) (edgeOf W L 0 1)) [IsIso A]
    (η₀ : h.isPinned.Cell (edgeOf W P 1 2) (edgeOf W L 1 3))
    (B : h.isPinned.Cell (edgeOf W L 2 3) (edgeOf W Q 1 2)) [IsIso B]
    (adj : Bicategory.Adjunction f g)
    (φ : h.isPinned.Cell (edgeOf W P 1 2) (idArr b₁).edge) [IsIso φ]
    (hη : η₀ ≫ bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g)
        (by decide) (by decide) i₁₂ i₂₃ = φ ≫ adj.unit) :
    Function.Bijective fun ε₀ : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1) =>
      paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3)
          (by decide) (by decide) (by decide) (by decide) A η₀ ≫
        paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) ε₀ B := by
  let b₀ : MarkedBicat h := ⟨markAt σ L 0⟩
  have hm₁ : markAt σ L 1 = b₁.mark := (markAt_eq_of_cell (by decide) i₁₂).1
  have hm₂ : markAt σ L 2 = b₂.mark := (markAt_eq_of_cell (by decide) i₁₂).2
  let a : b₀ ⟶ b₁ :=
    ⟨edgeOf W L 0 1, congrArg (markOf σ) (IsPinned.levelMap_edge_vertex L (by decide)).1,
      (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex L (by decide)).2).trans hm₁⟩
  let d : b₀ ⟶ b₂ :=
    ⟨edgeOf W Q 0 1,
      (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex Q (by decide)).1).trans h₀,
      (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex Q (by decide)).2).trans
        (((congrArg (markOf σ) (IsPinned.levelMap_edge_vertex Q
            (by decide : (1 : Fin 3) ≤ 2)).1).symm.trans
          ((markOf_eq_of_cell (h := h) B).1.symm.trans
            (congrArg (markOf σ) (IsPinned.levelMap_edge_vertex L
              (by decide : (2 : Fin 4) ≤ 3)).1))).trans hm₂)⟩
  let i₀₁ : h.isPinned.Cell (edgeOf W L 0 1) a.edge := 𝟙 _
  let j₀₁ : h.isPinned.Cell (edgeOf W Q 0 1) d.edge := 𝟙 _
  have : IsIso i₀₁ := (inferInstance : IsIso (𝟙 (⟨edgeOf W L 0 1⟩ : HoPoint (h.isPinned.segal 1))))
  have : IsIso j₀₁ := (inferInstance : IsIso (𝟙 (⟨edgeOf W Q 0 1⟩ : HoPoint (h.isPinned.segal 1))))
  let A' : h.isPinned.Cell (edgeOf W P 0 1) a.edge := A
  have : IsIso A' := (inferInstance : IsIso A)
  let B' : h.isPinned.Cell (edgeOf W Q 1 2) g.edge := inv B ≫ i₂₃
  have : IsIso B' := (inferInstance : IsIso (inv B ≫ i₂₃))
  let br : h.isPinned.Cell (edgeOf W L 0 2) (compArr a f).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := a) (g := f) (by decide) (by decide) i₀₁ i₁₂
  have : IsIso br := isIso_bracket i₀₁ i₁₂
  let R₁ : h.isPinned.Cell (edgeOf W L 0 3) (compArr (compArr a f) g).edge :=
    bracket (i := 0) (j := 2) (k := 3) (f := compArr a f) (g := g) (by decide) (by decide) br i₂₃
  let R₂ : h.isPinned.Cell (edgeOf W Q 0 2) (compArr d g).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := d) (g := g) (by decide) (by decide) j₀₁ B'
  have : IsIso R₂ := isIso_bracket j₀₁ B'
  let U₀ : h.isPinned.Cell (edgeOf W P 0 2) (compArr a (idArr b₁)).edge :=
    bracket (i := 0) (j := 1) (k := 2) (f := a) (g := idArr b₁) (by decide) (by decide) A' φ
  have : IsIso U₀ := isIso_bracket A' φ
  let U : h.isPinned.Cell (edgeOf W P 0 2) a.edge := U₀ ≫ (rightUnitorIso a).hom
  let hom₂ := fun γ : (compArr a f).point ⟶ d.point =>
    (adj.homEquiv₂ (g := a) (h := d) γ : a.point ⟶ (compArr d g).point)
  have key : ∀ ε₀ : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1),
      (paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3)
          (by decide) (by decide) (by decide) (by decide) A η₀ ≫
        paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2)
          (by decide) (by decide) (by decide) (by decide) ε₀ B) ≫ R₂ =
      U ≫ hom₂ (inv br ≫ ε₀) := by
    intro ε₀
    have e₁ : paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2)
        (by decide) (by decide) (by decide) (by decide) ε₀ B ≫ R₂ =
        R₁ ≫ horCell (f := compArr a f) (f' := d) (g := g) (g' := g) (inv br ≫ ε₀) (𝟙 _) := by
      rw [paste_bracket, bracket_horCell, Category.comp_id, IsIso.hom_inv_id_assoc,
        Category.comp_id]
      exact congrArg (bracket _ _ · _) (IsIso.hom_inv_id_assoc br _).symm
    have e₂ : paste h.isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 3)
        (by decide) (by decide) (by decide) (by decide) A η₀ ≫ R₁ ≫ (assocIso a f g).hom =
        U₀ ≫ horCell (f := a) (f' := a) (g := idArr b₁) (g' := compArr f g) (𝟙 _) adj.unit := by
      rw [show R₁ ≫ (assocIso a f g).hom = bracket (i := 0) (j := 1) (k := 3) (f := a)
          (g := compArr f g) (by decide) (by decide) i₀₁ (bracket (i := 1) (j := 2) (k := 3)
            (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃) from
        bracket_bracket_associator (i := 0) (j := 1) (l := 2) (m := 3) (by decide) (by decide)
          (by decide) i₀₁ i₁₂ i₂₃, paste_bracket, bracket_horCell]
      exact congrArg₂ (bracket _ _) rfl hη
    rw [Category.assoc, e₁, ← Category.assoc]
    rw [← Category.assoc] at e₂
    rw [← (Iso.comp_inv_eq _).2 e₂.symm]
    simp only [U, Category.assoc]
    exact congrArg (U₀ ≫ ·) (Iso.hom_inv_id_assoc (rightUnitorIso a) _).symm
  have hbr : Function.Bijective fun ε₀ : h.isPinned.Cell (edgeOf W L 0 2) (edgeOf W Q 0 1) =>
      (inv br ≫ ε₀ : (compArr a f).point ⟶ d.point) :=
    ⟨fun v v' e => (cancel_epi (inv br)).1 e, fun c => ⟨br ≫ c, IsIso.inv_hom_id_assoc br c⟩⟩
  have hU : Function.Bijective fun c : a.point ⟶ (compArr d g).point => U ≫ c ≫ inv R₂ := by
    have : IsIso U := inferInstanceAs (IsIso (U₀ ≫ (rightUnitorIso a).hom))
    exact ⟨fun c c' e => (cancel_mono (inv R₂)).1 ((cancel_epi U).1 e),
      fun c => ⟨inv U ≫ c ≫ R₂, by simp⟩⟩
  convert hU.comp ((adj.homEquiv₂ (g := a) (h := d)).bijective.comp hbr) using 1
  funext ε₀
  simp only [Function.comp_apply]
  rw [← Category.assoc, IsIso.eq_comp_inv]
  exact key ε₀

end CobordismLow.DimensionTwo.DualPart
