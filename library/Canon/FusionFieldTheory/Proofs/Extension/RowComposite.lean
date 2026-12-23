/-
The comparison of the long side of a triangle with the composite of its short sides.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSquares
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Configuration
import Canon.FusionFieldTheory.Proofs.Extension.TriangleValue

/-!
# Rows that are composites

A triangle whose edges are three 1-morphisms compares the long one with the composite of the
short ones. A square of triangles conjugates the horizontal composite of its short squares to its
long square by these comparisons, and the value on a long side of a staircase over the triangle is
the comparison followed by the pasting of the values on the short sides.

## Main definitions and results

* `FusionFieldTheory.Extension.rowComp`: the comparison.
* `FusionFieldTheory.Extension.edgeHom_comp_rowComp`: squares of triangles.
* `FusionFieldTheory.Extension.triangleValue_eq_rowComp`: the values.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {W : SimplicialObject (SimplicialObject SSet.{u})} {S : Type u}
  {σ : W _⦋0⦌ ⟶ Bridge.discreteSpace S} {h : IsMarked σ} {a b c : MarkedBicat h}
  {f f' : a ⟶ b} {g g' : b ⟶ c} {l l' : a ⟶ c} {P : levelPoint W 2}

/-- The comparison of the long side of a triangle with the composite of its short sides. -/
def rowComp (hf : edgeOf W P 0 1 = f.edge) (hg : edgeOf W P 1 2 = g.edge)
    (hl : edgeOf W P 0 2 = l.edge) : l.point ≅ (compArr f g).point :=
  have := isIso_bracket (hij := (by decide : (0 : Fin 3) ≤ 1))
    (hjk := (by decide : (1 : Fin 3) ≤ 2)) (f := f) (g := g) (eqToHom (congrArg HoPoint.mk hf))
    (eqToHom (congrArg HoPoint.mk hg))
  eqToIso (congrArg HoPoint.mk hl).symm ≪≫
    asIso (bracket (i := 0) (j := 1) (k := 2) (f := f) (g := g) _ _
      (eqToHom (congrArg HoPoint.mk hf)) (eqToHom (congrArg HoPoint.mk hg)))

variable (hf : edgeOf W P 0 1 = f.edge) (hg : edgeOf W P 1 2 = g.edge)
  (hl : edgeOf W P 0 2 = l.edge)

/-- A cell of triangles into the triangle of a comparison pastes its short sides to the comparison
after its long side. -/
theorem face_comp_rowComp {N : ℕ} {ω : levelPoint W N} {i j k : Fin (N + 1)} (hij : i ≤ j)
    (hjk : j ≤ k) (w : h.isPinned.Cell (triangleOf W ω i j k) (triangleOf W P 0 1 2)) :
    (h.isPinned.face _ (IsPinned.levelMap_δ_one ω hij hjk)
        (IsPinned.levelMap_δ_one P (by decide : (0 : Fin 3) ≤ 1) (by decide)) w ≫
        eqToHom (congrArg HoPoint.mk hl)) ≫ (rowComp hf hg hl).hom =
      bracket (f := f) (g := g) hij hjk
        (h.isPinned.face _ (IsPinned.levelMap_δ_two ω i j k) (IsPinned.levelMap_δ_two P 0 1 2) w ≫
          eqToHom (congrArg HoPoint.mk hf))
        (h.isPinned.face _ (IsPinned.levelMap_δ_zero ω hij hjk)
          (IsPinned.levelMap_δ_zero P (by decide : (0 : Fin 3) ≤ 1) (by decide)) w ≫
          eqToHom (congrArg HoPoint.mk hg)) := by
  rw [rowComp, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← paste_eq_face h.isPinned (hij := hij) (hjk := hjk)
      (hij' := (by decide : (0 : Fin 3) ≤ 1)) (hjk' := (by decide : (1 : Fin 3) ≤ 2)) w rfl rfl,
    paste_bracket]

/-- **Squares of triangles.** The long square of a square of triangles is the horizontal composite
of its short squares conjugated by the comparisons of the two triangles. -/
theorem edgeHom_comp_rowComp (K : ((W _⦋2⦌) _⦋1⦌) _⦋0⦌) {Q : levelPoint W 2}
    (hP : edgeSource (W _⦋2⦌) K = P) (hQ : edgeTarget (W _⦋2⦌) K = Q)
    (hf' : edgeOf W Q 0 1 = f'.edge) (hg' : edgeOf W Q 1 2 = g'.edge)
    (hl' : edgeOf W Q 0 2 = l'.edge) {L A B : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hL : squareImage (SimplexCategory.δ (1 : Fin 3)) K = L)
    (hA : squareImage (SimplexCategory.δ (2 : Fin 3)) K = A)
    (hB : squareImage (SimplexCategory.δ (0 : Fin 3)) K = B)
    (hL₀ : edgeSource (W _⦋1⦌) L = l.edge) (hL₁ : edgeTarget (W _⦋1⦌) L = l'.edge)
    (hA₀ : edgeSource (W _⦋1⦌) A = f.edge) (hA₁ : edgeTarget (W _⦋1⦌) A = f'.edge)
    (hB₀ : edgeSource (W _⦋1⦌) B = g.edge) (hB₁ : edgeTarget (W _⦋1⦌) B = g'.edge) :
    HoPoint.edgeHom (p := l.point) (q := l'.point) L hL₀ hL₁ ≫ (rowComp hf' hg' hl').hom =
      (rowComp hf hg hl).hom ≫
        horCell (HoPoint.edgeHom (p := f.point) (q := f'.point) A hA₀ hA₁)
          (HoPoint.edgeHom (p := g.point) (q := g'.point) B hB₀ hB₁) := by
  subst hL hA hB
  let w : h.isPinned.Cell (triangleOf W P 0 1 2) (triangleOf W Q 0 1 2) :=
    HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K (hP.trans (triangleOf_self P).symm)
      (hQ.trans (triangleOf_self Q).symm)
  have hc : ∀ {p q p' q' : HoPoint (h.isPinned.segal 1)} (e : p = p') (e' : q = q')
      (k : ((W _⦋1⦌) _⦋1⦌) _⦋0⦌) (hp hq hp' hq'),
      HoPoint.edgeHom (p := p) (q := q) k hp hq ≫ eqToHom e' =
        eqToHom e ≫ HoPoint.edgeHom (p := p') (q := q') k hp' hq' := by
    intro p q p' q' e e' k hp hq hp' hq'
    subst e e'
    simp
  have := face_comp_rowComp hf' hg' hl' (by decide : (0 : Fin 3) ≤ 1) (by decide) w
  rw [face_edgeHom (h := h), face_edgeHom (h := h), face_edgeHom (h := h)] at this
  refine Eq.trans ?_ (congrArg (· ≫ horCell _ _) (Iso.trans_hom _ _)).symm
  rw [eqToIso.hom, asIso_hom, Category.assoc, bracket_horCell,
    ← hc (congrArg HoPoint.mk hf) (congrArg HoPoint.mk hf') _ (hA₀.trans hf.symm)
      (hA₁.trans hf'.symm) hA₀ hA₁,
    ← hc (congrArg HoPoint.mk hg) (congrArg HoPoint.mk hg') _ (hB₀.trans hg.symm)
      (hB₁.trans hg'.symm) hB₀ hB₁, ← this,
    hc (congrArg HoPoint.mk hl) (congrArg HoPoint.mk hl') _ _ _ hL₀ hL₁]
  simp

section Staircase

attribute [local instance] IsPinned.isIso_face

variable {d : MarkedBicat h} {F : d ⟶ a} {F₁ : d ⟶ b} {F₂ : d ⟶ c} {ω : levelPoint W 3}
  {θ : levelPoint W 2}

/-- **The value on a composite row.** For a staircase whose last face is carried by `w` to the
triangle of a comparison, the value on the long row is the comparison beside the boundary followed
by the pasting of the values on the short rows. -/
theorem triangleValue_eq_rowComp
    (w : h.isPinned.Cell (triangleOf W ω 1 2 3) (triangleOf W P 0 1 2)) [IsIso w]
    (c₀ : h.isPinned.Cell (edgeOf W ω 0 1) F.edge) [IsIso c₀]
    (d₁ : h.isPinned.Cell (edgeOf W θ 0 1) F₁.edge) [IsIso d₁]
    (dg : h.isPinned.Cell (edgeOf W θ 1 2) g.edge) [IsIso dg]
    (w₁ : h.isPinned.Cell (edgeOf W ω 0 2) (edgeOf W θ 0 1))
    (w₂ : h.isPinned.Cell (edgeOf W ω 2 3) (edgeOf W θ 1 2))
    (hw₂ : w₂ ≫ dg = h.isPinned.face _
        (IsPinned.levelMap_δ_zero ω (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
        (IsPinned.levelMap_δ_zero P (by decide : (0 : Fin 3) ≤ 1) (by decide)) w ≫
          eqToHom (congrArg HoPoint.mk hg))
    (v : h.isPinned.Cell (edgeOf W θ 0 2) F₂.edge) :
    triangleValue (i := 0) (j := 1) (k := 3) (by decide) (by decide) c₀
        (h.isPinned.face _
          (IsPinned.levelMap_δ_one ω (by decide : (1 : Fin 4) ≤ 2) (by decide : (2 : Fin 4) ≤ 3))
          (IsPinned.levelMap_δ_one P (by decide : (0 : Fin 3) ≤ 1) (by decide)) w ≫
            eqToHom (congrArg HoPoint.mk hl))
        (paste h.isPinned (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1) (k' := 2) (by decide)
          (by decide) (by decide) (by decide) w₁ w₂ ≫ v) =
      F ◁ (isoOfCell (rowComp hf hg hl)).hom ≫ (α_ F f g).inv ≫
        triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) c₀
          (h.isPinned.face _ (IsPinned.levelMap_δ_two ω 1 2 3) (IsPinned.levelMap_δ_two P 0 1 2)
            w ≫ eqToHom (congrArg HoPoint.mk hf)) (w₁ ≫ d₁) ▷ g ≫
          triangleValue (i := 0) (j := 1) (k := 2) (by decide) (by decide) d₁ dg v :=
  triangleValue_eq_of_staircase c₀ _ _ _ d₁ dg w₁ w₂ hw₂ v _
    (face_comp_rowComp hf hg hl (by decide : (1 : Fin 4) ≤ 2) (by decide) w)

end Staircase

end FusionFieldTheory.Extension
