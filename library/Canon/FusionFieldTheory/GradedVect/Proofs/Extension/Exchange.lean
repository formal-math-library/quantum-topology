/-
Two different arrows across the two boxes of a birth.
-/
import Canon.FusionFieldTheory.Proofs.Extension.BirthAdjunctions
import Canon.FusionFieldTheory.Proofs.Extension.BirthBoxes
import Canon.FusionFieldTheory.Proofs.Extension.CellRelation

/-!
# Two different arrows across a birth

Over a unit corner two different arrows between values of boundaries across a square pass from
the corner to the upper left box of a birth when the values on the composite rows are pastings of
one pair of values on the middle edges.

## Main definitions

* `FusionFieldTheory.Extension.HasPastedValues`: values on the composite rows of a pair are
  pastings of one pair of values on its middle edges.

## Main results

* `FusionFieldTheory.Extension.hasTwoCells_boxes_iff`: one pair over a unit corner.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherBord
open CobordismLow CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (part pairRegion)
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Values

variable {Z : Local.Diagram 2}
  (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
  (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)) {e a b : LabelBicat hZ oneLabel}
  (F : e ⟶ a) (G : e ⟶ b) {f₀ f₁ : a ⟶ a} {g₀ g₁ : b ⟶ b} (i₀ : f₀ ≅ 𝟙 a) (j₁ : g₁ ≅ 𝟙 b)

/-- The values `vU` and `vK` on the composite rows of a pair are, over every middle simplex whose
long box is a triangle identity, pastings of one pair of values on its edges. -/
def HasPastedValues (Ku K : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌)
    (vU : F ≫ f₁ ⟶ F) (vK : G ≫ g₀ ⟶ G) : Prop :=
  ∀ (L : levelPoint (pinned (diagramCells Z)) 3) (f : a ⟶ b) (g : b ⟶ a)
    (i₀₁ : (⟨edgeOf (pinned (diagramCells Z)) L 0 1⟩ :
      HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ g.point)
    (i₁₂ : (⟨edgeOf (pinned (diagramCells Z)) L 1 2⟩ :
      HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ f.point)
    (i₂₃ : (⟨edgeOf (pinned (diagramCells Z)) L 2 3⟩ :
      HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ g.point)
    (e₀₂ : g₀.edge = edgeOf (pinned (diagramCells Z)) L 0 2)
    (e₁₃ : f₁.edge = edgeOf (pinned (diagramCells Z)) L 1 3)
    (P Q : levelPoint (pinned (diagramCells Z)) 2)
    (A : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 1)) [IsIso A]
    (B : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) L 2 3)
        (edgeOf (pinned (diagramCells Z)) Q 1 2)) [IsIso B]
    (R : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).Cell (edgeOf (pinned (diagramCells Z)) P 0 2)
        (edgeOf (pinned (diagramCells Z)) Q 0 2))
    (eP : edgeOf (pinned (diagramCells Z)) P 1 2 = f₀.edge)
    (eQ : edgeOf (pinned (diagramCells Z)) Q 0 1 = g₁.edge),
    mapPoint (pinnedι (diagramCells Z)) L = oldMiddle (oldPart y) →
    ∀ (k l : ((pinned (diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (Θ : ((pinned (diagramCells Z) _⦋1⦌) _⦋2⦌) _⦋0⦌),
    imageAt (pinnedι (diagramCells Z)) k = oldLowerSlab (oldPart y) →
    imageAt (pinnedι (diagramCells Z)) l = upperSlab y →
    imageAt (pinnedι (diagramCells Z)) Θ =
      cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
        (pairFace_mem (by decide) (by decide)) →
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) k = P →
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) k =
      triangleOf (pinned (diagramCells Z)) L 0 1 3 →
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (0 : Fin 2)) l =
      triangleOf (pinned (diagramCells Z)) L 0 2 3 →
    rowAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ (1 : Fin 2)) l = Q →
    faceAt (SimplexCategory.δ (0 : Fin 3)) k = Ku →
    faceAt (SimplexCategory.δ (2 : Fin 3)) l = K →
    rowAt (SimplexCategory.δ (2 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) k →
    rowAt (SimplexCategory.δ (0 : Fin 3)) Θ = faceAt (SimplexCategory.δ (1 : Fin 3)) l →
    HoPoint.arrow A = HoArrow.ofEdge (faceAt (SimplexCategory.δ (2 : Fin 3)) k) →
    HoPoint.arrow B = HoArrow.ofEdge (faceAt (SimplexCategory.δ (0 : Fin 3)) l) →
    HoPoint.arrow R = HoArrow.ofEdge (rowAt (SimplexCategory.δ (1 : Fin 3)) Θ) →
    bracket (i := 0) (j := 1) (k := 2) (f := g) (g := idArr a) (by decide) (by decide)
          (A ≫ i₀₁.hom) (eqToHom (congrArg HoPoint.mk eP) ≫ i₀.hom) ≫
        (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv =
      R ≫ bracket (i := 0) (j := 1) (k := 2) (f := idArr b) (g := g) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk eQ) ≫ j₁.hom) (inv B ≫ i₂₃.hom) →
    ∃ (φv : F ≫ f ⟶ G) (ψv : G ≫ g ⟶ F),
      vU = F ◁ ((eqToHom (congrArg HoPoint.mk e₁₃) ≫ bracket (i := 1) (j := 2) (k := 3)
            (f := f) (g := g) (by decide) (by decide) i₁₂.hom i₂₃.hom : f₁.point ⟶ _) :
            f₁ ⟶ f ≫ g) ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv ∧
      vK = G ◁ ((eqToHom (congrArg HoPoint.mk e₀₂) ≫ bracket (i := 0) (j := 1) (k := 2)
            (f := g) (g := f) (by decide) (by decide) i₀₁.hom i₁₂.hom : g₀.point ⟶ _) :
            g₀ ⟶ g ≫ f) ≫ (α_ G g f).inv ≫ ψv ▷ f ≫ φv

end Values

section Boxes

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

/-- Two cyclic permutations and the symmetry at the unit sides, for the boundaries at two ends
and the adjoint pairs of a class. -/
abbrev HasCyclicArrows {e a b : LabelBicat hZ oneLabel} (F : e ⟶ a) (G : e ⟶ b)
    (Q : (a ⟶ b) → (b ⟶ a) → Prop) : Prop :=
  ∀ (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g), Q f g →
    ∀ (φv : F ≫ f ⟶ G) (ψv : G ≫ g ⟶ F),
      (HasTwoCells hA hs ht (ρ_ F).hom (F ◁ adj.unit ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv) ↔
        HasTwoCells hA hs ht (F ◁ adj.unit ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv) (ρ_ F).hom) ∧
      (HasTwoCells hA hs ht (adj.homEquiv₂ φv ≫ ψv) (𝟙 F) ↔
        HasTwoCells hA hs ht (ψv ≫ adj.homEquiv₂ φv) (𝟙 (G ≫ g)))

/-- **One pair.** Over a unit corner two different arrows pass from the corner to the upper left
box, the values on the composite rows being pasted. -/
theorem hasTwoCells_boxes_iff (hF : Canon.IsInjectivelyFibrant Z)
    (y : (mapSpace (part pairRegion).toDiagram Z) _⦋0⦌)
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hunit : IsUnitCorner (oldCorner (oldPart y)) hZ)
    {e a b : LabelBicat hZ oneLabel} (F : e ⟶ a) (G : e ⟶ b)
    {Ku K : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌} {f₀ f₁ : a ⟶ a} {g₀ g₁ : b ⟶ b}
    (hc : HasCyclicArrows (hA := hA) hs ht F G (IsMiddlePair y hZ g₀ f₁))
    (hf₀ : edgeSource (pinned (diagramCells Z) _⦋1⦌) Ku = f₀.edge)
    (hf₁ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) Ku = f₁.edge)
    (hg₀ : edgeSource (pinned (diagramCells Z) _⦋1⦌) K = g₀.edge)
    (hg₁ : edgeTarget (pinned (diagramCells Z) _⦋1⦌) K = g₁.edge)
    (i₀ : f₀ ≅ 𝟙 a) (j₁ : g₁ ≅ 𝟙 b)
    (hKu : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) Ku =
      cornerBox (oldCorner (oldPart y)))
    (hK : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide)))
    (vU : F ≫ f₁ ⟶ F) (vK : G ≫ g₀ ⟶ G) (hv : HasPastedValues y hZ F G i₀ j₁ Ku K vU vK) :
    HasTwoCells hA hs ht (F ◁ i₀.hom ≫ (ρ_ F).hom)
        (F ◁ (HoPoint.edgeHom (p := f₀.point) (q := f₁.point) Ku hf₀ hf₁ : f₀ ⟶ f₁) ≫ vU) ↔
      HasTwoCells hA hs ht vK
        (G ◁ (HoPoint.edgeHom (p := g₀.point) (q := g₁.point) K hg₀ hg₁ : g₀ ⟶ g₁) ≫
          G ◁ j₁.hom ≫ (ρ_ G).hom) :=
  relation_boxes_iff_of_values y hF hZ hleft hright hlong hadj hunit (HasTwoCells hA hs ht)
    (hasTwoCells_conj_iff hs ht) (hasTwoCells_homEquiv₂_iff hs ht) F G
    (fun f g adj φv ψv h ↦ (hc f g adj h φv ψv).1)
    (fun f g adj φv ψv h ↦ (hc f g adj h φv ψv).2)
    hf₀ hf₁ hg₀ hg₁ i₀ j₁ hKu hK vU vK hv

end Boxes

end FusionFieldTheory.Extension
