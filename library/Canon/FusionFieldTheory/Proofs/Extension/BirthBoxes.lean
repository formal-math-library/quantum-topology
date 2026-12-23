/-
Values of boundaries on the rows of a pair over a unit corner.
-/
import Canon.FusionFieldTheory.Proofs.Extension.UnitCounitSide
import Canon.FusionFieldTheory.Proofs.Extension.UnitSlabs

/-!
# The two critical boxes of a pair and the values on their rows

At a pair over a unit corner the critical boxes are the unit and the counit of one adjunction.
Let boundaries at the two ends have values on the rows which on composites are pastings of the
values on the middle edges of one middle simplex, the two outer ones agreeing when the long box
is the triangle identity, idle rows having the values of identities. Hence a relation of parallel
cells kept by conjugation and transposes holds between the values across the first box exactly
when it holds across the second, given one cyclic permutation.

## Main results

* `FusionFieldTheory.Extension.relation_boxes_iff_of_values`: **from one box to the other**.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {Z : Local.Diagram 2}
  (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
  (hF : Canon.IsInjectivelyFibrant Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- Edges `f` and `g` are, up to invertible cells, the short edges of a middle simplex of the
configuration whose long sides are `g₀` and `f₁`. -/
def IsMiddlePair {a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ)))} (g₀ : b ⟶ b) (f₁ : a ⟶ a) (f : a ⟶ b)
    (g : b ⟶ a) : Prop :=
  ∃ L : levelPoint (pinned (diagramCells Z)) 3,
    mapPoint (pinnedι (diagramCells Z)) L = oldMiddle (oldPart y) ∧
    g₀.edge = edgeOf (pinned (diagramCells Z)) L 0 2 ∧
    f₁.edge = edgeOf (pinned (diagramCells Z)) L 1 3 ∧
    Nonempty ((⟨edgeOf (pinned (diagramCells Z)) L 0 1⟩ :
      HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ g.point) ∧
    Nonempty ((⟨edgeOf (pinned (diagramCells Z)) L 1 2⟩ :
      HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ f.point)

set_option maxHeartbeats 400000 in
include hF in
/-- **From one box to the other.** Over a unit corner let pinned squares over the corner and over
the upper left box have an identity as source, respectively as target, and let the values `vU`
and `vK` on their other rows be pastings of values on the edges of every middle simplex whose
long box is a triangle identity, the same on its outer edges. Then the relation holds between the
values across the first square exactly when it holds across the second. -/
theorem relation_boxes_iff_of_values
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hunit : IsUnitCorner (oldCorner (oldPart y)) hZ)
    {e a b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    (rel : ∀ {x z : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {p q : x ⟶ z}, (p ⟶ q) → (p ⟶ q) → Prop)
    (hiso : ∀ {x z : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {p q p' q' : x ⟶ z} (i : p ≅ p') (j : q ≅ q')
      (α β : p ⟶ q), rel (i.inv ≫ α ≫ j.hom) (i.inv ≫ β ≫ j.hom) ↔ rel α β)
    (hmate : ∀ {x z w : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))} {l : z ⟶ w} {r : w ⟶ z} (adj : l ⊣ r)
      {p : x ⟶ z} {q : x ⟶ w} (α β : p ≫ l ⟶ q),
      rel (adj.homEquiv₂ α) (adj.homEquiv₂ β) ↔ rel α β)
    (F : e ⟶ a) (G : e ⟶ b)
    {Ku K : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌} {f₀ f₁ : a ⟶ a} {g₀ g₁ : b ⟶ b}
    (hswap : ∀ (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g) (φv : F ≫ f ⟶ G)
      (ψv : G ≫ g ⟶ F), IsMiddlePair y hZ g₀ f₁ f g →
      (rel (ρ_ F).hom (F ◁ adj.unit ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv) ↔
        rel (F ◁ adj.unit ≫ (α_ F f g).inv ≫ φv ▷ g ≫ ψv) (ρ_ F).hom))
    (hcyc : ∀ (f : a ⟶ b) (g : b ⟶ a) (adj : Bicategory.Adjunction f g) (φv : F ≫ f ⟶ G)
      (ψv : G ≫ g ⟶ F), IsMiddlePair y hZ g₀ f₁ f g →
      (rel (adj.homEquiv₂ φv ≫ ψv) (𝟙 F) ↔ rel (ψv ≫ adj.homEquiv₂ φv) (𝟙 (G ≫ g))))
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
    (vU : F ≫ f₁ ⟶ F) (vK : G ≫ g₀ ⟶ G)
    (hval : ∀ (L : levelPoint (pinned (diagramCells Z)) 3) (f : a ⟶ b) (g : b ⟶ a)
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
              g₀ ⟶ g ≫ f) ≫ (α_ G g f).inv ≫ ψv ▷ f ≫ φv) :
    rel (F ◁ i₀.hom ≫ (ρ_ F).hom)
        (F ◁ (HoPoint.edgeHom (p := f₀.point) (q := f₁.point) Ku hf₀ hf₁ : f₀ ⟶ f₁) ≫ vU) ↔
      rel vK (G ◁ (HoPoint.edgeHom (p := g₀.point) (q := g₁.point) K hg₀ hg₁ : g₀ ⟶ g₁) ≫
        G ◁ j₁.hom ≫ (ρ_ G).hom) := by
  obtain ⟨L, f, g, adj, i₀₁, i₁₂, i₂₃, hL, ⟨e, he⟩, ⟨e', he'⟩,
      P, Q, A, B, hA, hB, R, eP, eQ, -, -, -, -, -, key, k, l, Θ, hk, hl, hΘ, hk₀, hk₁, hl₀,
      hl₁, hkKu, hlK, hΘ₂, hΘ₀, hA', hB', hR⟩ :=
    exists_unit_counit_of_unitCorner y hF hZ hleft hright hlong hadj hunit
      (a := a) (b := b) (K := K) (Ku := Ku)
      (eqToIso (congrArg HoPoint.mk hg₁) ≪≫
        (⟨j₁.hom, j₁.inv, j₁.hom_inv_id, j₁.inv_hom_id⟩ : g₁.point ≅ (idArr b).point))
      (eqToIso (congrArg HoPoint.mk hf₀) ≪≫
        (⟨i₀.hom, i₀.inv, i₀.hom_inv_id, i₀.inv_hom_id⟩ : f₀.point ≅ (idArr a).point)) hK hKu
  have := isIso_bracket (f := f) (g := g) (hij := (by decide : (1 : Fin 4) ≤ 2))
    (hjk := (by decide : (2 : Fin 4) ≤ 3)) i₁₂.hom i₂₃.hom
  have := isIso_bracket (f := g) (g := f) (hij := (by decide : (0 : Fin 4) ≤ 1))
    (hjk := (by decide : (1 : Fin 4) ≤ 2)) i₀₁.hom i₁₂.hom
  let c₁ : f₁.point ≅ (compArr f g).point :=
    eqToIso (congrArg HoPoint.mk (hf₁.symm.trans e')) ≪≫
      asIso (bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) _ _
        i₁₂.hom i₂₃.hom)
  let d : g₀.point ≅ (compArr g f).point :=
    eqToIso (congrArg HoPoint.mk (hg₀.symm.trans e.symm)) ≪≫
      asIso (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) _ _
        i₀₁.hom i₁₂.hom)
  have hu : (HoPoint.edgeHom (p := f₀.point) (q := f₁.point) Ku hf₀ hf₁ : f₀ ⟶ f₁) ≫
      (isoOfCell c₁).hom = i₀.hom ≫ adj.unit := by
    have h₀ : HoPoint.edgeHom (p := f₀.point) (q := f₁.point) Ku hf₀ hf₁ =
        eqToHom (congrArg HoPoint.mk hf₀.symm) ≫ HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) Ku rfl rfl ≫
          eqToHom (congrArg HoPoint.mk hf₁) :=
      HoPoint.arrow_injective (by
        rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom])
    let i₀' : f₀.point ≅ (idArr a).point := ⟨i₀.hom, i₀.inv, i₀.hom_inv_id, i₀.inv_hom_id⟩
    show HoPoint.edgeHom (p := f₀.point) (q := f₁.point) Ku hf₀ hf₁ ≫ c₁.hom = i₀'.hom ≫ adj.unit
    rw [h₀, Iso.trans_hom, eqToIso.hom, asIso_hom]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [he', Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
  have hε : (isoOfCell d).hom ≫ adj.counit =
      (HoPoint.edgeHom (p := g₀.point) (q := g₁.point) K hg₀ hg₁ : g₀ ⟶ g₁) ≫ j₁.hom := by
    have h₀ : HoPoint.edgeHom (p := g₀.point) (q := g₁.point) K hg₀ hg₁ =
        eqToHom (congrArg HoPoint.mk hg₀.symm) ≫ HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫
          eqToHom (congrArg HoPoint.mk hg₁) :=
      HoPoint.arrow_injective (by
        rw [HoPoint.arrow_eqToHom_comp_comp_eqToHom, HoPoint.arrow_edgeHom, HoPoint.arrow_edgeHom])
    let j₁' : g₁.point ≅ (idArr b).point := ⟨j₁.hom, j₁.inv, j₁.hom_inv_id, j₁.inv_hom_id⟩
    show d.hom ≫ adj.counit = HoPoint.edgeHom (p := g₀.point) (q := g₁.point) K hg₀ hg₁ ≫ j₁'.hom
    rw [h₀, Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, he, Iso.trans_hom, eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rfl
  obtain ⟨φv, ψv, hvU, hvK⟩ := hval L f g i₀₁ i₁₂ i₂₃ (hg₀.symm.trans e.symm)
    (hf₁.symm.trans e') P Q A B R (eP.trans hf₀) (eQ.trans hg₁) hL k l Θ hk hl hΘ hk₀ hk₁ hl₀
      hl₁ hkKu hlK hΘ₂ hΘ₀ hA' hB' hR (by
      simpa only [Iso.trans_hom, eqToIso.hom, eqToHom_trans_assoc] using key)
  have hQ : IsMiddlePair y hZ g₀ f₁ f g :=
    ⟨L, hL, hg₀.symm.trans e.symm, hf₁.symm.trans e', ⟨i₀₁⟩, ⟨i₁₂⟩⟩
  rw [hvU, hvK]
  exact (relation_unitBox_iff rel hiso adj φv ψv _ i₀ (isoOfCell c₁) hu).trans
    ((hswap f g adj φv ψv hQ).trans
      ((relation_unit_iff_counit rel hiso hmate adj φv ψv (hcyc f g adj φv ψv hQ)).trans
        (relation_counitBox_iff rel hiso adj φv ψv _ (isoOfCell d) j₁ hε).symm))

end FusionFieldTheory.Extension
