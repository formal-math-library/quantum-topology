import Canon.CobordismGeneral.Values.Proofs.Forced.Vertex
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Forced
import Canon.Lemmas.CobordismProgram.Noncompact.ScalarForcing

/-!
# One cancelling pair forces a unit configuration in every target

A configuration of a cancelling pair with invertible regular boxes and long box, idle bottom and
top of its critical boxes and scalars in its middle triangle is a unit configuration.  In contrast
to `CobordismLow.DimensionTwo.DualPart.isUnitConfiguration_of_vertex` no morphism is assumed
adjointable.

## Main results

* `CobordismProgram.Noncompact.isUnitSlab_of_scalars`
* `CobordismProgram.Noncompact.isUnitConfiguration_of_scalars`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow CobordismLow.DimensionTwo.DualPart
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace CobordismProgram.Noncompact

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

/-- A unit and a counit with one triangle identity on two sides of a pinned simplex are those of
an adjunction when the triangle of the two sides has scalars. -/
theorem exists_adjunction_of_zigzag {L : levelPoint (pinned Y) 3}
    (hscalar : HasScalars hrows hcols (triangleOf Y (mapPoint (pinnedι Y) L) 1 2 3))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (i₁₂ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 1 2) f.edge) [IsIso i₁₂]
    (i₂₃ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 2 3) g.edge) [IsIso i₂₃]
    {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hzig : Bicategory.rightZigzag η ε =
      (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv) :
    ∃ adj : Bicategory.Adjunction f g, adj.unit = η ∧ adj.counit = ε := by
  let hW := (isMarked_pinned hrows hcols).isPinned
  have sub : ∀ i j : Fin 3, i ≤ j → edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) i j =
      edgeOf (pinned Y) L (![1, 2, 3] i) (![1, 2, 3] j) := fun i j hij => by
    refine IsPinned.levelMap_levelMap ?_ L
    revert i j
    decide
  let j₁ : hW.Cell (edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 0 1) f.edge :=
    eqToHom (congrArg HoPoint.mk (sub 0 1 (by decide))) ≫ i₁₂
  let j₂ : hW.Cell (edgeOf (pinned Y) (triangleOf (pinned Y) L 1 2 3) 1 2) g.edge :=
    eqToHom (congrArg HoPoint.mk (sub 1 2 (by decide))) ≫ i₂₃
  have : IsIso j₁ := IsIso.comp_isIso' inferInstance ‹_›
  have : IsIso j₂ := IsIso.comp_isIso' inferInstance ‹_›
  obtain ⟨a₀, b₀, c₀, f₀, g₀, M, r₀, hT, hf₀, hg₀⟩ := hscalar
  obtain ⟨r', hf', hg'⟩ := exists_scalars_of_π₀_eq hrows hcols (f := f) (g := g) j₁ j₂
    ((congrArg SSet.π₀.mk (IsPinned.mapPoint_triangleOf (pinnedι Y) L 1 2 3)).trans hT) r₀ hf₀ hg₀
  exact exists_adjunction_of_rightTriangle hzig r' hf' hg'

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

include hY in
/-- **Two slabs with scalars carry a unit.**  When the outer boxes and the composite long box are
invertible, the bottom right and the top left edges idle and the triangle of the two middle edges
has scalars, the lower slab carries the unit of an adjunction. -/
theorem isUnitSlab_of_scalars {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {x₁ x₂ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) V) 0 1) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂))
    (hA : ((HoArrow.ofEdge U).map (Y.δ 2)).IsIso) (hB : ((HoArrow.ofEdge V).map (Y.δ 0)).IsIso)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite ((HoArrow.ofEdge U).map (Y.δ 1)) ((HoArrow.ofEdge V).map (Y.δ 1)) r)
    (hri : r.IsIso) (hscalar : HasScalars hrows hcols (triangleOf Y z 1 2 3)) :
    IsUnitSlab hrows hcols U z := by
  obtain ⟨b, K, ψ, hψ, hK⟩ := exists_top_square hrows hcols hY
    (U := ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) ((congrArg SSet.π₀.mk
      ((edgeTarget_map (Y.map (SimplexCategory.δ (2 : Fin 3)).op) V).trans
        ((congrArg (levelMap _) (triangleOf_self _).symm).trans
          (IsPinned.levelMap_δ_two _ 0 1 2)))).trans htop)
  obtain ⟨a, L, P, Q, k, l, W₁, W₂, φ, hQ, -, rfl, rfl, rfl, hW₁, hW₂, hφ, -, hL⟩ :=
    exists_pinned_slabs hrows hcols hY hU hV hbottom ψ hK
  let ψ' : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) Q 0 1) (idArr b).edge :=
    eqToHom (congrArg HoPoint.mk hQ) ≫ ψ
  let hW := (isMarked_pinned hrows hcols).isPinned
  let A := hW.face _ (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) W₁
  let η₀ := hW.face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
    (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁
  let ε₀ := hW.face _ (IsPinned.levelMap_δ_two L 0 2 3) (IsPinned.levelMap_δ_two Q 0 1 2) W₂
  let B := hW.face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
    (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂
  have hi₁ : pinnedImage W₁ =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k) :=
    (congrArg (HoArrow.map _) hW₁).trans (HoArrow.map_ofEdge _ k)
  have hi₂ : pinnedImage W₂ =
      HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l) :=
    (congrArg (HoArrow.map _) hW₂).trans (HoArrow.map_ofEdge _ l)
  have hAi : IsIso A := isIso_of_isIso_image hrows hcols A (by
    rw [pinnedImage_face hrows hcols, hi₁]; exact hA)
  have : IsIso B := isIso_of_isIso_image hrows hcols B (by
    rw [pinnedImage_face hrows hcols, hi₂]; exact hB)
  have := isIso_paste_of_slabs hrows hcols hW₁ hW₂ hr hri
  obtain ⟨f, g, η, ε, i₀₁, i₁₂, i₂₃, -, hi, hj, hzig, hη, -⟩ :=
    exists_rightZigzag_of_paste hL A η₀ ε₀ B φ ψ'
  have := hi
  have := hj
  obtain ⟨adj, hunit, -⟩ := exists_adjunction_of_zigzag hrows hcols hscalar i₁₂ i₂₃ hzig
  exact ⟨L, P, k, W₁, a, b, f, g, i₁₂, i₂₃, φ, adj, rfl, rfl, hW₁, hi, hj, hφ, hAi,
    hη.trans (congrArg (φ ≫ ·) hunit.symm)⟩

variable {Z : Local.Diagram 2}
  (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
  (hF : Canon.IsInjectivelyFibrant Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

include hF in
/-- **Forcing in every target.**  When the regular boxes and the long box are invertible, the
bottom of the lower right box and the top of the upper left box idle and the middle triangle has
scalars, the old data are a unit configuration. -/
theorem isUnitConfiguration_of_scalars
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    {x₁ x₂ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (htop : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₂))
    (hscalar : HasScalars (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)) (cellValue y
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))) :
    IsUnitConfiguration (oldPart y) hZ := by
  obtain ⟨hU, hV, hb, ht, hA, hB, r, hr, hri⟩ :=
    CobordismGeneral.Values.regionSlabs_spec y hleft hright hlong hbottom htop
  refine ⟨isUnitSlab_of_scalars _ _ (fun j => rlp_map_column hF hZ _
      (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _)) hU hV hb ht hA hB hr hri ?_, hright⟩
  exact Eq.subst (motive := HasScalars _ _)
    (triangleOf_cellValue y (i₀ := 1) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
      (hm' := pairFace_mem (by decide) (by decide))).symm hscalar

end CobordismProgram.Noncompact
