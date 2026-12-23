import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CarriedArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.EdgeHom
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PairClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinConjugation
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.PinnedSlabs
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.RightAdjoints
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.Scalars
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarForcing

/-!
# One cancelling pair forces a unit configuration

Let a map out of the configuration of a cancelling pair have invertible regular boxes and long
box and idle bottom and top of the two critical boxes.  Then its lower right box is a unit with a
counit for one triangle identity, and so it is the unit of an adjunction when the left one of
its two arrows has a right adjoint and the middle triangle has scalars.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_adjunction_of_slabs`, with `isUnitSlab_of_slabs`.
* `CobordismLow.DimensionTwo.DualPart.isUnitConfiguration_of_vertex`: the forcing, with
  `exists_adjunction_of_vertex`: the counit on a given pin of the upper left box.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (mapSpace)
open scoped Bicategory

namespace CobordismLow.DimensionTwo.DualPart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})} (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

variable (hY : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{0}).rlp
  ((Y _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op))

/-- A unit and a counit with one triangle identity on two sides of a pinned simplex are those of
an adjunction, when the first side is adjointable and the triangle of the two sides has scalars. -/
theorem exists_adjunction_of_zigzag (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {L : levelPoint (pinned Y) 3}
    (hadj : IsAdjointable Y (edgeOf Y (mapPoint (pinnedι Y) L) 1 2))
    (hscalar : HasScalars hrows hcols (triangleOf Y (mapPoint (pinnedι Y) L) 1 2 3))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} {f : a ⟶ b} {g : b ⟶ a}
    (i₁₂ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 1 2) f.edge) [IsIso i₁₂]
    (i₂₃ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 2 3) g.edge) [IsIso i₂₃]
    {η : 𝟙 a ⟶ f ≫ g} {ε : g ≫ f ⟶ 𝟙 b}
    (hzig : Bicategory.rightZigzag η ε =
      (Bicategory.rightUnitor g).hom ≫ (Bicategory.leftUnitor g).inv) :
    ∃ adj : Bicategory.Adjunction f g, adj.unit = η ∧ adj.counit = ε := by
  let hW := (isMarked_pinned hrows hcols).isPinned
  obtain ⟨g₀, ⟨adj₀⟩⟩ := exists_rightAdjoint hrows hcols hc₂ f (hadj.congr
    ((congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf (pinnedι Y) L 1 2)).symm.trans
      (π₀_mapPoint_eq_of_iso hrows hcols hc₁ (asIso i₁₂))))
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
  obtain ⟨a₀, b₀, c₀, f₀, g₀', M, r₀, hT, hf₀, hg₀⟩ := hscalar
  obtain ⟨r', hf', hg'⟩ := exists_scalars_of_π₀_eq hrows hcols (f := f) (g := g) j₁ j₂
    ((congrArg SSet.π₀.mk (IsPinned.mapPoint_triangleOf (pinnedι Y) L 1 2 3)).trans hT) r₀ hf₀ hg₀
  exact Bicategory.exists_adjunction_of_right_triangle adj₀ hzig r' hf' hg'

/-- Pinned slabs over slabs with invertible composite long box paste to an invertible cell. -/
theorem isIso_paste_of_slabs {L : levelPoint (pinned Y) 3} {P Q : levelPoint (pinned Y) 2}
    {k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    {W₁ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) P 0 1 2)
      (triangleOf (pinned Y) L 0 1 3)}
    {W₂ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) L 0 2 3)
      (triangleOf (pinned Y) Q 0 1 2)}
    (hW₁ : HoPoint.arrow W₁ = HoArrow.ofEdge k) (hW₂ : HoPoint.arrow W₂ = HoArrow.ofEdge l)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite
      ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k)).map (Y.δ 1))
      ((HoArrow.ofEdge ((((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l)).map (Y.δ 1)) r)
    (hri : r.IsIso) :
    IsIso (paste (isPinned_pinned hrows hcols) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
        (k' := 3) (by decide) (by decide) (by decide) (by decide)
        ((isPinned_pinned hrows hcols).face _ (IsPinned.levelMap_δ_two P 0 1 2)
          (IsPinned.levelMap_δ_two L 0 1 3) W₁)
        ((isPinned_pinned hrows hcols).face _ (IsPinned.levelMap_δ_zero P (by decide) (by decide))
          (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁) ≫
      paste (isPinned_pinned hrows hcols) (i := 0) (j := 2) (k := 3) (i' := 0) (j' := 1)
        (k' := 2) (by decide) (by decide) (by decide) (by decide)
        ((isPinned_pinned hrows hcols).face _ (IsPinned.levelMap_δ_two L 0 2 3)
          (IsPinned.levelMap_δ_two Q 0 1 2) W₂)
        ((isPinned_pinned hrows hcols).face _ (IsPinned.levelMap_δ_zero L (by decide) (by decide))
          (IsPinned.levelMap_δ_zero Q (by decide) (by decide)) W₂)) := by
  rw [paste_eq_face _ W₁ rfl rfl, paste_eq_face _ W₂ rfl rfl]
  refine isIso_of_isIso_image hrows hcols _ ?_
  rw [pinnedImage_comp_eq (hrows _) _ _ (by
      rw [pinnedImage_face hrows hcols, pinnedImage, hW₁, HoArrow.map_ofEdge]; rfl) (by
      rw [pinnedImage_face hrows hcols, pinnedImage, hW₂, HoArrow.map_ofEdge]; rfl) hr]
  exact hri

include hY in
/-- **Forcing on slabs.**  When the outer boxes and the composite long box are invertible, the
bottom right and the top left edges idle, the first of the two middle edges adjointable and their
triangle has scalars, the two middle edges are adjoint, the unit over the lower and the counit
over the upper slab. -/
theorem exists_adjunction_of_slabs (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 3}
    {U V : ((Y _⦋2⦌) _⦋1⦌) _⦋0⦌}
    (hU : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) U =
      triangleOf Y z 0 1 3)
    (hV : ((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) V =
      triangleOf Y z 0 2 3)
    {x₁ : levelPoint Y 0}
    (hbottom : SSet.π₀.mk (edgeOf Y
        (((Y _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) U) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    {b : MarkedBicat (isMarked_pinned hrows hcols)} {K : ((pinned Y _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (ψ : (isPinned_pinned hrows hcols).Cell
      (((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K) (idArr b).edge)
    [IsIso ψ]
    (hK : (((pinnedι Y).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V)
    (hA : ((HoArrow.ofEdge U).map (Y.δ 2)).IsIso) (hB : ((HoArrow.ofEdge V).map (Y.δ 0)).IsIso)
    {r : HoArrow (Y _⦋1⦌)}
    (hr : HoArrow.IsComposite ((HoArrow.ofEdge U).map (Y.δ 1)) ((HoArrow.ofEdge V).map (Y.δ 1)) r)
    (hri : r.IsIso) (hadj : IsAdjointable Y (edgeOf Y z 1 2))
    (hscalar : HasScalars hrows hcols (triangleOf Y z 1 2 3)) :
    ∃ (L : levelPoint (pinned Y) 3) (P Q : levelPoint (pinned Y) 2)
      (k l : ((pinned Y _⦋2⦌) _⦋1⦌) _⦋0⦌)
      (W₁ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) P 0 1 2)
        (triangleOf (pinned Y) L 0 1 3))
      (W₂ : (isPinned_pinned hrows hcols).Cell (triangleOf (pinned Y) L 0 2 3)
        (triangleOf (pinned Y) Q 0 1 2))
      (a : MarkedBicat (isMarked_pinned hrows hcols)) (f : a ⟶ b) (g : b ⟶ a)
      (i₀₁ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 0 1) g.edge)
      (i₁₂ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 1 2) f.edge)
      (i₂₃ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) L 2 3) g.edge)
      (φ : (isPinned_pinned hrows hcols).Cell (edgeOf (pinned Y) P 1 2) (idArr a).edge)
      (adj : Bicategory.Adjunction f g),
      (mapPoint (pinnedι Y) L = z ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = U ∧
        (((pinnedι Y).app (op ⦋2⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) l = V ∧
        HoPoint.arrow W₁ = HoArrow.ofEdge k ∧ HoPoint.arrow W₂ = HoArrow.ofEdge l) ∧
      (IsIso i₀₁ ∧ IsIso i₁₂ ∧ IsIso i₂₃ ∧ IsIso φ ∧
        IsIso ((isPinned_pinned hrows hcols).face _
          (IsPinned.levelMap_δ_two P 0 1 2) (IsPinned.levelMap_δ_two L 0 1 3) W₁)) ∧
      (isPinned_pinned hrows hcols).face _
          (IsPinned.levelMap_δ_zero P (by decide) (by decide))
          (IsPinned.levelMap_δ_zero L (by decide) (by decide)) W₁ ≫
        bracket (i := 1) (j := 2) (k := 3) (f := f) (g := g) (by decide) (by decide) i₁₂ i₂₃ =
        φ ≫ adj.unit ∧
      ∃ hK₀ : edgeOf (pinned Y) L 0 2 =
          ((pinned Y _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) K,
        bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) (by decide) (by decide) i₀₁ i₁₂ ≫
            adj.counit =
          eqToHom (congrArg HoPoint.mk hK₀) ≫
            HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫ ψ := by
  obtain ⟨a, L, P, Q, k, l, W₁, W₂, φ, hQ, hK₀, rfl, rfl, hl, hW₁, hW₂, hφ, hlK, hL⟩ :=
    exists_pinned_slabs hrows hcols hY hU hV hbottom ψ hK
  subst hl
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
  obtain ⟨f, g, η, ε, i₀₁, i₁₂, i₂₃, hh, hi, hj, hzig, hη, hε⟩ :=
    exists_rightZigzag_of_paste hL A η₀ ε₀ B φ ψ'
  have := hi
  have := hj
  obtain ⟨adj, hunit, hcounit⟩ :=
    exists_adjunction_of_zigzag hrows hcols hc₁ hc₂ hadj hscalar i₁₂ i₂₃ hzig
  refine ⟨L, P, Q, k, l, W₁, W₂, a, f, g, i₀₁, i₁₂, i₂₃, φ, adj, ⟨rfl, rfl, rfl, hW₁, hW₂⟩,
    ⟨hh, hi, hj, hφ, hAi⟩, ?_, hK₀, ?_⟩
  · rw [hunit]
    exact hη
  · rw [hcounit, hε, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ ψ) (HoPoint.arrow_injective ?_)
    rw [HoPoint.arrow_comp_eqToHom, HoPoint.arrow_eqToHom_comp, HoPoint.arrow_edgeHom,
      IsPinned.arrow_face, hW₂, HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge hlK

include hY in
/-- Under the hypotheses of forcing, the lower slab carries the unit of an adjunction. -/
theorem isUnitSlab_of_slabs (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌))
    (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 3}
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
    (hri : r.IsIso) (hadj : IsAdjointable Y (edgeOf Y z 1 2))
    (hscalar : HasScalars hrows hcols (triangleOf Y z 1 2 3)) :
    IsUnitSlab hrows hcols U z := by
  obtain ⟨b, K, ψ, hψ, hK⟩ := exists_top_square hrows hcols hY
    (U := ((Y.δ (2 : Fin 3)).app (op ⦋1⦌)).app (op ⦋0⦌) V) ((congrArg SSet.π₀.mk
      ((edgeTarget_map (Y.map (SimplexCategory.δ (2 : Fin 3)).op) V).trans
        ((congrArg (levelMap _) (triangleOf_self _).symm).trans
          (IsPinned.levelMap_δ_two _ 0 1 2)))).trans htop)
  obtain ⟨L, P, -, k, -, W₁, -, a, f, g, -, i₁₂, i₂₃, φ, adj, ⟨hz, hk, -, hW₁, -⟩,
    ⟨-, hi, hj, hφ, hA'⟩, hη, -⟩ :=
    exists_adjunction_of_slabs hrows hcols hY hc₁ hc₂ hU hV hbottom
      ψ hK hA hB hr hri hadj hscalar
  exact ⟨L, P, k, W₁, a, b, f, g, i₁₂, i₂₃, φ, adj, hz, hk, hW₁, hi, hj, hφ, hA', hη⟩

section Vertex

variable {Z : Local.Diagram 2}
  (y : (mapSpace (Local.part Local.pairRegion).toDiagram Z) _⦋0⦌)
  (hF : Canon.IsInjectivelyFibrant Z) (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))

/-- The upper slab of a map out of the configuration. -/
noncomputable def upperSlab : (((diagramCells Z) _⦋2⦌) _⦋1⦌) _⦋0⦌ :=
  cellValue y (SimplexCategory.mkOfLeComp (n := 3) 0 2 3 (by decide) (by decide))
    (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))

/-- A box of a map out of the configuration, between two cuts of either direction. -/
noncomputable def boxArrow (i j : Fin 4) (hij : i ≤ j) (β : ⦋1⦌ ⟶ ⦋2⦌)
    (h : Local.face (d := Local.Index.mk 1 (cellIndex 1 1))
      (pairFace (SimplexCategory.mkOfLe (n := 3) i j hij) β) ∈ Local.pairRegion) :
    HoArrow ((diagramCells Z) _⦋1⦌) :=
  HoArrow.ofEdge (cellValue y (SimplexCategory.mkOfLe (n := 3) i j hij) β h)

/-- The old data of a map out of the configuration. -/
noncomputable abbrev oldPart : (mapSpace (Local.part Local.pairOld).toDiagram Z) _⦋0⦌ :=
  (mapSpace.precomp (Local.Sub.homOfLE (Local.part_mono
    (Local.pairOld_le.trans Local.pairCell_le))) Z).app (op ⦋0⦌) y

/-- A triangle of the middle simplex of a map out of the configuration is its cell there. -/
theorem triangleOf_cellValue {i₀ i₁ i₂ : Fin 4} (h₀₁ : i₀ ≤ i₁) (h₁₂ : i₁ ≤ i₂) {hm} {hm'} :
    triangleOf (diagramCells Z) (cellValue y (𝟙 ⦋3⦌) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) hm)
        i₀ i₁ i₂ =
      cellValue y (SimplexCategory.mkOfLeComp (n := 3) i₀ i₁ i₂ h₀₁ h₁₂)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) hm' := by
  have e : SimplexCategory.mkOfLeComp i₀ (i₀ ⊔ i₁) (i₀ ⊔ i₁ ⊔ i₂) le_sup_left le_sup_left ≫
      𝟙 ⦋3⦌ = SimplexCategory.mkOfLeComp (n := 3) i₀ i₁ i₂ h₀₁ h₁₂ := by
    rw [Category.comp_id]
    simp [sup_of_le_right h₀₁, sup_of_le_right h₁₂]
  exact (map_fst_cellValue y _ (h' := e.symm ▸ hm')).trans (cellValue_congr y e rfl)

/-- A face of a cell of a map out of the configuration is a box. -/
theorem map_ofEdge_cellValue {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} (θ : ⦋1⦌ ⟶ ⦋2⦌) {i j : Fin 4}
    {hij} {hm} {hm'} (e : θ ≫ α = SimplexCategory.mkOfLe (n := 3) i j hij) :
    (HoArrow.ofEdge (cellValue y α β hm)).map ((diagramCells Z).map θ.op) =
      boxArrow y i j hij β hm' := by
  rw [HoArrow.map_ofEdge]
  exact congrArg HoArrow.ofEdge ((map_fst_cellValue y θ (h' := e.symm ▸ hm')).trans
    (cellValue_congr y e rfl))

/-- The two slabs of a map out of the configuration meet the hypotheses of forcing. -/
theorem slabs_of_vertex
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    {x₁ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hscalar : HasScalars (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)) (cellValue y
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))) :
    ((diagramCells Z _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌)
        (oldLowerSlab (oldPart y)) = triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 0 1 3 ∧
    ((diagramCells Z _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (upperSlab y) =
      triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 0 2 3 ∧
    SSet.π₀.mk (edgeOf (diagramCells Z)
        (((diagramCells Z _⦋2⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌)
          (oldLowerSlab (oldPart y))) 1 2) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁) ∧
    ((HoArrow.ofEdge (oldLowerSlab (oldPart y))).map ((diagramCells Z).δ 2)).IsIso ∧
    ((HoArrow.ofEdge (upperSlab y)).map ((diagramCells Z).δ 0)).IsIso ∧
    (∃ r, HoArrow.IsComposite ((HoArrow.ofEdge (oldLowerSlab (oldPart y))).map
        ((diagramCells Z).δ 1)) ((HoArrow.ofEdge (upperSlab y)).map ((diagramCells Z).δ 1)) r ∧
      r.IsIso) ∧
    IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z) (oldMiddle (oldPart y)) 1 2) ∧
    HasScalars (isSegalSpace_cells_row hZ (1 : ℕ)) (isSegalSpace_cells_column hZ (1 : ℕ))
      (triangleOf (diagramCells Z) (oldMiddle (oldPart y)) 1 2 3) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
    (pairFace_mem (by decide) (by decide)), ?_, hlong⟩, ?_, ?_⟩
  · exact ((map_snd_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (h' := pairFace_mem (by decide) (by decide)) rfl (by decide))).trans
        (triangleOf_cellValue y (i₀ := 0) (i₁ := 1) (i₂ := 3) (by decide) (by decide)
          (hm' := pairFace_mem (by decide) (by decide))).symm
  · exact ((map_snd_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (h' := pairFace_mem (by decide) (by decide)) rfl (by decide))).trans
        (triangleOf_cellValue y (i₀ := 0) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
          (hm' := pairFace_mem (by decide) (by decide))).symm
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) hbottom
    exact (congrArg (levelMap _) (map_snd_cellValue y _
      (h' := pairFace_mem (by decide) (by decide)))).trans
      ((map_fst_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
        (cellValue_congr y (by decide) (by decide)))
  · exact Eq.mpr (congrArg HoArrow.IsIso (map_ofEdge_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (i := 0) (j := 1) (hij := by decide) (hm' := pairFace_mem (by decide) (by decide))
      (by decide))) hleft
  · exact Eq.mpr (congrArg HoArrow.IsIso (map_ofEdge_cellValue y (SimplexCategory.δ (0 : Fin 3))
      (i := 2) (j := 3) (hij := by decide) (hm' := pairFace_mem (by decide) (by decide))
      (by decide))) hright
  · have h := HoArrow.isComposite_of_triangle (X := (diagramCells Z) _⦋1⦌)
      (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
        (pairFace_mem (by decide) (by decide)))
    have part : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {hm}, HoArrow.ofEdge ((((diagramCells Z) _⦋1⦌).map θ.op).app
        (op ⦋0⦌) (cellValue y (SimplexCategory.mkOfLe (n := 3) 0 3 (by decide)) (𝟙 ⦋2⦌)
          (pairFace_mem (by decide) (by decide)))) = boxArrow y 0 3 (by decide) θ hm :=
      fun θ {hm} => congrArg HoArrow.ofEdge ((map_snd_cellValue y θ
        (h' := (Category.comp_id θ).symm ▸ hm)).trans (cellValue_congr y rfl (Category.comp_id θ)))
    have side : ∀ {α : ⦋2⦌ ⟶ ⦋3⦌} {β : ⦋1⦌ ⟶ ⦋2⦌} {hm} {hm'},
        SimplexCategory.δ (1 : Fin 3) ≫ α = SimplexCategory.mkOfLe (n := 3) 0 3 (by decide) →
        (HoArrow.ofEdge (cellValue y α β hm)).map ((diagramCells Z).δ 1) =
          boxArrow y 0 3 (by decide) β hm' := fun {α β hm hm'} e =>
      map_ofEdge_cellValue y (SimplexCategory.δ (1 : Fin 3)) e
    rw [upperSlab, side (hm' := pairFace_mem (by decide) (by decide)) (by decide)]
    erw [side (hm' := pairFace_mem (by decide) (by decide)) (by decide)]
    rw [← part (SimplexCategory.δ (2 : Fin 3)), ← part (SimplexCategory.δ (0 : Fin 3)),
      ← part (SimplexCategory.δ (1 : Fin 3))]
    exact h
  · refine hadj.congr (congrArg SSet.π₀.mk ?_)
    exact ((map_fst_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
      (cellValue_congr y (by decide) rfl)).symm
  · exact Eq.subst (motive := HasScalars _ _)
      (triangleOf_cellValue y
      (i₀ := 1) (i₁ := 2) (i₂ := 3) (by decide) (by decide)
      (hm' := pairFace_mem (by decide) (by decide))).symm hscalar

include hF in
/-- **Forcing.**  When the regular boxes and the long box are invertible, the bottom of the lower
right box and the top of the upper left box idle, the left arrow of the lower right box
adjointable and its two arrows have scalars, the old data are a unit configuration. -/
theorem isUnitConfiguration_of_vertex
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
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hscalar : HasScalars (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)) (cellValue y
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide)))) :
    IsUnitConfiguration (oldPart y) hZ := by
  obtain ⟨hU, hV, hb, hA, hB, ⟨r, hr, hri⟩, hadj', hscalar'⟩ :=
    slabs_of_vertex y hZ hleft hright hlong hbottom hadj hscalar
  refine ⟨isUnitSlab_of_slabs _ _ (fun j => rlp_map_column hF hZ _
      (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌))
    (x₂ := x₂) hU hV hb ?_ hA hB hr hri hadj' hscalar', hright⟩
  · refine Eq.trans (congrArg SSet.π₀.mk ?_) htop
    exact (congrArg (levelMap _) (map_snd_cellValue y _
      (h' := pairFace_mem (by decide) (by decide)))).trans
      ((map_fst_cellValue y _ (h' := pairFace_mem (by decide) (by decide))).trans
        (cellValue_congr y (by decide) (by decide)))

include hF in
/-- **Forcing with a given pin of the upper left box.**  Under the hypotheses of forcing on the
lower boxes, a pinned upper left box with an identity on its top is, read from a composite of two
adjoint edges, the counit of their adjunction. -/
theorem exists_adjunction_of_vertex
    (hleft : (boxArrow y 0 1 (by decide) (SimplexCategory.δ (2 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hright : (boxArrow y 2 3 (by decide) (SimplexCategory.δ (0 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    (hlong : (boxArrow y 0 3 (by decide) (SimplexCategory.δ (1 : Fin 3))
      (pairFace_mem (by decide) (by decide))).IsIso)
    {x₁ : levelPoint (diagramCells Z) 0}
    (hbottom : SSet.π₀.mk (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) (pairFace_mem (by decide) (by decide))) =
      SSet.π₀.mk (levelMap (SimplexCategory.σ (0 : Fin 1)) x₁))
    (hadj : IsAdjointable (diagramCells Z) (cellValue y (SimplexCategory.mkOfLe (n := 3) 1 2
      (by decide)) (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    (hscalar : HasScalars (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)) (cellValue y
        (SimplexCategory.mkOfLeComp (n := 3) 1 2 3 (by decide) (by decide))
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) (pairFace_mem (by decide) (by decide))))
    {b : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    {K : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (ψ : (isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).Cell
      (((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) K)
      (idArr b).edge) [IsIso ψ]
    (hK : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) K =
      cellValue y (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide))
        (SimplexCategory.δ (0 : Fin 3)) (pairFace_mem (by decide) (by decide))) :
    ∃ (a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
        (isSegalSpace_cells_column hZ (1 : ℕ)))) (f : a ⟶ b) (g : b ⟶ a)
      (adj : Bicategory.Adjunction f g)
      (i : (⟨((pinned (diagramCells Z) _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app
          (op ⦋0⦌) K⟩ : HoPoint ((isPinned_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
            (isSegalSpace_cells_column hZ (1 : ℕ))).segal 1)) ≅ (compArr g f).point),
      i.hom ≫ adj.counit = HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) K rfl rfl ≫ ψ ∧
      SSet.π₀.mk (mapPoint (pinnedι (diagramCells Z)) g.edge) =
        SSet.π₀.mk (edgeOf (diagramCells Z) (oldMiddle (oldPart y)) 0 1) ∧
      SSet.π₀.mk (mapPoint (pinnedι (diagramCells Z)) f.edge) =
        SSet.π₀.mk (edgeOf (diagramCells Z) (oldMiddle (oldPart y)) 1 2) := by
  obtain ⟨hU, hV, hb, hA, hB, ⟨r, hr, hri⟩, hadj', hscalar'⟩ :=
    slabs_of_vertex y hZ hleft hright hlong hbottom hadj hscalar
  obtain ⟨L, -, -, -, -, -, -, a, f, g, i₀₁, i₁₂, -, -, adj, ⟨hL, -, -, -, -⟩,
    ⟨hi, hj, -, -, -⟩, -, hK₀, hε⟩ :=
    exists_adjunction_of_slabs _ _ (fun j => rlp_map_column hF hZ _
      (fun _ _ _ => Subsingleton.elim (α := Fin 1) _ _))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋2⦌))
    hU hV hb ψ (hK.trans ((map_fst_cellValue y (SimplexCategory.δ (2 : Fin 3))
      (h' := pairFace_mem (by decide) (by decide))).trans (cellValue_congr y
        (h' := pairFace_mem (by decide) (by decide)) (by decide) rfl)).symm) hA hB hr hri hadj'
    hscalar'
  have := isIso_bracket (hij := (by decide : (0 : Fin 4) ≤ 1))
    (hjk := (by decide : (1 : Fin 4) ≤ 2)) i₀₁ i₁₂
  refine ⟨a, f, g, adj, eqToIso (congrArg HoPoint.mk hK₀).symm ≪≫
    asIso (bracket (i := 0) (j := 1) (k := 2) (f := g) (g := f) _ _ i₀₁ i₁₂), ?_, ?_, ?_⟩
  · rw [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, hε, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  · rw [← hL, ← IsPinned.mapPoint_edgeOf]
    exact (π₀_mapPoint_eq_of_iso (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌)) (@asIso _ _ _ _ i₀₁ hi)).symm
  · rw [← hL, ← IsPinned.mapPoint_edgeOf]
    exact (π₀_mapPoint_eq_of_iso (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))
      (isCompleteSegalSpace_cells_row hZ (1 : ℕ) (op ⦋1⦌)) (@asIso _ _ _ _ i₁₂ hj)).symm

end Vertex

end CobordismLow.DimensionTwo.DualPart
