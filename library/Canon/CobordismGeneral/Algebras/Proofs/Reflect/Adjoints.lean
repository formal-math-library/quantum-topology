import Canon.CobordismGeneral.Algebras.Proofs.Reflect.HomSpace
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PairAdjoints
import Canon.CobordismGeneral.DualPart.Proofs.CellsLevels
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Composition

/-!
# Adjoints of 1-morphisms between images

Let a map of 2-fold Segal spaces to a complete one be a levelwise weak equivalence on spaces of
arrows.  A 1-morphism of the source whose image has, up to paths, an adjoint then has itself one,
sent to that one: an adjunction of the target is covered by one of the pinned space between the
given marks, and there the map is an equivalence on edges, so the adjunction comes from the
source.

## Main results

* `CobordismGeneral.Algebras.exists_isAdjunctionCell_left_of_map`,
  `exists_isAdjunctionCell_right_of_map`: adjoints are reflected.
* `CobordismGeneral.Algebras.exists_isAdjointPair_left_of_map`,
  `exists_isAdjointPair_right_of_map`: the same for adjoint pairs up to isomorphism.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.AdmitsAdjoints CobordismLow.DimensionTwo.DualPart

namespace CobordismGeneral.Algebras

variable {Y' Y : SimplicialObject (SimplicialObject SSet.{u})} (ψ : Y' ⟶ Y)
  (hr' : ∀ a, IsSegalSpace (Y'.obj a))
  (hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b))
  (hr : ∀ a, IsSegalSpace (Y.obj a)) (hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
  (H : ∀ b, IsHomotopyPullback (((pinnedMap ψ).app (op ⦋1⦌)).app b)
    (((marksLeg Y').app (op ⦋1⦌)).app b) (((marksLeg Y).app (op ⦋1⦌)).app b)
    (((vertexRowsMap (pointsSpaceMap (ψ.app (op ⦋0⦌)))).app (op ⦋1⦌)).app b))

include hr' hc' in
/-- Every 1-morphism is covered by an edge between marks. -/
theorem exists_markedArr_over (g : levelPoint Y' 1) :
    ∃ (a b : MarkedBicat (isMarked_pinned hr' hc')) (c : a ⟶ b),
      mapPoint (pinnedι Y') (MarkedArr.edge c) = g := by
  obtain ⟨s, hs, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  exact ⟨⟨_⟩, ⟨_⟩, ⟨s, rfl, rfl⟩, hs⟩

/-- An isomorphism out of a space read backwards undoes its inverse read backwards. -/
theorem antiPoint_antiPoint {A B : SimplicialObject (SimplicialObject SSet.{u})}
    (e : reverseFirst.obj A ≅ B) (x : levelPoint B 1) :
    antiPoint e.hom (antiPoint (reverseFirst.map e.inv ≫ unreverse A) x) = x :=
  congrArg (fun t : B ⟶ B => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) e.inv_hom_id

include hr hc in
/-- An adjunction cell is covered by one of the pinned space with the given pinned edge over its
left adjoint. -/
theorem exists_pinned_adjunction_left (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌)) {z : levelPoint Y 4}
    (hz : IsAdjunctionCell Y z) (c : levelPoint (pinned Y) 1)
    (e : SSet.π₀.mk (mapPoint (pinnedι Y) c) = SSet.π₀.mk (edgeOf Y z 1 2)) :
    ∃ (ω : levelPoint (pinned Y) 4)
      (a : (isPinned_pinned hr hc).Cell (edgeOf _ ω 1 2) (edgeOf _ ω 3 4))
      (b : (isPinned_pinned hr hc).Cell (edgeOf _ ω 0 1) (edgeOf _ ω 2 3))
      (_ : IsIso a) (_ : IsIso b)
      (η : (isPinned_pinned hr hc).Cell (edgeOf _ ω 1 1) (edgeOf _ ω 1 3))
      (ε : (isPinned_pinned hr hc).Cell (edgeOf _ ω 0 2) (edgeOf _ ω 2 2)),
      SSet.π₀.mk (edgeOf (pinned Y) ω 1 2) = SSet.π₀.mk c ∧
      SSet.π₀.mk (mapPoint (pinnedι Y) (edgeOf (pinned Y) ω 2 3)) =
        SSet.π₀.mk (edgeOf Y z 2 3) ∧
      (isPinned_pinned hr hc).IsTriangleData a b η ε := by
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_isAdjunctionCell_reverseFirst hr hc hc₂ hz
  let φ := (pinnedReverse Y).hom
  let χ : reverseFirst.obj (pinned (reverseFirst.obj Y)) ⟶ pinned Y :=
    reverseFirst.map (pinnedReverse Y).inv ≫ unreverse (pinned Y)
  have hχφ : antiPoint χ (antiPoint φ c) = c :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj (pinned Y) =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c) (pinnedReverse Y).hom_inv_id
  have hι : ∀ x : levelPoint (pinned Y) 1,
      mapPoint (pinnedι (reverseFirst.obj Y)) (antiPoint φ x) = mapPoint (pinnedι Y) x := fun x =>
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) x) (pinnedReverse_hom_comp_pinnedι Y)
  obtain ⟨ω, α, β, _, _, η, ε, hω, hπ, hd⟩ :=
    exists_pinned_adjunction (isSegalSpace_reverseFirst_row hr)
      (isSegalSpace_reverseFirst_column hc) hc₂ hw (antiPoint φ c)
      (((congrArg SSet.π₀.mk (hι c)).trans e).trans hw₂.symm)
  obtain ⟨A, B, hA, hB, η', ε', hd'⟩ := IsPinned.exists_isTriangleData_antiMap χ
    (isPinned_pinned (isSegalSpace_reverseFirst_row hr) (isSegalSpace_reverseFirst_column hc))
    (isPinned_pinned hr hc) hd
  refine ⟨antiPoint χ ω, A, B, hA, hB, η', ε', ?_, ?_, hd'⟩
  · rw [← IsPinned.antiPoint_edgeOf χ ω (by decide)]
    exact (π₀_mk_app_eq ((χ.app (op ⦋1⦌)).app (op ⦋0⦌)) hπ).trans (congrArg SSet.π₀.mk hχφ)
  · rw [← IsPinned.antiPoint_edgeOf χ ω (by decide)]
    refine Eq.trans (congrArg SSet.π₀.mk (((hι _).symm.trans (congrArg _
      (antiPoint_antiPoint (pinnedReverse Y) _))).trans ?_)) hw₁
    exact (edgeOf_map (pinnedι (reverseFirst.obj Y)) ω _ _).symm.trans
      (congrArg (fun x => edgeOf (reverseFirst.obj Y) x _ _) hω)

include hr' hc' hr hc hc₁ hc₂ H in
/-- A 1-morphism whose image is, up to paths, a right adjoint is one, of a 1-morphism sent to the
component of the left adjoint. -/
theorem exists_isAdjunctionCell_left_of_pullback (g : levelPoint Y' 1) {z : levelPoint Y 4}
    (hz : IsAdjunctionCell Y z)
    (e : SSet.π₀.mk (edgeOf Y z 2 3) = SSet.π₀.mk (mapPoint ψ g)) :
    ∃ ω : levelPoint Y' 4, IsAdjunctionCell Y' ω ∧
      SSet.π₀.mk (edgeOf Y' ω 2 3) = SSet.π₀.mk g ∧
      SSet.π₀.mk (mapPoint ψ (edgeOf Y' ω 1 2)) = SSet.π₀.mk (edgeOf Y z 1 2) := by
  obtain ⟨a, b, c, rfl⟩ := exists_markedArr_over hr' hc' g
  obtain ⟨ω', α, β, _, _, η, ε, hω', hπ, hd⟩ := exists_pinned_adjunction hr hc hc₂ hz
    (mapPoint (pinnedMap ψ) (MarkedArr.edge c))
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap ψ _)).trans e.symm)
  have := isEquivalence_homFunctor_pinnedMarkMap hr' hc' hr hc H
  obtain ⟨f, ⟨adj⟩, ⟨i⟩⟩ := exists_leftAdjoint_of_triangleData
    (pinnedMarkMap ψ hr' hc' hr hc) c hπ hd
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell adj
  have h₁' := (π₀_mk_edgeOf_map (pinnedι Y') ω 1 2).trans
    ((congrArg (SSet.mapπ₀ _) h₁).trans (SSet.mapπ₀_mk _ _))
  refine ⟨_, UnitCounitCell.map (pinnedι Y') hω,
    (π₀_mk_edgeOf_map (pinnedι Y') ω 2 3).trans
      ((congrArg (SSet.mapπ₀ _) h₂).trans (SSet.mapπ₀_mk _ _)),
    (π₀_mk_app_eq ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) h₁').trans ?_⟩
  refine ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap ψ _)).symm.trans
    (π₀_mapPoint_eq_of_iso hr hc hc₁ i)).trans ?_
  exact congrArg SSet.π₀.mk ((edgeOf_map (pinnedι Y) ω' 1 2).symm.trans
    (congrArg (fun x => edgeOf Y x 1 2) hω'))

include hr' hc' hr hc hc₁ hc₂ H in
/-- A 1-morphism whose image is, up to paths, a left adjoint is one, of a 1-morphism sent to the
component of the right adjoint. -/
theorem exists_isAdjunctionCell_right_of_pullback (f : levelPoint Y' 1) {z : levelPoint Y 4}
    (hz : IsAdjunctionCell Y z)
    (e : SSet.π₀.mk (edgeOf Y z 1 2) = SSet.π₀.mk (mapPoint ψ f)) :
    ∃ ω : levelPoint Y' 4, IsAdjunctionCell Y' ω ∧
      SSet.π₀.mk (edgeOf Y' ω 1 2) = SSet.π₀.mk f ∧
      SSet.π₀.mk (mapPoint ψ (edgeOf Y' ω 2 3)) = SSet.π₀.mk (edgeOf Y z 2 3) := by
  obtain ⟨a, b, c, rfl⟩ := exists_markedArr_over hr' hc' f
  obtain ⟨ω', α, β, _, _, η, ε, hπ', hω', hd'⟩ := exists_pinned_adjunction_left hr hc hc₂ hz
    (mapPoint (pinnedMap ψ) (MarkedArr.edge c))
    ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap ψ _)).trans e.symm)
  have := isEquivalence_homFunctor_pinnedMarkMap hr' hc' hr hc H
  obtain ⟨g, ⟨adj⟩, ⟨i⟩⟩ := exists_rightAdjoint_of_triangleData
    (pinnedMarkMap ψ hr' hc' hr hc) c hπ' hd'
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell adj
  have h₂' := (π₀_mk_edgeOf_map (pinnedι Y') ω 2 3).trans
    ((congrArg (SSet.mapπ₀ _) h₂).trans (SSet.mapπ₀_mk _ _))
  refine ⟨_, UnitCounitCell.map (pinnedι Y') hω,
    (π₀_mk_edgeOf_map (pinnedι Y') ω 1 2).trans
      ((congrArg (SSet.mapπ₀ _) h₁).trans (SSet.mapπ₀_mk _ _)),
    (π₀_mk_app_eq ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) h₂').trans ?_⟩
  refine ((congrArg SSet.π₀.mk (mapPoint_pinnedι_pinnedMap ψ _)).symm.trans
    (π₀_mapPoint_eq_of_iso hr hc hc₁ i)).trans ?_
  exact hω'

section Cells

variable {n : ℕ} {X₀ X : NUpleSimplicialSpace.{u} (n + 2)} (f : X₀ ⟶ X)
  (hX₀ : IsNFoldSegal X₀) (hX : IsCompleteNFoldSegal X)
  (hf : ∀ x y k, IsWeakEquivalence ((NUpleSimplicialSpace.homSpaceMap f x y).app k))
  (g : levelPoint (X₀.cells 1) 1)

include hX₀ hX hf

/-- A 1-morphism whose image is, up to paths, a right adjoint is one, of a 1-morphism sent to the
component of the left adjoint. -/
theorem exists_isAdjunctionCell_left_of_map {z : levelPoint (X.cells 1) 4}
    (hz : IsAdjunctionCell (X.cells 1) z)
    (e : SSet.π₀.mk (edgeOf (X.cells 1) z 2 3) = SSet.π₀.mk (mapPoint (cellsMap 1 f) g)) :
    ∃ ω : levelPoint (X₀.cells 1) 4, IsAdjunctionCell (X₀.cells 1) ω ∧
      SSet.π₀.mk (edgeOf (X₀.cells 1) ω 2 3) = SSet.π₀.mk g ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 f) (edgeOf (X₀.cells 1) ω 1 2)) =
        SSet.π₀.mk (edgeOf (X.cells 1) z 1 2) :=
  have hr := hX.1.1.isSegalSpace_cells_row (j := 1) (by omega)
  have hr₀ := hX₀.1.isSegalSpace_cells_row (j := 1) (by omega)
  exists_isAdjunctionCell_left_of_pullback (cellsMap 1 f) hr₀
    (hX₀.1.isSegalSpace_cells_column one_pos (by omega)) hr
    (hX.1.1.isSegalSpace_cells_column one_pos (by omega))
    (DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (isHomotopyPullback_pinnedMap_cellsMap f hr₀ hr hf) g hz e

/-- A 1-morphism whose image is, up to paths, a left adjoint is one, of a 1-morphism sent to the
component of the right adjoint. -/
theorem exists_isAdjunctionCell_right_of_map {z : levelPoint (X.cells 1) 4}
    (hz : IsAdjunctionCell (X.cells 1) z)
    (e : SSet.π₀.mk (edgeOf (X.cells 1) z 1 2) = SSet.π₀.mk (mapPoint (cellsMap 1 f) g)) :
    ∃ ω : levelPoint (X₀.cells 1) 4, IsAdjunctionCell (X₀.cells 1) ω ∧
      SSet.π₀.mk (edgeOf (X₀.cells 1) ω 1 2) = SSet.π₀.mk g ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 f) (edgeOf (X₀.cells 1) ω 2 3)) =
        SSet.π₀.mk (edgeOf (X.cells 1) z 2 3) :=
  have hr := hX.1.1.isSegalSpace_cells_row (j := 1) (by omega)
  have hr₀ := hX₀.1.isSegalSpace_cells_row (j := 1) (by omega)
  exists_isAdjunctionCell_right_of_pullback (cellsMap 1 f) hr₀
    (hX₀.1.isSegalSpace_cells_column one_pos (by omega)) hr
    (hX.1.1.isSegalSpace_cells_column one_pos (by omega))
    (DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _)
    (isHomotopyPullback_pinnedMap_cellsMap f hr₀ hr hf) g hz e

/-- A 1-morphism whose image has a left adjoint has one, sent to the component of that one. -/
theorem exists_isAdjointPair_left_of_map {l : levelPoint (X.cells 1) 1}
    (h : IsAdjointPair (X.cells 1) l (mapPoint (cellsMap 1 f) g)) :
    ∃ l₀, IsAdjointPair (X₀.cells 1) l₀ g ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 f) l₀) = SSet.π₀.mk l := by
  obtain ⟨z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, ⟨e₂, he₂, hs₂, ht₂⟩⟩ := h
  have hc : IsCompleteSegalSpace ((X.cells 1) _⦋1⦌) :=
    DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _
  obtain ⟨ω, hω, h₂, h₁⟩ := exists_isAdjunctionCell_left_of_map f hX₀ hX hf g hz
    ((congrArg SSet.π₀.mk ht₂).symm.trans ((π₀_eq_of_isIso_arrow hc e₂ he₂).symm.trans
      (congrArg SSet.π₀.mk hs₂)))
  have := (hX₀.1.isSegalSpace_cells_row (j := 1) (by omega) (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  refine ⟨edgeOf _ ω 1 2, ⟨ω, hω, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩,
    exists_isIso_of_π₀_eq h₂.symm⟩, h₁.trans ?_⟩
  exact (congrArg SSet.π₀.mk ht₁).symm.trans ((π₀_eq_of_isIso_arrow hc e₁ he₁).symm.trans
    (congrArg SSet.π₀.mk hs₁))

/-- A 1-morphism whose image has a right adjoint has one, sent to the component of that one. -/
theorem exists_isAdjointPair_right_of_map {r : levelPoint (X.cells 1) 1}
    (h : IsAdjointPair (X.cells 1) (mapPoint (cellsMap 1 f) g) r) :
    ∃ r₀, IsAdjointPair (X₀.cells 1) g r₀ ∧
      SSet.π₀.mk (mapPoint (cellsMap 1 f) r₀) = SSet.π₀.mk r := by
  obtain ⟨z, hz, ⟨e₁, he₁, hs₁, ht₁⟩, ⟨e₂, he₂, hs₂, ht₂⟩⟩ := h
  have hc : IsCompleteSegalSpace ((X.cells 1) _⦋1⦌) :=
    DualPart.isCompleteSegalSpace_cells_row (by omega) (hX.2.2 _) _
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell_right_of_map f hX₀ hX hf g hz
    ((congrArg SSet.π₀.mk ht₁).symm.trans ((π₀_eq_of_isIso_arrow hc e₁ he₁).symm.trans
      (congrArg SSet.π₀.mk hs₁)))
  have := (hX₀.1.isSegalSpace_cells_row (j := 1) (by omega) (op ⦋1⦌)).kanComplex_obj (op ⦋0⦌)
  refine ⟨edgeOf _ ω 2 3, ⟨ω, hω, exists_isIso_of_π₀_eq h₁.symm,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, rfl⟩⟩, h₂.trans ?_⟩
  exact (congrArg SSet.π₀.mk ht₂).symm.trans ((π₀_eq_of_isIso_arrow hc e₂ he₂).symm.trans
    (congrArg SSet.π₀.mk hs₂))

end Cells

end CobordismGeneral.Algebras
