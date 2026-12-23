import Canon.CobordismGeneral.Values.Proofs.Hom.FibreAdjointable
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Pairing

/-!
# Adjoint cells in homotopy fibres, composites and products

For a single 1-morphism of a bisimplicial space, having adjunction cells on both sides up to paths
passes to homotopy fibres over spaces with complete rows, to composites and to products.

## Main results

* `CobordismLurie.DualizablePart.hasAdjointCells_pairFibre`: descent to homotopy fibres.
* `CobordismLurie.DualizablePart.hasAdjointCells_composite`: composites.
* `CobordismLurie.DualizablePart.hasAdjointCells_of_components`: products.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DimensionTwo.DualPart CobordismGeneral.Values
open scoped Bicategory

namespace CobordismLurie.DualizablePart

variable {Y : SimplicialObject (SimplicialObject SSet.{0})}

section Bicategory

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hrows hcols in
/-- A pinned edge over a morphism with adjoint cells has a right adjoint. -/
theorem exists_rightAdjoint_of_hasAdjointCells (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} (c : a ⟶ b)
    (hadj : HasAdjointCells Y (mapPoint (pinnedι Y) c.edge)) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction c g) := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨z, hz, hzc⟩ := hadj.1
  obtain ⟨w, hw, -, hw₂⟩ := exists_isAdjunctionCell_reverseFirst hrows hcols hc₂ hz
  let φ := (pinnedReverse Y).hom
  let ψ : reverseFirst.obj (pinned (reverseFirst.obj Y)) ⟶ pinned Y :=
    reverseFirst.map (pinnedReverse Y).inv ≫ unreverse (pinned Y)
  have hψφ : antiPoint ψ (antiPoint φ c.edge) = c.edge :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj (pinned Y) =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c.edge) (pinnedReverse Y).hom_inv_id
  have hι : mapPoint (pinnedι (reverseFirst.obj Y)) (antiPoint φ c.edge) =
      mapPoint (pinnedι Y) c.edge :=
    congrArg (fun t : reverseFirst.obj (pinned Y) ⟶ reverseFirst.obj Y =>
      ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) c.edge) (pinnedReverse_hom_comp_pinnedι Y)
  let hR := isPinned_pinned (isSegalSpace_reverseFirst_row hrows)
    (isSegalSpace_reverseFirst_column hcols)
  obtain ⟨ω, α, β, _, _, η, ε, -, hω, hd⟩ :=
    exists_pinned_adjunction (isSegalSpace_reverseFirst_row hrows)
      (isSegalSpace_reverseFirst_column hcols) hc₂ hw (antiPoint φ c.edge)
      ((congrArg SSet.π₀.mk hι).trans (hw₂.trans hzc).symm)
  obtain ⟨A, B, _, _, η', ε', hd'⟩ :=
    IsPinned.exists_isTriangleData_antiMap ψ hR h.isPinned hd
  obtain ⟨a', b', f, g, hf, -, ⟨adj⟩⟩ := exists_adjunction (h := h) hd'
  have e : SSet.π₀.mk f.edge = SSet.π₀.mk c.edge := by
    rw [hf, ← IsPinned.antiPoint_edgeOf ψ ω (by decide)]
    exact (π₀_mk_app_eq ((ψ.app (op ⦋1⦌)).app (op ⦋0⦌)) hω).trans (congrArg SSet.π₀.mk hψφ)
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : a' = a := f.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : b' = b := f.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  obtain ⟨i⟩ : Nonempty (MarkedArr.point f ≅ MarkedArr.point c) := HoPoint.nonempty_iso_of_π₀_eq e
  exact ⟨g, ⟨adj.ofIsoLeft (isoOfCell i)⟩⟩

include hrows hcols in
/-- A pinned edge over a morphism with adjoint cells has a left adjoint. -/
theorem exists_leftAdjoint_of_hasAdjointCells (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))
    {a b : MarkedBicat (isMarked_pinned hrows hcols)} (c : a ⟶ b)
    (hadj : HasAdjointCells Y (mapPoint (pinnedι Y) c.edge)) :
    ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction g c) := by
  let h := isMarked_pinned hrows hcols
  obtain ⟨z, hz, hzc⟩ := hadj.2
  obtain ⟨ω, α, β, _, _, η, ε, -, hω, hd⟩ :=
    exists_pinned_adjunction hrows hcols hc₂ hz c.edge hzc.symm
  obtain ⟨a', b', f, g, -, hg, ⟨adj⟩⟩ := exists_adjunction (h := h) hd
  have e : SSet.π₀.mk g.edge = SSet.π₀.mk c.edge := by rw [hg]; exact hω
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨a'⟩ := a'
  obtain ⟨b'⟩ := b'
  obtain rfl : b' = a := g.start_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.start_eq)
  obtain rfl : a' = b := g.end_eq.symm.trans
    ((IsMarked.mark_eq_of_π₀_eq _ (IsMarked.π₀_levelMap_eq _ e)).trans c.end_eq)
  obtain ⟨i⟩ : Nonempty (MarkedArr.point g ≅ MarkedArr.point c) := HoPoint.nonempty_iso_of_π₀_eq e
  exact ⟨f, ⟨adj.ofIsoRight (isoOfCell i)⟩⟩

end Bicategory

section Fibre

variable {X : SimplicialObject (SimplicialObject SSet.{0})} {s : Y ⟶ X} (y : levelPoint X 0)
  (hX : ∀ a, IsCompleteSegalSpace (X.obj a))
  (hX' : ∀ b, IsSegalSpace (X ⋙ (evaluation _ _).obj b))
  (hY : ∀ a, IsCompleteSegalSpace (Y.obj a))
  (hY' : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))

include hX hX' hY hY' in
/-- **Descent**: a morphism of a homotopy fibre over a space with complete rows has adjoint cells
as soon as its image in the total space has. -/
theorem hasAdjointCells_pairFibre (g : levelPoint (pairFibre s y) 1)
    (hA : HasAdjointCells Y (mapPoint (pairFst s) (mapPoint (pairIncl s y) g))) :
    HasAdjointCells (pairFibre s y) g := by
  have hXs := fun a => (hX a).1
  have hYs := fun a => (hY a).1
  have hB := isPointFibre_pinned (s := s) y hX hX' hY hY'
  have hW := isMarked_pinned hYs hY'
  obtain ⟨c, hc, -⟩ := exists_pinned_point g
    (fun v => markedPoint (levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) g))
    (fun _ => mapPoint_pinnedι_markedPoint _)
  let jc := mapPoint (pinnedMap (pairIncl s y)) c
  let q₀ := mapPoint (pinnedMap (pairFst s)) jc
  let c₀ : (⟨markOf _ (startOf q₀)⟩ : MarkedBicat hW) ⟶ ⟨markOf _ (endOf q₀)⟩ := ⟨q₀, rfl, rfl⟩
  have hA' : HasAdjointCells Y (mapPoint (pinnedι Y) c₀.edge) := by
    rw [← hc] at hA
    show HasAdjointCells Y (mapPoint (pinnedι Y) q₀)
    rw [mapPoint_pinnedι_pinnedMap, mapPoint_pinnedι_pinnedMap]
    exact hA
  constructor
  · obtain ⟨g', ⟨adj⟩⟩ := exists_rightAdjoint_of_hasAdjointCells hYs hY' (hY _) c₀ hA'
    obtain ⟨ω, α, β, _, _, η, ε, hd, e₁₂, -⟩ := exists_isTriangleData_of_adjunction adj
    have m₁ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (0 : Fin 2)
    have m₂ := congrFun (marksOf_eq_of_π₀_eq e₁₂) (1 : Fin 2)
    rw [(marksOf_edgeOf ω (by decide)).1] at m₁
    rw [(marksOf_edgeOf ω (by decide)).2] at m₂
    obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
      hB.markedQ.isPinned hW.isPinned hd (marksOf jc 0) (marksOf jc 1)
      ((marksOf_mapPoint jc 0).symm.trans m₁.symm) ((marksOf_mapPoint jc 1).symm.trans m₂.symm)
    obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_rightAdjoint hD c
      (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 1) (congrFun hΩ 2)
        ((image 1 2).trans e₁₂))
    refine ⟨_, UnitCounitCell.map (pinnedι (pairFibre s y))
      (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP), ?_⟩
    rw [← IsPinned.mapPoint_edgeOf, ← hc]
    exact π₀_mapPoint_eq (pinnedι (pairFibre s y)) e
  · obtain ⟨g', ⟨adj⟩⟩ := exists_leftAdjoint_of_hasAdjointCells hYs hY' (hY _) c₀ hA'
    obtain ⟨ω, α, β, _, _, η, ε, hd, -, e₂₃⟩ := exists_isTriangleData_of_adjunction adj
    have m₁ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (0 : Fin 2)
    have m₂ := congrFun (marksOf_eq_of_π₀_eq e₂₃) (1 : Fin 2)
    rw [(marksOf_edgeOf ω (by decide)).1] at m₁
    rw [(marksOf_edgeOf ω (by decide)).2] at m₂
    obtain ⟨Ω, A, B, _, _, Η, Ε, hD, hΩ, image⟩ := exists_pairTotal_lift hXs hYs hY'
      hB.markedQ.isPinned hW.isPinned hd (marksOf jc 1) (marksOf jc 0)
      ((marksOf_mapPoint jc 1).symm.trans
        (m₂.symm.trans (marksOf_adjunction hYs hY' hW.isPinned α β 3)))
      ((marksOf_mapPoint jc 0).symm.trans m₁.symm)
    obtain ⟨ωP, aP, bP, _, _, ηP, εP, hP, e⟩ := hB.exists_leftAdjoint hD c
      (π₀_edgeOf_eq_of_pairFst hXs hYs (by decide) (congrFun hΩ 2) (congrFun hΩ 3)
        ((image 2 3).trans e₂₃))
    refine ⟨_, UnitCounitCell.map (pinnedι (pairFibre s y))
      (hB.markedP.isPinned.isAdjunctionCell_of_isTriangleData aP bP ηP εP hP), ?_⟩
    rw [← IsPinned.mapPoint_edgeOf, ← hc]
    exact π₀_mapPoint_eq (pinnedι (pairFibre s y)) e

end Fibre

section Composite

variable (hrows : ∀ a, IsSegalSpace (Y.obj a))
  (hcols : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b))
  (hc₁ : IsCompleteSegalSpace (Y _⦋1⦌)) (hc₂ : IsCompleteSegalSpace (Y _⦋2⦌))

include hrows hcols hc₁ hc₂ in
/-- The long side of a triangle has adjoint cells when the two short sides have. -/
theorem hasAdjointCells_composite {s : levelPoint Y 2} (h₁ : HasAdjointCells Y (edgeOf Y s 0 1))
    (h₂ : HasAdjointCells Y (edgeOf Y s 1 2)) : HasAdjointCells Y (edgeOf Y s 0 2) := by
  constructor
  · obtain ⟨z₁, hz₁, e₁⟩ := h₁.1
    obtain ⟨z₂, hz₂, e₂⟩ := h₂.1
    obtain ⟨ω, -, hω, hs, -⟩ :=
      exists_isAdjunctionCell_composite_left hrows hcols hc₁ hc₂ hz₁ e₁ hz₂ e₂
    exact ⟨ω, hω, hs⟩
  · obtain ⟨z₁, hz₁, e₁⟩ := h₁.2
    obtain ⟨z₂, hz₂, e₂⟩ := h₂.2
    obtain ⟨ω, -, hω, hs, -⟩ :=
      exists_isAdjunctionCell_composite hrows hcols hc₁ hc₂ hz₁ e₁ hz₂ e₂
    exact ⟨ω, hω, hs⟩

variable {Y₁ Y₂ : SimplicialObject (SimplicialObject SSet.{0})} (p : Y ⟶ Y₁) (q : Y ⟶ Y₂)
  (hY : ∀ a b, SSet.KanComplex ((Y.obj a).obj b))
  (hY₁ : ∀ a b, SSet.KanComplex ((Y₁.obj a).obj b))
  (hY₂ : ∀ a b, SSet.KanComplex ((Y₂.obj a).obj b))
  (hpq : ∀ a b, IsWeakEquivalence (lift ((p.app a).app b) ((q.app a).app b)))

include hY hY₁ hY₂ hpq in
/-- In a product, a morphism whose first component has adjoint cells and whose second component is
an identity has adjoint cells. -/
theorem hasAdjointCells_of_pairing {e : levelPoint Y 1} (z : levelPoint Y₂ 0)
    (hp : HasAdjointCells Y₁ (mapPoint p e))
    (hq : SSet.π₀.mk (mapPoint q e) = SSet.π₀.mk (degenerateSimplex Y₂ 1 z)) :
    HasAdjointCells Y e := by
  have := hY₂ (op ⦋1⦌) (op ⦋0⦌)
  have ez : degeneracyPoint z (op ⦋1⦌) (op ⦋0⦌) = degenerateSimplex Y₂ 1 z := by
    rw [degeneracyPoint]
    have : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op = 𝟙 (op ⦋0⦌ : SimplexCategoryᵒᵖ) := by
      rw [SimplexCategory.const_eq_id, op_id]
    rw [this, (Y₂.obj _).map_id]
    rfl
  obtain ⟨c, h₀, h₁⟩ := (pathSpace.exists_hom_iff_nonempty_edge (mapPoint q e)
    (degeneracyPoint z (op ⦋1⦌) (op ⦋0⦌))).2
      (nonempty_edge_of_π₀_mk_eq _ (hq.trans (congrArg SSet.π₀.mk ez.symm)))
  let e' : levelPoint (objectFibre q z) 1 := SSet.yonedaEquiv (hoPullback.mk
    (SSet.const e) (𝟙 Δ[0]) c (by rw [SSet.const_comp]; exact h₀.symm)
    (by rw [Category.id_comp]; exact h₁.symm))
  have he : mapPoint (objectFibreι q z) e' = e := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    refine (congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans ?_
    exact SSet.yonedaEquiv_const e
  have h : HasAdjointCells (objectFibre q z) e' := by
    refine HasAdjointCells.of_map (objectFibreι q z ≫ p) (kanComplex_objectFibre q z hY hY₂) hY₁
      (isWeakEquivalence_objectFibreι_comp p q z hY hY₁ hY₂ hpq) ?_
    rw [← he] at hp
    exact hp
  exact he ▸ h.map (objectFibreι q z)

include hY hY₁ hY₂ hpq hrows hcols hc₁ hc₂ in
/-- In a product, a morphism whose two components have adjoint cells has adjoint cells. -/
theorem hasAdjointCells_of_components {e : levelPoint Y 1}
    (hp : HasAdjointCells Y₁ (mapPoint p e)) (hq : HasAdjointCells Y₂ (mapPoint q e)) :
    HasAdjointCells Y e := by
  obtain ⟨s, hs₁, hs₂⟩ := exists_components p q hpq
    (levelMap (SimplexCategory.σ (1 : Fin 2)) (mapPoint p e))
    (levelMap (SimplexCategory.σ (0 : Fin 2)) (mapPoint q e))
  obtain ⟨⟨a₀, a₁, a₂⟩, -⟩ := edgeOf_levelMap_σ (Y := Y₁) (mapPoint p e)
  obtain ⟨-, b₀, b₁, b₂⟩ := edgeOf_levelMap_σ (Y := Y₂) (mapPoint q e)
  have side : ∀ {Y' : SimplicialObject (SimplicialObject SSet.{0})} (r : Y ⟶ Y')
      {x : levelPoint Y' 2} {c : levelPoint Y' 1} {i j : Fin 3},
      SSet.π₀.mk (mapPoint r s) = SSet.π₀.mk x → edgeOf Y' x i j = c →
      SSet.π₀.mk (mapPoint r (edgeOf Y s i j)) = SSet.π₀.mk c := fun r _ _ i j h h' =>
    (congrArg SSet.π₀.mk (edgeOf_map r s i j).symm).trans
      ((IsMarked.π₀_levelMap_eq _ h).trans (congrArg SSet.π₀.mk h'))
  have hqp : ∀ a b, IsWeakEquivalence (lift ((q.app a).app b) ((p.app a).app b)) := fun a b => by
    have h := (hpq a b).comp (isWeakEquivalence_of_isIso (β_ _ _).hom)
    rwa [show lift ((p.app a).app b) ((q.app a).app b) ≫ (β_ _ _).hom =
      lift ((q.app a).app b) ((p.app a).app b) from
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)] at h
  have key : HasAdjointCells Y (edgeOf Y s 0 2) := hasAdjointCells_composite hrows hcols hc₁ hc₂
    (hasAdjointCells_of_pairing p q hY hY₁ hY₂ hpq _ (hp.congr (side p hs₁ a₀).symm)
      (side q hs₂ b₀))
    (hasAdjointCells_of_pairing q p hY hY₂ hY₁ hqp _ (hq.congr (side q hs₂ b₁).symm)
      (side p hs₁ a₁))
  exact key.congr (π₀_eq_of_components p q hpq (side p hs₁ a₂) (side q hs₂ b₂))

end Composite

end CobordismLurie.DualizablePart
