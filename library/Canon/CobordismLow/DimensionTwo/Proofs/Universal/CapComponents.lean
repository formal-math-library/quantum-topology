import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.ComponentFibres
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapPointwise
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapCarry
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.UnitPaths

/-!
# The space of universal caps over left sides

Corners with universal caps over one map out of the left sides form a contractible space: in the
power by a parameter space the constant family is a universal cap, and its comparison with any
family of universal caps is invertible because it is so at every parameter.  So restriction to the
left sides is a weak equivalence from the components of universal caps onto their image.

## Main results

* `CobordismLow.DimensionTwo.DualPart.IsUnitCorner.isIso_map_rightCell`
* `CobordismLow.DimensionTwo.DualPart.isHomotopic_const_of_forall_isUnitCorner`
* `CobordismLow.Local.isWeakEquivalence_capClasses_cornerLeft`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open HomotopicalAlgebra SSet.modelCategoryQuillen
open Canon (mapSpace componentsSubcomplex componentsLift)

namespace CobordismLow.DimensionTwo.DualPart

attribute [local instance] Functor.functorCategoryMonoidalClosed

section Map

variable {Z Z' : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')}
  {y y' : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌}
  {L L' : levelPoint (pinned (diagramCells Z)) 2} {P : levelPoint (pinned (diagramCells Z)) 1}
  {k k' : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌}

/-- The comparison of right edges is carried to an invertible cell by every map which carries
both corners to universal caps. -/
theorem IsUnitCorner.isIso_map_rightCell (ψ : Z ⟶ Z') (hF : Canon.IsInjectivelyFibrant Z')
    (hy : IsUnitCorner ((mapSpace.postcomp _ ψ).app (op ⦋0⦌) y) hZ')
    (hy' : IsUnitCorner ((mapSpace.postcomp _ ψ).app (op ⦋0⦌) y') hZ')
    (hadj : IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z) (cornerTop y) 0 1))
    (hL : mapPoint (pinnedι (diagramCells Z)) L = cornerTop y)
    (hk : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k = cornerBox y)
    (hL' : mapPoint (pinnedι (diagramCells Z)) L' = cornerTop y')
    (hk' : (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k' = cornerBox y')
    {w : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k)
    {a : MarkedBicat (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ)))}
    (φ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (idArr a).edge) [IsIso φ]
    (h01 : edgeOf (pinned (diagramCells Z)) L' 0 1 = edgeOf (pinned (diagramCells Z)) L 0 1)
    {w' : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) P 0 1)
        (edgeOf (pinned (diagramCells Z)) L' 0 2)}
    (hw' : HoPoint.arrow w' = HoArrow.ofEdge k')
    {θ : (isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
      (isSegalSpace_cells_column hZ (1 : ℕ))).isPinned.Cell (edgeOf (pinned (diagramCells Z)) L 1 2)
        (edgeOf (pinned (diagramCells Z)) L' 1 2)}
    (hθ : w ≫ paste _ (hij := (by decide : (0 : Fin 3) ≤ 1))
      (hjk := (by decide : (1 : Fin 3) ≤ 2)) (hij' := (by decide : (0 : Fin 3) ≤ 1))
      (hjk' := (by decide : (1 : Fin 3) ≤ 2))
      (eqToHom (congrArg HoPoint.mk h01.symm)) θ = w') :
    ((HoPoint.arrow θ).map (((pinnedι (diagramCells Z)).app (op ⦋1⦌)) ≫
      (diagramCellsMap ψ).app (op ⦋1⦌))).IsIso := by
  let h := isMarked_pinned (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ))
  let h' := isMarked_pinned (isSegalSpace_cells_row hZ' (1 : ℕ))
    (isSegalSpace_cells_column hZ' (1 : ℕ))
  let F : MarkMap h h' := pinnedMarkMap (diagramCellsMap ψ) (isSegalSpace_cells_row hZ (1 : ℕ))
    (isSegalSpace_cells_column hZ (1 : ℕ)) (isSegalSpace_cells_row hZ' (1 : ℕ))
    (isSegalSpace_cells_column hZ' (1 : ℕ))
  let im : ∀ {N M : ℕ} {ω : levelPoint (pinned (diagramCells Z)) N}
      {ω' : levelPoint (pinned (diagramCells Z)) M} {i j : Fin (N + 1)} {i' j' : Fin (M + 1)},
      h.isPinned.Cell (edgeOf _ ω i j) (edgeOf _ ω' i' j') →
      h'.isPinned.Cell (edgeOf _ (mapPoint F.space ω) i j) (edgeOf _ (mapPoint F.space ω') i' j') :=
    fun x => imageCell h.isPinned h'.isPinned F.space x
  have := F.isIso_toArr φ
  have hedge : ∀ {L₀ : levelPoint (pinned (diagramCells Z)) 2}
      {v : h.isPinned.Cell (edgeOf _ P 0 1) (edgeOf _ L₀ 0 2)} {k₀},
      HoPoint.arrow v = HoArrow.ofEdge k₀ →
      HoPoint.arrow (im v) =
        HoArrow.ofEdge (((F.space.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₀) :=
    fun {L₀ v k₀} e => by
    rw [h.isPinned.arrow_mapCell, e, HoArrow.map_ofEdge]
  have hbox : ∀ {z : (mapSpace (Local.part Local.pairCorner).toDiagram Z) _⦋0⦌} {k₀},
      (((pinnedι (diagramCells Z)).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₀ = cornerBox z →
      (((pinnedι (diagramCells Z')).app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
        (((F.space.app (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) k₀) =
          cornerBox ((mapSpace.postcomp _ ψ).app (op ⦋0⦌) z) := fun {z k₀} e =>
    (imageAt_pinnedι_pinnedMap (diagramCellsMap ψ) (a := 1) (b := 1) k₀).trans
      ((congrArg (imageAt (diagramCellsMap ψ)) e).trans rfl)
  have h01' : edgeOf _ (mapPoint F.space L') 0 1 = edgeOf _ (mapPoint F.space L) 0 1 :=
    (IsPinned.mapPoint_edgeOf F.space L' 0 1).symm.trans
      ((congrArg (mapPoint F.space) h01).trans (IsPinned.mapPoint_edgeOf F.space L 0 1))
  have : IsIso (im θ) := hy.isIso_rightCell hy' hF
    (L := mapPoint F.space L) (L' := mapPoint F.space L')
    ((hadj.map (diagramCellsMap ψ)).congr (congrArg SSet.π₀.mk
      (IsPinned.mapPoint_edgeOf (diagramCellsMap ψ) (cornerTop y) 0 1)))
    ((mapPoint_pinnedMap _ L).trans ((congrArg (mapPoint _) hL).trans rfl)) (hbox hk)
    ((mapPoint_pinnedMap _ L').trans ((congrArg (mapPoint _) hL').trans rfl)) (hbox hk')
    (hedge hw) (F.toArr φ ≫ F.idCell a) h01' (hedge hw') (θ := im θ) (by
      refine Eq.trans ?_ ((h.isPinned.mapCell_comp h'.isPinned F.space
        (hy := IsPinned.mapPoint_edgeOf F.space L 0 2) w _).symm.trans (congrArg im hθ))
      refine congrArg (im w ≫ ·) (Eq.trans ?_ (imageCell_paste _ _ F.space _ θ).symm)
      refine congrArg (fun x => paste h'.isPinned _ _ _ _ x (im θ)) (HoPoint.arrow_injective ?_)
      rw [HoPoint.arrow_eqToHom, h.isPinned.arrow_mapCell, HoPoint.arrow_eqToHom,
        HoArrow.map_id_arrow]
      exact congrArg HoArrow.id (IsPinned.mapPoint_edgeOf F.space L 0 1).symm)
  have := HoArrow.IsIso.map ((pinnedι (diagramCells Z')).app (op ⦋1⦌))
    ((HoPoint.isIso_iff (im θ)).1 this)
  rw [h.isPinned.arrow_mapCell, HoArrow.map_map, ← NatTrans.comp_app] at this
  rw [← NatTrans.comp_app, ← pinnedMap_comp_pinnedι]
  exact this

end Map

variable {Z : Local.Diagram 2}

/-- **Contraction.**  A family of universal caps over one map out of the left sides is homotopic
to the constant family at any of them. -/
theorem isHomotopic_const_of_forall_isUnitCorner (hF : Canon.IsInjectivelyFibrant Z)
    (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
    (o : (mapSpace (Local.part Local.cornerLeft).toDiagram Z) _⦋0⦌) {K : SSet.{0}}
    (f : K ⟶ pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o))
    (u₀ : (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) : SSet.{0}) _⦋0⦌)
    (h₀ : IsUnitCorner ((pullback.fst (cornerLeftMap Z) _).app (op ⦋0⦌) u₀) hZ)
    (hadj : IsAdjointable (diagramCells Z) (edgeOf (diagramCells Z)
      (cornerTop ((pullback.fst (cornerLeftMap Z) _).app (op ⦋0⦌) u₀)) 0 1))
    (hf : ∀ k, IsUnitCorner ((pullback.fst (cornerLeftMap Z) _).app (op ⦋0⦌)
      (f.app (op ⦋0⦌) k)) hZ) :
    Canon.IsHomotopic f (SSet.const u₀) := by
  let Z' : Local.Diagram 2 := Z ⋙ ihom K
  have hF' : Canon.IsInjectivelyFibrant Z' := DimensionOne.isInjectivelyFibrant_power K hF
  have hZ' := Local.isSymmetricMonoidalComplete_curry_power hF hZ K
  let c := DimensionOne.constPower Z K
  let o' := (mapSpace.postcomp (Local.part Local.cornerLeft).toDiagram c).app (op ⦋0⦌) o
  obtain ⟨e, he⟩ : ∃ e : pullback (cornerLeftMap Z') (SSet.const (X := Δ[0]) o') ≅
      (ihom K).obj (pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o)),
      e.hom ≫ (ihom K).map (pullback.fst _ _) =
        pullback.fst _ _ ≫ (DimensionOne.powerMapIso Z K _).hom :=
    DimensionOne.exists_powerOverIso K _ (SSet.const o)
  let π := pullback.fst (cornerLeftMap Z) (SSet.const (X := Δ[0]) o)
  let π' := pullback.fst (cornerLeftMap Z') (SSet.const (X := Δ[0]) o')
  let at' := fun u : K ⟶ pullback (cornerLeftMap Z) (SSet.const (X := Δ[0]) o) =>
    e.inv.app (op ⦋0⦌) (Canon.ihomVertex u)
  have cancel : ∀ {A B : SSet.{0}} (i : A ≅ B) (v : A _⦋0⦌),
      i.inv.app (op ⦋0⦌) (i.hom.app _ v) = v := fun i v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app i.hom_inv_id _) v
  have hval : ∀ u, (DimensionOne.powerMapIso Z K _).hom.app (op ⦋0⦌) (π'.app _ (at' u)) =
      Canon.ihomVertex (u ≫ π) := fun u => by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app he _) _).symm.trans ?_
    refine (congrArg (fun v => ((ihom K).map π).app _ v) ?_).trans
      (DimensionOne.ihom_map_ihomVertex u π)
    exact cancel e.symm _
  have hev : ∀ u (k : K _⦋0⦌), (mapSpace.postcomp _ (DimensionOne.evalPower Z k)).app (op ⦋0⦌)
      (π'.app _ (at' u)) = π.app _ (u.app _ k) := fun u k => by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (DimensionOne.postcomp_evalPower Z k _) _) _).trans ?_
    exact (congrArg ((Canon.evalVertex k _).app _) (hval u)).trans (Canon.evalVertex_ihomVertex _ _)
  let p' := π'.app (op ⦋0⦌) (at' f)
  let q' := π'.app (op ⦋0⦌) (at' (SSet.const u₀))
  have hq' : q' = (mapSpace.postcomp _ c).app (op ⦋0⦌) (π.app _ u₀) := by
    refine (cancel (DimensionOne.powerMapIso Z K _) _).symm.trans
      (Eq.trans (congrArg _ ?_) (cancel (DimensionOne.powerMapIso Z K _) _))
    refine (hval _).trans (Eq.trans ?_ (Eq.trans
      (DimensionOne.constantFamilyMaps_app_vertex (π.app _ u₀)).symm ?_))
    · exact congrArg Canon.ihomVertex (SSet.const_comp _ _)
    · rw [← DimensionOne.postcomp_constPower_powerMapIso Z K _]
      rfl
  have hq : IsUnitCorner q' hZ' := hq' ▸ h₀.postcomp c hZ'
  have hadj' : IsAdjointable (diagramCells Z') (edgeOf (diagramCells Z') (cornerTop q') 0 1) := by
    rw [hq']
    exact (hadj.map (diagramCellsMap c)).congr
      (congrArg SSet.π₀.mk (IsPinned.mapPoint_edgeOf (diagramCellsMap c) _ 0 1))
  obtain ⟨L, P, k, w, a, b, g₁, g₂, i₀₁, i₁₂, φ, adj, hL, hk, hw, _, _, _, -⟩ := id hq
  obtain ⟨L', k', hL', hk', hv, hc, hs', ht', h01⟩ := exists_pins_of_left
    (y := q') (y' := p') ((cornerLeftMap_fst (o := o') _).trans (cornerLeftMap_fst _).symm) hL hk
    (congrArg HoArrow.src hw).symm (congrArg HoArrow.tgt hw).symm
  obtain ⟨w', hw'⟩ : ∃ w' : (isMarked_pinned (isSegalSpace_cells_row hZ' (1 : ℕ))
      (isSegalSpace_cells_column hZ' (1 : ℕ))).isPinned.Cell
        (edgeOf (pinned (diagramCells Z')) P 0 1) (edgeOf (pinned (diagramCells Z')) L' 0 2),
      HoPoint.arrow w' = HoArrow.ofEdge k' :=
    ⟨HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) k' hs' ht', HoPoint.arrow_edgeHom _ _ _⟩
  obtain ⟨θ, hθ, -⟩ := hq.existsUnique_rightCell hF' hadj' hL hk hw φ h01 w'
  have : IsIso θ := isIso_cell_of_forall_evalPower hZ hZ' θ fun v =>
    IsUnitCorner.isIso_map_rightCell (hZ := hZ') (DimensionOne.evalPower Z v) hF
      (by rw [hev, HigherCat.const_app_vertex]; exact h₀) (by rw [hev]; exact hf v)
      hadj' hL hk hL' hk' hw φ h01 hw' hθ
  have hπ := π₀_mk_eq_of_rightCell (hZ := hZ') hF' o' _ _ hL hk hL' hk' hv hc h01 hw hw' hθ
  have h' := congrArg (SSet.mapπ₀ e.hom) hπ.symm
  exact (congrArg SSet.π₀.mk (cancel e.symm _)).symm.trans (((SSet.mapπ₀_mk _ _).symm.trans
    (h'.trans (SSet.mapπ₀_mk _ _))).trans (congrArg SSet.π₀.mk (cancel e.symm _)))

end CobordismLow.DimensionTwo.DualPart

namespace CobordismLow.Local

open DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **Universal caps are determined by their left sides.**  Restriction to the left sides is a
weak equivalence from the components of universal caps onto their image. -/
theorem isWeakEquivalence_capClasses_cornerLeft (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    Canon.IsWeakEquivalence (componentsLift
      (SSet.mapπ₀ (mapSpace.precomp (Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C)) ''
          capClasses hC)
      ((componentsSubcomplex _ (capClasses hC)).ι ≫ mapSpace.precomp (Sub.homOfLE (Local.part_mono
        (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) (Local.model C))
      fun z ↦ ⟨_, Canon.π₀_mk_mem_of_componentsSubcomplex _ z, SSet.mapπ₀_mk _ _⟩) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hF := Local.isInjectivelyFibrant_model hT
  have := Local.kanComplex_mapSpace_model hT (Local.part cornerLeft).toDiagram
  have := Canon.mapSpace.fibration_precomp (Sub.homOfLE (Local.part_mono
    (cornerLeft_le.trans (cornerSides_le.trans cornerBoundary_le)))) hF
  have hunit : ∀ y, SSet.π₀.mk y ∈ capClasses hC →
      IsUnitCorner y (isSymmetricMonoidalComplete_curry_model hC) :=
    fun _ ⟨_, e, hy⟩ ↦ hy.of_π₀_eq hF e
  exact DimensionOne.isWeakEquivalence_componentsLift_of_isHomotopic _ _ fun o _ f u₀ h₀ hf ↦
    isHomotopic_const_of_forall_isUnitCorner hF (isSymmetricMonoidalComplete_curry_model hC) o f u₀
      (hunit _ h₀) (isAdjointable_model hC hD _) fun k ↦ hunit _ (hf k)

end CobordismLow.Local
