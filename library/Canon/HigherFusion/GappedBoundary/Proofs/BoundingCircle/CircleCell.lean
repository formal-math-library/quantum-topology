import Canon.Bridge.Proofs.HigherCat.Duals.CellAdjoints
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.CircleAdjunction
import Canon.HigherFusion.GappedBoundary.Proofs.BoundingCircle.ValleyCircle
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalCellAdjoints

/-!
# The adjunction cell at the bounding circle

In an injectively fibrant target the image of the left arm of the circle is a right adjoint, by an
adjunction cell whose long middle edge is the image of the bounding circle.

## Main results

* `HigherFusion.Arm.π₀_mk_eq_of_shortEdges`: triangles of a Segal space with equal short edges.
* `HigherFusion.Arm.exists_circle_adjunctionCell`
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.Bridge

noncomputable section

namespace HigherFusion.Arm

/-- Two triangles of a Segal space with equal short edges lie in one component. -/
theorem π₀_mk_eq_of_shortEdges {Z : SimplicialObject SSet.{0}} (hZ : IsSegalSpace Z)
    {s s' : (Z _⦋2⦌) _⦋0⦌} (h₂ : (Z.δ 2).app (op ⦋0⦌) s = (Z.δ 2).app (op ⦋0⦌) s')
    (h₀ : (Z.δ 0).app (op ⦋0⦌) s = (Z.δ 0).app (op ⦋0⦌) s') :
    SSet.π₀.mk s = SSet.π₀.mk s' := by
  have e₂ : SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ 2 := by
    decide
  have e₀ : SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl = SimplexCategory.δ 0 := by
    decide
  obtain ⟨w₀, X', Y', Z', α, β, γ, f', g', w, hX', hY', hZ', -, -, -, -, -, hw⟩ := hZ.2 1 1
  have := hX'
  have := hY'
  have := hZ'
  refine hw.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective ?_)
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  have ha : SSet.yonedaEquiv.symm s ≫ Z.map
      (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op =
      SSet.yonedaEquiv.symm s' ≫ Z.map
        (SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega)).op := by
    rw [e₂]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm h₂).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  have hb : SSet.yonedaEquiv.symm s ≫ Z.map
      (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).op =
      SSet.yonedaEquiv.symm s' ≫ Z.map
        (SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl).op := by
    rw [e₀]
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm h₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  refine Limits.pullback.hom_ext ?_ ?_
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Limits.pullback.lift_fst _ _ _))).symm)
    rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift,
      reassoc_of% ha, reassoc_of% hb]
  · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _))).trans
      (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Limits.pullback.lift_snd _ _ _))).symm)
    simp only [Category.assoc, reassoc_of% ha]

open Canon Canon.Bordism HigherBord MultiSimplicialSpace

/-- An arrow read at the two indices of 1-cells gives one point of the cells. -/
theorem arrowPoint_map (R : MultiSimplicialSpace.{0} 3)
    (x : (R.obj (op (MultiSimplex.cell 1 3))) _⦋0⦌) :
    arrowPoint (n := 1) R ((R.map valleyLevelHom.op).app (op ⦋0⦌) x) =
      cellPoint (X := R) (k := 1) x := by
  refine (congrArg _ (HigherCat.Bridge.map_map_app R _ _ x)).trans
    ((HigherCat.Bridge.map_map_app R _ _ x).trans ?_)
  refine congrArg (fun m => (R.map (Quiver.Hom.op m)).app (op ⦋0⦌) x) (funext fun i => ?_)
  fin_cases i
  · rfl
  · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
  · exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _

/-- The image of the left arm is a right adjoint by an adjunction cell over the bounding
circle. -/
theorem exists_circle_adjunctionCell {R : MultiSimplicialSpace.{0} 3}
    (hR : IsInjectivelyFibrant R)
    (hS : ∀ l, (MultiSimplicialSpace.direction (n := 3) R 0 l).IsSegalSpace)
    (hcol : IsSegalSpace ((NUpleSimplicialSpace.cells (N := 3) 1 R) ⋙
      (evaluation _ _).obj (op ⦋0⦌)))
    (Φ : (Canon.PBordFr 3).level 1 ⟶ R) :
    ∃ z, AdmitsAdjoints.IsAdjunctionCell (NUpleSimplicialSpace.cells (N := 3) 1 R) z ∧
      SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells (N := 3) 1 R) z 2 3) =
        SSet.π₀.mk (arrowPoint (n := 1) R
          ((Φ.app (op arrowLevel)).app (op ⦋0⦌) mirrorArcFamily)) ∧
      SSet.π₀.mk (edgeOf (NUpleSimplicialSpace.cells (N := 3) 1 R) z 1 3) =
        SSet.π₀.mk (arrowPoint (n := 1) R ((Φ.app (op arrowLevel)).app (op ⦋0⦌)
          (((framedRestrict 3 1 (op arrowLevel)).app (op ⦋0⦌)) boundingCircle))) := by
  have hk : ∀ i : Fin (1 + 2 + 0), (i : ℕ) ≤ 0 → (arrowLevel i).len ≠ 0 :=
    fun i hi ↦ by
      obtain rfl : i = 0 := Fin.ext (Nat.le_zero.1 hi)
      exact one_ne_zero
  obtain ⟨g, hg⟩ := exists_map_components (isHomotopyDiscrete_planarGrids 0 1) hR
    (planarCell 1 (mul_one 1) isNormalCell_arcFamily ≫ Φ)
  let F : planarTypes 0 1 ⟶ R := g
  obtain ⟨ω, hω, e₁₂, e₂₃⟩ := HigherCat.Bridge.exists_isAdjunctionCell (X := R) hR hS
    ((isAdjointPair_steps 1).map F)
  -- a cell over a grid, read at the level of arrows
  have key : ∀ (P : ((planarGrids 0 1).obj (op (lineIndex 1 1))) _⦋0⦌)
      (c : ((R.obj (op (lineIndex 1 1)))) _⦋0⦌),
      SSet.π₀.mk c = SSet.π₀.mk ((F.app _).app (op ⦋0⦌)
        (SSet.π₀.mk (X := (planarGrids 0 1).obj (op (lineIndex 1 1))) P)) →
      ∀ τ, SSet.π₀.mk (X := ((Canon.PBordFr 3).level 1).obj (op arrowLevel))
          (((planarCell (j := 0) 1 (mul_one 1) isNormalCell_arcFamily).app (op arrowLevel)).app
            (op ⦋0⦌) (((planarGrids 0 1).map valleyLevelHom.op).app (op ⦋0⦌) P)) =
          SSet.π₀.mk τ →
      SSet.π₀.mk (cellPoint (X := R) (k := 1) c) =
        SSet.π₀.mk (arrowPoint (n := 1) R ((Φ.app (op arrowLevel)).app (op ⦋0⦌) τ)) := by
    intro P c hc τ hτ
    refine (congrArg SSet.π₀.mk (arrowPoint_map R c)).symm.trans ?_
    have h₁ := congrArg (SSet.mapπ₀ (R.map valleyLevelHom.op)) (hc.trans (hg _ P))
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₁
    have h₂ := congrArg (SSet.mapπ₀ (Φ.app (op arrowLevel))) hτ
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h₂
    refine π₀_mk_arrowPoint_congr (h₁.trans ?_)
    refine Eq.trans ?_ h₂
    exact congrArg SSet.π₀.mk (congrArg (fun t => t.app (op ⦋0⦌) P)
      ((planarCell (j := 0) 1 (mul_one 1) isNormalCell_arcFamily ≫ Φ).naturality
        valleyLevelHom.op)).symm
  refine ⟨_, UnitCounitCell.map (firstTwoIso R).hom hω, ?_, ?_⟩
  · rw [edgeOf_map, e₂₃]
    refine (congrArg SSet.π₀.mk (firstTwoIso_cellVertex _)).trans ?_
    refine key _ _ (congrArg (fun c ↦ SSet.π₀.mk ((F.app _).app _ c))
      (risingStep_eq_stepCell 1)) _ ?_
    refine Eq.trans (congrArg SSet.π₀.mk (congrArg _ ?_)) (π₀_mk_planarCell_arcFamily hk)
    refine PlanarGrid.ext (funext fun i ↦ ?_) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
    fin_cases i <;> rfl
  · obtain ⟨P, hP, hPc⟩ := exists_valley_grid
    let T := lineWalk 1 2 zigzag (Bordism.seq [0, 1, 2]) (by decide)
    let T' : R.Simplices 2 := Object.map (sliceMap F (op ⦋2⦌)) T
    let Z := NUpleSimplicialSpace.cells (N := 3) 1 R
    let ψ := firstTwoIso R
    have face : ∀ (i : Fin 3) {R' μ' : ℕ → ℕ} (h : IsWalk 1 0 R' μ') (d : ℕ),
        Sends (a := 2) (b := 0) (a' := 1) (b' := 0) (SimplexCategory.δ i).toOrderHom id zigzag
          (Bordism.seq [0, 1, 2]) R' μ' d →
        subsimplex (SimplexCategory.δ i) T' =
          Object.map (sliceMap F (op ⦋1⦌)) (lineWalk 1 1 R' μ' h) := fun i _ _ h d hs ↦
      (subsimplex_map F _ T).trans (congrArg (Object.map (sliceMap F (op ⦋1⦌)))
        (map_lineWalk _ h d hs))
    have side : ∀ i : Fin 3, (((firstTwo R).δ i).app (op ⦋0⦌)).app (op ⦋0⦌) (cellVertex T') =
        cellVertex (subsimplex (SimplexCategory.δ i) T') := fun i ↦ map_cellVertex _ _
    let s := triangleOf Z ((((ψ.hom.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)) ω) 1 2 3
    let s' := ((ψ.hom.app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (cellVertex T')
    have nat : ∀ i : Fin 3, ((Z.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) s' =
        ((ψ.hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((((firstTwo R).δ i).app (op ⦋0⦌)).app (op ⦋0⦌) (cellVertex T')) := fun i ↦
      (congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) (cellVertex T'))
        (ψ.hom.naturality (SimplexCategory.δ i).op)).symm
    have short : ∀ i : Fin 3, i = 0 ∨ i = 2 → ((Z.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) s =
        ((Z.δ i).app (op ⦋0⦌)).app (op ⦋0⦌) s' := by
      rintro i (rfl | rfl)
      · refine (δ_zero_triangleOf _ (by decide) (by decide)).trans ?_
        rw [edgeOf_map, e₂₃]
        refine Eq.trans ?_ (nat 0).symm
        rw [side 0, face 0 (by decide : IsWalk 1 0 zigzag (Bordism.seq [1, 2])) 0 (by decide)]
        rfl
      · refine (δ_two_triangleOf _ 1 2 3).trans ?_
        rw [edgeOf_map, e₁₂]
        refine Eq.trans ?_ (nat 2).symm
        rw [side 2, face 2 (by decide : IsWalk 1 0 zigzag (Bordism.seq [0, 1])) 0 (by decide)]
        rfl
    have hss : SSet.π₀.mk s = SSet.π₀.mk s' :=
      π₀_mk_eq_of_shortEdges hcol (short 2 (Or.inr rfl)) (short 0 (Or.inl rfl))
    rw [← δ_one_triangleOf _ (a := 1) (b := 2) (c := 3) (by decide) (by decide)]
    refine ((SSet.mapπ₀_mk _ _).symm.trans ((congrArg (SSet.mapπ₀ _) hss).trans
      (SSet.mapπ₀_mk _ _))).trans ?_
    rw [nat 1, side 1, face 1 (by decide : IsWalk 1 0 zigzag (Bordism.seq [0, 2])) 0 (by decide)]
    refine (congrArg SSet.π₀.mk (firstTwoIso_cellVertex _)).trans ?_
    refine key P _ (congrArg (fun c ↦ SSet.π₀.mk ((F.app _).app _ c)) hP.symm) _ ?_
    exact (congrArg SSet.π₀.mk
      (IsNormalCell.planarVertex_reindex isNormalCell_arcFamily _ P _ _)).trans hPc

end HigherFusion.Arm

end
