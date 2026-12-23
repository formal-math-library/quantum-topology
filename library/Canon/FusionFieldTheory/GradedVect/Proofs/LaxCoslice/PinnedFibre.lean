/-
The fibre of the projection at the point as the pinned edges between two marks.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.HomBridge
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.FibreEdges
import Canon.FusionFieldTheory.Proofs.Boundary.EdgeLoops

/-!
# Edges over an object as pinned edges

The edges with paths from their target to `z` and from their source to the unit are the pinned
edges whose marks are the unit and `z`: a union of components of all pinned edges. So the classes
of paths between two of them are the invertible cells between the two 1-morphisms.

## Main definitions

* `FusionFieldTheory.Codiagonal.edgePins`: such an edge as a pinned edge.

## Main results

* `FusionFieldTheory.Codiagonal.exists_edgesOver_path`: every invertible cell comes from a path.
* `FusionFieldTheory.Codiagonal.pathArrow_eq_of_isPathCell_edgePins`: from one path up to homotopy.
* `FusionFieldTheory.Codiagonal.comp_eq_of_isComposite_edgePins`: composites.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (Index)
open FusionFieldTheory.Boundary (IsPathCell)

noncomputable section

namespace FusionFieldTheory.Codiagonal

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The shifted index of the point is that of the edges. -/
def shiftPlace :
    shiftLevels.obj (plane ⦋0⦌) ≅ (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) :=
  Pi.isoMk (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) finZeroElim))

/-- The index of the point is that of the objects. -/
def rowPlaceIso : plane ⦋0⦌ ≅ (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) :=
  Pi.isoMk (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) finZeroElim))

/-- The first column at the point is that of the objects. -/
def colPlace : colLevels.obj (plane ⦋0⦌) ≅ (cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌) :=
  Pi.isoMk (Fin.cons (Iso.refl _) (Fin.cons (Iso.refl _) finZeroElim))

variable (z : ((cellsAt C rowLevels).obj pointLevel) _⦋0⦌)
  (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌)

/-- The unit as a mark. -/
def sourceMark : levelPoint ((C.obj (1 : ℕ)).cells 1) 0 :=
  ((unitColumn C).app pointLevel ≫ (C.obj (1 : ℕ)).map colPlace.inv.op).app (op ⦋0⦌) e

/-- The object as a mark. -/
def targetMark : levelPoint ((C.obj (1 : ℕ)).cells 1) 0 :=
  ((cellsMap C rowCollapse).app pointLevel ≫ (C.obj (1 : ℕ)).map rowPlaceIso.inv.op).app (op ⦋0⦌) z

/-- The two ends of an edge as the vertices of a pinned edge. -/
def pointEnds : (cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel ⟶
    ((vertexRows (((C.obj (1 : ℕ)).cells 1) _⦋0⦌)).obj (op ⦋1⦌)).obj (op ⦋0⦌) :=
  vertexPower.lift (op ⦋1⦌) fun v : Fin 2 ↦
    ![snd ((cellsAt C (𝟭 _)).obj pointLevel) ((cellsAt C colLevels).obj pointLevel) ≫
        (C.obj (1 : ℕ)).map colPlace.inv.op,
      fst ((cellsAt C (𝟭 _)).obj pointLevel) ((cellsAt C colLevels).obj pointLevel) ≫
        (C.obj (1 : ℕ)).map rowPlaceIso.inv.op] v

instance : IsIso (pointEnds C) := by
  refine ⟨lift (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ (C.obj (1 : ℕ)).map rowPlaceIso.hom.op)
    (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ (C.obj (1 : ℕ)).map colPlace.hom.op),
    CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, vertexPower.hom_ext fun v : Fin 2 ↦ ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (fst _ _ ≫ ·)
      (((C.obj (1 : ℕ)).map_comp _ _).symm.trans ((congrArg (C.obj (1 : ℕ)).map
        rowPlaceIso.op.inv_hom_id).trans ((C.obj (1 : ℕ)).map_id _)))).trans (Category.comp_id _))
  · exact (Category.assoc _ _ _).trans ((congrArg (snd _ _ ≫ ·)
      (((C.obj (1 : ℕ)).map_comp _ _).symm.trans ((congrArg (C.obj (1 : ℕ)).map
        colPlace.op.inv_hom_id).trans ((C.obj (1 : ℕ)).map_id _)))).trans (Category.comp_id _))
  · fin_cases v
    · exact (Category.assoc _ _ _).trans ((congrArg (vertexPower.π (op ⦋1⦌) _ (0 : Fin 2) ≫ ·)
        (((C.obj (1 : ℕ)).map_comp _ _).symm.trans ((congrArg (C.obj (1 : ℕ)).map
          colPlace.op.hom_inv_id).trans ((C.obj (1 : ℕ)).map_id _)))).trans (Category.comp_id _))
    · exact (Category.assoc _ _ _).trans ((congrArg (vertexPower.π (op ⦋1⦌) _ (1 : Fin 2) ≫ ·)
        (((C.obj (1 : ℕ)).map_comp _ _).symm.trans ((congrArg (C.obj (1 : ℕ)).map
          rowPlaceIso.op.hom_inv_id).trans ((C.obj (1 : ℕ)).map_id _)))).trans (Category.comp_id _))

/-- Cells at moved indices over one label are the cells moved. -/
theorem cellsMap_app_point {K K' : (Fin 2 → SimplexCategory) ⥤ (Fin 2 → SimplexCategory)}
    (τ : K ⟶ K') :
    (cellsMap C τ).app pointLevel = (C.obj (1 : ℕ)).map (τ.app (plane ⦋0⦌)).op := by
  change (C.map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The ends are the two vertices. -/
theorem decalageLeg_pointEnds :
    (decalageLeg C).app pointLevel ≫ pointEnds C =
      (C.obj (1 : ℕ)).map shiftPlace.inv.op ≫
        ((vertexLeg ((C.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  have key : ∀ {p q₁ q₂ r : Fin 2 → SimplexCategory} (a : q₁ ⟶ p) (b : r ⟶ q₁) (c : q₂ ⟶ p)
      (d : r ⟶ q₂), b ≫ a = d ≫ c →
      (C.obj (1 : ℕ)).map a.op ≫ (C.obj (1 : ℕ)).map b.op =
        (C.obj (1 : ℕ)).map c.op ≫ (C.obj (1 : ℕ)).map d.op := fun a b c d h ↦ by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, h]
  refine vertexPower.hom_ext fun v : Fin 2 ↦ ?_
  fin_cases v
  · refine ((congrArg (· ≫ (C.obj (1 : ℕ)).map colPlace.inv.op)
      ((lift_snd _ _).trans (cellsMap_app_point C shiftHead))).trans ?_ :
      ((decalageLeg C).app pointLevel ≫ snd _ _) ≫ _ = _)
    refine key _ _ shiftPlace.inv
      ((cellIndexFunctor 1 2).map (X := (⦋0⦌, ⦋0⦌)) (Y := (⦋1⦌, ⦋0⦌))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 ⦋0⦌)) ?_
    funext i
    fin_cases i
    · ext x : 3
      rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _
  · refine ((congrArg (· ≫ (C.obj (1 : ℕ)).map rowPlaceIso.inv.op)
      ((lift_fst _ _).trans (cellsMap_app_point C shiftTail))).trans ?_ :
      ((decalageLeg C).app pointLevel ≫ fst _ _) ≫ _ = _)
    refine key _ _ shiftPlace.inv
      ((cellIndexFunctor 1 2).map (X := (⦋0⦌, ⦋0⦌)) (Y := (⦋1⦌, ⦋0⦌))
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 ⦋0⦌)) ?_
    funext i
    fin_cases i
    · ext x : 3
      fin_cases x
      rfl
    · exact SimplexCategory.isTerminalZero.hom_ext _ _

/-- The unit and the object are the two marks. -/
theorem lift_unitLeg_pointEnds :
    (lift (SSet.const z) (SSet.const e) ≫ (unitLeg C).app pointLevel :
      Δ[0] ⟶ (cellsAt C (𝟭 _) ⊗ cellsAt C colLevels).obj pointLevel) ≫ pointEnds C =
      SSet.const (X := Δ[0]) (Y := discrete.obj (Fin 2 → levelPoint ((C.obj (1 : ℕ)).cells 1) 0))
        ![sourceMark C e, targetMark C z] ≫
        ((markLeg ((C.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌) := by
  have hid : ∀ s : levelPoint ((C.obj (1 : ℕ)).cells 1) 0,
      ((((C.obj (1 : ℕ)).cells 1) _⦋0⦌).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app (op ⦋0⦌) s =
        s := fun s ↦ by
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  refine vertexPower.hom_ext fun v : Fin 2 ↦ ?_
  have hr : ∀ (w : Fin 2) (s : levelPoint ((C.obj (1 : ℕ)).cells 1) 0),
      ![sourceMark C e, targetMark C z] w = s →
      (SSet.const (X := Δ[0]) (Y := discrete.obj (Fin 2 → levelPoint ((C.obj (1 : ℕ)).cells 1) 0))
        ![sourceMark C e, targetMark C z] ≫
        ((markLeg ((C.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
          vertexPower.π (op ⦋1⦌) _ w = SSet.const s := fun w s h ↦ by
    exact (congrArg (· ≫ vertexPower.π (op ⦋1⦌) _ w) (SSet.const_comp _ _)).trans
      ((SSet.const_comp _ _).trans (congrArg SSet.const
        ((hid _).trans ((discreteVertexMap_app_zero id _).trans h))))
  refine (Category.assoc _ _ _).trans ?_
  fin_cases v
  · refine Eq.trans ((congrArg (_ ≫ ·) (vertexPower.lift_π _ _)).trans ?_) (hr 0 _ rfl).symm
    refine ((congrArg (· ≫ snd _ _ ≫ _) (lift_map _ _ _ _)).trans ?_ :
      (lift (SSet.const z) (SSet.const e) ≫
        ((cellsMap C rowCollapse).app pointLevel ⊗ₘ (unitColumn C).app pointLevel)) ≫
        snd _ _ ≫ (C.obj (1 : ℕ)).map colPlace.inv.op = _)
    exact (lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).trans (SSet.const_comp _ _))
  · refine Eq.trans ((congrArg (_ ≫ ·) (vertexPower.lift_π _ _)).trans ?_) (hr 1 _ rfl).symm
    refine ((congrArg (· ≫ fst _ _ ≫ _) (lift_map _ _ _ _)).trans ?_ :
      (lift (SSet.const z) (SSet.const e) ≫
        ((cellsMap C rowCollapse).app pointLevel ⊗ₘ (unitColumn C).app pointLevel)) ≫
        fst _ _ ≫ (C.obj (1 : ℕ)).map rowPlaceIso.inv.op = _)
    exact (lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).trans (SSet.const_comp _ _))

/-- An edge with its two paths as a pinned edge. -/
def edgePins : edgesOver C z e ⟶
    ((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌ :=
  hoPullback.map (f' := ((vertexLeg ((C.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌))
    (g' := ((markLeg ((C.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌))
    ((C.obj (1 : ℕ)).map shiftPlace.inv.op)
    (SSet.const (X := Δ[0]) (Y := discrete.obj (Fin 2 → levelPoint ((C.obj (1 : ℕ)).cells 1) 0))
      ![sourceMark C e, targetMark C z])
    (pointEnds C) (decalageLeg_pointEnds C) (lift_unitLeg_pointEnds C z e)

/-- The pinned edge lies over the edge. -/
theorem edgePins_pinnedι :
    edgePins C z e ≫ ((pinnedι ((C.obj (1 : ℕ)).cells 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      hoPullback.fst _ _ ≫ (C.obj (1 : ℕ)).map shiftPlace.inv.op :=
  hoPullback.map_fst _ _ _ (decalageLeg_pointEnds C) (lift_unitLeg_pointEnds C z e)

/-- The edges over an object are a union of components of the pinned edges. -/
theorem isComponentInclusion_edgePins : IsComponentInclusion (edgePins C z e) :=
  (IsComponentInclusion.of_isIso ((C.obj (1 : ℕ)).map shiftPlace.inv.op)).hoPullback_map
    (Dualizable.isComponentInclusion_const_discrete _) (IsComponentInclusion.of_isIso (pointEnds C))
    (decalageLeg_pointEnds C) (lift_unitLeg_pointEnds C z e)

variable {C} {hC : IsSymmetricMonoidalComplete C} {a b : LabelBicat hC ((1 : ℕ) : SegalGamma)}

variable {z e} {f g h : a ⟶ b} {p q : (edgesOver C z e) _⦋0⦌}

/-- **Every invertible cell is that of a path of edges over the object.** -/
theorem exists_edgesOver_path (hp : (edgePins C z e).app (op ⦋0⦌) p = f.edge)
    (hq : (edgePins C z e).app (op ⦋0⦌) q = g.edge) (η : f ⟶ g) [IsIso η] :
    ∃ P : Δ[1] ⟶ edgesOver C z e, intervalVertex 0 ≫ P = SSet.const p ∧
      intervalVertex 1 ≫ P = SSet.const q ∧ IsPathCell η (P ≫ edgePins C z e) := by
  obtain ⟨P, hP₀, hP₁, hP⟩ := Boundary.exists_edgePath_of_isIso η
  have hi := isComponentInclusion_edgePins C z e
  have : SSet.KanComplex (((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hC _).isPinned.segal 1 |>.1 0
  have := hi.kanComplex
  obtain ⟨Q, hQ₀, hQ₁, hQ⟩ := exists_path_map_eq (isWeakEquivalence_id _) hi (x := p) (y := q) P
    (by rw [Category.id_comp, hp]; exact hP₀) (by rw [Category.id_comp, hq]; exact hP₁)
  rw [Category.id_comp] at hQ
  exact ⟨Q, hQ₀, hQ₁, hP.trans (congrArg (HoArrow.map _) hQ.symm)⟩

/-- **Paths of edges over the object with one cell are homotopic** relative to their ends. -/
theorem pathArrow_eq_of_isPathCell_edgePins {η : f ⟶ g} {P Q : Δ[1] ⟶ edgesOver C z e}
    (h₀ : intervalVertex 0 ≫ P = intervalVertex 0 ≫ Q)
    (h₁ : intervalVertex 1 ≫ P = intervalVertex 1 ≫ Q)
    (hP : IsPathCell η (P ≫ edgePins C z e)) (hQ : IsPathCell η (Q ≫ edgePins C z e)) :
    pathArrow P = pathArrow Q := by
  have hi := isComponentInclusion_edgePins C z e
  have : SSet.KanComplex (((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌) _⦋0⦌) :=
    (isMarked_label hC _).isPinned.segal 1 |>.1 0
  have := hi.kanComplex
  refine pathArrow_eq_of_map_eq (isWeakEquivalence_id _) hi h₀ h₁ ?_
  rw [Category.id_comp]
  exact hP.pathArrow_eq (by rw [← Category.assoc, h₀, Category.assoc])
    (by rw [← Category.assoc, h₁, Category.assoc]) hQ

/-- **Composite paths of edges over the object have composite cells.** -/
theorem comp_eq_of_isComposite_edgePins {η : f ⟶ g} {θ : g ⟶ h} {ω : f ⟶ h}
    {P Q R : Δ[1] ⟶ edgesOver C z e}
    (hc : HoArrow.IsComposite (pathArrow P) (pathArrow Q) (pathArrow R))
    (hP : IsPathCell η (P ≫ edgePins C z e)) (hQ : IsPathCell θ (Q ≫ edgePins C z e))
    (hR : IsPathCell ω (R ≫ edgePins C z e)) : η ≫ θ = ω := by
  have h' := (hc.map (constSpaceMap (edgePins C z e))).map
    (constMap ((pinned ((C.obj (1 : ℕ)).cells 1)) _⦋1⦌))
  rw [pathArrow_map, pathArrow_map, pathArrow_map, ← hP, ← hQ, ← hR] at h'
  exact (HoPoint.isComposite_arrow_iff _ _ _).1 h'

end FusionFieldTheory.Codiagonal
