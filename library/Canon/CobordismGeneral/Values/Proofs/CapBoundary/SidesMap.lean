import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SidesIndex

/-!
# Maps out of the boundary of the corner times the cube from a family empty at the ends

A family at the index of a cut edge times the cube whose faces at the ends do not see the label
gives a map out of the boundary of the corner times the cube: faces on top carry the family read
there, the others the same without its label.  An edge of such families gives homotopic
restrictions of maps.

## Main definitions

* `CobordismGeneral.Values.IsEmptyAtEnds`: the condition on a family.
* `CobordismGeneral.Values.cubeSides`, `cubeSidesAt`: the maps.

## Main results

* `CobordismGeneral.Values.cubeSidesAt_comp`: naturality in the diagram.
* `CobordismGeneral.Values.isHomotopic_precomp_cubeSidesAt`: edges give homotopies.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat
open CobordismLow.Local (face part insertParam)
open CobordismLow.Slices (pointVertex)
open CobordismGeneral.Generation (cubePairIndex cubeCornerBoundary)

noncomputable section

namespace CobordismGeneral.Values

variable {j : ℕ} {F F' : CobordismLow.Local.Diagram (j + 2)} {K : SSet.{0}}
  {d d' : CobordismLow.Local.Index (j + 2)}

/-- The faces at the ends do not see the label of the family. -/
def IsEmptyAtEnds (φ : K ⟶ F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))) : Prop :=
  ∀ (d : CobordismLow.Local.Index (j + 2))
    (z : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d), IsEndFace j (face z) →
      φ ≫ F.map (cubeClip j ≫ z) = φ ≫ F.map (cubeClip j ≫ unlabel _ ≫ z)

/-- Maps of diagrams keep the condition. -/
theorem IsEmptyAtEnds.postcomp {φ : K ⟶ F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))}
    (h : IsEmptyAtEnds φ) (η : F ⟶ F') : IsEmptyAtEnds (φ ≫ η.app _) := fun d z hz ↦ by
  rw [Category.assoc, ← η.naturality, reassoc_of% h d z hz, η.naturality, Category.assoc]

variable (φ : K ⟶ F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j)))

open Classical in
/-- The value on a face. -/
def cubeSidesValue (z : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d) : K ⟶ F.obj d :=
  if IsTopFace j (face z) then φ ≫ F.map (cubeClip j ≫ z)
  else φ ≫ F.map (cubeClip j ≫ unlabel _ ≫ z)

variable {φ} (hφ : IsEmptyAtEnds φ)

include hφ in
/-- The values of faces of faces. -/
theorem cubeSidesValue_comp {z : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d}
    (hz : face z ∈ cubeCornerBoundary j) (g : d ⟶ d') :
    cubeSidesValue φ (z ≫ g) = cubeSidesValue φ z ≫ F.map g := by
  unfold cubeSidesValue
  by_cases h : IsTopFace j (face z)
  · rw [if_pos h, if_pos (h.comp g), Category.assoc, ← F.map_comp, Category.assoc]
  by_cases h' : IsTopFace j (face (z ≫ g))
  · rw [if_neg h, if_pos h', Category.assoc, ← F.map_comp, Category.assoc, Category.assoc]
    by_cases hl : (0 : Fin 1) ∈ (face (z ≫ g)).2
    · exact hφ _ _ (isEndFace_of_not_isTopFace hz h g h' hl)
    · rw [unlabel_comp hl]
  · rw [if_neg h, if_neg h', Category.assoc, ← F.map_comp, Category.assoc, Category.assoc]

/-- **The map out of the boundary of the corner times the cube.** -/
def cubeSides : (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight K ⟶ F where
  app d :=
    { app := fun l ↦ ↾fun y ↦ (cubeSidesValue φ
        (y.1.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l y.2
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun y ↦
        NatTrans.naturality_apply (cubeSidesValue φ
          (y.1.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)) f y.2 }
  naturality _ _ g := SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (cubeSidesValue_comp hφ y.1.2 g) l) y.2

/-- The values over parameters read along a map of them. -/
theorem comp_cubeSidesValue {L : SSet.{0}} (t : L ⟶ K)
    (z : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d) :
    cubeSidesValue (t ≫ φ) z = t ≫ cubeSidesValue φ z := by
  unfold cubeSidesValue
  split <;> exact Category.assoc _ _ _

/-- Maps of diagrams take the values to those of the images. -/
theorem cubeSidesValue_comp_app (η : F ⟶ F')
    (z : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d) :
    cubeSidesValue φ z ≫ η.app d = cubeSidesValue (φ ≫ η.app _) z := by
  unfold cubeSidesValue
  split <;> rw [Category.assoc, η.naturality, Category.assoc]

/-- The map is natural in the diagram. -/
theorem cubeSides_comp (η : F ⟶ F') : cubeSides hφ ≫ η = cubeSides (hφ.postcomp η) := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  change (η.app d).app l ((cubeSidesValue φ
      (y.1.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l y.2) =
    (cubeSidesValue (φ ≫ η.app _)
      (y.1.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l y.2
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (cubeSidesValue_comp_app η
    (y.1.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)) l) y.2

section Vertices

variable {x : (F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))) _⦋0⦌}
  (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _))

/-- The map given by a vertex. -/
def cubeSidesAt : (part (cubeCornerBoundary j)).toDiagram ⟶ F :=
  insertParam _ (pointVertex (op ⦋0⦌)) ≫ cubeSides hx

/-- Its value on a face. -/
theorem cubeSidesAt_app {l : SimplexCategoryᵒᵖ}
    (z : ((part (cubeCornerBoundary j)).toDiagram.obj d).obj l) :
    ((cubeSidesAt hx).app d).app l z = (cubeSidesValue (SSet.const x)
      (z.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l (pointVertex l) :=
  congrArg ((cubeSidesValue (SSet.const x)
      (z.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l)
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

include hx in
/-- Maps of diagrams keep the condition at a vertex. -/
theorem isEmptyAtEnds_app (η : F ⟶ F') :
    IsEmptyAtEnds (SSet.const ((η.app _).app _ x) : (Δ[0] : SSet.{0}) ⟶ _) := by
  rw [← SSet.const_comp]
  exact hx.postcomp η

/-- **Maps of diagrams take these maps to those of the images.** -/
theorem cubeSidesAt_comp (η : F ⟶ F') :
    cubeSidesAt hx ≫ η = cubeSidesAt (isEmptyAtEnds_app hx η) := by
  rw [cubeSidesAt, cubeSidesAt, Category.assoc, cubeSides_comp]
  congr 2
  exact SSet.const_comp _ _

end Vertices

/-- The map at an end of an edge, read on the edge. -/
theorem cubeSidesAt_app_of_delta
    {σ : (F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))) _⦋1⦌} {i : Fin 2}
    {a : (F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))) _⦋0⦌}
    (ha : IsEmptyAtEnds (SSet.const a : (Δ[0] : SSet.{0}) ⟶ _)) (hia : (F.obj _).δ i σ = a)
    {l : SimplexCategoryᵒᵖ} (z : ((part (cubeCornerBoundary j)).toDiagram.obj d).obj l) :
    ((cubeSidesAt ha).app d).app l z = (cubeSidesValue (SSet.yonedaEquiv.symm σ)
      (z.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l
        ((SSet.stdSimplex.δ i).app l (pointVertex l)) := by
  have ea : SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm σ = SSet.const a :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, hia]
      exact (SSet.yonedaEquiv_const a).symm)
  have e : cubeSidesValue (SSet.const a : (Δ[0] : SSet.{0}) ⟶ _)
      (z.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d) =
      SSet.stdSimplex.δ i ≫ cubeSidesValue (SSet.yonedaEquiv.symm σ)
        (z.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d) := by
    rw [← ea]
    exact comp_cubeSidesValue _ _
  rw [cubeSidesAt_app ha z, e]
  rfl

/-- The parameters of a map along an edge, at an end. -/
theorem pointVertex_delta (i : Fin 2) (l : SimplexCategoryᵒᵖ) :
    (SSet.stdSimplex.δ i).app l (pointVertex l) =
      SSet.stdSimplex.objEquiv.symm (SimplexCategory.const l.unop ⦋1⦌ (i.rev)) :=
  SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun _ ↦ by fin_cases i <;> rfl)))

/-- **An edge of families empty at the ends gives homotopic restrictions.** -/
theorem isHomotopic_precomp_cubeSidesAt
    (σ : (F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))) _⦋1⦌)
    (hσ : IsEmptyAtEnds (SSet.yonedaEquiv.symm σ))
    {x x' : (F.obj (CobordismLow.Local.Index.mk 1 (cubeCutIndex j))) _⦋0⦌}
    (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _))
    (hx' : IsEmptyAtEnds (SSet.const x' : (Δ[0] : SSet.{0}) ⟶ _))
    (h₁ : (F.obj _).δ 1 σ = x) (h₀ : (F.obj _).δ 0 σ = x')
    (G : CobordismLow.Local.Diagram (j + 2)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (cubeSidesAt hx) G)
      (Canon.mapSpace.precomp (cubeSidesAt hx') G) := by
  refine .of_homotopy _
    (Canon.mapSpace.ι₀_precompHomotopy (H := cubeSides hσ) (fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ?_) G)
    (Canon.mapSpace.ι₁_precompHomotopy (H := cubeSides hσ) (fun d ↦ SSet.hom_ext fun l ↦
      ConcreteCategory.hom_ext _ _ fun z ↦ ?_) G)
  all_goals refine Eq.trans ?_ (cubeSidesAt_app_of_delta (σ := σ) (i := ?_) _ ?_ z).symm
  case refine_1.refine_2 => exact 1
  case refine_2.refine_2 => exact 0
  case refine_1.refine_3 => exact h₁
  case refine_2.refine_3 => exact h₀
  all_goals rw [pointVertex_delta]
  all_goals
    exact congrArg ((cubeSidesValue (SSet.yonedaEquiv.symm σ)
        (z.1 : CobordismLow.Local.Index.mk 1 (cubePairIndex j) ⟶ d)).app l)
      (SSet.stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))))

end CobordismGeneral.Values
