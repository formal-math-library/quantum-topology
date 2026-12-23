import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Ends

/-!
# Maps out of the boundary of the corner into a class of bordisms with fields

In any class of bordisms with fields a bordism at the index of the collar which avoids the ends
gives a map out of the boundary of the corner times the cube. An edge of them, or a path of
parameters of families of patches in the class, gives homotopic restrictions.

## Main definitions

* `CobordismProgram.Walls.classSides`: the map given by such a bordism.
* `CobordismProgram.Walls.patchVertex`: families of patches with a field, in a class.

## Main results

* `CobordismProgram.Walls.isHomotopic_precomp_classSides`: edges give homotopies.
* `CobordismProgram.Walls.isHomotopic_precomp_patchVertex`: so do paths of parameters.
-/

open CategoryTheory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Patches MovingGrid Local.Index Local.Diagram Local.Sub)
open CobordismLow.Local (part)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral.Generation (cubeCornerBoundary)
open CobordismGeneral.Values
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n m : ℕ} {D : FieldType (n + 1 + 1)} {Q : Local.Sub (fieldBord D)}

/-- **In any class, bordisms avoiding the ends are empty at the ends.** -/
theorem isEmptyAtEnds_of_avoidsEnds_sub (τ : (Q.toDiagram.obj (collarIndex n)) _⦋m⦌)
    (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure D) 1 (collarLen n) ⦋m⦌)) :
    IsEmptyAtEnds (SSet.yonedaEquiv.symm ((Q.toDiagram.map (cutBack n)).app _ τ)) :=
    fun d z hz ↦ by
  rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
  refine congrArg SSet.yonedaEquiv.symm ?_
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← Functor.map_comp,
    ← Functor.map_comp]
  refine Subtype.ext (CobordismLow.Slices.eq_of_forall_notMem_total ?_
    (notMem_map_of_avoidsEnds hτ z hz (cubeClip n ≫ z) rfl)
    (notMem_map_of_avoidsEnds hτ z hz (cubeClip n ≫ unlabel _ ≫ z) rfl))
  change (StructuredFamily.family (((fieldBord D).map
      (cutBack n ≫ cubeClip n ≫ z)).app (op ⦋m⦌) τ.1)).intervals =
    (StructuredFamily.family (((fieldBord D).map
      (cutBack n ≫ cubeClip n ≫ unlabel _ ≫ z)).app (op ⦋m⦌) τ.1)).intervals
  rw [CobordismLow.Opens.fieldBord_map_apply, CobordismLow.Opens.fieldBord_map_apply]
  rfl

variable {τ : (Q.toDiagram.obj (collarIndex n)) _⦋0⦌}
  (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure D) 1 (collarLen n) ⦋0⦌))

include hτ in
/-- A bordism avoiding the ends at a vertex is empty at the ends. -/
theorem isEmptyAtEnds_cutBack_sub :
    IsEmptyAtEnds (F := Q.toDiagram) (SSet.const ((Q.toDiagram.map (cutBack n)).app _ τ) :
      (Δ[0] : SSet.{0}) ⟶ _) := by
  rw [show (SSet.const ((Q.toDiagram.map (cutBack n)).app _ τ) : (Δ[0] : SSet.{0}) ⟶ _) = _ from
    SSet.yonedaEquiv.injective
      ((SSet.yonedaEquiv_const _).trans (Equiv.apply_symm_apply _ _).symm)]
  exact isEmptyAtEnds_of_avoidsEnds_sub τ hτ

/-- **The map out of the boundary of the corner given by a bordism in a class.** -/
abbrev classSides : (part (cubeCornerBoundary n)).toDiagram ⟶ Q.toDiagram :=
  cubeSidesAt (isEmptyAtEnds_cutBack_sub hτ)

/-- **An edge of bordisms of a class avoiding the ends gives homotopic restrictions.** -/
theorem isHomotopic_precomp_classSides {τ' : (Q.toDiagram.obj (collarIndex n)) _⦋0⦌}
    (hτ' : AvoidsEnds (τ'.1 : StructuredFamily (fieldStructure D) 1 (collarLen n) ⦋0⦌))
    (E : (Q.toDiagram.obj (collarIndex n)) _⦋1⦌)
    (hE : AvoidsEnds (E.1 : StructuredFamily (fieldStructure D) 1 (collarLen n) ⦋1⦌))
    (h₁ : (Q.toDiagram.obj (collarIndex n)).δ 1 E = τ)
    (h₀ : (Q.toDiagram.obj (collarIndex n)).δ 0 E = τ') (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (classSides hτ) G)
      (Canon.mapSpace.precomp (classSides hτ') G) :=
  isHomotopic_precomp_cubeSidesAt (F := Q.toDiagram)
    ((Q.toDiagram.map (cutBack n)).app _ E) (isEmptyAtEnds_of_avoidsEnds_sub E hE)
    (isEmptyAtEnds_cutBack_sub hτ) (isEmptyAtEnds_cutBack_sub hτ') (δ_app_eq _ 1 h₁)
    (δ_app_eq _ 0 h₀) G

section Patches

variable {P : Type} [TopologicalSpace P] [T2Space P] {A : Patches P (n + 1 + 1) 1}
  {B : MovingGrid P (collarLen n)} {hA : A.IsPlaced B}
  {v : Fin A.num → (Fin (n + 1 + 1) → ℝ) × P → D.Value} {hv : ∀ i, ContinuousOn (v i) (A.dom i)}
  {hv' : ∀ i, ∀ q ∈ A.dom i, D.IsAdmissible ((LinearMap.range (A.deriv i q).toLinearMap).map
    (inclLinear (n + 1 + 1) A.coords).toLinearMap) (v i q)}

/-- Families of patches with a field, as bordisms of a class holding them. -/
def patchVertex
    (hQ : ∀ (a : SimplexCategory) (g : C(Canon.TopologicalSimplex a.len, P)),
      Q.Mem (d := collarIndex n) (l := op a) (patchField hA hv hv' g))
    {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P)) :
    (Q.toDiagram.obj (collarIndex n)).obj L :=
  ⟨patchField hA hv hv' g, hQ _ g⟩

variable (hQ : ∀ (a : SimplexCategory) (g : C(Canon.TopologicalSimplex a.len, P)),
  Q.Mem (d := collarIndex n) (l := op a) (patchField hA hv hv' g))

/-- The faces of these families. -/
theorem map_patchVertex {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
    (g : C(Canon.TopologicalSimplex L.unop.len, P)) :
    (Q.toDiagram.obj (collarIndex n)).map f (patchVertex hQ g) =
      patchVertex hQ (g.comp (Canon.TopologicalSimplex.map f.unop)) :=
  Subtype.ext (patchField_comp_map hA hv hv' g f.unop).symm

variable (hT : ∀ (a : SimplexCategory) (g : C(Canon.TopologicalSimplex a.len, P)),
  AvoidsEnds (patchField hA hv hv' g : StructuredFamily (fieldStructure D) 1 (collarLen n) a))

/-- **A path of parameters gives homotopic restrictions.** -/
theorem isHomotopic_precomp_patchVertex (c : C(I, P)) (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic
      (Canon.mapSpace.precomp (classSides
        (τ := patchVertex hQ (L := op ⦋0⦌) (ContinuousMap.const _ (c 0))) (hT _ _)) G)
      (Canon.mapSpace.precomp (classSides
        (τ := patchVertex hQ (L := op ⦋0⦌) (ContinuousMap.const _ (c 1))) (hT _ _)) G) := by
  refine isHomotopic_precomp_classSides _ _ (patchVertex hQ (L := op ⦋1⦌) (c.comp share))
    (hT _ _) ?_ ?_ G
  · refine (map_patchVertex hQ (SimplexCategory.δ 1).op _).trans
      (congrArg (patchVertex hQ (L := op ⦋0⦌)) ?_)
    change (c.comp share).comp _ = _
    rw [ContinuousMap.comp_assoc]
    erw [share_comp_map_zero]
    rfl
  · refine (map_patchVertex hQ (SimplexCategory.δ 0).op _).trans
      (congrArg (patchVertex hQ (L := op ⦋0⦌)) ?_)
    change (c.comp share).comp _ = _
    rw [ContinuousMap.comp_assoc]
    erw [share_comp_map_one]
    rfl

end Patches

end CobordismProgram.Walls
