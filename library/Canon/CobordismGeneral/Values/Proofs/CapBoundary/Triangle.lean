import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Slices.Proofs.RegularLabels
import Canon.CobordismGeneral.Sites.Proofs.Patches.Moved
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.TriangleModel

/-!
# The top of the corner of a pair and the collar of a minimum

Models with the data of the top triangle of the corner of a pair of births of upper index one are
compared, among the bordisms without critical points of the last time, with the first stage of
the collar of the standard minimum with labels zero: the moving model reaches the parabola, and
then both are moved to the standard positions of their points, where they agree.

## Main definitions

* `CobordismGeneral.Values.collarZero`: the collar with labels zero.
* `CobordismGeneral.Values.levelVertex`: families over one interval of the last time, as bordisms
  without critical points.

## Main results

* `CobordismGeneral.Values.collarZero_eq`: the collar with its field, labelled by zero.
* `CobordismGeneral.Values.movedTriangle_one`, `movedCollar_zero`: the ends of the two moves.
-/

open CategoryTheory Simplicial Opposite Set Function Canon Canon.Bordism HigherCat
open CobordismLow (Patches MovingGrid)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Generation (Coord FramingSpace timedRows modelForm foldProfile framingLabel
  standardFrame IsProfileModel profilePatches filtration)
open CobordismGeneral.Sites (moved labelled isPlaced_moved)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

variable (n) in
/-- The index of the collar. -/
abbrev collarIndex : CobordismLow.Local.Index (n + 1 + 1) :=
  CobordismLow.Local.Index.mk 1 fun i ↦ SimplexCategory.mk (collarLen n i)

variable {P : Type} [TopologicalSpace P] [T2Space P] {A : Patches P (n + 1 + 1) 1}
  {D : MovingGrid P (collarLen n)} (hA : A.IsPlaced D)
  {tag : Fin A.num → Coord (n + 1 + 1) × P → Fin (n + 1 + 1) → Coord (n + 1 + 1)}
  (ha : ∀ i, ContinuousOn (tag i) (A.dom i))

/-- Labelled families over one interval of the last time have no critical data. -/
theorem mem_filtration_zero_labelled {a : SimplexCategory}
    (g : C(Canon.TopologicalSimplex a.len, P)) :
    (filtration (n + 1) 0).Mem (d := collarIndex n) (l := op a) (labelled hA ha g) :=
  (hasCriticalPointsIn_iff_isRegular _ fun J ↦ CriticalData.not_isInFiltration_zero J).2
    (isRegular_of_level hA collarLen_levelDir g)

/-- A labelled family over one interval of the last time, as a bordism without critical points. -/
def levelVertex {L : SimplexCategoryᵒᵖ} (g : C(Canon.TopologicalSimplex L.unop.len, P)) :
    ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).obj L :=
  ⟨labelled hA ha g, mem_filtration_zero_labelled hA ha g⟩

/-- The faces of these families. -/
theorem map_levelVertex (i : Fin 2) (g : C(Canon.TopologicalSimplex 1, P)) :
    ((filtration (n + 1) 0).toDiagram.obj (collarIndex n)).map (SimplexCategory.δ i).op
        (levelVertex hA ha (L := op ⦋1⦌) g) =
      levelVertex hA ha (L := op ⦋0⦌)
        (g.comp (Canon.TopologicalSimplex.map (SimplexCategory.δ i))) :=
  Subtype.ext (Sites.labelled_comp_map hA ha g (SimplexCategory.δ i)).symm

/-- The label zero. -/
abbrev zeroTag {Q : Type*} (num : ℕ) (_ : Fin num) (_ : Q) :
    Fin (n + 1 + 1) → Coord (n + 1 + 1) :=
  0

/-- **The moving collar with labels zero.** -/
def collarZero {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1 (collarLen n) a :=
  labelled (isPlaced_collar n) (tag := zeroTag _) (fun _ ↦ continuousOn_const) g

/-- It is the collar with its field, labelled by zero. -/
theorem collarZero_eq {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, I)) :
    collarZero (n := n) g = (((Slices.zeroLabels (n + 1 + 1)).app (collarIndex n)).app (op a)
      (collarField g) : StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1
        (collarLen n) a) := by
  refine (Sites.eq_labelled (isPlaced_collar n) (tag := zeroTag _)
    (fun _ ↦ continuousOn_const) g rfl (fun _ ↦ rfl) fun i u p hu he ↦ ?_).symm
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine Prod.ext ?_ rfl
  change value (collarField g) ⟨p.1, p.2⟩ = collarFrame (u, g p.1.2)
  exact value_patchField (isPlaced_collar n) _ _ g ⟨p.1, p.2⟩ hu he

variable (γ : C(I, FramingSpace 1 (n + 1 + 1)))

/-- The moving model, moved to standard positions. -/
abbrev movedTriangle : Patches (I × I) (n + 1 + 1) 1 :=
  moved (profilePatches (timedRows γ) (foldProfile n CobordismLow.Slices.triangleProfile)
      (modelForm γ 0) (triangleCubeGrid n) (standardFrame (n + 1) I) (some (0 : Fin 1)))
    fun _ _ j ↦ Pi.single j 1

/-- The collar, moved to standard positions. -/
abbrev movedCollar (n : ℕ) : Patches (I × I) (n + 1 + 1) 1 :=
  moved (collarPatches n) fun i q ↦ (collarPatches n).frame i (q.1, q.2.1)

/-- The moved model is placed. -/
theorem isPlaced_movedTriangle : (movedTriangle γ).IsPlaced
    ((triangleCubeGrid n).comap ⟨Prod.fst, continuous_fst⟩) :=
  isPlaced_moved (isProfileModel_triangle γ).isPlaced (fun _ ↦ continuousOn_const)
    fun {i q} hq ↦ (isProfileModel_triangle γ).isPlaced.frame_indep (i := i)
      (q := (q.1, q.2.1)) hq

/-- The moved collar is placed. -/
theorem isPlaced_movedCollar (n : ℕ) : (movedCollar n).IsPlaced
    ((collarGrid n).comap ⟨Prod.fst, continuous_fst⟩) :=
  isPlaced_moved (isPlaced_collar n)
    (fun i ↦ ((isPlaced_collar n).continuousOn_frame i).comp
      (f := fun q : Coord (n + 1 + 1) × I × I ↦ (q.1, q.2.1)) (by fun_prop) fun _ hq ↦ hq)
    fun {i q} hq ↦ (isPlaced_collar n).frame_indep (i := i) (q := (q.1, q.2.1)) hq

/-- The labels of the moved model. -/
theorem continuousOn_movedLabel (i : Fin (movedTriangle γ).num) :
    ContinuousOn (fun q : Coord (n + 1 + 1) × I × I ↦ triangleLabel γ (q.1, q.2.1))
      ((movedTriangle γ).dom i) :=
  ((triangleLabel γ).continuous.comp (by fun_prop)).continuousOn

/-- At standard positions the end of the path and the first stage of the collar agree. -/
theorem movedTriangle_one (hγ : γ 1 = cutFraming n) :
    labelled (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ) (a := ⦋0⦌)
        (ContinuousMap.const _ ((1 : I), (1 : I))) =
      labelled (isPlaced_movedCollar n) (tag := zeroTag _) (fun _ ↦ continuousOn_const) (a := ⦋0⦌)
        (ContinuousMap.const _ ((0 : I), (1 : I))) := by
  have hgrid := triangleCubeGrid_one (n := n)
  have hI : ((triangleCubeGrid n).comap ⟨Prod.fst, continuous_fst⟩).grid
      (ContinuousMap.const (Canon.TopologicalSimplex 0) ((1 : I), (1 : I))) =
      ((collarGrid n).comap ⟨Prod.fst, continuous_fst⟩).grid
        (ContinuousMap.const (Canon.TopologicalSimplex 0) ((0 : I), (1 : I))) :=
    funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun _ ↦ (hgrid r j).1)
      (funext fun j ↦ funext fun _ ↦ (hgrid r j).2)
  refine Sites.labelled_congr_point (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ) _
    (isPlaced_movedCollar n) (fun _ ↦ continuousOn_const) _ (Equiv.refl (Fin 1))
    (fun i ↦ Subsingleton.elim (α := Fin 1) _ _) (fun i u _ ↦ ?_) hI (fun i u _ _ ↦ ?_)
    (fun i u _ _ ↦ ?_) fun i u _ _ ↦ ?_
  · change collarTimes (u, (0 : I)) ∈ (collarGrid n).span 0 ↔
      Generation.profileTimes (timedRows γ) (foldProfile n CobordismLow.Slices.triangleProfile)
        (modelForm γ 0) (u, (1 : I)) ∈ (triangleCubeGrid n).span 1
    rw [profileTimes_triangle_one γ hγ]
    exact forall_congr' fun r ↦
      Iff.of_eq (congrArg₂ (fun x y ↦ collarTimes (u, (0 : I)) r ∈ Ioo x y) (hgrid r 0).1.symm
        (hgrid r _).2.symm)
  · refine ((Sites.point_moved_one (collarPatches n) _ _ u 0).trans ?_).trans
      (Sites.point_moved_one (profilePatches (timedRows γ)
        (foldProfile n CobordismLow.Slices.triangleProfile) (modelForm γ 0) (triangleCubeGrid n)
        (standardFrame (n + 1) I) (some (0 : Fin 1))) (fun _ _ j ↦ Pi.single j 1) i u 1).symm
    exact Prod.ext rfl (profileTimes_triangle_one γ hγ u).symm
  · change collarTurn ((0 : I) : ℝ) = fun j ↦ Pi.single j 1
    funext j
    simp only [collarTurn, Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, zero_add]
    split_ifs with h₁ h₂ <;> simp [*]
  · change (0 : Fin (n + 1 + 1) → Coord (n + 1 + 1)) = (1 - ((1 : I) : ℝ)) • _
    rw [Set.Icc.coe_one, sub_self, zero_smul]

/-- The moved model starts at the moving model. -/
theorem movedTriangle_zero (u : I) :
    labelled (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ) (a := ⦋0⦌)
        (ContinuousMap.const _ (u, (0 : I))) =
      triangleMember γ (a := ⦋0⦌) (ContinuousMap.const _ u) :=
  Sites.labelled_moved_zero (isPlaced_movedTriangle γ) (continuousOn_movedLabel γ)
    (ContinuousMap.const _ u) (isProfileModel_triangle γ).isPlaced
    (fun _ ↦ (triangleLabel γ).continuous.continuousOn) (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl

/-- The moved collar starts at the collar. -/
theorem movedCollar_zero :
    labelled (isPlaced_movedCollar n) (tag := zeroTag _) (fun _ ↦ continuousOn_const) (a := ⦋0⦌)
        (ContinuousMap.const _ ((0 : I), (0 : I))) =
      collarZero (a := ⦋0⦌) (ContinuousMap.const _ 0) :=
  Sites.labelled_moved_zero (isPlaced_movedCollar n) (fun _ ↦ continuousOn_const)
    (ContinuousMap.const _ 0) (isPlaced_collar n) (fun _ ↦ continuousOn_const)
    (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl

end CobordismGeneral.Values
