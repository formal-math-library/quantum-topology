/-
A step as one simplex of four vertices in the second direction.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.CutCell

/-!
# The row of a step

A step avoids the intervals of the first direction, so its image under a natural map out of the
bordisms is one closed cell over four vertices of the second direction. Its faces are the
triangles and the parts of the step, and its two outer vertices are empty, so they come from the
unit part.

## Main definitions

* `FusionFieldTheory.Handles.Tower.rowCell`: the image of the closed cell on the whole step.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_stepRow`: **the row of a step.**
-/

open Bundle Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- A step as the face at all four values of the second direction. -/
def rowFace : loopIndex 1 ((consFunctor 1).obj (⦋3⦌, bandIndex)) ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => 𝟙 ⦋3⦌
  | 2 => 𝟙 ⦋1⦌

/-- The faces with three values of a step are those of the whole step. -/
theorem loopIndexMap_comp_rowFace_triangle (d : ⦋2⦌ ⟶ ⦋3⦌) :
    loopIndexMap 1 ((consFunctor 1).map ((d, 𝟙 bandIndex) :
        ((⦋2⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, bandIndex))) ≫
      rowFace = triangleFace d := by
  funext i
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The parts of a step are faces of the whole step. -/
theorem loopIndexMap_comp_rowFace_part (φ : ⦋1⦌ ⟶ ⦋3⦌) :
    loopIndexMap 1 ((consFunctor 1).map ((φ, 𝟙 bandIndex) :
        ((⦋1⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, bandIndex))) ≫
      rowFace = partFace φ := by
  funext i
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The slices of a step are the vertices of the whole step. -/
theorem loopIndexMap_comp_rowFace_slice (v : Fin 4) :
    loopIndexMap 1 ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋3⦌ v, 𝟙 bandIndex) :
        ((⦋0⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, bandIndex))) ≫
      rowFace = sliceFace v := by
  funext i
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

section Cells

variable {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : F ⟶ F')
  {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}

/-- The image of the closed cell on a whole step. -/
def rowCell (h : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋3⦌, bandIndex))
      (((F.obj (1 : ℕ)).map rowFace.op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F').curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌ :=
  ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋3⦌, bandIndex)))).app (op ⦋0⦌)
    (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋3⦌, bandIndex)) _ h)

/-- The faces of the image of the closed cell on a whole step are the images of the closed cells
on the faces of the step. -/
theorem map_rowCell
    (h : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋3⦌, bandIndex))
      (((F.obj (1 : ℕ)).map rowFace.op).app (op ⦋0⦌) s))
    {m : SimplexCategory} (d : m ⟶ ⦋3⦌)
    {χ : loopIndex 1 ((consFunctor 1).obj (m, bandIndex)) ⟶ stepIndex}
    (hχ : loopIndexMap 1 ((consFunctor 1).map ((d, 𝟙 bandIndex) :
        ((m, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, bandIndex))) ≫
      rowFace = χ)
    (he : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (m, bandIndex))
      (((F.obj (1 : ℕ)).map χ.op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F').curry.map d.op).app (op bandIndex)).app (op ⦋0⦌)
        (rowCell α h) =
      ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (m, bandIndex)))).app (op ⦋0⦌)
        (closedCells.ofCell 1 (n := 2) F _ _ he) := by
  subst hχ
  refine ((congrArg (fun f => f.app (op ⦋0⦌)
      (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋3⦌, bandIndex)) _ h))
    ((closedCellsMap 1 α).naturality ((consFunctor 1).map ((d, 𝟙 bandIndex) :
      ((m, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋3⦌, bandIndex))).op)).symm).trans (congrArg
      (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (m, bandIndex)))).app (op ⦋0⦌)) ?_)
  refine (closedCells.map_ofCell 1 (n := 2) F ((consFunctor 1).map ((d, 𝟙 bandIndex) :
      ((m, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋3⦌, bandIndex)))
    _ h).trans (closedCells.ofCell_congr 1 (n := 2) F _ _ _ ?_)
  rw [op_comp, Functor.map_comp]
  rfl

end Cells

variable {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]
  {r : ℝ}

/-- **The row of a step.** The image of a whole step under a natural map out of the bordisms is a
closed cell over four vertices. Its faces with three vertices are the triangles, those with two
are the parts, and its two outer vertices come from the unit part. -/
theorem exists_stepRow {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ A')
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {hr : 0 < r} (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} {hks : Monotone ks}
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    {hxs : Monotone ![-4, a, b, 4]}
    {e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E)}
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e) :
    ∃ (R : (((closedCells 1 (n := 2) A').curry _⦋3⦌).obj (op bandIndex)) _⦋0⦌)
      (h : closedCells.HasUnitFaces 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 1).obj (⦋3⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map rowFace.op).app
          (op ⦋0⦌) s)),
      R = rowCell α h ∧
      (∀ (d : ⦋2⦌ ⟶ ⦋3⦌) (ht : closedCells.HasUnitFaces 1 (n := 2)
          (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) ((consFunctor 1).obj (⦋2⦌, bandIndex))
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (triangleFace d).op).app (op ⦋0⦌) s)),
        (((closedCells 1 (n := 2) A').curry.map d.op).app (op bandIndex)).app (op ⦋0⦌) R =
          triangleCell α ht) ∧
      (∀ φ : ⦋1⦌ ⟶ ⦋3⦌, ∃ he : closedCells.HasUnitFaces 1 (n := 2)
          (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) ((consFunctor 1).obj (⦋1⦌, bandIndex))
          ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
            (partFace φ).op).app (op ⦋0⦌) s),
        (((closedCells 1 (n := 2) A').curry.map φ.op).app (op bandIndex)).app (op ⦋0⦌) R =
          ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
              ((consFunctor 1).obj (⦋1⦌, bandIndex)) _ he)) ∧
      ∀ v : Fin 4, v = 0 ∨ v = 3 →
        ∃ z : (((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj (op bandIndex)) _⦋0⦌,
          (((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)).app (op bandIndex)).app
              (op ⦋0⦌) z =
            (((closedCells 1 (n := 2) A').curry.map (SimplexCategory.const ⦋0⦌ ⦋3⦌ v).op).app
              (op bandIndex)).app (op ⦋0⦌) R := by
  let A := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  have havoid : AvoidsIntervals (k := 1) (m := 2)
      (((A.obj (1 : ℕ)).map rowFace.op).app (op ⦋0⦌) s) := by
    rintro _ ⟨w, ⟨hw, -⟩, rfl⟩ i hi j
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    rw [hsG] at hw
    obtain ⟨q, u, rfl⟩ := hw
    obtain ⟨h1, h2⟩ := abs_lt.1 (hregion q.1 ⟨q.2.1.le, q.2.2.le⟩).2
    change q.1 1 ≤ ((s.1.1 0).reindex (rowFace 0).toOrderHom).a j (ExtSimplex.vertex 0) ∨
      ((s.1.1 0).reindex (rowFace 0).toOrderHom).b j (ExtSimplex.vertex 0) ≤ q.1 1
    rw [hsI]
    fin_cases j
    · exact Or.inr (show -4 + r ≤ q.1 1 by linarith)
    · exact Or.inl (show q.1 1 ≤ 4 - r by linarith)
  have h := hasUnitFaces_of_avoids havoid
  refine ⟨_, h, rfl, fun d ht => map_rowCell α h d (loopIndexMap_comp_rowFace_triangle d) ht,
    fun φ => ?_, fun v hv => ?_⟩
  · have he : closedCells.HasUnitFaces 1 (n := 2) A ((consFunctor 1).obj (⦋1⦌, bandIndex))
        (((A.obj (1 : ℕ)).map (partFace φ).op).app (op ⦋0⦌) s) := by
      rw [← loopIndexMap_comp_rowFace_part, op_comp, Functor.map_comp]
      exact h.map_loopIndexMap _
    exact ⟨he, map_rowCell α h φ (loopIndexMap_comp_rowFace_part φ) he⟩
  · obtain ⟨-, hslices, hempty⟩ := faces_of_step hr1 hregion hsI hsG (SimplexCategory.δ 0)
    obtain ⟨z, hz⟩ := exists_ofZero_eq α (hasUnitFaces_of_avoids (hslices v))
      (eq_unit_unitCell_of_eq_empty _ (hempty v hv))
    exact ⟨z, hz.trans (map_rowCell α h _ (loopIndexMap_comp_rowFace_slice v)
      (hasUnitFaces_of_avoids (hslices v))).symm⟩

end FusionFieldTheory.Handles.Tower
