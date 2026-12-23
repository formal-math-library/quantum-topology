/-
The cut faces of a step read as triangles on legs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Slices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.UnitEnds

/-!
# The cut faces of a step

A face of a step with three values in the second direction, the outer two and one inner one,
avoids the intervals of the first direction, so it is a closed cell of dimension one: a triangle
in the second direction over the band of the step. Its outer vertices are empty, so they are unit
cells, and its middle vertex is joined by the path of the slice to the degeneracy of an object.
After any natural map out of the bordisms this is a triangle with paths to the legs given by the
unit cells and by that object.

## Main definitions

* `FusionFieldTheory.Handles.Tower.triangleFace`: the faces.

## Main results

* `FusionFieldTheory.Handles.Tower.exists_stepTriangle`: **the triangle of a cut.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The face of a step at three values of the second direction. -/
def triangleFace (d : ⦋2⦌ ⟶ ⦋3⦌) :
    loopIndex 1 ((consFunctor 1).obj (⦋2⦌, bandIndex)) ⟶ stepIndex := fun i =>
  match i with
  | 0 => 𝟙 ⦋1⦌
  | 1 => d
  | 2 => 𝟙 ⦋1⦌

/-- The degeneracy of the objects at a slice is that in the band. -/
theorem loopIndexMap_toZero :
    loopIndexMap 1 (toZero ((consFunctor 1).obj (⦋0⦌, bandIndex))) = sliceCollapse := by
  funext i
  fin_cases i
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  all_goals
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
    exact Subsingleton.elim (α := Fin 1) _ _

/-- The vertices of a cut face are the slices. -/
theorem loopIndexMap_comp_triangleFace (d : ⦋2⦌ ⟶ ⦋3⦌) (j : Fin 3) :
    loopIndexMap 1 ((consFunctor 1).map
      ((SimplexCategory.const ⦋0⦌ ⦋2⦌ j, 𝟙 bandIndex) :
        ((⦋0⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋2⦌, bandIndex))) ≫
      triangleFace d = sliceFace (d.toOrderHom j) := by
  funext i
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

section Cells

variable {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {d : ⦋2⦌ ⟶ ⦋3⦌}
  {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌}

/-- The vertices of the closed cell on a cut face are the closed cells on the slices. -/
theorem vertex_ofCell_triangleFace
    (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (triangleFace d).op).app (op ⦋0⦌) s)) (j : Fin 3)
    (hj : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋0⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (sliceFace (d.toOrderHom j)).op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F).curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app
        (op bandIndex)).app (op ⦋0⦌)
        (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht) =
      closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋0⦌, bandIndex)) _ hj := by
  refine (closedCells.map_ofCell 1 (n := 2) F ((consFunctor 1).map
    ((SimplexCategory.const ⦋0⦌ ⦋2⦌ j, 𝟙 bandIndex) :
      ((⦋0⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋2⦌, bandIndex)))
    _ ht).trans (closedCells.ofCell_congr 1 (n := 2) F _ _ _ ?_)
  rw [← loopIndexMap_comp_triangleFace d j, op_comp, Functor.map_comp]
  rfl

/-- The image of the closed cell on a cut face has as vertices the images of the slices. -/
theorem vertex_closedCellsMap_triangleFace {F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (α : F ⟶ F')
    (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (triangleFace d).op).app (op ⦋0⦌) s)) (j : Fin 3)
    (hj : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋0⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (sliceFace (d.toOrderHom j)).op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F').curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ j).op).app
        (op bandIndex)).app (op ⦋0⦌)
        (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋2⦌, bandIndex)))).app (op ⦋0⦌)
          (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht)) =
      ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋0⦌, bandIndex)))).app (op ⦋0⦌)
        (closedCells.ofCell 1 (n := 2) F _ _ hj) :=
  ((congrArg (fun f => f.app (op ⦋0⦌)
      (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht))
    ((closedCellsMap 1 α).naturality
      ((consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋2⦌ j, 𝟙 bandIndex) :
        ((⦋0⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋2⦌, bandIndex))).op)).symm).trans
    (congrArg
      (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋0⦌, bandIndex)))).app (op ⦋0⦌))
      (vertex_ofCell_triangleFace ht j hj))

/-- The image of the closed cell on a cell equal to the image of its unit cell comes from a unit
cell. -/
theorem exists_ofZero_eq {F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : F ⟶ F')
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 ((consFunctor 1).obj (⦋0⦌, bandIndex))))) _⦋0⦌}
    (h : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋0⦌, bandIndex)) p)
    (hp : p = ((F.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌)
      (closedCells.unitCell F _ p)) :
    ∃ v : (((onesCells 1 (n := 2) (F'.obj (0 : ℕ))).curry _⦋0⦌).obj (op bandIndex)) _⦋0⦌,
      (((curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌)).app (op bandIndex)).app
          (op ⦋0⦌) v =
        ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋0⦌, bandIndex)))).app (op ⦋0⦌)
          (closedCells.ofCell 1 (n := 2) F _ p h) := by
  let v₀ := (onesCells.ofCell 1 (n := 2) (F.obj (0 : ℕ))
    ((consFunctor 1).obj (⦋0⦌, bandIndex))).app (op ⦋0⦌)
      (closedCells.unitCell F (loopIndex 1 ((consFunctor 1).obj (⦋0⦌, bandIndex))) p)
  refine ⟨((onesCellsMap 1 (α.app (0 : ℕ))).app
    (op ((consFunctor 1).obj (⦋0⦌, bandIndex)))).app (op ⦋0⦌) v₀, ?_⟩
  refine (congrArg (fun f => (f.app (op ((consFunctor 1).obj (⦋0⦌, bandIndex)))).app (op ⦋0⦌) v₀)
    (closedCells.ofZero_comp_closedCellsMap 1 α)).symm.trans (congrArg
      (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋0⦌, bandIndex)))).app (op ⦋0⦌)) ?_)
  refine (closedCells.ofZero_app_app 1 (n := 2) F _ v₀).trans
    (closedCells.ofCell_congr 1 (n := 2) F _ _ _ ?_)
  refine Eq.trans (congrArg _ ?_) hp.symm
  exact congrArg (fun f => f.app (op ⦋0⦌) (closedCells.unitCell F _ p))
    (onesCells.ofCell_toCell 1 (n := 2) (F.obj (0 : ℕ)) _)

end Cells

variable {g : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- A cell of bordisms without points is the image of its unit cell. -/
theorem eq_unit_unitCell_of_eq_empty {L : Fin 3 → SimplexCategory}
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋0⦌)
    (hp : p.1.2 0 = ∅) :
    p = (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
      (SegalGamma.unitHom (1 : ℕ))).app (op L)).app (op ⦋0⦌)
        (closedCells.unitCell (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) L p) := by
  have hz : closedCells.unitCell (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) L p =
      StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 0 p.1.1 :=
    StableStrTuple.gamma_eq_empty _ p
  rw [hz]
  exact (StableStrTuple.eq_empty_of_eq_empty p hp).trans
    (StableStrTuple.empty_gamma 3 p.1.1 _).symm

variable {r : ℝ}

/-- The cut faces and the slices of a step avoid the intervals of the first direction, and the
outer slices are empty. -/
theorem faces_of_step {T : EuclideanSpace ℝ (Fin 3) → ℝ} {hr : 0 < r} (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} {hks : Monotone ks}
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    {hxs : Monotone ![-4, a, b, 4]}
    {e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E)}
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e)
    (d : ⦋2⦌ ⟶ ⦋3⦌) :
    AvoidsIntervals (k := 1) (m := 2) (K := (consFunctor 1).obj (⦋2⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (triangleFace d).op).app (op ⦋0⦌) s) ∧
      (∀ v : Fin 4, AvoidsIntervals (k := 1) (m := 2) (K := (consFunctor 1).obj (⦋0⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (sliceFace v).op).app (op ⦋0⦌) s)) ∧
      ∀ v : Fin 4, v = 0 ∨ v = 3 →
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (sliceFace v).op).app (op ⦋0⦌) s).1.2 0 = ∅ := by
  let A := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  -- the points of a face of the step
  have hpts : ∀ {L : Fin 3 → SimplexCategory} (φ : L ⟶ stepIndex) (y : TotalInf 3 0),
      y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 3)) E
        ((((A.obj (1 : ℕ)).map φ.op).app (op ⦋0⦌) s).1.2 0) →
      ∃ q : EuclideanSpace ℝ (Fin 3), y = Total.toInf (heightPoint T q) ∧
        (heightPoint T q).2 ∈ boxFamily (fun l => (s.1.1 l).reindex (φ l).toOrderHom) ∧
        |q 0| < 2 ∧ |q 1| < 2 := by
    rintro L φ _ ⟨w, ⟨hw, hb⟩, rfl⟩
    rw [hsG] at hw
    obtain ⟨q, u, rfl⟩ := hw
    exact ⟨q.1, rfl, hb, hregion q.1 ⟨q.2.1.le, q.2.2.le⟩⟩
  have havoid : AvoidsIntervals (k := 1) (m := 2)
      (((A.obj (1 : ℕ)).map (triangleFace d).op).app (op ⦋0⦌) s) := by
    intro y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    obtain ⟨q, rfl, -, -, hy'⟩ := hpts _ y hy
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy'
    change q 1 ≤ ((s.1.1 0).reindex (triangleFace d 0).toOrderHom).a j (ExtSimplex.vertex 0) ∨
      ((s.1.1 0).reindex (triangleFace d 0).toOrderHom).b j (ExtSimplex.vertex 0) ≤ q 1
    rw [hsI]
    fin_cases j
    · exact Or.inr (show -4 + r ≤ q 1 by linarith)
    · exact Or.inl (show q 1 ≤ 4 - r by linarith)
  have hslices : ∀ v : Fin 4, AvoidsIntervals (k := 1) (m := 2)
      (((A.obj (1 : ℕ)).map (sliceFace v).op).app (op ⦋0⦌) s) := by
    intro v y hy a ha j
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 ha)
    obtain ⟨q, rfl, -, -, hy'⟩ := hpts _ y hy
    obtain ⟨hy1, hy2⟩ := abs_lt.1 hy'
    change q 1 ≤ ((s.1.1 0).reindex (sliceFace v 0).toOrderHom).a j (ExtSimplex.vertex 0) ∨
      ((s.1.1 0).reindex (sliceFace v 0).toOrderHom).b j (ExtSimplex.vertex 0) ≤ q 1
    rw [hsI]
    fin_cases j
    · exact Or.inr (show -4 + r ≤ q 1 by linarith)
    · exact Or.inl (show q 1 ≤ 4 - r by linarith)
  have hempty : ∀ v : Fin 4, v = 0 ∨ v = 3 →
      (((A.obj (1 : ℕ)).map (sliceFace v).op).app (op ⦋0⦌) s).1.2 0 = ∅ := by
    intro v hv
    refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
    obtain ⟨q, -, hb, hx, -⟩ := hpts _ _ ⟨z, hz, rfl⟩
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have h := hb 1
    rw [hsI] at h
    rcases hv with rfl | rfl
    · exact absurd (show q 0 < -4 + r from h.2) (by linarith)
    · exact absurd (show 4 - r < q 0 from h.1) (by linarith)
  exact ⟨havoid, hslices, hempty⟩

/-- **The triangle of a cut.** For the graph `s` of a step, three values `d` of the second
direction, the outer two and an inner one, and a natural map `α` out of the bordisms: the cut
face is a closed cell, its outer vertices are images of unit cells and its middle vertex is
joined by a path to the object of the slice. -/
theorem exists_stepTriangle {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ A')
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {i : Fin g}
    (hslice : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      |(|q 0 - centre g i|) - halfWidth g| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hxs : Monotone ![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e)
    (d : ⦋2⦌ ⟶ ⦋3⦌) (hd₀ : d.toOrderHom 0 = 0) (hd₂ : d.toOrderHom 2 = 3)
    (hd₁ : d.toOrderHom 1 = 1 ∨ d.toOrderHom 1 = 2) :
    ∃ (o : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
        (op sliceObjIndex)) _⦋0⦌)
      (ho : closedCells.HasUnitFaces 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        (zeroIndex 2) o)
      (ht : closedCells.HasUnitFaces 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
        ((consFunctor 1).obj (⦋2⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (triangleFace d).op).app (op ⦋0⦌) s))
      (v w : (((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj (op bandIndex)) _⦋0⦌)
      (γ : Δ[1] ⟶ ((closedCells 1 (n := 2) A').curry _⦋0⦌).obj (op bandIndex)),
      o.1.1 = sliceIntervals
        (![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4] (d.toOrderHom 1))
        (ks 0) hr ∧
      o.1.2 0 = {w | ∃ q u, ∃ t τ : ℝ, T q.1 = ks 0 ∧ fderiv ℝ T q.1 u = 0 ∧
        (![q.1 1, q.1 0, t], ExtSimplex.vertex 0) ∈ boxFamily
          (sliceIntervals
            (![-4, centre g i - halfWidth g, centre g i + halfWidth g, 4] (d.toOrderHom 1))
            (ks 0) hr) ∧
        w = ((Total.toInf ((fun _ => q.1 2, ![q.1 1, q.1 0, t], ExtSimplex.vertex 0) :
            Total 1 3 0), (extendZero 1 fun _ => u 2, ![u 1, u 0, τ])),
        (⟨(e q).proj, (e q).basis.repr.symm (u + τ • ∇ T q.1)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 3)) E))} ∧
      (((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)).app (op bandIndex)).app
          (op ⦋0⦌) v =
        (((closedCells 1 (n := 2) A').curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).app
          (op bandIndex)).app (op ⦋0⦌)
          (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋2⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
            ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht)) ∧
      (((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)).app (op bandIndex)).app
          (op ⦋0⦌) w =
        (((closedCells 1 (n := 2) A').curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).app
          (op bandIndex)).app (op ⦋0⦌)
          (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋2⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
            ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht)) ∧
      intervalVertex 0 ≫ γ = SSet.const
        ((((closedCells 1 (n := 2) A').curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).app
          (op bandIndex)).app (op ⦋0⦌)
          (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋2⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
            ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht))) ∧
      intervalVertex 1 ≫ γ = SSet.const
        (((closedCells 1 (n := 2) A').map (toZero ((consFunctor 1).obj (⦋0⦌, bandIndex))).op).app
          (op ⦋0⦌) (((closedCellsMap 1 α).app (op (zeroIndex 2))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3)
              (zeroIndex 2) o ho))) := by
  let A := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  obtain ⟨o, σ, hoI, hoG, hσ₀, hσ₁, hoA, hσA⟩ := exists_slicePath hT hr hr1 hks hK hregion hslice
    hxs e hsI hsG _ hd₁
  obtain ⟨havoid, hslices, hempty⟩ := faces_of_step hr1 hregion hsI hsG d
  have ho := hasUnitFaces_of_avoids hoA
  have ht := hasUnitFaces_of_avoids havoid
  -- the path
  obtain ⟨γ, -, -, hγ₀, hγ₁⟩ := exists_closedPath_of_avoids hσA
    (hasUnitFaces_of_avoids (hslices (d.toOrderHom 1)))
    (q := ((A.obj (1 : ℕ)).map (loopIndexMap 1
      (toZero ((consFunctor 1).obj (⦋0⦌, bandIndex)))).op).app (op ⦋0⦌) o)
    (ho.map_loopIndexMap _)
    (by
      rw [SimplicialObject.δ, SimplexCategory.δ_one_eq_const]
      exact hσ₀)
    (by
      rw [SimplicialObject.δ, SimplexCategory.δ_zero_eq_const, loopIndexMap_toZero]
      exact hσ₁)
  have hvert := fun j : Fin 3 => vertex_closedCellsMap_triangleFace α ht j
    (hasUnitFaces_of_avoids (hslices (d.toOrderHom j)))
  obtain ⟨v, hv⟩ := exists_ofZero_eq α (hasUnitFaces_of_avoids (hslices (d.toOrderHom 0)))
    (eq_unit_unitCell_of_eq_empty _ (hempty _ (Or.inl hd₀)))
  obtain ⟨w, hw⟩ := exists_ofZero_eq α (hasUnitFaces_of_avoids (hslices (d.toOrderHom 2)))
    (eq_unit_unitCell_of_eq_empty _ (hempty _ (Or.inr hd₂)))
  refine ⟨o, ho, ht, v, w,
    γ ≫ (closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋0⦌, bandIndex))), hoI, hoG,
    hv.trans (hvert 0).symm, hw.trans (hvert 2).symm,
    ?_, ?_⟩
  · refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hγ₀).trans (SSet.const_comp _ _))).trans ?_
    exact congrArg SSet.const (hvert 1).symm
  · refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hγ₁).trans (SSet.const_comp _ _))).trans ?_
    refine congrArg SSet.const ?_
    refine (congrArg _ (closedCells.map_ofCell 1 (n := 2) A
      (toZero ((consFunctor 1).obj (⦋0⦌, bandIndex))) o ho).symm).trans ?_
    exact congrArg (fun f => f.app (op ⦋0⦌) (closedCells.ofCell 1 (n := 2) A _ o ho))
      ((closedCellsMap 1 α).naturality (toZero ((consFunctor 1).obj (⦋0⦌, bandIndex))).op)

end FusionFieldTheory.Handles.Tower
