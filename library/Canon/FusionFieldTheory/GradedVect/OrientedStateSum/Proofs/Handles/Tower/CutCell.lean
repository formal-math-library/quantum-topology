/-
A step cut at both ends of a slab, as two triangles with outer sides joined to degenerate arrows.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LongSide
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.OuterParts
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.Triangles
import Canon.Lemmas.FusionFieldTheory.ClosedCells.FamilyMap

/-!
# The triangles of a step

The faces of a step at the values `(0, 1, 3)` and `(1, 2, 3)` of the second direction are
triangles of closed cells with a common side. When the height has no critical point outside the
slab, the two outer sides are joined by paths of closed cells to degenerate ones, and the empty
ends of these paths come from the unit part. So a step gives the triangles and paths from which
two cut cells with one common side are made.

## Main definitions

* `FusionFieldTheory.Handles.Tower.triangleCell`: the image of the closed cell on a cut face.

## Main results

* `FusionFieldTheory.Handles.Tower.δ_triangleCell`: the sides of a triangle.
* `FusionFieldTheory.Handles.Tower.exists_stepCut`: **the two triangles of a step.**
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped ContDiff Topology Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

section Cells

variable {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : F ⟶ F')

/-- The image of the closed cell on a cut face of a step. -/
def triangleCell {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌} {d : ⦋2⦌ ⟶ ⦋3⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (triangleFace d).op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F').curry _⦋2⦌).obj (op bandIndex)) _⦋0⦌ :=
  ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋2⦌, bandIndex)))).app (op ⦋0⦌)
    (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht)

/-- The sides of a cut face are the parts of the step between two values. -/
theorem loopIndexMap_comp_triangleFace_side (d : ⦋2⦌ ⟶ ⦋3⦌) (φ : ⦋1⦌ ⟶ ⦋2⦌) :
    loopIndexMap 1 ((consFunctor 1).map ((φ, 𝟙 bandIndex) :
        ((⦋1⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋2⦌, bandIndex))) ≫
      triangleFace d = partFace (φ ≫ d) := by
  funext i
  fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))

/-- The sides of the image of the closed cell on a cut face are the images of the closed cells on
its parts. -/
theorem δ_triangleCell {s : ((F.obj (1 : ℕ)).obj (op stepIndex)) _⦋0⦌} {d : ⦋2⦌ ⟶ ⦋3⦌}
    (ht : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (triangleFace d).op).app (op ⦋0⦌) s)) (i : Fin 3) {φ : ⦋1⦌ ⟶ ⦋3⦌}
    (hφ : SimplexCategory.δ i ≫ d = φ)
    (he : closedCells.HasUnitFaces 1 (n := 2) F ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (((F.obj (1 : ℕ)).map (partFace φ).op).app (op ⦋0⦌) s)) :
    (((closedCells 1 (n := 2) F').curry.δ i).app (op bandIndex)).app (op ⦋0⦌)
        (triangleCell α ht) =
      ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)
        (closedCells.ofCell 1 (n := 2) F _ _ he) := by
  subst hφ
  refine ((congrArg (fun f => f.app (op ⦋0⦌)
      (closedCells.ofCell 1 (n := 2) F ((consFunctor 1).obj (⦋2⦌, bandIndex)) _ ht))
    ((closedCellsMap 1 α).naturality
      ((consFunctor 1).map ((SimplexCategory.δ i, 𝟙 bandIndex) :
        ((⦋1⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
          (⦋2⦌, bandIndex))).op)).symm).trans (congrArg
      (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)) ?_)
  refine (closedCells.map_ofCell 1 (n := 2) F ((consFunctor 1).map
    ((SimplexCategory.δ i, 𝟙 bandIndex) :
      ((⦋1⦌, bandIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋2⦌, bandIndex)))
    _ ht).trans (closedCells.ofCell_congr 1 (n := 2) F _ _ _ ?_)
  rw [← loopIndexMap_comp_triangleFace_side d (SimplexCategory.δ i), op_comp, Functor.map_comp]
  rfl

end Cells

/-- The degeneracy of the objects at a part is that in the band. -/
theorem loopIndexMap_toZero_part :
    loopIndexMap 1 ((consFunctor 1).map ((𝟙 ⦋1⦌, toZero intervalIndex) :
      ((⦋1⦌, intervalIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
        (⦋1⦌, zeroIndex 1))) = partCollapse := by
  funext i
  fin_cases i
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  · exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => ?_))
    exact Subsingleton.elim (α := Fin 1) _ _

variable {g : ℕ} {X : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E]

/-- A simplex of bordisms avoiding the intervals of the first direction is a family of cells with
unit faces. -/
theorem hasUnitFaceFamily_of_avoids {K : Fin 2 → SimplexCategory} {l : ℕ}
    {σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op (loopIndex 1 K))) _⦋l⦌} (hσ : AvoidsIntervals (k := 1) (m := 2) σ) :
    HasUnitFaceFamily 1 (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) K
      (SSet.yonedaEquiv.symm σ) := fun L φ i hi hφ => by
  refine SSet.yonedaEquiv.injective ?_
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact map_eq_map_unit_of_avoids hσ L φ i hi hφ

/-- A simplex of bordisms without points is the image of its cell of the unit part. -/
theorem eq_unit_zero_of_eq_empty {L : Fin 3 → SimplexCategory} {l : ℕ}
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋l⦌)
    (hp : p.1.2 0 = ∅) :
    p = (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
      (SegalGamma.unitHom (1 : ℕ))).app (op L)).app (op ⦋l⦌)
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
          (SegalGamma.zeroHom (1 : ℕ))).app (op L)).app (op ⦋l⦌) p) := by
  have hz : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
      (SegalGamma.zeroHom (1 : ℕ))).app (op L)).app (op ⦋l⦌) p =
      StableStrTuple.empty (EuclideanSpace ℝ (Fin 3)) E 3 0 p.1.1 :=
    StableStrTuple.gamma_eq_empty _ p
  rw [hz]
  exact (StableStrTuple.eq_empty_of_eq_empty p hp).trans
    (StableStrTuple.empty_gamma 3 p.1.1 _).symm

/-- At a vertex the family on an edge is the closed cell on the cell there. -/
theorem intervalVertex_familyLift {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    {K : Fin 2 → SimplexCategory} {σ : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋1⦌}
    (h : HasUnitFaceFamily 1 F K (SSet.yonedaEquiv.symm σ)) (i : Fin 2)
    {p : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))) _⦋0⦌}
    (hp : ((F.obj (1 : ℕ)).obj (op (loopIndex 1 K))).map
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op σ = p)
    (hf : closedCells.HasUnitFaces 1 (n := 2) F K p) :
    intervalVertex i ≫ familyLift 1 F K (SSet.yonedaEquiv.symm σ) h =
      SSet.const (closedCells.ofCell 1 (n := 2) F K p hf) := by
  refine SSet.yonedaEquiv.injective (Eq.trans (SSet.yonedaEquiv_comp _ _) ?_)
  exact (familyLift_app_vertex 1 F K _ h _ p hp hf).trans (SSet.yonedaEquiv_const _).symm

/-- A structure map in the first direction of a curried multisimplicial space is one of the
space. -/
theorem curry_map_app {n : ℕ} (W : NUpleSimplicialSpace.{0} (n + 1)) {K : Fin n → SimplexCategory}
    {a b : SimplexCategory} (φ : a ⟶ b) :
    (W.curry.map φ.op).app (op K) = W.map ((consFunctor n).map
      ((φ, 𝟙 K) : ((a, K) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (b, K))).op :=
  rfl

/-- An end of a path of closed cells whose cells are images of cells of the unit part comes from
the unit part. -/
theorem exists_unitEnd {F F' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (α : F ⟶ F')
    {K : Fin 1 → SimplexCategory}
    (γ : Δ[1] ⟶ (F.obj (1 : ℕ)).obj (op (loopIndex 1 ((consFunctor 1).obj (⦋1⦌, K)))))
    (h : HasUnitFaceFamily 1 F ((consFunctor 1).obj (⦋1⦌, K)) γ) (j : Fin 2)
    (ε : Δ[1] ⟶ (F.obj (0 : ℕ)).obj (op (loopIndex 1 ((consFunctor 1).obj (⦋0⦌, K)))))
    (hj : γ ≫ (F.obj (1 : ℕ)).map (loopIndexMap 1 ((consFunctor 1).map
        ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 K) :
          ((⦋0⦌, K) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, K)))).op =
      ε ≫ (F.map (SegalGamma.unitHom (1 : ℕ))).app _) :
    ∃ ρ : Δ[1] ⟶ ((onesCells 1 (n := 2) (F'.obj (0 : ℕ))).curry _⦋0⦌).obj (op K),
      ρ ≫ ((curryMap (closedCells.ofZero 1 (n := 2) F')).app (op ⦋0⦌)).app (op K) =
        (familyLift 1 F _ γ h ≫
          (closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, K)))) ≫
          ((closedCells 1 (n := 2) F').curry.map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op K) := by
  refine ⟨ε ≫ onesCells.ofCell 1 (n := 2) (F.obj (0 : ℕ)) ((consFunctor 1).obj (⦋0⦌, K)) ≫
    (onesCellsMap 1 (α.app (0 : ℕ))).app (op ((consFunctor 1).obj (⦋0⦌, K))), ?_⟩
  rw [curry_map_app]
  let ψ : (consFunctor 1).obj (⦋0⦌, K) ⟶ (consFunctor 1).obj (⦋1⦌, K) :=
    (consFunctor 1).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ j, 𝟙 K) :
      ((⦋0⦌, K) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶ (⦋1⦌, K))
  have h₁ := congrArg (fun t => t.app (op ((consFunctor 1).obj (⦋0⦌, K))))
    (closedCells.ofZero_comp_closedCellsMap 1 (n := 2) α)
  rw [NatTrans.comp_app, NatTrans.comp_app] at h₁
  have h₂ := familyLift_unit (k := 1) _ _ (h.structureMap ψ) ε hj
  have h₃ := familyLift_structureMap (k := 1) ψ γ h
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (familyLift 1 F _ γ h ≫ ·)
    ((closedCellsMap 1 α).naturality ψ.op)).symm.trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (h₃.trans h₂))))).symm
  simp only [Category.assoc]
  exact congrArg (fun t => ε ≫ onesCells.ofCell 1 (n := 2) (F.obj (0 : ℕ)) _ ≫ t) h₁.symm

/-- The cells of a simplex at an end where it has no points are images of cells of the unit
part. -/
theorem comp_map_eq_unit_of_eq_empty {K L : Fin 3 → SimplexCategory} (φ : K ⟶ L)
    {σ : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj (op L)) _⦋1⦌}
    (hj : ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map φ.op).app
      (op ⦋1⦌) σ).1.2 0 = ∅) :
    SSet.yonedaEquiv.symm σ ≫ ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
        φ.op =
      ((SSet.yonedaEquiv.symm σ ≫
          ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map φ.op) ≫
        ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
          (SegalGamma.zeroHom (1 : ℕ))).app (op K)) ≫
        ((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).map
          (SegalGamma.unitHom (1 : ℕ))).app (op K) := by
  refine SSet.yonedaEquiv.injective ?_
  simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact eq_unit_zero_of_eq_empty _ hj

variable {r : ℝ}

/-- **The two triangles of a step.** When the height varies along the slices at the ends `a` and
`b` of a slab and has no critical point outside it, the faces `(0, 1, 3)` and `(1, 2, 3)` of the
step give two triangles with a common side, their outer sides are joined to degenerate arrows,
and the empty ends of the paths come from the unit part. -/
theorem exists_stepCut {A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (α : PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3 ⟶ A')
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} (hT : ContDiff ℝ ∞ T) (hr : 0 < r) (hr1 : r ≤ 1)
    {ks : Fin 2 → ℝ} (hks : Monotone ks)
    (hK : IsCompact {q | T q ∈ Icc (ks 0 - r) (ks 1 + r)})
    (hregion : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0| < 2 ∧ |q 1| < 2) {a b : ℝ}
    (hends : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → |q 0 - a| ≤ r ∨ |q 0 - b| ≤ r →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨ fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0)
    (hout : ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) → q 0 ≤ a + r ∨ b - r ≤ q 0 →
      fderiv ℝ T q ≠ 0)
    (hxs : Monotone ![-4, a, b, 4])
    (e : C({q : EuclideanSpace ℝ (Fin 3) // ks 0 - r < T q ∧ T q < ks 1 + r},
      OrthonormalFrameB 3 E))
    {s : (((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).obj
      (op stepIndex)) _⦋0⦌}
    (hsI : s.1.1 = stepIntervals _ hxs ks hks hr) (hsG : s.1.2 0 = heightGraph T e) :
    ∃ (ht : ∀ d, closedCells.HasUnitFaces 1 (n := 2)
        (PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3) ((consFunctor 1).obj (⦋2⦌, bandIndex))
        ((((PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3).obj (1 : ℕ)).map
          (triangleFace d).op).app (op ⦋0⦌) s))
      (c₁ c₃ : (((closedCells 1 (n := 2) A').curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
      (Γ₁ Γ₃ : Δ[1] ⟶ ((closedCells 1 (n := 2) A').curry _⦋1⦌).obj (op intervalIndex))
      (ρ₀ ρ₃ : Δ[1] ⟶
        ((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj (op intervalIndex)),
      (((closedCells 1 (n := 2) A').curry.δ 0).app (op intervalIndex)).app (op ⦋0⦌)
          (triangleCell α (ht (SimplexCategory.δ 2))) =
        (((closedCells 1 (n := 2) A').curry.δ 1).app (op intervalIndex)).app (op ⦋0⦌)
          (triangleCell α (ht (SimplexCategory.δ 0))) ∧
      intervalVertex 0 ≫ Γ₁ = SSet.const
        ((((closedCells 1 (n := 2) A').curry.δ 2).app (op intervalIndex)).app (op ⦋0⦌)
          (triangleCell α (ht (SimplexCategory.δ 2)))) ∧
      intervalVertex 0 ≫ Γ₃ = SSet.const
        ((((closedCells 1 (n := 2) A').curry.δ 0).app (op intervalIndex)).app (op ⦋0⦌)
          (triangleCell α (ht (SimplexCategory.δ 0)))) ∧
      intervalVertex 1 ≫ Γ₁ = SSet.const
        ((((closedCells 1 (n := 2) A').curry _⦋1⦌).map (toZero intervalIndex).op).app
          (op ⦋0⦌) c₁) ∧
      intervalVertex 1 ≫ Γ₃ = SSet.const
        ((((closedCells 1 (n := 2) A').curry _⦋1⦌).map (toZero intervalIndex).op).app
          (op ⦋0⦌) c₃) ∧
      ρ₀ ≫ ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)).app (op intervalIndex) =
        Γ₁ ≫ ((closedCells 1 (n := 2) A').curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op intervalIndex) ∧
      ρ₃ ≫ ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)).app (op intervalIndex) =
        Γ₃ ≫ ((closedCells 1 (n := 2) A').curry.map
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op intervalIndex) := by
  let A := PBordStrGamma (EuclideanSpace ℝ (Fin 3)) E 3 3
  let xs : Fin 4 → ℝ := ![-4, a, b, 4]
  have hab : -4 ≤ a ∧ b ≤ 4 := ⟨hxs (show (0 : Fin 4) ≤ 1 by decide),
    hxs (show (2 : Fin 4) ≤ 3 by decide)⟩
  have ht := fun d => hasUnitFaces_of_avoids (faces_of_step hr1 hregion hsI hsG d).1
  -- the ends
  have hvary : ∀ (v : Fin 4) (q : EuclideanSpace ℝ (Fin 3)), |q 0 - xs v| ≤ r →
      T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      fderiv ℝ T q (EuclideanSpace.single 1 1) ≠ 0 ∨
        fderiv ℝ T q (EuclideanSpace.single 2 1) ≠ 0 := by
    intro v q hv hq
    obtain ⟨h1, h2⟩ := abs_lt.1 (hregion q hq).1
    obtain ⟨h3, h4⟩ := abs_le.1 hv
    fin_cases v
    · exact absurd (show q 0 ≤ -4 + r by linarith [show q 0 - -4 ≤ r from h4]) (by linarith)
    · exact hends q hq (Or.inl hv)
    · exact hends q hq (Or.inr hv)
    · exact absurd (show 4 - r ≤ q 0 by linarith [show -r ≤ q 0 - 4 from h3]) (by linarith)
  have hfar : ∀ v : Fin 4, v = 0 ∨ v = 3 → ∀ q, T q ∈ Icc (ks 0 - r) (ks 1 + r) →
      r < |q 0 - xs v| := by
    intro v hv q hq
    obtain ⟨h1, h2⟩ := abs_lt.1 (hregion q hq).1
    rcases hv with rfl | rfl
    · exact lt_abs.2 (Or.inl (show r < q 0 - -4 by linarith))
    · exact lt_abs.2 (Or.inr (show r < -(q 0 - 4) by linarith))
  -- the path of an outer part
  have key : ∀ (d : ⦋1⦌ ⟶ ⦋3⦌) (j : Fin 2),
      (d.toOrderHom j = 0 ∨ d.toOrderHom j = 3) →
      (∀ q : EuclideanSpace ℝ (Fin 3), xs (d.toOrderHom 0) - r ≤ q 0 →
        q 0 ≤ xs (d.toOrderHom 1) + r → q 0 ≤ a + r ∨ b - r ≤ q 0) →
      ∃ (he : closedCells.HasUnitFaces 1 (n := 2) A ((consFunctor 1).obj (⦋1⦌, bandIndex))
          (((A.obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) s))
        (c : (((closedCells 1 (n := 2) A').curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
        (Γ : Δ[1] ⟶ ((closedCells 1 (n := 2) A').curry _⦋1⦌).obj (op intervalIndex))
        (ρ : Δ[1] ⟶ ((onesCells 1 (n := 2) (A'.obj (0 : ℕ))).curry _⦋0⦌).obj (op intervalIndex)),
        intervalVertex 0 ≫ Γ = SSet.const
          (((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, bandIndex)))).app (op ⦋0⦌)
            (closedCells.ofCell 1 (n := 2) A _ _ he)) ∧
        intervalVertex 1 ≫ Γ = SSet.const
          ((((closedCells 1 (n := 2) A').curry _⦋1⦌).map (toZero intervalIndex).op).app
            (op ⦋0⦌) c) ∧
        ρ ≫ ((curryMap (closedCells.ofZero 1 (n := 2) A')).app (op ⦋0⦌)).app (op intervalIndex) =
          Γ ≫ ((closedCells 1 (n := 2) A').curry.map
            (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op intervalIndex) := by
    intro d j hj hd
    obtain ⟨p, σ, -, -, hσ₀, hσ₁, hp, hσ, -, -, hσe⟩ :=
      exists_partPath hT hr hr1 hxs hks hK d
        (fun q h1 h2 hq => ⟨hout q hq (hd q h1 h2), (hregion q hq).2⟩)
        (fun i q hq hTq => hvary _ q hq hTq) e hsI hsG
    have hs : AvoidsIntervals (k := 1) (m := 2) (K := (consFunctor 1).obj (⦋1⦌, bandIndex))
        (((A.obj (1 : ℕ)).map (partFace d).op).app (op ⦋0⦌) s) := by
      intro y hy i hi k
      obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
      obtain ⟨w, ⟨hw, -⟩, rfl⟩ := hy
      rw [hsG] at hw
      obtain ⟨q, u, rfl⟩ := hw
      obtain ⟨h1, h2⟩ := abs_lt.1 (hregion q.1 ⟨q.2.1.le, q.2.2.le⟩).2
      change q.1 1 ≤ ((s.1.1 0).reindex (partFace d 0).toOrderHom).a k (ExtSimplex.vertex 0) ∨
        ((s.1.1 0).reindex (partFace d 0).toOrderHom).b k (ExtSimplex.vertex 0) ≤ q.1 1
      rw [hsI]
      fin_cases k
      · exact Or.inr (show -4 + r ≤ q.1 1 by linarith)
      · exact Or.inl (show q.1 1 ≤ 4 - r by linarith)
    have hF := hasUnitFaceFamily_of_avoids hσ
    have hpu := hasUnitFaces_of_avoids hp
    obtain ⟨ρ, hρ⟩ := exists_unitEnd α _ hF j _
      (comp_map_eq_unit_of_eq_empty _ (hσe j (hfar _ hj)))
    refine ⟨hasUnitFaces_of_avoids hs,
      ((closedCellsMap 1 α).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
        (closedCells.ofCell 1 (n := 2) A _ p hpu),
      familyLift 1 A _ _ hF ≫ (closedCellsMap 1 α).app _, ρ, ?_, ?_, hρ⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (intervalVertex_familyLift hF 0 hσ₀ (hasUnitFaces_of_avoids hs))).trans
          (SSet.const_comp _ _))
    · let ψ : (consFunctor 1).obj (⦋1⦌, intervalIndex) ⟶ (consFunctor 1).obj (⦋1⦌, zeroIndex 1) :=
        (consFunctor 1).map ((𝟙 ⦋1⦌, toZero intervalIndex) :
          ((⦋1⦌, intervalIndex) : SimplexCategory × (Fin 1 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 1))
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (intervalVertex_familyLift hF 1 (p := ((A.obj (1 : ℕ)).map (loopIndexMap 1 ψ).op).app
          (op ⦋0⦌) p) (hσ₁.trans (by rw [loopIndexMap_toZero_part]))
          (hpu.map_loopIndexMap ψ))).trans ((SSet.const_comp _ _).trans (congrArg SSet.const ?_)))
      refine (congrArg _ (closedCells.map_ofCell 1 (n := 2) A ψ p hpu).symm).trans ?_
      exact congrArg (fun t => t.app (op ⦋0⦌) (closedCells.ofCell 1 (n := 2) A _ p hpu))
        ((closedCellsMap 1 α).naturality ψ.op)
  obtain ⟨he₁, c₁, Γ₁, ρ₀, h₁₀, h₁₁, hρ₀⟩ := key (SimplexCategory.δ 2 ≫ SimplexCategory.δ 2) 0
    (Or.inl rfl) fun q _ h => Or.inl h
  obtain ⟨he₃, c₃, Γ₃, ρ₃, h₃₀, h₃₁, hρ₃⟩ := key (SimplexCategory.δ 0 ≫ SimplexCategory.δ 0) 1
    (Or.inr rfl) fun q h _ => Or.inr h
  have hδ : SimplexCategory.δ (n := 1) 1 ≫ SimplexCategory.δ (n := 2) 0 =
      SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    fin_cases i <;> rfl
  refine ⟨ht, c₁, c₃, Γ₁, Γ₃, ρ₀, ρ₃, ?_,
    h₁₀.trans (congrArg SSet.const (δ_triangleCell α _ 2 rfl he₁).symm),
    h₃₀.trans (congrArg SSet.const (δ_triangleCell α _ 0 rfl he₃).symm), h₁₁, h₃₁, hρ₀, hρ₃⟩
  have hm : closedCells.HasUnitFaces 1 (n := 2) A ((consFunctor 1).obj (⦋1⦌, bandIndex))
      (((A.obj (1 : ℕ)).map (partFace (SimplexCategory.δ 0 ≫ SimplexCategory.δ 2)).op).app
        (op ⦋0⦌) s) := by
    rw [← loopIndexMap_comp_triangleFace_side, op_comp, Functor.map_comp]
    exact (ht _).map_loopIndexMap _
  exact (δ_triangleCell α _ 0 rfl hm).trans (δ_triangleCell α _ 1 hδ hm).symm

end FusionFieldTheory.Handles.Tower
