import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Collar
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TriangleStart

/-!
# The boundary of the cap on the wall is that of the collar across the wall

The moving triangle ends at the first stage of the collar across the wall: the same times and
intervals, the standard frame, and the coordinates for positions.  So among the bordisms with
regular walls the restrictions of the boundary of the cap are homotopic to those given by that
stage, and to those given by the last.

## Main results

* `CobordismProgram.Walls.baseVertex_wallTriangle_one`: the end of the triangle.
* `CobordismProgram.Walls.isHomotopic_precomp_capBoundaryBase_collar`: the homotopy.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (Local.Diagram)
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (inclLinear_fst)
open CobordismGeneral.Values
open CobordismProgram.Collar (blendPlace blendPlace_zero_slot blendPlace_succ)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- The coordinates as positions in one slot more. -/
theorem inclLinear_blendPlace_zero (u t : Fin (n + 1 + 1) → ℝ) :
    inclLinear (n + 1 + 1) (n + 1 + 1 + 1)
        (blendPlace 0 u + Pi.single 0 (u (Fin.last (n + 1))), t) =
      inclLinear (n + 1 + 1) (n + 1 + 1) (wallShift 0 u, t) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp only [inclLinear_fst]
  rcases j with _ | r
  · rw [dif_pos (Nat.succ_pos _), dif_pos (Nat.succ_pos _)]
    simp [blendPlace_zero_slot, wallShift]
  rcases lt_trichotomy r (n + 1) with h | rfl | h
  · rw [dif_pos (by omega), dif_pos (by omega)]
    have hl : (⟨r + 1, by omega⟩ : Fin (n + 1 + 1 + 1)) = Fin.succ ⟨r, by omega⟩ := rfl
    have hr : (⟨r + 1, by omega⟩ : Fin (n + 1 + 1)) = Fin.succ ⟨r, by omega⟩ := rfl
    rw [hl, hr, Pi.add_apply, blendPlace_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
    have hne : (⟨r, by omega⟩ : Fin (n + 1 + 1)) ≠ Fin.last (n + 1) :=
      fun e ↦ absurd (congrArg Fin.val e) (by simp; omega)
    simp only [Collar.wallCoords, Function.update_of_ne hne, zero_mul, zero_add, sub_zero,
      one_mul, add_zero, wallShift, Fin.cons_succ]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · rw [show (⟨r, h⟩ : Fin (n + 1)) = Fin.castSucc ⟨r, h'⟩ from rfl, Fin.snoc_castSucc]
      rfl
    · rw [show (⟨r, h⟩ : Fin (r + 1)) = Fin.last r from rfl, Fin.snoc_last]
      rfl
  · rw [dif_pos (by omega), dif_neg (by omega)]
    rw [show (⟨n + 1 + 1, by omega⟩ : Fin (n + 1 + 1 + 1)) = Fin.succ (Fin.last (n + 1)) from rfl,
      Pi.add_apply, blendPlace_succ, Pi.single_eq_of_ne (Fin.succ_ne_zero _)]
    simp [Collar.wallCoords_last]
  · rw [dif_neg (by omega), dif_neg (by omega)]

/-- The first stage of the collar across the wall is wall framed. -/
theorem isWallFramed_wallCollar : IsWallFramed (wallCollarPatches n) := by
  intro i q hq h0
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  change (inclLinear (n + 1 + 1) (n + 1 + 1) _).1 0 = 0 at h0
  rw [inclLinear_fst, dif_pos (Nat.succ_pos _)] at h0
  have hl : q.1 (levelDir n) = 0 := h0
  refine ⟨?_, ?_⟩
  · change 0 < wallDiff (wallCollarFrame q) (levelDir n)
    rw [wallDiff_wallCollarFrame, Pi.single_eq_same]
    exact one_pos
  · funext r
    rw [deriv_wallCollar_snd]
    simp [dotProduct_single, hl]

/-- The families of the collar across the wall are those of its patches. -/
theorem baseVertex_wallCollar {L : SimplexCategoryᵒᵖ}
    (g : C(Canon.TopologicalSimplex L.unop.len, I)) :
    baseVertex (isPlaced_wallCollar n) isWallFramed_wallCollar g = wallCollarVertex g := by
  refine Subtype.ext (StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_)
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_wallCollar n).mem_total_family_iff g p).1 hp'
  refine (congrArg Prod.fst (CobordismGeneral.Sites.value_labelled (isPlaced_wallCollar n)
    (tag := zeroTag _) (fun _ ↦ continuousOn_const) g ⟨p, hp'⟩ hu he)).trans ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (value_patchField (isPlaced_wallCollar n) _ _ g ⟨p, hp'⟩ hu he).symm

/-- **The triangle ends at the first stage of the collar across the wall.** -/
theorem baseVertex_wallTriangle_one :
    baseVertex (isPlaced_wallTriangle n) (isWallFramed_wallTriangle n) (L := op ⦋0⦌)
        (ContinuousMap.const _ 1) =
      wallCollarVertex (ContinuousMap.const _ 0) := by
  rw [← baseVertex_wallCollar]
  have hgrid := triangleCubeGrid_one (n := n)
  have hI : (triangleCubeGrid n).grid (ContinuousMap.const (Canon.TopologicalSimplex 0) (1 : I)) =
      (collarGrid n).grid (ContinuousMap.const (Canon.TopologicalSimplex 0) (0 : I)) :=
    funext fun r ↦ IntervalFamily.ext (funext fun j ↦ funext fun _ ↦ (hgrid r j).1)
      (funext fun j ↦ funext fun _ ↦ (hgrid r j).2)
  refine baseVertex_congr _ _ _ (isPlaced_wallCollar n) isWallFramed_wallCollar _
    (Equiv.refl (Fin 1)) (fun i u _ ↦ ?_) hI (fun i u _ _ ↦ ?_) fun _ _ _ _ ↦ rfl
  · change collarTimes (u, (0 : I)) ∈ (collarGrid n).span 0 ↔
      CobordismGeneral.Generation.profileTimes
        (CobordismGeneral.Generation.timedRows (wallTurning n))
        (CobordismGeneral.Generation.foldProfile n CobordismLow.Slices.triangleProfile)
        (CobordismGeneral.Generation.modelForm (wallTurning n) 0) (u, (1 : I)) ∈
          (triangleCubeGrid n).span 1
    rw [profileTimes_triangle_one (wallTurning n) wallTurning_one]
    exact forall_congr' fun r ↦
      Iff.of_eq (congrArg₂ (fun x y ↦ collarTimes (u, (0 : I)) r ∈ Ioo x y) (hgrid r 0).1.symm
        (hgrid r _).2.symm)
  · change inclLinear (n + 1 + 1) (n + 1 + 1) (wallShift ((0 : I) : ℝ) u, collarTimes (u, 0)) =
      inclLinear (n + 1 + 1) (n + 1 + 1 + 1)
        (blendPlace (1 - ((1 : I) : ℝ)) u + Pi.single 0 (1 * u (Fin.last (n + 1))), _)
    rw [Icc.coe_zero, Icc.coe_one, sub_self, one_mul, inclLinear_blendPlace_zero]
    exact congrArg (fun t ↦ inclLinear (n + 1 + 1) (n + 1 + 1) (wallShift 0 u, t))
      (profileTimes_triangle_one (wallTurning n) wallTurning_one u).symm

/-- Sides given by equal bordisms give homotopic restrictions. -/
theorem isHomotopic_precomp_classSides_of_eq
    {τ τ' : ((baseSub (n + 1)).toDiagram.obj (collarIndex n)) _⦋0⦌}
    (hτ : AvoidsEnds (τ.1 : StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1
      (collarLen n) ⦋0⦌))
    (hτ' : AvoidsEnds (τ'.1 : StructuredFamily
      (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n) ⦋0⦌))
    (e : τ = τ') (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (classSides hτ) G)
      (Canon.mapSpace.precomp (classSides hτ') G) := by
  subst e
  exact .refl _

/-- **The boundary of the cap on the wall gives, up to homotopy, the map of the last stage of the
collar across the wall.** -/
theorem isHomotopic_precomp_capBoundaryBase_collar (G : Local.Diagram (n + 1 + 1)) :
    Canon.IsHomotopic (Canon.mapSpace.precomp (capBoundaryBase n) G)
      (Canon.mapSpace.precomp (classSides (τ := wallCollarVertex (ContinuousMap.const _ 1))
        (avoidsEnds_wallCollarField _)) G) :=
  (isHomotopic_precomp_capBoundaryBase G).trans
    ((isHomotopic_precomp_classSides_of_eq _ (avoidsEnds_wallCollarField _)
      baseVertex_wallTriangle_one G).trans (isHomotopic_precomp_wallCollar G))

end CobordismProgram.Walls
