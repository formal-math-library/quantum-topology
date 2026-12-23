import Canon.CobordismGeneral.Generation.Proofs.Legs.LineSweep
import Canon.CobordismProgram.Wall.Proofs.Models.StarPositions
import Canon.CobordismProgram.Wall.Proofs.Models.WallData
import Canon.CobordismProgram.Wall.Proofs.Models.WallPositions
import Canon.CobordismProgram.Wall.Proofs.Transfer.StarPart

/-!
# Constant data of a birth across the wall

Constant data of a birth lie across the wall when their rows do not see the last coordinate vector
and this vector is orthogonal for the form to the hyperplane of the others and positive.  Then the
framing lies in that hyperplane.  Over compact parameters the families get as first position the
root of the value of the form on the last vector times the last coordinate, and the marks of the
other coordinates as the rest.  So they have a standard collar, charts of stars with the same
folds, and their folds on the wall.

## Main definitions

* `CobordismProgram.Transfer.IsWallLine X`: the condition on line data.
* `CobordismProgram.Transfer.IsWallLine.family`: the families with the positions of the wall.

## Main results

* `IsWallLine.framing_last`: the framing lies in the hyperplane.
* `IsWallLine.hasCollar_family`, `IsWallLine.exists_birthChart`: collar, chart and fold.
* `IsWallLine.family_comap`, `IsWallLine.family_comp_map`: naturality.
-/

open CategoryTheory Set Filter Function Matrix Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Sites (IsStarFold spanFold)
open CobordismGeneral (labelType CriticalData HasCriticalPointsIn)
open CobordismGeneral.Sites (labelled gridOf)
open CobordismGeneral.Generation (Coord Rows Forms LineData IsLineData BirthChart profileTimes
  profilePatches foldProfile standardFrame linearIndependent_standardFrame axisLine axisSet
  axisProfile lineChartMap lineFunc exists_line_coordinates isBirthChart_line
  mem_lineDomain_single_iff axisRestriction_lineFunc initVectors frameProjection framingRows
  framingRows_apply lastTwoGrid)
open CobordismProgram.Collar (HasCollar markPositions wallCoords wallCoords_last wallOfMark
  wallOfMark_markPoint isSmoothAlongFibres_wallOfMark isWallPositions_markPositions
  isRepositioned_reposition)
open scoped Matrix Topology

noncomputable section

-- The forms are valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Transfer

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {j m : ℕ}
  {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)}

variable (j) in
/-- The last coordinate vector, across the wall. -/
abbrev normalVec : Coord (j + 2) :=
  Pi.single (Fin.last (j + 1)) 1

/-- **Line data across the wall**: the rows do not see the last vector, which is positive and
orthogonal for the form to the hyperplane of the others. -/
structure IsWallLine (X : LineData P k m p) : Prop where
  /-- The rows do not see the last vector. -/
  rows_single : ∀ s, X.rows s (normalVec j) = 0
  /-- Paired with it the form reads the last coordinate. -/
  form_single : ∀ s v,
    X.form s (normalVec j) v = X.form s (normalVec j) (normalVec j) * v (Fin.last (j + 1))
  /-- It is positive. -/
  coeff_pos : ∀ s, 0 < X.form s (normalVec j) (normalVec j)

/-- The factor of the first position: the root of the value of the form on the last vector. -/
def lineWallFactor (X : LineData P k m p) : C(P, ℝ) :=
  ⟨fun s ↦ Real.sqrt (X.form s (normalVec j) (normalVec j)), Real.continuous_sqrt.comp
    ((X.form.continuous.clm_apply continuous_const).clm_apply continuous_const)⟩

/-- The patch of line data with the positions of the wall. -/
abbrev wallLinePatches (X : LineData P k m p) : Patches P (j + 1 + 1) m :=
  Transfer.wallPatches (profilePatches X.rows (foldProfile j X.profile) X.form X.grid
    (standardFrame (j + 1) P) (some X.colour)) (lineWallFactor X) fun _ q ↦ wallMark q.1

namespace IsWallLine

variable {X : LineData P k m p} (hX : IsWallLine X)
include hX

/-- Data along a map of parameters stay across the wall. -/
theorem comap (φ : C(P', P)) : IsWallLine (X.comap φ) where
  rows_single s := hX.rows_single (φ s)
  form_single s := hX.form_single (φ s)
  coeff_pos s := hX.coeff_pos (φ s)

/-- The rows see the wall only. -/
theorem rows_wallCoords (s : P) (u : Coord (j + 2)) : X.rows s (wallCoords u) = X.rows s u := by
  have e : u = wallCoords u + u (Fin.last (j + 1)) • normalVec j := funext fun r ↦ by
    rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
    · simp [wallCoords_last, normalVec]
    · simp [wallCoords, hr, normalVec]
  conv_rhs => rw [e]
  simp [hX.rows_single]

variable (h : IsLineData X)
include h

/-- **The form is that of the wall plus a multiple of the square of the last coordinate.** -/
theorem form_eq (s : P) (u : Coord (j + 2)) :
    X.form s u u = X.form s (wallCoords u) (wallCoords u) +
      X.form s (normalVec j) (normalVec j) * u (Fin.last (j + 1)) ^ 2 := by
  have e : u = wallCoords u + u (Fin.last (j + 1)) • normalVec j := funext fun r ↦ by
    rcases eq_or_ne r (Fin.last (j + 1)) with rfl | hr
    · simp [wallCoords_last, normalVec]
    · simp [wallCoords, hr, normalVec]
  have h₁ := hX.form_single s (wallCoords u)
  rw [wallCoords_last, mul_zero] at h₁
  have h₂ : X.form s (wallCoords u) (normalVec j) = 0 :=
    ((h.line.shape s).symm _ _).trans h₁
  conv_lhs => rw [e]
  simp only [map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul, h₁, h₂]
  ring

/-- **The framing lies in the hyperplane.** -/
theorem framing_last (s : P) (i : Fin ((p : ℕ) + 1)) :
    (X.framing s).1 i (Fin.last (j + 1)) = 0 := by
  have hshape := h.line.shape s
  have hc := hX.coeff_pos s
  cases i using Fin.lastCases with
  | last =>
    have h₁ := hX.form_single s ((X.framing s).1 (Fin.last (p : ℕ)))
    rw [hshape.symm, hshape.ker] at h₁
    exact (mul_eq_zero.1 h₁.symm).resolve_left hc.ne'
  | cast b =>
    set π := frameProjection (initVectors (X.framing s)) (normalVec j) with hπ
    have hsplit := hshape.orth (normalVec j) (normalVec j)
    rw [← hπ, map_sub, sub_eq_zero, hshape.symm, hX.form_single] at hsplit
    have hlast : π (Fin.last (j + 1)) = π ⬝ᵥ π := by
      have hB : LinearIndependent ℝ (initVectors (X.framing s)) :=
        (X.framing s).2.comp Fin.castSucc (Fin.castSucc_injective _)
      rw [hπ, CobordismGeneral.Generation.dotProduct_frameProjection,
        CobordismGeneral.Generation.frameProjection_idempotent hB]
      simp [normalVec, single_dotProduct]
    have hzero : π = 0 := by
      by_contra hne
      have hneg := hshape.neg (normalVec j) hne
      rw [← hπ, ← hsplit, hlast] at hneg
      have hnn : (0 : ℝ) ≤ π ⬝ᵥ π := Finset.sum_nonneg fun r _ ↦ mul_self_nonneg _
      nlinarith [mul_nonneg hc.le hnn]
    have hrows := (CobordismGeneral.Generation.frameProjection_eq_zero_iff
      ((X.framing s).2.comp Fin.castSucc (Fin.castSucc_injective _))).1 hzero
    have := congrFun hrows b
    rw [framingRows_apply] at this
    simpa [normalVec, initVectors, Fin.init, dotProduct_single] using this

omit h in
/-- The factor squares to the value of the form on the last vector. -/
theorem sq_lineWallFactor (s : P) :
    lineWallFactor X s ^ 2 = X.form s (normalVec j) (normalVec j) :=
  Real.sq_sqrt (hX.coeff_pos s).le

variable [CompactSpace P] [T2Space P]

omit hX [T2Space P] in
/-- Over compact parameters the last coordinate is bounded over the box. -/
theorem exists_abs_last_le :
    ∃ R, ∀ q, profileTimes X.rows (foldProfile j X.profile) X.form q ∈ X.grid.span q.2 →
      |q.1 (Fin.last (j + 1))| ≤ R := by
  obtain ⟨a, ha⟩ := (isCompact_range (f := fun s : P ↦ fun r : Fin (j + 2) ↦
    max |X.grid.lo r 0 s| |X.grid.hi r (Fin.last _) s|) (by fun_prop)).isBounded.exists_norm_le
  obtain ⟨R, hR⟩ := (h.line.isProfileModel (F := standardFrame (j + 1) P)
    (map_continuous _) linearIndependent_standardFrame (some X.colour)).exists_norm_le
      ((isCompact_closedBall (0 : Coord (j + 2)) a).prod (isCompact_univ (X := P)))
  refine ⟨R, fun q hq ↦ (norm_le_pi_norm q.1 _).trans (hR q ⟨mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (ha _ (mem_range_self q.2)))).2
      fun r ↦ le_trans ?_ ((norm_le_pi_norm _ r).trans (ha _ (mem_range_self q.2)))), trivial⟩)⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left (abs_nonneg _))]
  exact abs_le_max_abs_abs (hq r).1.le (hq r).2.le

omit [T2Space P] in
/-- The positions suit the data. -/
theorem isWallPositions :
    IsWallPositions (profilePatches X.rows (foldProfile j X.profile) X.form X.grid
      (standardFrame (j + 1) P) (some X.colour)) (lineWallFactor X) fun _ q ↦ wallMark q.1 :=
  isWallPositions_markPositions (fun i i' ↦ Subsingleton.elim (α := Fin 1) i i')
    (fun s ↦ Real.sqrt_pos.2 (hX.coeff_pos s)) (lineWallFactor X).continuous fun _ ↦ by
      obtain ⟨R, hR⟩ := exists_abs_last_le h
      obtain ⟨C, hC⟩ := (isCompact_range (lineWallFactor X).continuous).isBounded.exists_norm_le
      refine ⟨C * R, fun q hq ↦ ?_⟩
      rw [abs_mul]
      exact mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (hC _ (mem_range_self q.2))) (hR q hq)
        (abs_nonneg _) ((norm_nonneg _).trans (hC _ (mem_range_self q.2)))

/-- **The patch is placed.** -/
theorem isPlaced : (wallLinePatches X).IsPlaced X.grid :=
  (hX.isWallPositions h).isPlaced (h.line.isProfileModel (F := standardFrame (j + 1) P)
    (map_continuous _) linearIndependent_standardFrame (some X.colour)).isPlaced

variable {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The families with the positions of the wall. -/
def family : StructuredFamily (fieldStructure (labelType (j + 1 + 1))) m k a :=
  labelled (hX.isPlaced h) (tag := fun _ q ↦ X.label q.2)
    (fun _ ↦ (X.label.continuous.comp continuous_snd).continuousOn) g

/-- They are natural in the simplex of parameters. -/
theorem family_comp_map (f : b ⟶ a) :
    hX.family h (g.comp (Canon.TopologicalSimplex.map f)) =
      (hX.family h g).reindex some (fun _ ↦ OrderHom.id) f :=
  CobordismGeneral.Sites.labelled_comp_map (hX.isPlaced h) _ g f

omit g in
/-- **Families of pulled back data.** -/
theorem family_comap [CompactSpace P'] [T2Space P'] (φ : C(P', P))
    (g : C(Canon.TopologicalSimplex a.len, P')) :
    (hX.comap φ).family (h.comap φ) g = hX.family h (φ.comp g) :=
  CobordismGeneral.Sites.labelled_congr_point ((hX.comap φ).isPlaced (h.comap φ))
    (fun _ ↦ ((X.label.comp φ).continuous.comp continuous_snd).continuousOn) g (hX.isPlaced h)
    (fun _ ↦ (X.label.continuous.comp continuous_snd).continuousOn) (φ.comp g) (Equiv.refl _)
    (fun _ ↦ rfl) (fun _ _ _ ↦ Iff.rfl) rfl (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl)
    fun _ _ _ _ ↦ rfl

omit g in
/-- Equal data give equal families. -/
theorem family_congr {X' : LineData P k m p} (hX' : IsWallLine X') (h' : IsLineData X')
    (e : X' = X) (g : C(Canon.TopologicalSimplex a.len, P)) :
    hX'.family h' g = hX.family h g := by
  subst e
  rfl

/-- **They have a standard collar along the wall.** -/
theorem hasCollar_family : HasCollar (hX.family h g) := by
  refine ((hX.isWallPositions h).isCollarPatches (h.line.isProfileModel
    (F := standardFrame (j + 1) P) (map_continuous _) linearIndependent_standardFrame
      (some X.colour)).isPlaced (fun i q _ _ ↦ Eventually.of_forall fun q' ↦
        ⟨(wallMark_wallCoords q'.1).symm, funext fun r ↦ ?_⟩)
    (fun i q _ _ l ↦ ?_) fun i q _ _ ↦ ⟨1, one_pos, rfl⟩).hasCollar_labelled (hX.isPlaced h) _ g
  · show Function.update (profileTimes X.rows (foldProfile j X.profile) X.form q')
      (Fin.last (j + 1)) (profileTimes X.rows (foldProfile j X.profile) X.form q'
        (Fin.last (j + 1)) - (lineWallFactor X q'.2 * q'.1 (Fin.last (j + 1))) ^ 2) r =
      profileTimes X.rows (foldProfile j X.profile) X.form (wallCoords q'.1, q'.2) r
    cases r using Fin.lastCases with
    | last =>
      rw [Function.update_self, CobordismGeneral.Generation.profileTimes_last,
        CobordismGeneral.Generation.profileTimes_last, hX.rows_wallCoords, hX.form_eq h q'.2 q'.1,
        mul_pow, hX.sq_lineWallFactor]
      ring
    | cast i =>
      rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne,
        CobordismGeneral.Generation.profileTimes_castSucc,
        CobordismGeneral.Generation.profileTimes_castSucc, hX.rows_wallCoords]
  · show (Pi.single l.castSucc 1 : Coord (j + 2)) (Fin.last (j + 1)) = 0
    rw [Pi.single_apply, if_neg (Fin.castSucc_lt_last l).ne']

/-- **They have charts of stars with the folds of the data**, their fold on the wall, and at the
births the slope of the data. -/
theorem exists_birthChart :
    ∃ C : BirthChart p (Relative.AxisData p) (hX.family h g),
      (∀ s, C.foldSet s = spanFold (lastTwoGrid X.grid) X.profile (g s)) ∧
      (∀ z, C.profile z = X.profile (z.1, g z.2)) ∧
      FoldOnWall (hX.family h g) ∧
      HasCriticalPointsIn (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) (hX.family h g) := by
  obtain ⟨E, hE⟩ := exists_line_coordinates (X.framing.comp g) (T := fun s ↦ X.rows (g s))
    (H := fun s ↦ X.form (g s)) (L := fun s ↦ X.label (g s))
    (X.rows.continuous.comp g.continuous) (X.label.continuous.comp g.continuous)
    (fun s ↦ h.line.shape (g s)) fun e he s v ↦ h.line.rows_untimed e he (g s) v
  have hfold : ∀ s, {Y | (Y, s) ∈ axisSet {q : Coord (j + 2) × Canon.TopologicalSimplex a.len |
      (lineChartMap g E X.rows X.form X.profile q).2 ∈ X.grid.span (g q.2)} (axisLine p)} =
      spanFold (lastTwoGrid X.grid) X.profile (g s) :=
    fun s ↦ Set.ext fun Y ↦ mem_lineDomain_single_iff h.line hE s Y
  have hprof : ∀ z : ℝ × Canon.TopologicalSimplex a.len,
      axisProfile p (lineFunc g E X.form X.profile p) z = X.profile (z.1, g z.2) :=
    fun z ↦ congrFun (axisRestriction_lineFunc h.line hE z.2) z.1
  have hchart := isBirthChart_line h.line hE X.label.continuous X.colour h.data
  have hstar : IsStarFold (lastTwoGrid (gridOf (h.family g).family.intervals))
      (axisProfile p (lineFunc g E X.form X.profile p))
      fun s ↦ {Y | (Y, s) ∈ axisSet {q : Coord (j + 2) × Canon.TopologicalSimplex a.len |
        (lineChartMap g E X.rows X.form X.profile q).2 ∈ X.grid.span (g q.2)}
          (axisLine p)} := by
    rw [funext hfold, show axisProfile p (lineFunc g E X.form X.profile p) =
      fun z ↦ X.profile (z.1, g z.2) from funext hprof]
    exact (h.line.fold.comap g).isStarFold
  let C : BirthChart p (Relative.AxisData p) (h.family g) := ⟨_, _, _, _, _, hchart, hstar⟩
  have hR := isRepositioned_reposition (h.line.isProfileModel (F := standardFrame (j + 1) P)
    (map_continuous _) linearIndependent_standardFrame (some X.colour)).isPlaced
    (hX.isPlaced h) (tag := fun _ q ↦ X.label q.2)
    (fun _ ↦ (X.label.continuous.comp continuous_snd).continuousOn) g (i := (0 : Fin 1))
    (fun l ↦ Subsingleton.elim (α := Fin 1) l 0) (G := wallOfMark (d := j + 1) (lineWallFactor X))
    (O := {z | Real.cos (z.1.1 (Fin.last (j + 1)).succ) ≠ 0})
    (isOpen_ne_fun (by fun_prop) continuous_const)
    (isSmoothAlongFibres_wallOfMark (lineWallFactor X).continuous)
    (fun q _ ↦ ⟨by simp [Patches.markPoint, (Real.cos_arctan_pos _).ne'],
      (wallOfMark_markPoint _ q.1 _ q.2).symm⟩) C.isPatch
  refine ⟨hR.birthChart C, hfold, hprof, (foldOnWall_iff (hR.birthChart C)).2 fun s Y hY ↦ ?_,
    hR.hasCriticalPointsIn C
      ((CobordismGeneral.Generation.isOpenCondition_isAllowed _).isKernelDetermined.and
        (CobordismGeneral.Generation.isKernelDetermined_isBirthSlope _))
      (h.line.hasCriticalPointsIn_birthStep X.label.continuous X.colour g h.data h.birth)⟩
  -- the axis is in the hyperplane
  have haxis : E s (Pi.single p Y) (Fin.last (j + 1)) = 0 := by
    have e₀ : (Pi.single p Y : Coord (j + 2)) = Y • Pi.single p 1 := by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]
    have h₁ := hX.form_single (g s) (E s (Pi.single p Y))
    rw [(h.line.shape (g s)).symm, e₀, map_smul, map_smul, _root_.smul_apply, hE.kernel,
      smul_zero, ← map_smul, ← e₀] at h₁
    exact (mul_eq_zero.1 h₁.symm).resolve_left (hX.coeff_pos _).ne'
  show (inclPoint (j + 1 + 1 + 1) ((wallOfMark (d := j + 1) (lineWallFactor X)
      (projLinear (j + 1 + 1) (j + 1 + 1 + 1) (inclLinear (j + 1 + 1) (j + 1 + 1 + 1)
        (lineChartMap g E X.rows X.form X.profile (axisLine p (Y, s), s))), g s),
      (lineChartMap g E X.rows X.form X.profile (axisLine p (Y, s), s)).2), s)).1.1 0 = 0
  rw [inclPoint_eq, projLinear_inclLinear]
  simp only [lineChartMap, wallOfMark_markPoint, CobordismGeneral.Sites.inclLinear_fst,
    axisLine]
  simp [haxis, Collar.markPositions_zero]

end IsWallLine

end CobordismProgram.Transfer
