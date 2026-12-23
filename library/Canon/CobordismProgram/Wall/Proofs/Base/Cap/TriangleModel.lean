import Canon.CobordismGeneral.Values.Proofs.CapBoundary.EndsStages
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Vertices
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.WallBlend
import Canon.CobordismProgram.Wall.Proofs.Models.WallForms

/-!
# The top triangle on the wall

Turning the vector of the framing from the first coordinate to that of the time of the cut stays in
the hyperplane of the wall.  So the triangle moving to the parabola is a model of the wall, whose
families are bordisms with regular walls avoiding the ends; on the way the marks of its positions
become the coordinates.

## Main definitions

* `CobordismProgram.Walls.wallTurning`: the turning framing.
* `CobordismProgram.Walls.wallTriangle`: the moving triangle with those positions.

## Main results

* `CobordismProgram.Walls.isWallModel_triangle`: it is a model of the wall.
* `CobordismProgram.Walls.isPlaced_wallTriangle`, `isWallFramed_wallTriangle`: its patches.
* `CobordismProgram.Walls.avoidsEnds_wallTriangle`: it avoids the ends.
-/

open CategoryTheory Set Filter Canon Canon.Bordism Matrix
open CobordismLow (Patches)
open CobordismLow.Slices (triangleProfile firstShare continuous_shares)
open CobordismGeneral.Generation (Coord FramingSpace timedRows modelForm foldProfile standardFrame
  profileTimes profilePatches)
open CobordismGeneral.Sites (labelled)
open CobordismGeneral.Values (collarLen cutDir cutFraming triangleCubeGrid isProfileModel_triangle
  AvoidsEnds zeroTag notMem_Ioo_triangle)
open CobordismProgram.Collar (IsWallModel isWallModel_timedRows blendPlace blendPlace_zero_slot
  blendPlace_wallCoords contDiff_blendPlace eq_of_blendPlace_eq eq_zero_of_fderiv_blendPlace)
open CobordismProgram.Transfer (IsWallPositions)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismProgram.Walls

section Model

variable (n : ℕ)

/-- The framing of the hyperplane turning from the first coordinate to that of the cut. -/
def wallTurning : C(I, FramingSpace 1 (n + 1 + 1)) where
  toFun t := ⟨fun _ ↦ (1 - (t : ℝ)) • Pi.single 0 1 + (t : ℝ) • Pi.single (cutDir n) 1,
    linearIndependent_unique_iff.2 fun h ↦ by
      have h0 := congrFun h 0
      rcases eq_or_ne (0 : Fin (n + 1 + 1)) (cutDir n) with e | e
      · simp [← e] at h0
      · have hc := congrFun h (cutDir n)
        simp [e, e.symm] at h0 hc
        rw [hc] at h0
        norm_num at h0⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ ↦ by fun_prop) _

variable {n}

/-- It stays in the hyperplane. -/
theorem wallTurning_last (t : I) (i : Fin 1) : (wallTurning n t).1 i (Fin.last (n + 1)) = 0 := by
  change (1 - (t : ℝ)) * (Pi.single 0 1 : Fin (n + 1 + 1) → ℝ) (Fin.last (n + 1)) +
    (t : ℝ) * (Pi.single (cutDir n) 1 : Fin (n + 1 + 1) → ℝ) (Fin.last (n + 1)) = 0
  rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]),
    Pi.single_eq_of_ne (Fin.castSucc_ne_last _).symm]
  simp

/-- It starts at the first coordinate. -/
theorem wallTurning_zero : (wallTurning n 0).1 = fun _ ↦ Pi.single 0 1 :=
  funext fun _ ↦ by simp [wallTurning]

/-- It ends at the time of the cut. -/
theorem wallTurning_one : wallTurning n 1 = cutFraming n :=
  Subtype.ext (funext fun _ ↦ by simp [wallTurning, cutFraming])

variable (n)

/-- The intervals of the moving triangle and its profile over them are bounded. -/
theorem exists_bounds_triangle : ∃ R R' : ℝ, (∀ r p, |(triangleCubeGrid n).lo r 0 p| ≤ R ∧
      |(triangleCubeGrid n).hi r (Fin.last _) p| ≤ R) ∧
    ∀ X p, |X| ≤ R → -R' ≤ triangleProfile (X, p) := by
  have hb : ∀ f : C(I, ℝ), ∃ R, ∀ p, |f p| ≤ R := fun f ↦
    (isCompact_range f.continuous).isBounded.exists_norm_le.imp fun R h p ↦
      (Real.norm_eq_abs _).symm.trans_le (h _ (mem_range_self p))
  choose A hA using fun r ↦ hb ((triangleCubeGrid n).lo r 0)
  choose B hB using fun r ↦ hb ((triangleCubeGrid n).hi r (Fin.last _))
  obtain ⟨R, hR⟩ := (finite_range fun r ↦ max (A r) (B r)).bddAbove
  obtain ⟨R', hR'⟩ := (((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ).image
    (f := triangleProfile) (by
      have := continuous_shares.1
      unfold triangleProfile
      fun_prop)).isBounded.exists_norm_le
  refine ⟨R, R', fun r p ↦ ?_, fun X p hX ↦ ?_⟩
  · exact ⟨(hA r p).trans ((le_max_left _ _).trans (hR (mem_range_self r))),
      (hB r p).trans ((le_max_right _ _).trans (hR (mem_range_self r)))⟩
  · exact (abs_le.1 ((Real.norm_eq_abs _).symm.trans_le
      (hR' _ (mem_image_of_mem _ (mk_mem_prod (abs_le.1 hX) (mem_univ p)))))).1

/-- **The moving triangle is a model of the wall.** -/
theorem isWallModel_triangle :
    IsWallModel (triangleCubeGrid n) (timedRows (wallTurning n))
      (foldProfile n triangleProfile) (modelForm (wallTurning n) 0) := by
  obtain ⟨R, R', hgrid, hR'⟩ := exists_bounds_triangle n
  refine isWallModel_timedRows wallTurning_last (fun i h ↦ absurd h (Nat.not_lt_zero _))
    ⟨R, hgrid⟩ ⟨R', fun x p hx ↦ hR' _ p ?_⟩
  have h := hx (Fin.last n)
  exact abs_le.2 ⟨by linarith [(abs_le.1 (hgrid (Fin.last n).castSucc p).1).1, h.1],
    by linarith [(abs_le.1 (hgrid (Fin.last n).castSucc p).2).2, h.2]⟩

/-- The squares of the coordinates of the moving triangle are bounded. -/
theorem exists_sq_le_triangle : ∃ C, ∀ q : Coord (n + 1 + 1) × I,
    profileTimes (timedRows (wallTurning n)) (foldProfile n triangleProfile)
      (modelForm (wallTurning n) 0) q ∈ (triangleCubeGrid n).span q.2 →
    q.1 ⬝ᵥ q.1 ≤ C := by
  obtain ⟨R, R', hgrid, hR'⟩ := exists_bounds_triangle n
  refine ⟨R + R' + 2 * R ^ 2, fun q hq ↦ ?_⟩
  set B := wallTurning n q.2 with hB
  set b := B.1 0 with hb
  have hbb : (1 : ℝ) / 2 ≤ b ⬝ᵥ b := by
    rcases eq_or_ne (0 : Fin (n + 1 + 1)) (cutDir n) with e | e
    · simp [hb, hB, wallTurning, ← e, ← add_smul]
      norm_num
    · simp [hb, hB, wallTurning, dotProduct_add, e, e.symm]
      nlinarith [sq_nonneg (1 - 2 * (q.2 : ℝ))]
  have hX := hq (Fin.last n).castSucc
  rw [CobordismGeneral.Generation.profileTimes_castSucc,
    CobordismGeneral.Generation.timedRows_apply,
    CobordismGeneral.Generation.timedRow_apply_row B.1 q.1 (i := (0 : Fin 1)) (by simp),
    ← hb] at hX
  have hlast := (hq (Fin.last (n + 1))).2
  rw [CobordismGeneral.Generation.profileTimes_last] at hlast
  simp only [foldProfile, CobordismGeneral.Generation.timedRows_apply,
    CobordismGeneral.Generation.modelForm_apply] at hlast
  rw [CobordismGeneral.Generation.timedRow_apply_row B.1 q.1 (i := (0 : Fin 1)) (by simp),
    ← hb] at hlast
  set X := b ⬝ᵥ q.1 with hXdef
  have hXR : |X| ≤ R :=
    abs_le.2 ⟨by linarith [(abs_le.1 (hgrid (Fin.last n).castSucc q.2).1).1, hX.1],
      by linarith [(abs_le.1 (hgrid (Fin.last n).castSucc q.2).2).2, hX.2]⟩
  have hproj : CobordismGeneral.Generation.frameProjection B.1 q.1 = (X / (b ⬝ᵥ b)) • b := by
    have h := CobordismGeneral.Generation.frameProjection_eq_zero_of_rows (B := B.1)
      (u := q.1 - (X / (b ⬝ᵥ b)) • b) (funext fun i ↦ by
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [CobordismGeneral.Generation.framingRows_apply, ← hb, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ (by linarith : b ⬝ᵥ b ≠ 0)]
        exact sub_self _)
    rw [map_sub, map_smul, hb, CobordismGeneral.Generation.frameProjection_framing B.2,
      sub_eq_zero] at h
    exact h
  have hform : CobordismGeneral.Generation.modelBilin 0 B.1 q.1 q.1 =
      q.1 ⬝ᵥ q.1 - X / (b ⬝ᵥ b) * X := by
    rw [CobordismGeneral.Generation.modelBilin_apply, hproj]
    simp [sub_dotProduct, smul_dotProduct, hXdef]
  have hR := hR' X q.2 hXR
  have hq' : X / (b ⬝ᵥ b) * X ≤ 2 * R ^ 2 := by
    have hpos : 0 < b ⬝ᵥ b := by linarith
    have hXX : X ^ 2 ≤ R ^ 2 := sq_le_sq' (abs_le.1 hXR).1 (abs_le.1 hXR).2
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul_of_nonneg_left hbb (sq_nonneg R)]
  nlinarith [(abs_le.1 (hgrid (Fin.last (n + 1)) q.2).2).2, hlast, hform, hR, hq']

end Model

variable (n : ℕ)

/-- The positions on the wall of the moving triangle, from the marks to the coordinates. -/
abbrev triangleMark (q : Coord (n + 1 + 1) × I) : Fin (n + 1 + 1 + 1) → ℝ :=
  blendPlace (1 - (q.2 : ℝ)) q.1

/-- They suit the moving triangle. -/
theorem isWallPositions_triangleMark :
    IsWallPositions (profilePatches (timedRows (wallTurning n)) (foldProfile n triangleProfile)
      (modelForm (wallTurning n) 0) (triangleCubeGrid n) (standardFrame (n + 1) I)
        (some (0 : Fin 1))) (fun _ ↦ 1) fun _ ↦ triangleMark n := by
  have hw : ∀ p : I, 1 - (p : ℝ) ∈ Icc (0 : ℝ) 1 := fun p ↦
    ⟨by linarith [p.2.2], by linarith [p.2.1]⟩
  obtain ⟨C, hC⟩ := exists_sq_le_triangle n
  exact
    { pos := fun _ ↦ one_pos
      continuous := continuous_const
      apply_zero := fun _ q _ ↦ blendPlace_zero_slot _ q.1
      smooth := fun _ ↦ IsSmoothAlongFibres.of_contDiff_param contDiff_blendPlace
        (continuous_const.sub continuous_subtype_val) _
      bounded := fun _ ↦ by
        refine (((isCompact_closedBall (0 : Coord (n + 1 + 1)) (C + 1)).prod
          (isCompact_univ (X := I))).image ((contDiff_blendPlace (d := n + 1)).continuous.comp
            (f := fun q : Coord (n + 1 + 1) × I ↦ (q.1, 1 - (q.2 : ℝ)))
              (by fun_prop))).isBounded.subset ?_
        rintro _ ⟨q, hq, rfl⟩
        have hnn : 0 ≤ q.1 ⬝ᵥ q.1 := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
        refine ⟨q, ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg
          (by linarith [hC q hq])).2 fun i ↦ ?_), mem_univ _⟩, rfl⟩
        have hi : q.1 i * q.1 i ≤ q.1 ⬝ᵥ q.1 :=
          Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (q.1 j)) (Finset.mem_univ i)
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [hC q hq, hnn]
      bounded_last := fun _ ↦ (isWallModel_triangle n).bounded.imp fun _ hR q hq ↦ by
        simpa using hR q hq
      inj := fun _ _ e hN _ ↦ ⟨Subsingleton.elim (α := Fin 1) _ _,
        eq_of_blendPlace_eq (hw _) e hN⟩
      immersive := fun _ q _ v e hN _ ↦ eq_zero_of_fderiv_blendPlace (hw q.2) e hN }

/-- **The patches of the moving triangle on the wall**, the marks becoming the coordinates. -/
abbrev wallTriangle : Patches I (n + 1 + 1) 1 :=
  Transfer.wallPatches (profilePatches (timedRows (wallTurning n))
    (foldProfile n triangleProfile) (modelForm (wallTurning n) 0) (triangleCubeGrid n)
      (standardFrame (n + 1) I) (some (0 : Fin 1))) (fun _ ↦ 1) fun _ ↦ triangleMark n

/-- They are placed. -/
theorem isPlaced_wallTriangle : (wallTriangle n).IsPlaced (triangleCubeGrid n) :=
  (isWallPositions_triangleMark n).isPlaced (isProfileModel_triangle (wallTurning n)).isPlaced

/-- **They are wall framed.** -/
theorem isWallFramed_wallTriangle : IsWallFramed (wallTriangle n) := by
  refine isWallFramed_of_isCollarPatches (isPlaced_wallTriangle n)
    ((isWallPositions_triangleMark n).isCollarPatches
      (isProfileModel_triangle (wallTurning n)).isPlaced
      (fun i q _ _ ↦ Eventually.of_forall fun q' ↦
        ⟨(blendPlace_wallCoords _ q'.1).symm, ?_⟩)
      (fun i q _ _ j ↦ ?_) fun i q _ _ ↦ ⟨1, one_pos, rfl⟩)
  · show Function.update (profileTimes _ _ _ q') (Fin.last (n + 1))
      (profileTimes _ _ _ q' (Fin.last (n + 1)) - (1 * q'.1 (Fin.last (n + 1))) ^ 2) =
        profileTimes _ _ _ (Collar.wallCoords q'.1, q'.2)
    rw [(isWallModel_triangle n).profileTimes_eq q']
    simp
  · show (Pi.single j.castSucc (1 : ℝ) : Coord (n + 1 + 1)) (Fin.last (n + 1)) = 0
    rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne']

/-- **They avoid the ends.** -/
theorem avoidsEnds_wallTriangle (a : SimplexCategory)
    (g : C(Canon.TopologicalSimplex a.len, I)) :
    AvoidsEnds (labelled (isPlaced_wallTriangle n) (tag := zeroTag _)
      (fun _ ↦ continuousOn_const) g) := by
  intro p hp i j hj
  obtain ⟨k, u, hu, he⟩ := ((isPlaced_wallTriangle n).mem_total_family_iff g p).1 hp
  have ht : p.1.2 = profileTimes (timedRows (wallTurning n)) (foldProfile n triangleProfile)
      (modelForm (wallTurning n) 0) (u, g p.2) := by
    rw [← he]
    rfl
  rw [ht]
  exact notMem_Ioo_triangle (wallTurning n) (q := (u, g p.2)) hu hj

end CobordismProgram.Walls
