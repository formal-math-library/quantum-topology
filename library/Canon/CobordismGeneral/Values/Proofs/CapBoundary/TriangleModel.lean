import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Collar
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.CapTriangle

/-!
# The top of the corner of a pair moving to the collar of a minimum

In a pair of births of upper index one the top triangle of the corner has the last two intervals
of dimension two and zero outside the intervals of the earlier times.  It moves, as a model of a
birth without critical points of the last time, to the model of the parabola over the intervals
of the collar: the profile and the intervals move as in dimension two, the vector of the framing
moves to that of the time before the last, and the labels move to zero.

## Main definitions

* `CobordismGeneral.Values.triangleCubeGrid`: the moving intervals.
* `CobordismGeneral.Values.triangleMember`: the moving model as labelled families.

## Main results

* `CobordismGeneral.Values.isBirthModel_triangle`, `isRegular_of_level`: no critical points.
* `CobordismGeneral.Values.profileTimes_triangle_one`: the end has the times of the collar.
* `CobordismGeneral.Values.family_eq_triangleMember`: models with the data of the triangle start
  the path.
* `CobordismGeneral.Values.exists_turningPath`: a framing of one vector turns to the last but one
  coordinate.
-/

open CategoryTheory Simplicial Opposite Set Function Matrix Canon Canon.Bordism HigherCat
open CobordismLow (Patches MovingGrid)
open CobordismLow.Slices (IsRegular firstShare secondShare shares_mem continuous_shares
  triangleProfile triangleGrid mem_span_triangle triangleProfile_critical triangleProfile_cut)
open CobordismGeneral.Generation (Coord FramingSpace timedRows modelForm foldProfile framingLabel
  standardFrame IsBirthModel IsProfileModel profileTimes profilePatches)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The intervals of the top triangle moving to those of the collar. -/
def triangleCubeGrid (n : ℕ) : MovingGrid I (collarLen n) where
  lo := Fin.lastCases (fun _ ↦ triangleGrid.lo 1 0)
    (Fin.lastCases (fun j ↦ triangleGrid.lo 0 ⟨(j : ℕ), by
      have := j.2
      simpa [collarLen] using this⟩)
      fun _ j ↦ ⟨fun u ↦ 17 * (j : ℕ) - 9 + secondShare u * (7 - 14 * (j : ℕ)), by
        have := continuous_shares.2
        fun_prop⟩)
  hi := Fin.lastCases (fun _ ↦ triangleGrid.hi 1 0)
    (Fin.lastCases (fun j ↦ triangleGrid.hi 0 ⟨(j : ℕ), by
      have := j.2
      simpa [collarLen] using this⟩)
      fun _ j ↦ ⟨fun u ↦ 17 * (j : ℕ) - 8 + secondShare u * (7 - 14 * (j : ℕ)), by
        have := continuous_shares.2
        fun_prop⟩)
  lo_lt_hi r := by
    induction r using Fin.lastCases with
    | last =>
      intro j s
      simp only [Fin.lastCases_last]
      exact triangleGrid.lo_lt_hi 1 0 s
    | cast r =>
      induction r using Fin.lastCases with
      | last =>
        intro j s
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact triangleGrid.lo_lt_hi 0 _ s
      | cast r =>
        intro j s
        simp only [Fin.lastCases_castSucc, ContinuousMap.coe_mk]
        linarith
  monotone_lo r := by
    induction r using Fin.lastCases with
    | last => intro s j j' _; simp
    | cast r =>
      induction r using Fin.lastCases with
      | last =>
        intro s j j' h
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact triangleGrid.monotone_lo 0 s (Fin.mk_le_mk.2 h)
      | cast r =>
        intro s j j' h
        simp only [Fin.lastCases_castSucc, ContinuousMap.coe_mk]
        have h' : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
        nlinarith [(shares_mem s).2.1.1, (shares_mem s).2.1.2]
  monotone_hi r := by
    induction r using Fin.lastCases with
    | last => intro s j j' _; simp
    | cast r =>
      induction r using Fin.lastCases with
      | last =>
        intro s j j' h
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        exact triangleGrid.monotone_hi 0 s (Fin.mk_le_mk.2 h)
      | cast r =>
        intro s j j' h
        simp only [Fin.lastCases_castSucc, ContinuousMap.coe_mk]
        have h' : ((j : ℕ) : ℝ) ≤ (j' : ℕ) := Nat.cast_le.2 h
        nlinarith [(shares_mem s).2.1.1, (shares_mem s).2.1.2]

/-- Times over the intervals are over those of dimension two in the last two directions. -/
theorem vec_mem_span_triangle {s : I} {X Y : ℝ}
    (hX : X ∈ Ioo ((triangleCubeGrid n).lo (cutDir n) 0 s)
      ((triangleCubeGrid n).hi (cutDir n) (Fin.last _) s))
    (hY : Y ∈ Ioo ((triangleCubeGrid n).lo (levelDir n) 0 s)
      ((triangleCubeGrid n).hi (levelDir n) (Fin.last _) s)) :
    ![X, Y] ∈ triangleGrid.span s := by
  simp only [triangleCubeGrid, cutDir, levelDir, Fin.lastCases_castSucc, Fin.lastCases_last]
    at hX hY
  have hlast : (⟨(Fin.last (collarLen n (Fin.last n).castSucc) : ℕ), by simp [collarLen]⟩ : Fin 3) =
      Fin.last 2 := Fin.ext (by simp [collarLen])
  intro r
  fin_cases r
  · exact ⟨hX.1, hlast ▸ hX.2⟩
  · exact hY

/-- **The moving triangle is a model of a birth of upper index one.** -/
theorem isBirthModel_triangle :
    IsBirthModel 1 (triangleCubeGrid n) triangleProfile (some (0 : Fin 1)) where
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦ (1 - z.2) * (z.1 ^ 3 / 2 - 3 * z.1 / 2) + z.2 * z.1 ^ 2) (by fun_prop)
    (φ := firstShare) continuous_shares.1 univ
  untimed _ r hr i s := by
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 (show r ≠ Fin.last (n + 1) from fun h ↦ by
      rw [h] at hr; simp at hr)
    obtain ⟨r, rfl⟩ := Fin.exists_castSucc_eq.2 (show r ≠ Fin.last n from fun h ↦ by
      rw [h] at hr; simp at hr)
    have hi : (i : ℕ) < 2 := by
      have := i.2
      simpa [collarLen] using this
    obtain ⟨h₀, h₁⟩ := (shares_mem s).2.1
    simp only [triangleCubeGrid, Fin.lastCases_castSucc, ContinuousMap.coe_mk, mem_Icc, not_and_or,
      not_le]
    interval_cases (i : ℕ) <;> norm_num
    · right; linarith
    · left; linarith
  row _ r hr hr' := absurd hr' (by omega)
  first _ s X hX hY i hi := by
    refine triangleProfile_cut (j := ⟨(i : ℕ), ?_⟩) (vec_mem_span_triangle hX hY) ?_
    · have := i.2
      simpa [collarLen] using this
    · simpa [triangleCubeGrid, cutDir] using hi
  last _ s X hX hY hd := (triangleProfile_critical (vec_mem_span_triangle hX hY) hd).elim

variable (γ : C(I, FramingSpace 1 (n + 1 + 1)))

/-- The moving triangle is a profile model with the standard frame. -/
theorem isProfileModel_triangle :
    IsProfileModel (triangleCubeGrid n) (timedRows γ) (foldProfile n triangleProfile)
      (modelForm γ 0) (standardFrame (n + 1) I) (some (0 : Fin 1)) :=
  isBirthModel_triangle.isProfileModel_standardFrame γ le_rfl (by omega)

/-- The vector of the framing, moving to zero. -/
def triangleLabel : C(Coord (n + 1 + 1) × I, Fin (n + 1 + 1) → Coord (n + 1 + 1)) :=
  ⟨fun q ↦ (1 - (q.2 : ℝ)) • framingLabel γ q,
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (framingLabel γ).continuous⟩

variable {a : SimplexCategory}

/-- **The triangle moving to the parabola.** -/
def triangleMember (g : C(Canon.TopologicalSimplex a.len, I)) :
    StructuredFamily (fieldStructure (labelType (n + 1 + 1))) 1 (collarLen n) a :=
  (isProfileModel_triangle γ).family (triangleLabel γ).continuous.continuousOn g

/-- Patches over one interval of the last time have no critical point of it. -/
theorem isRegular_of_level {d : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {m : ℕ}
    {k : Fin (d + 1) → ℕ} {A : Patches P (d + 1) m} {D : MovingGrid P k} (hA : A.IsPlaced D)
    (hk : k (Fin.last d) = 0) (g : C(Canon.TopologicalSimplex a.len, P)) :
    IsRegular (hA.family g) := by
  intro p hp w
  obtain ⟨i, v, hv, he⟩ := (hA.mem_total_family_iff g p).1 hp
  have hlast : A.time i (v, g p.2) (Fin.last d) ∈
      Icc (D.lo (Fin.last d) 0 (g p.2)) (D.hi (Fin.last d) 0 (g p.2)) := by
    have h := hA.mem_span hv (Fin.last d)
    rw [show Fin.last (k (Fin.last d)) = 0 from Fin.ext hk] at h
    exact Ioo_subset_Icc_self h
  obtain ⟨x, hx⟩ := hA.regular hv (Fin.last d) 0 hlast w
  refine ⟨inclLinear (d + 1) A.coords (A.deriv i (v, g p.2) x), ?_, fun r hr ↦ hx r hr⟩
  show _ ∈ verticalTangent (hA.family g).total p
  rw [hA.total_family, hA.verticalTangent_piece g _ trivial hv he]
  exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ x)

/-- The index of the collar has one interval of the last time. -/
theorem collarLen_levelDir : collarLen n (Fin.last (n + 1)) = 0 := by
  simp [collarLen]

variable (n) in
/-- The framing by the coordinate of the time of the cut. -/
def cutFraming : FramingSpace 1 (n + 1 + 1) :=
  ⟨fun _ ↦ Pi.single (cutDir n) 1,
    linearIndependent_unique_iff.2 (Pi.single_ne_zero_iff.2 one_ne_zero)⟩

/-- **A framing of one vector turns to the time of the cut.** -/
theorem exists_turningPath (B : FramingSpace 1 (n + 1 + 1)) :
    ∃ γ : C(I, FramingSpace 1 (n + 1 + 1)), γ 0 = B ∧ γ 1 = cutFraming n := by
  obtain ⟨γ⟩ := ((joinedIn_coordinateTuple (k := 1) (by omega) B.2).trans
    (joinedIn_coordinateTuple (k := 1) (by omega) (cutFraming n).2).symm).joined_subtype
  exact ⟨γ.toContinuousMap, γ.source, γ.target⟩

/-- The projection to the time of the cut. -/
theorem frameProjection_cutFraming (u : Coord (n + 1 + 1)) :
    Generation.frameProjection (cutFraming n).1 u = Pi.single (cutDir n) (u (cutDir n)) := by
  have hrow : Generation.framingRows (cutFraming n).1 (u - u (cutDir n) • (cutFraming n).1 0) =
      0 := funext fun i ↦ by
    rw [Generation.framingRows_apply]
    simp [cutFraming, dotProduct_sub]
  have h := congrArg (u (cutDir n) • (cutFraming n).1 0 + ·)
    (Generation.frameProjection_eq_zero_of_rows hrow)
  rw [map_sub, map_smul, Generation.frameProjection_framing (cutFraming n).2] at h
  simpa [cutFraming, ← Pi.single_smul] using h

/-- The times of the end are those of the first stage of the collar. -/
theorem profileTimes_triangle_one (hγ : γ 1 = cutFraming n) (u : Coord (n + 1 + 1)) :
    profileTimes (timedRows γ) (foldProfile n triangleProfile) (modelForm γ 0) (u, (1 : I)) =
      collarTimes (u, (0 : I)) := by
  have hX : Generation.timedRow (γ 1).1 u (Fin.last n) = u (cutDir n) := by
    rw [Generation.timedRow_apply_row (γ 1).1 u (j := Fin.last n) (i := 0) (by simp), hγ]
    simp [cutFraming, cutDir]
  funext r
  induction r using Fin.lastCases with
  | last =>
    rw [Generation.profileTimes_last, foldProfile, Generation.timedRows_apply]
    dsimp only
    rw [hX,
      Generation.modelForm_apply, Generation.modelBilin_apply, hγ, frameProjection_cutFraming]
    change _ = collarTimes (u, (0 : I)) (levelDir n)
    rw [collarTimes_levelDir, Finset.sum_eq_zero fun i _ ↦ by rw [if_neg (Nat.not_lt_zero _)],
      sub_zero, sub_dotProduct, single_dotProduct]
    norm_num [triangleProfile, firstShare]
    ring
  | cast r =>
    rw [Generation.profileTimes_castSucc, Generation.timedRows_apply]
    induction r using Fin.lastCases with
    | last => exact hX.trans (collarTimes_cutDir (u, (0 : I))).symm
    | cast r =>
      rw [collarTimes_cube, Generation.timedRow_apply_untimed _ _ (by simp)]

/-- The intervals of the end are those of the first stage of the collar. -/
theorem triangleCubeGrid_one (r : Fin (n + 1 + 1)) (j : Fin (collarLen n r + 1)) :
    (triangleCubeGrid n).lo r j 1 = (collarGrid n).lo r j 0 ∧
      (triangleCubeGrid n).hi r j 1 = (collarGrid n).hi r j 0 := by
  have e : secondShare 1 = 1 := by norm_num [secondShare]
  induction r using Fin.lastCases with
  | last => norm_num [triangleCubeGrid, collarGrid, collarLo, collarHi, triangleGrid, e]
  | cast r =>
    induction r using Fin.lastCases with
    | last =>
      have hj : (j : ℕ) < 3 := by
        have := j.2
        simpa [collarLen] using this
      simp only [triangleCubeGrid, Fin.lastCases_castSucc, Fin.lastCases_last, collarGrid,
        collarLo, collarHi, triangleGrid, ContinuousMap.coe_mk, if_true, e, Set.Icc.coe_zero]
      interval_cases (j : ℕ) <;> norm_num
    | cast r =>
      simp only [triangleCubeGrid, Fin.lastCases_castSucc, collarGrid, collarLo, collarHi,
        ContinuousMap.coe_mk, e]
      constructor <;> ring

/-- **A model with the data of the top triangle starts the path.** -/
theorem family_eq_triangleMember {P : Type} [TopologicalSpace P] [T2Space P]
    {D : MovingGrid P (collarLen n)} {B : C(P, FramingSpace 1 (n + 1 + 1))} {μ : ℝ × P → ℝ}
    (h : IsProfileModel D (timedRows B) (foldProfile n μ) (modelForm B 0)
      (standardFrame (n + 1) P) (some (0 : Fin 1)))
    (g : C(Canon.TopologicalSimplex a.len, P))
    (hI : D.grid g = (triangleCubeGrid n).grid (ContinuousMap.const _ 0))
    (hB : ∀ s, B (g s) = γ 0) (hμ : ∀ X s, μ (X, g s) = triangleProfile (X, 0)) :
    h.family (framingLabel B).continuous.continuousOn g =
      triangleMember γ (ContinuousMap.const _ 0) := by
  refine h.family_congr _ g (isProfileModel_triangle γ) _ _ rfl hI (fun u s ↦ ?_)
    fun u s _ ↦ ⟨rfl, ?_⟩
  · simp only [profileTimes, Generation.profileLast, foldProfile, Generation.timedRows_apply,
      Generation.modelForm_apply, ContinuousMap.const_apply, hB, hμ]
  · change (1 - ((0 : I) : ℝ)) • framingLabel γ (u, 0) = framingLabel B (u, g s)
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
    simp only [framingLabel, ContinuousMap.coe_mk, hB]

end CobordismGeneral.Values
