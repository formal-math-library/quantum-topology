import Canon.CobordismGeneral.Generation.Proofs.Configuration.CubeCorner
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthMap
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.CornerPath

/-!
# Lowering the corner of a pair of index zero and one

The cube times the square of the corner of a cancelling pair of indices zero and one holds the
lower critical point and the inflection of the standard cubic along the first coordinate.
Lowering its upper interval of the last time below the origin keeps it among bordisms of index at
most zero, and its boundary stays without critical points.

## Main definitions

* `CobordismGeneral.Generation.cornerCubeGrid`: the moving intervals.
* `CobordismGeneral.Generation.cornerPath`: the path of cubes.

## Main results

* `CobordismGeneral.Generation.eq_one_of_critical_corner`: the only critical point.
* `CobordismGeneral.Generation.cornerPath_mem_filtration`, `cornerPath_mem_filtration_zero`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (Index boundary part corep vertexMap)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (cornerGrid cornerLo cornerHi intervalReading pairProfile
  pairProfile_zero_critical cornerHi_lt_pairProfile iteratedDeriv_pairProfile)
open CobordismGeneral.Values (coordinateTuple coordinateTuple_mem)
open scoped ContDiff unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable (j : ℕ)

/-- The intervals of the cube times the square of the corner, the upper one of the last time
lowered along the path. -/
def cornerCubeGrid : MovingGrid I fun r ↦ (cubeIndex (j + 2) r).len where
  lo := Fin.lastCases (cornerGrid.lo 1) (Fin.lastCases (cornerGrid.lo 0)
    fun _ c ↦ ContinuousMap.const I (![-9, 8] c))
  hi := Fin.lastCases (cornerGrid.hi 1) (Fin.lastCases (cornerGrid.hi 0)
    fun _ c ↦ ContinuousMap.const I (![-8, 9] c))
  lo_lt_hi r c t := by
    cases r using Fin.lastCases with
    | last => simpa using cornerGrid.lo_lt_hi 1 c t
    | cast r =>
      cases r using Fin.lastCases with
      | last => simpa using cornerGrid.lo_lt_hi 0 c t
      | cast r => change Fin 2 at c; fin_cases c <;> norm_num
  monotone_lo r t := by
    cases r using Fin.lastCases with
    | last => simpa using cornerGrid.monotone_lo 1 t
    | cast r =>
      cases r using Fin.lastCases with
      | last => simpa using cornerGrid.monotone_lo 0 t
      | cast r => simpa using CobordismLow.Sites.Exchange.monotone_pair (by norm_num : (-9 : ℝ) ≤ 8)
  monotone_hi r t := by
    cases r using Fin.lastCases with
    | last => simpa using cornerGrid.monotone_hi 1 t
    | cast r =>
      cases r using Fin.lastCases with
      | last => simpa using cornerGrid.monotone_hi 0 t
      | cast r => simpa using CobordismLow.Sites.Exchange.monotone_pair (by norm_num : (-8 : ℝ) ≤ 9)

/-- The left ends in the last direction. -/
@[simp]
theorem cornerCubeGrid_lo_last (c : Fin 2) :
    (cornerCubeGrid j).lo (Fin.last (j + 1)) c = cornerGrid.lo 1 c :=
  congrFun (Fin.lastCases_last (n := j + 1) (motive := fun _ ↦ Fin 2 → C(I, ℝ))) c

/-- The right ends in the last direction. -/
@[simp]
theorem cornerCubeGrid_hi_last (c : Fin 2) :
    (cornerCubeGrid j).hi (Fin.last (j + 1)) c = cornerGrid.hi 1 c :=
  congrFun (Fin.lastCases_last (n := j + 1) (motive := fun _ ↦ Fin 2 → C(I, ℝ))) c

/-- The left ends in the direction before the last. -/
@[simp]
theorem cornerCubeGrid_lo_castSucc_last (c : Fin 2) :
    (cornerCubeGrid j).lo (Fin.last j).castSucc c = cornerGrid.lo 0 c := by
  simp [cornerCubeGrid]

/-- The right ends in the direction before the last. -/
@[simp]
theorem cornerCubeGrid_hi_castSucc_last (c : Fin 2) :
    (cornerCubeGrid j).hi (Fin.last j).castSucc c = cornerGrid.hi 0 c := by
  simp [cornerCubeGrid]

/-- The left ends in the earlier directions. -/
@[simp]
theorem cornerCubeGrid_lo_castSucc (r : Fin j) (c : Fin 2) (t : I) :
    (cornerCubeGrid j).lo r.castSucc.castSucc c t = (![-9, 8] : Fin 2 → ℝ) c := by
  simp [cornerCubeGrid]

/-- The right ends in the earlier directions. -/
@[simp]
theorem cornerCubeGrid_hi_castSucc (r : Fin j) (c : Fin 2) (t : I) :
    (cornerCubeGrid j).hi r.castSucc.castSucc c t = (![-8, 9] : Fin 2 → ℝ) c := by
  simp [cornerCubeGrid]

/-- The framing by the first coordinate vector. -/
def cornerFraming : C(I, FramingSpace 1 (j + 2)) :=
  ContinuousMap.const _ ⟨coordinateTuple (by omega), coordinateTuple_mem (by omega)⟩

/-- The values of the framing are those of the first coordinate. -/
@[simp]
theorem cornerFraming_dotProduct (t : I) (l : Fin 1) (u : Coord (j + 2)) :
    (cornerFraming j t).1 l ⬝ᵥ u = u 0 := by
  obtain rfl : l = 0 := Subsingleton.elim _ _
  simp [cornerFraming, coordinateTuple, single_dotProduct]

/-- The standard cubic as a profile over the parameters of the path. -/
def cornerProfile (q : ℝ × I) : ℝ := pairProfile 0 q.1

/-- The profile is smooth along fibres. -/
theorem isSmoothAlongFibres_cornerProfile : IsSmoothAlongFibres cornerProfile univ :=
  IsSmoothAlongFibres.of_contDiff (by unfold pairProfile; fun_prop)

variable {j}

/-- **The conditions of a birth model hold on all faces of the cube.** -/
theorem isBirthModel_corner {d : Index (j + 2)}
    (z : Index.mk 1 (cubeIndex (j + 2)) ⟶ d) :
    IsBirthModel 1 (faceGrid (cornerCubeGrid j) z) cornerProfile (colour z) where
  smooth := isSmoothAlongFibres_cornerProfile
  untimed _ r hr i s := by
    obtain ⟨r, rfl⟩ : ∃ r' : Fin j, r'.castSucc.castSucc = r :=
      ⟨⟨r, by omega⟩, Fin.ext rfl⟩
    change 0 ∉ Icc ((cornerCubeGrid j).lo _ (vertexMap z _ i) s)
      ((cornerCubeGrid j).hi _ (vertexMap z _ i) s)
    generalize vertexMap z r.castSucc.castSucc i = c
    change Fin 2 at c
    rw [cornerCubeGrid_lo_castSucc, cornerCubeGrid_hi_castSucc]
    fin_cases c <;> norm_num
  row _ r h h' := absurd h' (by omega)
  first _ s X _ hT i hI := by
    change cornerProfile (X, s) ∈ Ioo
      ((cornerCubeGrid j).lo _ (vertexMap z _ 0) s)
      ((cornerCubeGrid j).hi _ (vertexMap z _ (Fin.last _)) s) at hT
    change X ∈ Icc ((cornerCubeGrid j).lo _ (vertexMap z _ i) s)
      ((cornerCubeGrid j).hi _ (vertexMap z _ i) s) at hI
    generalize vertexMap z (Fin.last j).castSucc i = c at hI
    generalize vertexMap z (Fin.last (j + 1)) 0 = a at hT
    generalize vertexMap z (Fin.last (j + 1)) (Fin.last _) = b at hT
    change Fin 2 at a b c
    rw [cornerCubeGrid_lo_castSucc_last, cornerCubeGrid_hi_castSucc_last] at hI
    rw [cornerCubeGrid_lo_last, cornerCubeGrid_hi_last] at hT
    replace hT : pairProfile 0 X ∈ Ioo (cornerLo s 1 a) (cornerHi s 1 b) := hT
    replace hI : X ∈ Icc (cornerLo s 0 c) (cornerHi s 0 c) := hI
    fin_cases c
    · exact absurd hT.2 (cornerHi_lt_pairProfile s.2.1 b (by simpa [cornerLo] using hI.1)
        (by simpa [cornerHi] using hI.2)).not_gt
    · have := CobordismLow.Sites.pairProfile_right (t := 0) le_rfl (by simpa [cornerLo] using hI.1)
      have := s.2.1
      fin_cases b <;> simp [cornerHi] at hT <;> linarith [hT.2]
  last _ s X _ _ hd i hI := by
    change cornerProfile (X, s) ∈ Icc ((cornerCubeGrid j).lo _ (vertexMap z _ i) s)
      ((cornerCubeGrid j).hi _ (vertexMap z _ i) s) at hI
    generalize vertexMap z (Fin.last (j + 1)) i = a at hI
    change Fin 2 at a
    rw [cornerCubeGrid_lo_last, cornerCubeGrid_hi_last] at hI
    replace hI : pairProfile 0 X ∈ Icc (cornerLo s 1 a) (cornerHi s 1 a) := hI
    have := s.2.1
    have := s.2.2
    rcases pairProfile_zero_critical hd with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at hI <;>
      fin_cases a <;> simp [cornerLo, cornerHi] at hI <;> linarith [hI.1, hI.2]

/-- **The cube gives profile models on all its faces.** -/
theorem isProfileModel_corner {d : Index (j + 2)} (z : Index.mk 1 (cubeIndex (j + 2)) ⟶ d) :
    IsProfileModel (faceGrid (cornerCubeGrid j) z) (timedRows (cornerFraming j))
      (foldProfile j cornerProfile) (modelForm (cornerFraming j) 0) (standardFrame (j + 1) I)
      (colour z) :=
  (isBirthModel_corner z).isProfileModel_standardFrame (cornerFraming j) le_rfl (by omega)

/-- A critical value of the profile over a face with zero over the box in front is that of the
minimum, and the face has both vertices in each direction. -/
theorem eq_one_of_critical_corner {d : Index (j + 2)} {z : Index.mk 1 (cubeIndex (j + 2)) ⟶ d}
    {s : I} {X : ℝ}
    (hlow : ∀ r : Fin (j + 2), (r : ℕ) < j → (0 : ℝ) ∈
      Ioo ((faceGrid (cornerCubeGrid j) z).lo r 0 s)
        ((faceGrid (cornerCubeGrid j) z).hi r (Fin.last _) s))
    (h0 : X ∈ Ioo ((faceGrid (cornerCubeGrid j) z).lo (Fin.last j).castSucc 0 s)
      ((faceGrid (cornerCubeGrid j) z).hi (Fin.last j).castSucc (Fin.last _) s))
    (h1 : cornerProfile (X, s) ∈ Ioo ((faceGrid (cornerCubeGrid j) z).lo (Fin.last (j + 1)) 0 s)
      ((faceGrid (cornerCubeGrid j) z).hi (Fin.last (j + 1)) (Fin.last _) s))
    (hcrit : deriv (fun x ↦ cornerProfile (x, s)) X = 0) :
    X = 1 ∧ ∀ r : Fin (j + 2), vertexMap z r 0 = (0 : Fin 2) ∧
      vertexMap z r (Fin.last _) = (1 : Fin 2) := by
  have hlow' : ∀ r : Fin j, vertexMap z r.castSucc.castSucc 0 = (0 : Fin 2) ∧
      vertexMap z r.castSucc.castSucc (Fin.last _) = (1 : Fin 2) := fun r ↦ by
    have h := hlow r.castSucc.castSucc r.2
    change (0 : ℝ) ∈ Ioo ((cornerCubeGrid j).lo _ (vertexMap z _ 0) s)
      ((cornerCubeGrid j).hi _ (vertexMap z _ (Fin.last _)) s) at h
    generalize vertexMap z r.castSucc.castSucc 0 = a at h
    generalize vertexMap z r.castSucc.castSucc (Fin.last _) = b at h
    change Fin 2 at a b
    rw [cornerCubeGrid_lo_castSucc, cornerCubeGrid_hi_castSucc] at h
    fin_cases a <;> fin_cases b <;> first | (exact ⟨rfl, rfl⟩) | (norm_num at h)
  change X ∈ Ioo ((cornerCubeGrid j).lo _ (vertexMap z _ 0) s)
    ((cornerCubeGrid j).hi _ (vertexMap z _ (Fin.last _)) s) at h0
  change pairProfile 0 X ∈ Ioo ((cornerCubeGrid j).lo _ (vertexMap z _ 0) s)
    ((cornerCubeGrid j).hi _ (vertexMap z _ (Fin.last _)) s) at h1
  suffices h : X = 1 ∧ (vertexMap z (Fin.last j).castSucc 0 = (0 : Fin 2) ∧
      vertexMap z (Fin.last j).castSucc (Fin.last _) = (1 : Fin 2)) ∧
      vertexMap z (Fin.last (j + 1)) 0 = (0 : Fin 2) ∧
        vertexMap z (Fin.last (j + 1)) (Fin.last _) = (1 : Fin 2) from
    ⟨h.1, fun r ↦ Fin.lastCases h.2.2 (fun r ↦ Fin.lastCases h.2.1 hlow' r) r⟩
  generalize vertexMap z (Fin.last j).castSucc 0 = a at h0
  generalize vertexMap z (Fin.last j).castSucc (Fin.last _) = b at h0
  generalize vertexMap z (Fin.last (j + 1)) 0 = a' at h1
  generalize vertexMap z (Fin.last (j + 1)) (Fin.last _) = b' at h1
  change Fin 2 at a b a' b'
  rw [cornerCubeGrid_lo_castSucc_last, cornerCubeGrid_hi_castSucc_last] at h0
  rw [cornerCubeGrid_lo_last, cornerCubeGrid_hi_last] at h1
  replace h0 : X ∈ Ioo (cornerLo s 0 a) (cornerHi s 0 b) := h0
  replace h1 : pairProfile 0 (X) ∈ Ioo (cornerLo s 1 a') (cornerHi s 1 b') := h1
  have := s.2.1
  have := s.2.2
  rcases pairProfile_zero_critical hcrit with ⟨hx, e⟩ | ⟨hx, e⟩ <;> rw [e] at h1 <;>
    rw [hx] at h0 <;> fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [cornerLo, cornerHi] at h0 h1 <;>
    first
      | (exact ⟨hx, ⟨rfl, rfl⟩, rfl, rfl⟩)
      | linarith

variable (j)

/-- **The path of cubes.** -/
def cornerPath : corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (labelType (j + 2)) :=
  birthMap (cornerFraming j) le_rfl (by omega) (𝟙 _) (fun x ↦ isBirthModel_corner x)
    intervalReading

variable {j} {d : Index (j + 2)} {l : SimplexCategoryᵒᵖ}
  (y : ((corep (Index.mk 1 (cubeIndex (j + 2))) ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj l)

/-- **The cubes have only minima.** -/
theorem cornerPath_mem_filtration :
    (filtration (j + 1) 1).Mem (((cornerPath j).app d).app l y) :=
  IsProfileModel.hasCriticalPointsIn_of_axis_zero (cornerFraming j) (isProfileModel_corner y.1)
    isSmoothAlongFibres_cornerProfile _ fun _ _ X hlow hX hT hd J hJ _ ↦
      J.isInFiltration_succ.2 <| Or.inl ⟨0, le_rfl, hJ.isMorse_of_pos <| by
        have e := (iteratedDeriv_pairProfile 0 X).2.1
        rw [iteratedDeriv_succ, iteratedDeriv_one] at e
        change 0 < deriv (deriv (pairProfile 0)) X
        rw [e, (eq_one_of_critical_corner hlow hX hT hd).1]
        norm_num⟩

/-- **The boundary of the cubes has no critical points.** -/
theorem cornerPath_mem_filtration_zero
    (hy : Local.face (y.1 : Index.mk 1 (cubeIndex (j + 2)) ⟶ d) ∈
      boundary 1 (cubeIndex (j + 2))) :
    (filtration (j + 1) 0).Mem (((cornerPath j).app d).app l y) := by
  refine IsProfileModel.hasCriticalPointsIn_of_axis_zero (cornerFraming j)
    (isProfileModel_corner y.1) isSmoothAlongFibres_cornerProfile _
    fun ho s X hlow hX hT hd J _ _ ↦ ?_
  obtain ⟨-, hv⟩ := eq_one_of_critical_corner hlow hX hT hd
  rw [boundary_cubeIndex] at hy
  refine absurd ⟨fun r ↦ ?_, Finset.eq_univ_of_forall fun β ↦ ?_⟩ hy
  · exact ⟨Finset.mem_image.2 ⟨0, Finset.mem_univ _, (hv r).1⟩,
      Finset.mem_image.2 ⟨Fin.last _, Finset.mem_univ _, (hv r).2⟩⟩
  · rw [Subsingleton.elim (α := Fin 1) β 0]
    exact (isSome_colour_iff _).1 ho

end CobordismGeneral.Generation
