import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CornerDeformation
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CornerPositions

/-!
# The positions of the round cap moved to the coordinates

The data of the round cap are kept and the positions of its points move from the marks to the
coordinates.  The time before the last is half the first coordinate and the last is one less than
the sum of the squares, so the points over the box stay bounded, and over the boundary of the
corner no point becomes critical.

## Main definitions

* `CobordismGeneral.Values.roundEndGrid`, `roundEndProfile`, `roundEndFraming`: the data.
* `CobordismGeneral.Values.roundPositions`: the path of caps.
* `CobordismGeneral.Values.coordinateCap`: the cap at the end.

## Main results

* `CobordismGeneral.Values.profileTimes_roundEnd`: the times.
* `CobordismGeneral.Values.IsPairsForm.to_coordinateCap`: **pairs with the standard cap are pairs
  with the cap with coordinate positions.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix HigherCat Canon
  Canon.Bordism
open CobordismLow
open CobordismLow.Local (Index part part_mono Sub Sub.homOfLE insertParam pairIndex)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (IsRegular regularSub)
open CobordismLow.Sites (intervalReading)
open CobordismGeneral.Generation
open CobordismGeneral.Assembly (IsCornerPairsForm)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

section Families

variable {d m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P] {L : Rows P d}
  {μ : (Fin d → ℝ) × P → ℝ} {B : Forms P d}
  {F : (Fin (d + 1) → ℝ) × P → Fin (d + 1) → Fin (d + 1) → ℝ} {k : Fin (d + 1) → ℕ}
  {D : MovingGrid P k} {o : Option (Fin m)} (h : IsProfileModel D L μ B F o) {R : ℝ}
  (hR : ∀ q, profileTimes L μ B q ∈ D.span q.2 → ‖q.1‖ ≤ R) (w : C(P, I))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The families have no critical point where no differential of the last time vanishes. -/
theorem isRegular_positionFamily
    (hd : ∀ q, profileTimes L μ B q ∈ D.span q.2 → o.isSome →
      ∃ v, profileDeriv L μ B q v (Fin.last d) ≠ 0) :
    IsRegular (positionFamily h hR w g).family := by
  intro p hp c
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_position h hR w).mem_total_family_iff g p).1 hp
  obtain ⟨v, hv⟩ := hd (u, g p.2) hu (by
    cases o
    · exact i.elim0
    · rfl)
  refine ⟨inclLinear (d + 1) (d + 1 + 1) ((positionPatches L μ B D o w).deriv i (u, g p.2)
    ((c (Fin.last d) / profileDeriv L μ B (u, g p.2) v (Fin.last d)) • v)), ?_, fun r hr ↦ ?_⟩
  · change _ ∈ verticalTangent ((isPlaced_position h hR w).family g).total p
    rw [(isPlaced_position h hR w).total_family,
      (isPlaced_position h hR w).verticalTangent_piece g _ trivial hu he]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
  · obtain rfl : r = Fin.last d := le_antisymm (Fin.le_last r) hr
    rw [show (positionPatches L μ B D o w).deriv i (u, g p.2) = _ from
      (hasFDerivAt_positionParam w h.smooth (u, g p.2)).fderiv]
    change profileDeriv L μ B (u, g p.2) _ (Fin.last d) = _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]

end Families

variable (j : ℕ)

/-- The framing of the round cap, at all parameters. -/
def roundEndFraming : C(I, FramingSpace 1 (j + 2)) :=
  (roundFraming j).comp (ContinuousMap.const I 1)

/-- The intervals of the round cap, at all parameters. -/
def roundEndGrid : MovingGrid I fun r ↦ (cubePairIndex j r).len :=
  cubeSqueezeGrid (roundGrid.comap (ContinuousMap.const I 1)) (ContinuousMap.const I 1) j

/-- The profile of the round cap, at all parameters. -/
def roundEndProfile (q : ℝ × I) : ℝ :=
  roundProfile (q.1, 1)

/-- The profile of the round cap fits its intervals. -/
theorem isCornerProfile_roundEnd :
    IsCornerProfile (roundGrid.comap (ContinuousMap.const I 1)) roundEndProfile where
  smooth := IsSmoothAlongFibres.of_contDiff_param
    (g := fun z : ℝ × ℝ ↦
      ((9 / 10 + 11 / 10 * (1 : ℝ)) * z.1 - 9 / 10 * (1 - (1 : ℝ))) ^ 2 - 1)
    (by fun_prop) continuous_subtype_val univ
  side _ := isCornerProfile_round.side 1
  middle _ := isCornerProfile_round.middle 1
  critical _ := isCornerProfile_round.critical 1
  bottom _ := isCornerProfile_round.bottom 1
  top _ := isCornerProfile_round.top 1

variable {j}

/-- The data give profile models on the corner. -/
theorem isProfileModel_roundEnd {d : Index (j + 2)} (z : Index.mk 1 (cubePairIndex j) ⟶ d)
    (hz : Local.face z ∈ cubeCorner j) :
    IsProfileModel (faceGrid (roundEndGrid j) z) (timedRows (roundEndFraming j))
      (foldProfile j roundEndProfile) (modelForm (roundEndFraming j) 0)
      (standardFrame (j + 1) I) (colour z) :=
  (isCornerProfile_roundEnd.isBirthModel (c := ContinuousMap.const I 1) z
    hz).isProfileModel_standardFrame (roundEndFraming j) le_rfl (by omega)

/-- The vector of the framing is half the first coordinate vector. -/
theorem roundEndFraming_apply (s : I) (i : Fin 1) :
    (roundEndFraming j s).1 i = Pi.single 0 (1 / 2) := by
  change (1 - ((1 : I) : ℝ) / 2) • (Pi.single 0 1 : Coord (j + 2)) = _
  rw [← Pi.single_smul]
  norm_num

/-- The projection on the framing is on the first coordinate. -/
theorem frameProjection_roundEndFraming (s : I) (u : Coord (j + 2)) :
    frameProjection (roundEndFraming j s).1 u = Pi.single 0 (u 0) := by
  have h₁ : frameProjection (roundEndFraming j s).1 (u - Pi.single 0 (u 0)) = 0 := by
    refine frameProjection_eq_zero_of_rows (funext fun i ↦ ?_)
    rw [framingRows_apply, roundEndFraming_apply, single_dotProduct]
    simp
  have h₂ : (Pi.single 0 (u 0) : Coord (j + 2)) = (2 * u 0) • (roundEndFraming j s).1 0 := by
    rw [roundEndFraming_apply, ← Pi.single_smul]
    exact congrArg _ (by rw [smul_eq_mul]; ring)
  rw [map_sub, sub_eq_zero] at h₁
  rw [h₁, h₂, map_smul, frameProjection_framing (roundEndFraming j s).2]

/-- **The times**: half the first coordinate before the last, the height of the paraboloid last,
zero before. -/
theorem profileTimes_roundEnd (q : Coord (j + 2) × I) :
    profileTimes (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
        (modelForm (roundEndFraming j) 0) q =
      Fin.snoc (Pi.single (Fin.last j) (q.1 0 / 2)) (q.1 ⬝ᵥ q.1 - 1) := by
  have hrow : timedRow (roundEndFraming j q.2).1 q.1 = Pi.single (Fin.last j) (q.1 0 / 2) := by
    funext r
    induction r using Fin.lastCases with
    | last =>
      rw [timedRow_apply_row _ _ (i := (0 : Fin 1)) (by simp), roundEndFraming_apply,
        single_dotProduct, Pi.single_eq_same]
      ring
    | cast r =>
      rw [timedRow_apply_untimed _ _ (by simp only [Fin.val_castSucc]; omega),
        Pi.single_eq_of_ne (Fin.castSucc_ne_last r)]
  funext r
  induction r using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last, profileTimes_last, foldProfile, timedRows_apply, hrow, modelForm_apply,
      modelBilin_apply, frameProjection_roundEndFraming]
    simp [roundEndProfile, roundProfile, sub_dotProduct, single_dotProduct]
    ring
  | cast r => rw [Fin.snoc_castSucc, profileTimes_castSucc, timedRows_apply, hrow]

/-- Points over the box have size at most two. -/
theorem norm_le_two_of_roundEnd (q : Coord (j + 2) × I)
    (hq : profileTimes (timedRows (roundEndFraming j)) (foldProfile j roundEndProfile)
      (modelForm (roundEndFraming j) 0) q ∈ (roundEndGrid j).span q.2) : ‖q.1‖ ≤ 2 := by
  obtain ⟨φ, hφ, -⟩ := exists_lastVertices (l := 1) (roundGrid.comap (ContinuousMap.const I 1)) j
    (Fin.last (j + 1)) 1 rfl
  have h := (hq (Fin.last (j + 1))).2
  rw [profileTimes_roundEnd, Fin.snoc_last, roundEndGrid,
    (cubeSqueezeGrid_of_le (Nat.le_succ j) _).2, (hφ _).2] at h
  have hle : roundGrid.hi 1 (φ (Fin.last _)) 1 ≤ roundGrid.hi 1 (Fin.last _) 1 :=
    roundGrid.monotone_hi 1 1 (Fin.le_last _)
  have htop : roundGrid.hi 1 (Fin.last _) 1 = 3 := by
    change roundHi 1 1 (2 : Fin 3) = 3
    simp [roundHi]
  refine (pi_norm_le_iff_of_nonneg two_pos.le).2 fun i ↦ ?_
  have hi : q.1 i * q.1 i ≤ q.1 ⬝ᵥ q.1 :=
    Finset.single_le_sum (fun r _ ↦ mul_self_nonneg (q.1 r)) (Finset.mem_univ i)
  have h' : q.1 ⬝ᵥ q.1 - 1 < 3 := htop ▸ (lt_of_lt_of_le h hle)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

variable (j)

/-- The weight falling from one to zero. -/
abbrev fallingWeight : C(I, I) :=
  ⟨unitInterval.symm, unitInterval.continuous_symm⟩

/-- **The path from the round cap to coordinate positions.** -/
def roundPositions : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    fieldBord (frameType (j + 2) (j + 2)) :=
  positionMap fallingWeight (part (cubeCorner j)).ι (fun x ↦ isProfileModel_roundEnd _ x.2)
    norm_le_two_of_roundEnd intervalReading

/-- Over the boundary of the corner the path has no critical points. -/
def roundPositionsBoundary :
    (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram :=
  Sub.lift (Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
    roundPositions j) _ fun {_ _} y ↦ by
      change IsRegular (positionFamily
        (isProfileModel_roundEnd _ (cubeCornerBoundary_le j y.1.2))
        (norm_le_of_face norm_le_two_of_roundEnd _) fallingWeight (intervalReading.read y.2)).family
      refine isRegular_positionFamily _ _ _ _ fun q hq ho ↦ ?_
      by_contra hne
      push Not at hne
      obtain ⟨hfix, hl, hd⟩ := critical_foldModel (i := 0) (roundEndFraming j)
        isCornerProfile_roundEnd.smooth hne
      refine isCornerProfile_roundEnd.deriv_ne_zero (c := ContinuousMap.const I 1) _ y.1.2 ho
        (fun r hr ↦ ?_) ?_ ?_ hd
      · have h₀ := hq ⟨r, by omega⟩
        obtain ⟨r', rfl⟩ : ∃ r' : Fin (j + 1), r = r'.castSucc :=
          ⟨⟨r, by omega⟩, Fin.ext rfl⟩
        rw [profileTimes_castSucc, timedRows_apply,
          timedRow_apply_untimed _ _ (by simp only [Fin.val_castSucc] at hr; omega)] at h₀
        exact h₀
      · have h₀ := hq (Fin.last j).castSucc
        rw [profileTimes_castSucc, timedRows_apply,
          timedRow_apply_row _ _ (i := Fin.last 0) (by simp)] at h₀
        exact h₀
      · have h₀ := hq (Fin.last (j + 1))
        rwa [profileTimes_last_of_axis (roundEndFraming j) hfix hl] at h₀

/-- The boundary is that of the path. -/
theorem roundPositionsBoundary_ι :
    roundPositionsBoundary j ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
      Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
        roundPositions j :=
  rfl

/-- **The round cap with coordinate positions.** -/
def coordinateCap : (part (cubeCorner j)).toDiagram ⟶ fieldBord (frameType (j + 2) (j + 2)) :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ roundPositions j

/-- The boundary of the cap with coordinate positions. -/
def coordinateCapBoundary : (part (cubeCornerBoundary j)).toDiagram ⟶
    (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
    roundPositionsBoundary j

/-- The path starts at the round cap. -/
theorem roundPositions_start :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ roundPositions j =
      roundCap j := by
  have h := insertParam_birthMap_congr (B := roundEndFraming j) (B' := roundFraming j)
    (D := roundEndGrid j) (D' := cubeSqueezeGrid roundGrid (ContinuousMap.id I) j)
    (μ := roundEndProfile) (μ' := roundProfile)
    (ρ := (part (cubeCorner j)).ι) (ρ' := (part (cubeCorner j)).ι)
    (hρ := fun x ↦ isCornerProfile_roundEnd.isBirthModel (c := ContinuousMap.const I 1) _ x.2)
    (hρ' := fun x ↦ isCornerProfile_round.isBirthModel (c := ContinuousMap.id I) _ x.2)
    (Rd := intervalReading) (Rd' := intervalReading)
    le_rfl (Nat.le_add_left 1 (j + 1)) (φ := 𝟙 _) (Category.id_comp _)
    (s := SSet.stdSimplex.obj₀Equiv.symm 0) (s' := SSet.stdSimplex.obj₀Equiv.symm 1)
    intervalReading_read.1 intervalReading_read.2 rfl (fun r i ↦ ?_) (fun r i ↦ ?_) fun _ ↦ rfl
  · refine Eq.trans ?_ ((congrArg (· ≫ forgetLabels (j + 2)) h).trans
      (congrArg (· ≫ forgetLabels (j + 2)) (Category.id_comp _)))
    exact insertParam_positionMap_one fallingWeight (part (cubeCorner j)).ι
      (fun x ↦ isProfileModel_roundEnd _ x.2) norm_le_two_of_roundEnd intervalReading
      intervalReading_read.1 (congrArg Subtype.val unitInterval.symm_zero)
      (framingLabel (roundEndFraming j))
  · change (if _ then _ else _) = (if _ then _ else _)
    rw [(prefixGrid_congr (D := roundGrid.comap (ContinuousMap.const I 1)) (D' := roundGrid)
      (p := 0) (p' := 1) (fun _ _ ↦ ⟨rfl, rfl⟩) j r i).1]
    rfl
  · change (if _ then _ else _) = (if _ then _ else _)
    rw [(prefixGrid_congr (D := roundGrid.comap (ContinuousMap.const I 1)) (D' := roundGrid)
      (p := 0) (p' := 1) (fun _ _ ↦ ⟨rfl, rfl⟩) j r i).2]
    rfl

variable {j} {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}

/-- **Pairs with the standard cap are pairs with the cap with coordinate positions.** -/
theorem IsPairsForm.to_coordinateCap (hC : IsSymmetricMonoidalComplete C)
    (hP : IsCornerPairsForm j C hC) :
    IsPairsForm (Z := Local.model C)
      (v := coordinateCapBoundary j) (i := Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))
      (a := (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι) (c := coordinateCap j)
      (w := by rw [coordinateCapBoundary, Category.assoc, roundPositionsBoundary_ι,
        ← Category.assoc, ← Local.insertParam_naturality, Category.assoc]; rfl)
      (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
  have w₀ : (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
      roundPositionsBoundary j) ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ roundCap j := by
    rw [Category.assoc, roundPositionsBoundary_ι, ← Category.assoc, ← Local.insertParam_naturality,
      Category.assoc, roundPositions_start]
  have hv : roundCapBoundary j =
      insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        roundPositionsBoundary j := by
    refine (cancel_mono (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι).1
      (Eq.trans ?_ w₀.symm)
    rw [roundCapBoundary, Category.assoc, cornerModelBoundary_ι, ← Category.assoc,
      ← Local.insertParam_naturality, Category.assoc]
    rfl
  have key {c₀} {v₀ : (part (cubeCornerBoundary j)).toDiagram ⟶
        (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).toDiagram}
      {u₀ : v₀ ≫ (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₀}
      (hv₀ : v₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        roundPositionsBoundary j)
      (hc : c₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        roundPositions j)
      (hP₀ : IsPairsForm (Z := Local.model C) u₀
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)))
      (u₁ : (insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
          roundPositionsBoundary j) ≫
            (regularSub (fieldStructure (frameType (j + 2) (j + 2)))).ι =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫
          insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
            roundPositions j) :
      IsPairsForm (Z := Local.model C) u₁
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC (cubeAll Local.pairCorner j)) := by
    subst hv₀ hc
    exact IsPairsForm.of_path hC (roundPositions j) (roundPositionsBoundary j)
      (roundPositionsBoundary_ι j) _ _ hP₀ u₁
  exact key hv (roundPositions_start j).symm (IsPairsForm.to_roundCap hC hP) _

end CobordismGeneral.Values
