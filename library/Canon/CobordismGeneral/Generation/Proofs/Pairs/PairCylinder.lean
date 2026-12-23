import Canon.CobordismGeneral.Generation.Proofs.Legs.StraightData
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData
import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismGeneral.Generation.Proofs.Pairs.CellRead
import Canon.CobordismGeneral.Generation.Proofs.Slots.CellSlots
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.StarCover

/-!
# The moving long boxes of a step by pairs

Off the boundary the moving long boxes of a step by pairs are families of straight births: the
last two directions bend as in dimension two and zero lies between the two intervals of each
direction before.  On the boundary and at the end they have no critical points; at the middle
time they are outside the middle of the step and at the start outside the class before it.

## Main definitions

* `CobordismGeneral.Generation.longStraight`: the straight data.

## Main results

* `CobordismGeneral.Generation.isStraightBirth_longCubeGrid`, `bendFamilies_eq_family`: the
  straight births.
* `CobordismGeneral.Generation.bendFamilies_boundary`, `finish_bendFamilies_mem`,
  `bendFamilies_middle`, `mem_boundary_of_start_bendFamilies`: the classes of the moving boxes.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.Local (part corep Sub boundary vertexMap longVertices)
open CobordismLow.Local.DiagonalCylinder (start finish)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (pairProfile singReading)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Generation

variable {P : Type} [TopologicalSpace P] {j : ℕ} {d : Local.Index (j + 2)}

/-- A face of the long box off the boundary keeps the label and the outer ends. -/
theorem ends_of_notMem_boundary (z : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ d)
    (hz : Local.face z ∉ boundary 1 (cubeIndex (j + 2))) :
    (colour z).isSome ∧
      ∀ r, vertexMap z r 0 = (0 : Fin 2) ∧ vertexMap z r (Fin.last _) = (1 : Fin 2) := by
  obtain ⟨hl, hv⟩ := (notMem_boundary_iff (l := op (SimplexCategory.mk 0)) z).1 hz
  exact ⟨(isSome_colour_iff z).2 (Local.mem_labels.2 (hl 0)), hv⟩

/-- **The long box moves through straight births** of every index while it keeps label and
ends. -/
theorem isStraightBirth_longCubeGrid (kk : ℕ) (z : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ d)
    (hl : (colour z).isSome)
    (hv : ∀ r, vertexMap z r 0 = (0 : Fin 2) ∧ vertexMap z r (Fin.last _) = (1 : Fin 2)) :
    IsStraightBirth kk (faceGrid (k := cubeIndex (j + 2)) (longCubeGrid (P × I) j) z)
      (fun q ↦ pairProfile q.2.2 q.1) (ContinuousMap.const _ (-3)) (ContinuousMap.const _ 3) where
  fold := by
    let z' := planarMap (k := Local.unitIndex) (k' := fun r ↦ d.2.unop (lastDirections j r))
      fun r ↦ vertexMap z (lastDirections j r)
    have h := Sites.isStraightFold_bend (P := P) z' fun i ↦ hv (lastDirections j i)
    have hlast : ∀ r, (lastDirections j r : ℕ) = j + r := by
      intro r
      fin_cases r <;> simp [lastDirections]
    have e := fun r ↦ prefixGrid_cubeBox_last (Sites.pairGrid (P × I)) longVertices j
      (lastDirections j r) r (hlast r)
    rwa [show lastTwoGrid (faceGrid (k := cubeIndex (j + 2)) (longCubeGrid (P × I) j) z) =
      Sites.faceGrid (Sites.longGrid (P × I)) z' from MovingGrid.ext_ends
        (funext₂ fun r i ↦ (e r _).1) (funext₂ fun r i ↦ (e r _).2)]
  centre r hr s := by
    obtain ⟨h₀, h₁⟩ := hv r
    have h := zero_mem_prefixGrid_cubeBox (Sites.pairGrid (P × I)) longVertices j r hr s
    rw [mem_Ioo] at h
    change (prefixGrid _ j).lo r (cubeBox j longVertices r (vertexMap z r 0)) s < 0 ∧
      0 < (prefixGrid _ j).hi r (cubeBox j longVertices r (vertexMap z r (Fin.last _))) s
    rwa [h₀, h₁]
  untimed := (isBirthModel_longCubeGrid kk z).untimed hl
  row := (isBirthModel_longCubeGrid kk z).row hl

/-- The straight data of a long box which keeps label and ends, moving through a birth. -/
def longStraight {kk : ℕ} (B : C(P, FramingSpace kk (j + 2))) (h1 : 1 ≤ kk) (h2 : kk ≤ j + 2)
    (z : Local.Index.mk 1 (cubeIndex (j + 2)) ⟶ d)
    (hz : Local.face z ∉ boundary 1 (cubeIndex (j + 2))) :
    StraightData (P × I) (fun r ↦ (d.2.unop r).len) (Bridge.toCanonGamma.obj d.1).card kk where
  grid := faceGrid (k := cubeIndex (j + 2)) (longCubeGrid (P × I) j) z
  profile q := pairProfile q.2.2 q.1
  left := ContinuousMap.const _ (-3)
  right := ContinuousMap.const _ 3
  framing := cylinderFraming B
  colour := (colour z).get (ends_of_notMem_boundary z hz).1
  one_le := h1
  le_top := h2
  straight := isStraightBirth_longCubeGrid kk z (ends_of_notMem_boundary z hz).1
    (ends_of_notMem_boundary z hz).2

section Bend

variable {j k : ℕ} (hk : k + 1 ≤ j + 2) {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
  (z : (((corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2))) ⋙ tensorRight Δ[1]).obj c).obj l)

/-- The parameters of a simplex of moving boxes. -/
abbrev bendParam : C(Canon.TopologicalSimplex l.unop.len,
    FramingSpace (k + 1) (j + 2) × unitInterval) :=
  ((singReading _).read z.1.2).prodMk (edgeParam z.2)

/-- **Off the boundary the moving long boxes are straight births.** -/
theorem bendFamilies_eq_family (hz : ¬(part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) :
    (((bendFamilies j k hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _) =
      (longStraight (pairFraming j k) k.succ_pos hk z.1.1 hz).family
        (bendParam z) (a := l.unop) := by
  refine (bendFamilies_app j k hk z).trans (IsProfileModel.family_congr _ _ _ _ _ _
    (Option.some_get _).symm rfl (fun u s ↦ ?_) fun u s _ ↦ ⟨rfl, rfl⟩)
  rfl

include hk in
/-- The profile models of the moving long boxes. -/
theorem isProfileModel_bend :
    IsProfileModel (faceGrid (k := cubeIndex (j + 2))
        (longCubeGrid (FramingSpace (k + 1) (j + 2) × unitInterval) j) z.1.1)
      (timedRows (cylinderFraming (pairFraming j k)))
      (foldProfile j fun q : ℝ × (FramingSpace (k + 1) (j + 2) × unitInterval) ↦
        pairProfile q.2.2 q.1)
      (modelForm (cylinderFraming (pairFraming j k)) k) (standardFrame (j + 1) _)
      (colour z.1.1) :=
  (isBirthModel_longCubeGrid (k + 1) z.1.1).isProfileModel_standardFrame _ k.succ_pos hk

/-- **On the boundary the moving long boxes have no critical points.** -/
theorem bendFamilies_boundary (hz : (part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1) (n : ℕ) :
    (filtration (j + 1) n).Mem (((bendFamilies j k hk).app c).app l z) := by
  change HasCriticalPointsIn (CriticalData.IsInFiltration n)
    (((bendFamilies j k hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _)
  rw [bendFamilies_app]
  exact (isProfileModel_bend hk z).hasCriticalPointsIn_of_axis_zero
    (cylinderFraming (pairFraming j k)) (isBirthModel_longCubeGrid (k + 1) z.1.1).smooth
    (bendParam z) fun ho s X hlow hX hT hd _ _ _ ↦ absurd hd
      (deriv_pairProfile_ne_zero_of_mem_boundary z.1.1 hz ((isSome_colour_iff _).1 ho) hlow hX hT)

/-- **Off the boundary a critical point of the profile of a moving long box is one of the box.** -/
theorem bend_axis (hz : ¬(part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1)
    {p : FramingSpace (k + 1) (j + 2) × unitInterval} {X : ℝ}
    (hX : X ∈ Icc (-1 : ℝ) 1) (hd : deriv (fun x ↦ pairProfile p.2 x) X = 0) :
    (∀ r : Fin (j + 2), (r : ℕ) < j → (0 : ℝ) ∈ Ioo
      ((faceGrid (longCubeGrid (FramingSpace (k + 1) (j + 2) × I) j) z.1.1).lo r 0 p)
      ((faceGrid (longCubeGrid (FramingSpace (k + 1) (j + 2) × I) j) z.1.1).hi r (Fin.last _) p)) ∧
    X ∈ Ioo
      ((faceGrid (longCubeGrid (FramingSpace (k + 1) (j + 2) × I) j) z.1.1).lo
        (Fin.last j).castSucc 0 p)
      ((faceGrid (longCubeGrid (FramingSpace (k + 1) (j + 2) × I) j) z.1.1).hi
        (Fin.last j).castSucc (Fin.last _) p) ∧
    pairProfile p.2 X ∈ Ioo
      ((faceGrid (longCubeGrid (FramingSpace (k + 1) (j + 2) × I) j) z.1.1).lo
        (Fin.last (j + 1)) 0 p)
      ((faceGrid (longCubeGrid (FramingSpace (k + 1) (j + 2) × I) j) z.1.1).hi
        (Fin.last (j + 1)) (Fin.last _) p) := by
  have h := isStraightBirth_longCubeGrid (P := FramingSpace (k + 1) (j + 2)) (k + 1) z.1.1
    (ends_of_notMem_boundary _ hz).1 (ends_of_notMem_boundary _ hz).2
  obtain ⟨h₀, -, h₁⟩ := h.fold.inside p
  have hX' : X ∈ Icc (-3 : ℝ) 3 := ⟨le_trans (by norm_num) hX.1, hX.2.trans (by norm_num)⟩
  exact ⟨fun r hr ↦ h.centre r hr p, ⟨h₀.trans_le hX'.1, hX'.2.trans_lt h₁⟩,
    h.fold.window p X hX' hd⟩

/-- **At the middle time a moving long box off the boundary is outside the middle of the step.** -/
theorem bendFamilies_middle (s : Canon.TopologicalSimplex l.unop.len)
    (hz : ¬(part (boundary 1 (cubeIndex (j + 2)))).Mem z.1.1)
    (hs : (edgeParam z.2 s : ℝ) = 1 / 2) :
    ¬(criticalSub fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1)).Mem
      (((bendFamilies j k hk).app c).app l z) := by
  change ¬HasCriticalPointsIn (fun J : CriticalData (j + 2) ↦ J.IsBeforeBirths (k + 1))
    (((bendFamilies j k hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _)
  rw [bendFamilies_app]
  have hd : deriv (fun x ↦ pairProfile ((bendParam z s).2 : ℝ) x) 0 = 0 := by
    change deriv (pairProfile (edgeParam z.2 s : ℝ)) 0 = 0
    rw [(Sites.iteratedDeriv_pairProfile _ 0).1, hs]
    norm_num
  obtain ⟨hlow, hX, hT⟩ := bend_axis z hz (X := 0) ⟨by norm_num, by norm_num⟩ hd
  refine (isProfileModel_bend hk z).not_hasCriticalPointsIn_isBeforeBirths_of_axis
    (cylinderFraming (pairFraming j k)) (isBirthModel_longCubeGrid (k + 1) z.1.1).smooth
    (bendParam z) (ends_of_notMem_boundary _ hz).1 hlow hX hT hd ?_
  have h := (Sites.iteratedDeriv_pairProfile (edgeParam z.2 s : ℝ) 0).2.1
  rw [iteratedDeriv_succ, iteratedDeriv_one, mul_zero] at h
  exact h

end Bend

section Ends

variable {j k : ℕ} (hk : k + 1 ≤ j + 2) {c : Local.Index (j + 2)} {l : SimplexCategoryᵒᵖ}
  (y : ((corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2))).obj c).obj l)

/-- **At the end the moving long boxes have no critical points.** -/
theorem finish_bendFamilies_mem (n : ℕ) :
    (filtration (j + 1) n).Mem (((finish _ ≫ bendFamilies j k hk).app c).app l y) := by
  change HasCriticalPointsIn (CriticalData.IsInFiltration n)
    (((bendFamilies j k hk).app c).app l (((finish _).app c).app l y) :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _)
  rw [bendFamilies_app]
  let z := ((finish (corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2)))).app c).app l y
  refine (isProfileModel_bend hk z).hasCriticalPointsIn_of_forall_deriv_ne
    (cylinderFraming (pairFraming j k))
    (isBirthModel_longCubeGrid (k + 1) z.1.1).smooth (bendParam z) fun s X _ _ ↦ ?_
  change deriv (pairProfile (edgeParam (((finish _).app c).app l y).2 s : ℝ)) X ≠ 0
  rw [show (edgeParam (((finish _).app c).app l y).2 s : ℝ) = 1 from edgeParam_ι₁ y s]
  exact deriv_pairProfile_one_ne_zero X

/-- **At the start a long box off the boundary has a point of the upper index.** -/
theorem mem_boundary_of_start_bendFamilies
    (hy : (filtration (j + 1) (k + 1)).Mem (((start _ ≫ bendFamilies j k hk).app c).app l y)) :
    (part (boundary 1 (cubeIndex (j + 2)))).Mem y.1 := by
  by_contra hz
  revert hy
  let z := ((start (corep (Local.Index.mk 1 (cubeIndex (j + 2))) ⋙
    tensorRight (framingSimplices (k + 1) (j + 2)))).app c).app l y
  change ¬HasCriticalPointsIn (CriticalData.IsInFiltration (k + 1))
    (((bendFamilies j k hk).app c).app l z :
      StructuredFamily (fieldStructure (labelType (j + 2))) _ _ _)
  rw [bendFamilies_app]
  let s : Canon.TopologicalSimplex l.unop.len := stdSimplex.vertex 0
  have ht : (edgeParam z.2 s : ℝ) = 0 := edgeParam_ι₀ y s
  have hd : deriv (fun x ↦ pairProfile ((bendParam z s).2 : ℝ) x) (-1) = 0 := by
    change deriv (pairProfile (edgeParam z.2 s : ℝ)) (-1) = 0
    rw [(Sites.iteratedDeriv_pairProfile _ _).1, ht]
    norm_num
  obtain ⟨hlow, hX, hT⟩ := bend_axis z hz (X := -1) ⟨le_rfl, by norm_num⟩ hd
  refine (isProfileModel_bend hk z).not_hasCriticalPointsIn_isInFiltration_of_axis
    (cylinderFraming (pairFraming j k)) (isBirthModel_longCubeGrid (k + 1) z.1.1).smooth
    (bendParam z) (ends_of_notMem_boundary z.1.1 hz).1 hlow hX hT hd ?_
  have h := (Sites.iteratedDeriv_pairProfile (edgeParam z.2 s : ℝ) (-1)).2.1
  rw [iteratedDeriv_succ, iteratedDeriv_one] at h
  exact h.trans_le (by norm_num)

end Ends

end CobordismGeneral.Generation
