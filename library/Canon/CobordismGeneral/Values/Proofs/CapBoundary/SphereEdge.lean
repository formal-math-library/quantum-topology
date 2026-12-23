import Canon.CobordismGeneral.Slices.Proofs.Slice
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.Collar
import Canon.CobordismGeneral.Values.Proofs.CapBoundary.UpperEnds

/-!
# The cut sphere

The slice of the last collar on its middle level is the unit sphere of the first `n + 1` positions
and the time of the cut, each point carrying itself as direction and the projections of the
standard vectors as tangential parts.

## Main definitions

* `CobordismGeneral.Values.sphereValue`: the values of the sphere.
* `CobordismGeneral.Values.sphereEdge`: the slice of the last collar.

## Main results

* `CobordismGeneral.Values.mem_total_sphereEdge`, `value_sphereEdge`: its points and values.
-/

open CategoryTheory Set Function Canon.Bordism Matrix
open CobordismLow (Patches MovingGrid)
open CobordismLow.Opens (value)
open CobordismLow.Slices (levelPoint middle mem_total_sliceFamily)
open CobordismGeneral.Slices (slicedType slice sliceValue lastTimes levelPart dropVec)
open scoped unitInterval

noncomputable section

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- The value of the sphere at a point. -/
def sphereValue (b : Fin (n + 1 + 1) → ℝ) (hb : b ⬝ᵥ b = 1) : (slicedType (n + 1)).Value :=
  (sphereTuple b, ⟨b, fun h ↦ by simp [h] at hb⟩)

/-- The coordinates along the turned frame at the last stage. -/
def sphereDirection (v : Fin (n + 1 + 1) → ℝ) : Fin (n + 1 + 1) → ℝ :=
  Fin.lastCases (v (cutDir n))
    (Fin.lastCases (-v (levelDir n)) fun i ↦ v i.castSucc.castSucc)

/-- The vector with given coordinates along the turned frame at the last stage. -/
def sphereCoord (b : Fin (n + 1 + 1) → ℝ) : Fin (n + 1 + 1) → ℝ :=
  Fin.lastCases (-b (cutDir n))
    (Fin.lastCases (b (levelDir n)) fun i ↦ b i.castSucc.castSucc)

/-- The coordinates of the vector with given ones. -/
theorem sphereDirection_sphereCoord (b : Fin (n + 1 + 1) → ℝ) :
    sphereDirection (sphereCoord b) = b := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [sphereDirection, sphereCoord]
  | cast j =>
    induction j using Fin.lastCases with
    | last => simp [sphereDirection, sphereCoord]
    | cast j => simp [sphereDirection, sphereCoord]

/-- The coordinates keep the inner product. -/
theorem sphereDirection_dotProduct (v w : Fin (n + 1 + 1) → ℝ) :
    sphereDirection v ⬝ᵥ sphereDirection w = v ⬝ᵥ w := by
  simp only [dotProduct, Fin.sum_univ_castSucc, sphereDirection, Fin.lastCases_last,
    Fin.lastCases_castSucc, cutDir, levelDir]
  ring

/-- The turned frame has the standard coordinates. -/
theorem sphereDirection_collarTurn (j : Fin (n + 1 + 1)) :
    sphereDirection (collarTurn 1 j) = Pi.single j 1 := by
  have h₁ : (Fin.last n).castSucc ≠ Fin.last (n + 1) := Fin.castSucc_ne_last _
  induction j using Fin.lastCases with
  | last =>
    have e : collarTurn (n := n) 1 (Fin.last (n + 1)) = Pi.single (Fin.last n).castSucc 1 := by
      simp [collarTurn, cutDir, levelDir, h₁.symm]
    rw [e]
    funext i
    induction i using Fin.lastCases with
    | last => simp [sphereDirection]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp [sphereDirection, Pi.single_apply, Fin.ext_iff]
      | cast i =>
        simp [sphereDirection, Pi.single_apply, Fin.ext_iff, i.isLt.ne,
          (Nat.lt_succ_of_lt i.isLt).ne]
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      have e : collarTurn (n := n) 1 (Fin.last n).castSucc = -Pi.single (Fin.last (n + 1)) 1 := by
        simp [collarTurn, cutDir, levelDir]
      rw [e]
      funext i
      induction i using Fin.lastCases with
      | last => simp [sphereDirection, Pi.single_apply, Fin.ext_iff]
      | cast i =>
        induction i using Fin.lastCases with
        | last => simp [sphereDirection, Pi.single_apply, Fin.ext_iff]
        | cast i =>
          simp [sphereDirection, Pi.single_apply, Fin.ext_iff, i.isLt.ne,
            (Nat.lt_succ_of_lt i.isLt).ne]
    | cast j =>
      have e : collarTurn (n := n) 1 j.castSucc.castSucc = Pi.single j.castSucc.castSucc 1 :=
        (if_neg (fun h ↦ (Fin.castSucc_ne_last j) (Fin.castSucc_injective _ h))).trans
          (if_neg (Fin.castSucc_ne_last _))
      rw [e]
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp [sphereDirection, Pi.single_apply, Fin.ext_iff, j.isLt.ne',
          (Nat.lt_succ_of_lt j.isLt).ne']
      | cast i =>
        induction i using Fin.lastCases with
        | last =>
          simp [sphereDirection, Pi.single_apply, Fin.ext_iff, j.isLt.ne',
            (Nat.lt_succ_of_lt j.isLt).ne']
        | cast i => simp [sphereDirection, Pi.single_apply, Fin.ext_iff]

/-- A vector of the last collar, seen on the level, by its coordinates. -/
theorem dropVec_incl_collar (v : Fin (n + 1 + 1) → ℝ) (c : ℝ) :
    dropVec (inclLinear (n + 1 + 1) (n + 1 + 1) (collarShift 1 v,
      Pi.single (cutDir n) (v (cutDir n)) + Pi.single (levelDir n) c)) =
      sphereIncl n (sphereDirection v) := by
  refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_)
  · simp only [dropVec, LinearMap.coe_mk, AddHom.coe_mk, sphereIncl_apply, inclLinear,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_pi']
    by_cases hj : j < n + 1
    · rw [dif_pos (Nat.lt_succ_of_lt hj), dif_pos hj]
      obtain ⟨a, rfl⟩ : ∃ a : Fin (n + 1), (a : ℕ) = j := ⟨⟨j, hj⟩, rfl⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.proj_apply]
      rw [show (⟨(a : ℕ), Nat.lt_succ_of_lt hj⟩ : Fin (n + 1 + 1)) = a.castSucc from rfl,
        show (⟨(a : ℕ), hj⟩ : Fin (n + 1)) = a from rfl]
      induction a using Fin.lastCases with
      | last => simp [sphereDirection, collarShift]
      | cast a =>
        simp [sphereDirection, collarShift, Fin.ext_iff, a.isLt.ne,
          (Nat.lt_succ_of_lt a.isLt).ne]
    · rw [dif_neg hj]
      by_cases hj' : j < n + 1 + 1
      · rw [dif_pos hj']
        obtain rfl : j = n + 1 := by omega
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.proj_apply]
        rw [show (⟨n + 1, hj'⟩ : Fin (n + 1 + 1)) = levelDir n from rfl]
        simp [collarShift, cutDir_ne_levelDir.symm]
      · rw [dif_neg hj']
        simp
  · simp only [dropVec, LinearMap.coe_mk, AddHom.coe_mk, sphereIncl_apply, inclLinear,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
    induction i using Fin.lastCases with
    | last => simp [sphereDirection]
    | cast i => simp [Fin.ext_iff, i.isLt.ne, (Nat.lt_succ_of_lt i.isLt).ne]

variable (n) in
/-- **The cut sphere**: the slice of the last collar. -/
def sphereEdge : StructuredFamily (fieldStructure (slicedType (n + 1))) 1
    (fun i : Fin (n + 1) ↦ collarLen n i.castSucc) (SimplexCategory.mk 0) :=
  slice (collarMember (ContinuousMap.const _ 1)) (isRegular_collarMember _)

/-- The middle level of the last collar. -/
theorem middle_collar (s : Canon.TopologicalSimplex 0) :
    middle (collarMember (n := n) (a := SimplexCategory.mk 0)
      (ContinuousMap.const _ 1)).family.intervals s = 1 / 2 := by
  change (collarLo ((1 : I) : ℝ) (levelDir n) 0 +
    collarHi ((1 : I) : ℝ) (levelDir n) (Fin.last (collarLen n (levelDir n))).val) / 2 = _
  norm_num [collarLo, collarHi, levelDir]

/-- A point of the last collar on the middle level has unit coordinates, which give its place. -/
theorem exists_sphereCoord {p : Point (n + 1) 0}
    (hp : p ∈ (sphereEdge n).family.total) :
    ∃ v : Fin (n + 1 + 1) → ℝ, (v, (1 : I)) ∈ (collarPatches n).dom (0 : Fin 1) ∧
      (collarPatches n).point (0 : Fin 1) (v, 1) = (levelPoint
        (middle (collarMember (n := n) (a := SimplexCategory.mk 0)
          (ContinuousMap.const _ 1)).family.intervals) p).1 ∧
      v ⬝ᵥ v = 1 ∧ p.1 = sphereIncl n (sphereDirection v) := by
  obtain ⟨i, v, hv, he⟩ := ((isPlaced_collar n).mem_total_family_iff _ _).1
    ((mem_total_sliceFamily (h := isRegular_collarMember _) _).1 hp)
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨v, hv, he, ?_, ?_⟩
  · have h := congrFun (congrArg Prod.snd he) (levelDir n)
    change collarTimes (v, (1 : I)) (Fin.last (n + 1)) = (Fin.snoc p.1.2 (middle (collarMember
      (n := n) (a := SimplexCategory.mk 0) (ContinuousMap.const _ 1)).family.intervals p.2) :
        Fin (n + 1 + 1) → ℝ) (Fin.last (n + 1)) at h
    rw [Fin.snoc_last, middle_collar, collarTimes_levelDir] at h
    norm_num at h
    linarith
  · have h := congrArg dropVec he
    change dropVec (inclLinear (n + 1 + 1) (n + 1 + 1) (collarShift ((1 : I) : ℝ) v,
      collarTimes (v, (1 : I)))) = _ at h
    rw [Set.Icc.coe_one, collarTimes, dropVec_incl_collar] at h
    exact (h.trans (congrArg Prod.fst (Slices.dropPoint_levelPoint _ p))).symm

/-- **The points of the cut sphere.** -/
theorem mem_total_sphereEdge {p : Point (n + 1) 0} :
    p ∈ (sphereEdge n).family.total ↔ ∃ b : Fin (n + 1 + 1) → ℝ, b ⬝ᵥ b = 1 ∧
      p.1 = sphereIncl n b := by
  refine ⟨fun hp ↦ ?_, ?_⟩
  · obtain ⟨v, -, -, hv, he⟩ := exists_sphereCoord hp
    exact ⟨_, (sphereDirection_dotProduct v v).trans hv, he⟩
  rintro ⟨b, hb, he⟩
  set v := sphereCoord b
  have hv : v ⬝ᵥ v = 1 := by
    rw [← sphereDirection_dotProduct, sphereDirection_sphereCoord, hb]
  refine (mem_total_sliceFamily (h := isRegular_collarMember _) _).2
    (((isPlaced_collar n).mem_total_family_iff _ _).2
    ⟨(0 : Fin 1), v, mem_span_collar.2 ?_, ?_⟩)
  · have hc : v (cutDir n) * v (cutDir n) ≤ v ⬝ᵥ v :=
      Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ _)
    simp only [ContinuousMap.const_apply, Set.Icc.coe_one, hv, mem_Ioo]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  · have h := dropVec_incl_collar v ((1 - (1 : ℝ) / 2) * (v ⬝ᵥ v))
    rw [sphereDirection_sphereCoord, ← he] at h
    refine Prod.ext ((congrArg Prod.fst h :)) (funext fun i ↦ ?_)
    induction i using Fin.lastCases with
    | cast i =>
      exact (congrFun (congrArg Prod.snd h :) i).trans
        (Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ i).symm
    | last =>
      refine Eq.trans ?_ (Eq.trans (Fin.snoc_last (α := fun _ ↦ ℝ) _ _)
        (middle_collar p.2)).symm
      change collarTimes (v, (1 : I)) (levelDir n) = _
      rw [collarTimes_levelDir, hv]
      norm_num

/-- The value at a point of a cut. -/
theorem value_slice {N m : ℕ} {k : Fin (N + 1) → ℕ} {a : SimplexCategory}
    (z : StructuredFamily (framingStructure (N + 1)) m k a)
    (h : CobordismLow.Slices.IsRegular z.family) (p : (slice z h).family.total) :
    value (slice z h) p = sliceValue ((z.str : Framing z.family.total).vec (Slices.levelBase h p))
      (Slices.lastTimes_ne_zero h _ _) :=
  rfl

/-- **The value at a point of the cut sphere.** -/
theorem value_sphereEdge (p : (sphereEdge n).family.total) {b : Fin (n + 1 + 1) → ℝ}
    (hb : b ⬝ᵥ b = 1) (he : p.1.1 = sphereIncl n b) :
    value (sphereEdge n) p = sphereValue b hb := by
  obtain ⟨v, hv, hpoint, hv1, hv2⟩ := exists_sphereCoord p.2
  obtain rfl : b = sphereDirection v := by
    simpa only [sphereCoords_sphereIncl] using congrArg sphereCoords (he.symm.trans hv2)
  set w : Fin (n + 1 + 1) → Ambient (n + 1 + 1) := collarFrame (v, 1)
  have hw : ∀ j, lastTimes w j = sphereDirection v j := fun j ↦ by
    change (collarFrame (v, (1 : I)) j).2 (levelDir n) = _
    rw [collarFrame, deriv_collar]
    simp only [Set.Icc.coe_one]
    change (Pi.single (cutDir n) _ + Pi.single (levelDir n) _ : Fin (n + 1 + 1) → ℝ)
      (levelDir n) = _
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne cutDir_ne_levelDir.symm, zero_add,
      ← sphereDirection_dotProduct, sphereDirection_collarTurn, dotProduct_single]
    ring
  have hd : ∀ j, dropVec (w j) = sphereIncl n (Pi.single j 1) := fun j ↦ by
    change dropVec (collarFrame (v, (1 : I)) j) = _
    rw [collarFrame, deriv_collar, ← sphereDirection_collarTurn]
    exact dropVec_incl_collar _ _
  have hl : lastTimes w = sphereDirection v := funext hw
  have hval : ∀ (w' : Fin (n + 1 + 1) → Ambient (n + 1 + 1)) (h : lastTimes w' ≠ 0) (_ : w' = w),
      sliceValue w' h = sphereValue (sphereDirection v) hb := by
    rintro _ h rfl
    refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext hl)
    change dropVec (levelPart w j) = _
    simp only [sphereValue, sphereTuple]
    rw [levelPart, map_sub, map_smul, map_sum, hl, hb, div_one, map_sub, map_smul, hd]
    refine congrArg (fun z ↦ sphereIncl n (Pi.single j 1) - sphereDirection v j • z) ?_
    simp only [LinearMap.map_smul, hd]
    rw [← Finset.sum_congr rfl fun i _ ↦ LinearMap.map_smul (sphereIncl n) (sphereDirection v i)
      (Pi.single i 1), ← map_sum]
    refine congrArg _ ?_
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hvec : ∀ q : (collarMember (n := n) (a := SimplexCategory.mk 0)
      (ContinuousMap.const _ 1)).family.total,
      q.1 = levelPoint (middle (collarMember (n := n) (a := SimplexCategory.mk 0)
        (ContinuousMap.const _ 1)).family.intervals) p.1 →
      value (collarField (n := n) (a := SimplexCategory.mk 0) (ContinuousMap.const _ 1)) q = w :=
    fun q hq ↦ value_patchField (isPlaced_collar n) _ _ _ q hv
      (hpoint.trans (congrArg Prod.fst hq.symm))
  exact (value_slice _ _ p).trans (hval _ _ (hvec _ rfl))

end CobordismGeneral.Values
