import Canon.CobordismGeneral.Values.Proofs.CapBoundary.CornerEnd
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.CornerEnd
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Transfer
import Canon.CobordismProgram.Wall.Proofs.Base.Products

/-!
# The turned sheared cap on the wall

The path of sheared caps on the corner, turned towards the wall, consists of bordisms with a wall,
over the boundary of the corner with regular walls.  It starts at the round cap on the wall, so
pairs with that cap are pairs with its end, the turned sheared cap.

## Main definitions

* `CobordismProgram.Walls.turnedCapPath j`, `turnedBoundaryPath j`: the paths.
* `CobordismProgram.Walls.turnedCap j`, `turnedCapBoundary j`: their ends.

## Main results

* `CobordismProgram.Walls.isPairsForm_turnedCap`: **pairs with the cap on the wall are pairs with
  the turned sheared cap.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism
open CobordismLow (Local.Index Local.Sub)
open CobordismLow.Local (part part_mono insertParam Sub.homOfLE)
open CobordismLow.Opens (fieldBord value)
open CobordismGeneral.Values
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ}

/-- Where the position `k` vanishes, the last vector is a positive multiple of that position's and
the others leave that position. -/
def CapPlace (k : ℕ) (z : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value) : Prop :=
  z.1.1 k = 0 → (∃ c : ℝ, 0 < c ∧ z.2 (Fin.last k) = (Pi.single k c, 0)) ∧
    ∀ i : Fin k, (z.2 i.castSucc).1 k = 0

/-- Such a vector rises. -/
theorem CapPlace.isRisingAt {z : Ambient (k + 1) × (frameType (k + 1) (k + 1)).Value}
    (h : CapPlace k z) : IsRisingAt k z.1 (z.2 (Fin.last k)) := fun hx ↦ by
  obtain ⟨⟨c, hc, e⟩, -⟩ := h hx
  rw [e]
  exact ⟨by simpa using hc, rfl⟩

/-- **Such bordisms without critical points turn into regular walls.** -/
theorem turnTilted_mem_baseSub {d : Local.Index (k + 1)} {L : SimplexCategoryᵒᵖ}
    (ρ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1)))
      (Bridge.toCanonGamma.obj d.1).card (fun i ↦ (d.2.unop i).len) L.unop)
    (h : ∀ p, CapPlace k (atPlace ρ p)) (hreg : CobordismLow.Slices.IsRegular ρ.family) :
    (baseSub k).Mem (((turnTilted k).app d).app L ρ) := by
  refine ⟨(turnTilted_mem_wallFrames ρ fun p ↦ (h p).isRisingAt).1, fun q hq ↦ ?_⟩
  let τ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) _
    (fun i ↦ (d.2.unop i).len) L.unop := ((turnTilted k).app d).app L ρ
  let p : ρ.family.total := (turnPositions k).oldPoint (q : τ.family.total)
  obtain ⟨⟨c, hc, e⟩, hoff⟩ := h p (oldPoint_fst_eq_zero (q : τ.family.total) hq)
  change value ρ p (Fin.last k) = _ at e
  have hw : ∀ i : Fin (k + 1), value τ q i =
      timeSign (Fin.last k) i • (turnPositions k).place (k + 1) (value ρ p i) := fun _ ↦ rfl
  have hd : ∀ i : Fin (k + 1), wallDiff (value τ q) i =
      -(timeSign (Fin.last k) i * (value ρ p i).1 k) := fun i ↦ by
    change (value τ q i).1 0 = _
    rw [hw]
    change timeSign (Fin.last k) i * ((turnPositions k).place (k + 1) (value ρ p i)).1 0 = _
    rw [turnPositions_place_zero, mul_neg]
  refine (isRegularPair_iff_of_eq_zero (d := wallDiff (value τ q)) ?_ fun i ↦ ?_).2 ?_
  · rw [hd, timeSign_self, e]
    simpa using hc
  · rw [hd, show (value ρ p i.castSucc).1 k = 0 from hoff i, mul_zero, neg_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((isRegular_iff_lastTimes_ne_zero ρ).1 hreg p)
  induction i using Fin.lastCases with
  | last => exact absurd (congrArg (fun v : Ambient (k + 1) ↦ v.2 (Fin.last k)) e) hi
  | cast a =>
    refine ⟨a, ?_⟩
    change (value τ q a.castSucc).2 (Fin.last k) ≠ 0
    rw [hw, timeSign_of_ne _ (Fin.castSucc_ne_last a), one_smul]
    exact hi

section Members

variable {a : SimplexCategory}

/-- **The moving cap turns into walls.** -/
theorem capPlace_capMember (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (capMember (n := k) g).family.total) : CapPlace k (atPlace (capMember g) p) := by
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_cap k).mem_total_family_iff g p.1).1 p.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  intro hx
  change p.1.1.1 k = 0 at hx
  rw [← he] at hx
  change (inclLinear (k + 1) (k + 1) (capPosition (u, g p.1.2), capTimes (u, g p.1.2))).1 k = 0
    at hx
  rw [CobordismGeneral.Sites.inclLinear_fst, dif_pos (Nat.lt_succ_self k)] at hx
  change capScale (g p.1.2 : ℝ) (squareSum u) * u (Fin.last k) = 0 at hx
  have hs : 0 < capScale (g p.1.2 : ℝ) (squareSum u) :=
    capScale_pos (g p.1.2).2 (squareSum_nonneg u)
  have hu0 : u (Fin.last k) = 0 := (mul_eq_zero.1 hx).resolve_left hs.ne'
  have hv : value (capMember g) p = capFrame (u, g p.1.2) :=
    value_patchField (isPlaced_cap k) _ _ g p hu he
  change (∃ c : ℝ, 0 < c ∧ value (capMember g) p (Fin.last k) = _) ∧
    ∀ i : Fin k, (value (capMember g) p i.castSucc).1 k = 0
  rw [hv]
  refine ⟨⟨capScale (g p.1.2 : ℝ) (squareSum u), hs, ?_⟩, fun i ↦ ?_⟩
  · rw [capFrame, deriv_cap]
    refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
    · rw [CobordismGeneral.Sites.inclLinear_fst]
      by_cases hr : r < k + 1
      · rw [dif_pos hr]
        simp [Pi.single_apply, Fin.ext_iff, hu0]
      · rw [dif_neg hr]
        simp [Pi.single_eq_of_ne (show r ≠ k by omega)]
    · simp [inclLinear, hu0]
  · rw [capFrame, deriv_cap, CobordismGeneral.Sites.inclLinear_fst, dif_pos (Nat.lt_succ_self k)]
    simp [Fin.ext_iff, i.isLt.ne']
    exact Or.inr hu0

/-- Shears keep this. -/
theorem capPlace_liftStructured {r : Fin (k + 1)} (hk : k ≠ 0) {m : ℕ}
    {g g' : Fin (k + 1) → ℕ} {J : IntervalGrid g' a.len}
    {c : C(Canon.TopologicalSimplex a.len, ℝ)}
    {ρ : StructuredFamily (fieldStructure (frameType (k + 1) (k + 1))) m g a}
    (h : IsLiftable r ρ.family J c) (hρ : ∀ q, CapPlace k (atPlace ρ q))
    (p : (liftStructured ρ h).family.total) : CapPlace k (atPlace (liftStructured ρ h) p) := by
  obtain ⟨q, e⟩ := atPlace_liftStructured h p
  rw [e]
  intro hx
  rw [liftTime_fst] at hx
  obtain ⟨⟨s, hs, he⟩, hoff⟩ := hρ q hx
  refine ⟨⟨s, hs, ?_⟩, fun i ↦ ?_⟩
  · change liftTime r (c p.1.2) (value ρ q (Fin.last k)) = _
    rw [show value ρ q (Fin.last k) = (Pi.single k s, 0) from he]
    refine Prod.ext (liftTime_fst _ _ _) ?_
    rw [liftTime_snd]
    simp [Ne.symm hk]
  · change (liftTime r (c p.1.2) (value ρ q i.castSucc)).1 k = 0
    rw [liftTime_fst]
    exact hoff i

end Members

/-- The members of the path of sheared caps turn into walls. -/
theorem capPlace_shearedCapPath {j : ℕ} {d : Local.Index (j + 2)} {L : SimplexCategoryᵒᵖ}
    (y : (((part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj L)
    (p : (((shearedCapPath j).app d).app L y : StructuredFamily
      (fieldStructure (frameType (j + 2) (j + 2))) _ (fun i ↦ (d.2.unop i).len)
        L.unop).family.total) :
    CapPlace (j + 1) (atPlace (((shearedCapPath j).app d).app L y : StructuredFamily
      (fieldStructure (frameType (j + 2) (j + 2))) _ (fun i ↦ (d.2.unop i).len) L.unop) p) :=
  capPlace_liftStructured (Nat.succ_ne_zero j) _
    (fun q ↦ capPlace_capMember _ (CobordismLow.Opens.basePoint _ _ _ _ q)) p

variable (j : ℕ)

/-- **The turned path of sheared caps.** -/
def turnedCapPath : (part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (sideSub (wallSide (j + 1))).toDiagram :=
  Local.Sub.lift (shearedCapPath j ≫ turnTilted (j + 1)) _ fun {_ _} y ↦
    (wallFrames_eq_sideSub (j + 1)).le _
      (turnTilted_mem_wallFrames _ fun p ↦ (capPlace_shearedCapPath y p).isRisingAt)

/-- **The turned path over the boundary**, with regular walls. -/
def turnedBoundaryPath : (part (cubeCornerBoundary j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
    (baseSub (j + 1)).toDiagram :=
  Local.Sub.lift (shearedBoundaryPath j ≫ (regularFrames (j + 1)).ι ≫ turnTilted (j + 1)) _
    fun {d L} y ↦ turnTilted_mem_baseSub _
      (fun p ↦ capPlace_shearedCapPath
        (((Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j)))
          (tensorRight (Δ[1] : SSet.{0}))).app d).app L y) p)
      (((shearedBoundaryPath j).app d).app L y).2

/-- The two paths agree. -/
theorem turnedBoundaryPath_comp :
    turnedBoundaryPath j ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
      Functor.whiskerRight (Sub.homOfLE (part_mono (cubeCornerBoundary_le j))) _ ≫
        turnedCapPath j :=
  rfl

/-- **The turned sheared cap.** -/
def turnedCap : (part (cubeCorner j)).toDiagram ⟶ (sideSub (wallSide (j + 1))).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ turnedCapPath j

/-- **Its boundary.** -/
def turnedCapBoundary : (part (cubeCornerBoundary j)).toDiagram ⟶ (baseSub (j + 1)).toDiagram :=
  insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ turnedBoundaryPath j

/-- The boundary is that of the cap. -/
theorem turnedCapBoundary_comp :
    turnedCapBoundary j ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
      Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ turnedCap j :=
  rfl

/-- It is the sheared cap turned. -/
theorem turnedCap_ι :
    turnedCap j ≫ (sideSub (wallSide (j + 1))).ι = shearedCap j ≫ turnTilted (j + 1) :=
  rfl

variable {j}

/-- The path starts at the round cap on the wall. -/
theorem turnedCapPath_start :
    insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫ turnedCapPath j =
      roundWallCap j := by
  refine (cancel_mono (sideSub (wallSide (j + 1))).ι).1 ?_
  rw [roundWallCap_eq, coordinateCap_eq, Category.assoc, Category.assoc]
  rfl

/-- **Pairs with the cap on the wall are pairs with the turned sheared cap.** -/
theorem isPairsForm_turnedCap {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2)}
    (hC : IsSymmetricMonoidalComplete C) (hP : IsWallPairsForm j C hC) :
    IsPairsForm (Z := CobordismLow.Local.model C) (turnedCapBoundary_comp j)
      (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC
        (cubeAll CobordismLow.Local.pairCorner j)) := by
  have key {c₀} {v₀ : (part (cubeCornerBoundary j)).toDiagram ⟶ (baseSub (j + 1)).toDiagram}
      {w₀ : v₀ ≫ Sub.homOfLE (baseSub_le_wallSide (j + 1)) =
        Sub.homOfLE (part_mono (cubeCornerBoundary_le j)) ≫ c₀}
      (hc : c₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        turnedCapPath j)
      (hP₀ : IsPairsForm (Z := CobordismLow.Local.model C) w₀
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC
          (cubeAll CobordismLow.Local.pairCorner j))) :
      IsPairsForm (Z := CobordismLow.Local.model C) (turnedCapBoundary_comp j)
        (presentedCaps (B := (part (cubeCorner j)).toDiagram) hC
          (cubeAll CobordismLow.Local.pairCorner j)) := by
    subst hc
    obtain rfl : v₀ = insertParam _ (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{0}) _⦋0⦌) ≫
        turnedBoundaryPath j :=
      (cancel_mono (Sub.homOfLE (baseSub_le_wallSide (j + 1)))).1 (w₀.trans rfl)
    exact IsPairsForm.of_path hC (turnedCapPath j) (turnedBoundaryPath j)
      (turnedBoundaryPath_comp j) _ _ hP₀ _
  exact key turnedCapPath_start.symm (isPairsForm_roundWallCap hC hP)

end CobordismProgram.Walls
