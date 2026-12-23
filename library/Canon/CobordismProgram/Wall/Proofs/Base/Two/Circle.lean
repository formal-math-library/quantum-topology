import Canon.CobordismGeneral.Values.Proofs.CapBoundary.SphereHalves
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TurnWalls
import Canon.CobordismProgram.Wall.Proofs.Base.Two.Legs
import Canon.CobordismProgram.Wall.Proofs.Sides.Translation

/-!
# The turned half circle, moved along the first position

In dimension one the start of the upper hemisphere is the part of the unit circle above minus one
half in time.  Turned, its value at a point `(x, t)` has last times `(t, x)` and its vectors are
multiples of the tangent `(-t, x)`.  Moved along the first position by amounts between zero and
three fifths it crosses the wall above time zero, off the intervals, so it is a sliced wall of
the upper half.

## Main definitions

* `CobordismProgram.Walls.circleFamily c`: the turned half circle moved by `c`.

## Main results

* `CobordismProgram.Walls.mem_total_circleFamily`, `value_circleFamily`: points and values.
* `CobordismProgram.Walls.circleFamily_mem`: it is a sliced wall of the upper half.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism Matrix
open CobordismLow (Local.Index)
open CobordismLow.Opens (value fieldBord mapValue)
open CobordismGeneral.Slices (slicedType)
open CobordismGeneral.Values
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {a b : SimplexCategory}

/-- A point of the plane of the first position and the time. -/
def planePoint (x t : ℝ) : Ambient 1 := (Pi.single 0 x, fun _ ↦ t)

/-- The value of the turned circle at `(x, t)`. -/
def circleValue (x t : ℝ) : (slicedType 1).Value :=
  (lineTuple ![t, x] (-1) (planePoint (-t) x), nonzeroTimes ![t, x])

/-- An included vector of the plane. -/
theorem sphereIncl_zero (b : Fin 2 → ℝ) : sphereIncl 0 b = planePoint (b 0) (b 1) := by
  rw [sphereIncl_apply]
  refine Prod.ext (funext fun j ↦ ?_) (funext fun r ↦ ?_)
  · rcases eq_or_ne j 0 with rfl | hj
    · simp [planePoint, inclLinear]
    · simp [planePoint, inclLinear, hj]
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    simp [planePoint, inclLinear]

/-- The turn of the plane negates the position. -/
theorem place_planePoint (x t : ℝ) :
    (turnPositions 0).place 1 (planePoint x t) = planePoint (-x) t := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  rcases eq_or_ne r 0 with rfl | hr
  · exact (turnPositions_place_zero (k := 0) _).trans (by simp [planePoint])
  · rw [turnPositions_place_of_lt _ (Nat.pos_of_ne_zero hr)]
    simp [planePoint, hr]

/-- The turned value of the circle. -/
theorem turnedValue_sphere {b : Fin 2 → ℝ} (h : b ⬝ᵥ b = 1) {v : (slicedType 1).Value}
    (hv₁ : v.1 = sphereTuple (n := 0) b) (hv₂ : v.2.1 = b) :
    turnedValue 0 ((slicedType 1).map
      ((turnPositions 0).place 1 : Ambient 1 →ₗ[ℝ] Ambient 1) v) = circleValue (-b 0) (b 1) := by
  simp only [dotProduct, Fin.sum_univ_two] at h
  have hne : ![b 1, -b 0] ≠ (0 : Fin 2 → ℝ) := fun e ↦ by
    have h0 : b 1 = 0 := congrFun e 0
    have h1 : -b 0 = 0 := congrFun e 1
    rw [h0, neg_eq_zero.1 h1] at h
    norm_num at h
  have hs0 : timeSign (Fin.last 1) (0 : Fin 2) = 1 := timeSign_of_ne _ (by decide)
  have hs1 : timeSign (Fin.last 1) (1 : Fin 2) = -1 := timeSign_self _
  have e0 : heightSwap 0 (0 : Fin 2) = 1 := heightSwap_heightIndex
  have e1 : heightSwap 0 (1 : Fin 2) = 0 := heightSwap_last
  have hv : ∀ j, (turnPositions 0).place 1 (v.1 j) =
      planePoint (-((Pi.single j 1 : Fin 2 → ℝ) 0 - b j * b 0))
        ((Pi.single j 1 : Fin 2 → ℝ) 1 - b j * b 1) := fun j ↦ by
    rw [hv₁, sphereTuple, sphereIncl_zero, place_planePoint]
    rfl
  refine Prod.ext (funext fun i ↦ ?_) (Subtype.ext (funext fun i ↦ ?_))
  · change timeSign (Fin.last 1) i • (turnPositions 0).place 1 (v.1 (heightSwap 0 i)) =
      lineTuple ![b 1, -b 0] (-1) (planePoint (-b 1) (-b 0)) i
    fin_cases i
    · simp only [Fin.zero_eta, hs0, e0, one_smul, hv]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
      · rcases eq_or_ne r 0 with rfl | hr
        · simp [planePoint, lineTuple]
          ring
        · simp [planePoint, lineTuple, hr]
      · simp [planePoint, lineTuple]
        linear_combination -h
    · simp only [Fin.mk_one, hs1, e1, neg_smul, one_smul, hv]
      refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
      · rcases eq_or_ne r 0 with rfl | hr
        · simp [planePoint, lineTuple]
          linear_combination -h
        · simp [planePoint, lineTuple, hr]
      · simp [planePoint, lineTuple]
        ring
  · change timeSign (Fin.last 1) i * v.2.1 (heightSwap 0 i) =
      (nonzeroTimes ![b 1, -b 0]).1 i
    rw [nonzeroTimes_val hne, hv₂]
    fin_cases i
    · simp only [Fin.zero_eta, hs0, e0, one_mul, Matrix.cons_val_zero]
    · simp only [Fin.mk_one, hs1, e1, Matrix.cons_val_one]
      simp

/-- The turned start of the upper hemisphere. -/
def turnedCircle (a : SimplexCategory) :
    StructuredFamily (fieldStructure (slicedType 1)) 1 (boxLen 0) a :=
  mapValue (turnedValue 0)
    ((turnPositions 0).movedStructured (upperMember (ContinuousMap.const _ 0))) fun p ↦
      isAdmissible_turnedValue 0 _ _ ((((turnPositions 0).movedStructured
        (upperMember (a := a) (n := 0) (ContinuousMap.const _ 0))).str :
          TangentField (slicedType 1) _).isAdmissible p)

/-- The turned half circle moved along the first position. -/
def circleFamily (c : C(Canon.TopologicalSimplex a.len, ℝ)) :
    StructuredFamily (fieldStructure (slicedType 1)) 1 (boxLen 0) a :=
  translate (turnedCircle a) c

/-- **The points of the moved circle.** -/
theorem mem_total_circleFamily {c : C(Canon.TopologicalSimplex a.len, ℝ)} {p : Point 1 a.len} :
    p ∈ (circleFamily c).family.total ↔ ∃ x t : ℝ, x * x + t * t = 1 ∧ -(1 / 2) < t ∧
      p.1 = planePoint (x + c p.2) t := by
  have hmove : ∀ x t : ℝ, planePoint x t + firstVec 1 (c p.2) = planePoint (x + c p.2) t :=
    fun x t ↦ Prod.ext (by simp [planePoint, firstVec, ← Pi.single_add])
      (by simp [planePoint, firstVec])
  refine mem_total_translate.trans ((turnPositions 0).mem_total_movedFamily.trans
    ((mem_total_upperMember _ _).trans ⟨?_, ?_⟩))
  · rintro ⟨b, hb, hlt, he⟩
    have hb' : b 0 * b 0 + b 1 * b 1 = 1 := (Fin.sum_univ_two _).symm.trans hb
    refine ⟨-b 0, b 1, by linarith, hlt, ?_⟩
    have e := congrArg ((turnPositions 0).place 1) he
    rw [sphereIncl_zero, place_planePoint] at e
    rw [← hmove, ← e]
    exact ((congrArg (· + _) ((turnPositions 0).place_symm_place _)).trans
      (sub_add_cancel _ _)).symm
  · rintro ⟨x, t, h, hlt, he⟩
    refine ⟨![-x, t], by simp [dotProduct, Fin.sum_univ_two]; linarith, hlt, ?_⟩
    rw [sphereIncl_zero]
    change (turnPositions 0).symm.place 1 (p.1 - firstVec 1 (c p.2)) = planePoint (-x) t
    rw [he, ← hmove, add_sub_cancel_right]
    refine (congrArg ((turnPositions 0).symm.place 1) ?_).trans
      ((turnPositions 0).symm_place_place _)
    rw [place_planePoint, neg_neg]

/-- **The values of the moved circle.** -/
theorem value_circleFamily {c : C(Canon.TopologicalSimplex a.len, ℝ)}
    (p : (circleFamily c).family.total) :
    value (circleFamily c) p = circleValue (p.1.1.1 0 - c p.1.2) (p.1.1.2 0) := by
  refine (value_translate _ _ p).trans ?_
  let q : (turnedCircle a).family.total := ⟨_, mem_total_translate.1 p.2⟩
  let q' : (upperMember (a := a) (n := 0) (ContinuousMap.const _ 0)).family.total :=
    (turnPositions 0).oldPoint q
  obtain ⟨h₁, h₂⟩ := value_upperMember_zero (ContinuousMap.const _ 0) q' rfl
  obtain ⟨b, hb, -, he⟩ := (mem_total_upperMember _ _).1 q'.2
  have hz : sphereCoords q'.1.1 = b := by rw [he, sphereCoords_sphereIncl]
  rw [hz] at h₁ h₂
  change turnedValue 0 ((slicedType 1).map
    ((turnPositions 0).place 1 : Ambient 1 →ₗ[ℝ] Ambient 1) (value _ q')) = _
  rw [turnedValue_sphere hb h₁ h₂]
  have e := congrArg ((turnPositions 0).place 1) he
  rw [sphereIncl_zero, place_planePoint] at e
  have e' : p.1.1 - firstVec 1 (c p.1.2) = planePoint (-b 0) (b 1) :=
    ((turnPositions 0).place_symm_place _).symm.trans e
  have ex := congrArg (fun v : Ambient 1 ↦ v.1 0) e'
  have et := congrArg (fun v : Ambient 1 ↦ v.2 0) e'
  simp [planePoint, firstVec] at ex et
  rw [ex, et]

/-- The intervals of the moved circle. -/
theorem intervals_circleFamily (c : C(Canon.TopologicalSimplex a.len, ℝ))
    (s : Canon.TopologicalSimplex a.len) :
    ((circleFamily c).family.intervals 0).lo 0 s = -(1 / 2) ∧
      ((circleFamily c).family.intervals 0).hi 0 s = 1 / 2 ∧
      ((circleFamily c).family.intervals 0).lo 1 s = 2 ∧
      ((circleFamily c).family.intervals 0).hi 1 s = 3 := by
  have e : (circleFamily c).family.intervals 0 =
      reverseIntervals ((capGrid 0).grid (ContinuousMap.const _ (0 : I)) (Fin.last 0)) :=
    (reverseGrid_self (Fin.last 0) _).symm.symm
  have hlo : ∀ j : ℕ, capLo (Fin.last 0) j = 5 / 2 * j - 3 := fun j ↦ by
    rw [capLo, Fin.lastCases_last]
  rw [e]
  change -(capLo (Fin.last 0) 1 + 1) = _ ∧ -capLo (Fin.last 0) 1 = _ ∧
    -(capLo (Fin.last 0) 0 + 1) = _ ∧ -capLo (Fin.last 0) 0 = _
  simp only [hlo]
  norm_num

/-- **The moved circle is a sliced wall of the upper half.** -/
theorem circleFamily_mem {d : Local.Index 1} {l : SimplexCategoryᵒᵖ}
    (c : C(Canon.TopologicalSimplex l.unop.len, ℝ)) (hc : ∀ s, c s ∈ Icc (0 : ℝ) (3 / 5))
    {x : ((fieldBord (slicedType 1)).obj d).obj l} {φ : Fin 1 → Option (Fin _)}
    {γ : ∀ r, Fin ((d.2.unop r).len + 1) →o Fin (boxLen 0 r + 1)}
    (hx : x = (circleFamily c).reindex φ γ (𝟙 _)) :
    (slicedWallSubOn (InWallHalf (k := 0) 1)).Mem x := by
  have hA : IsTransverse (circleFamily c).family ∧ IsSliceInward (circleFamily c) ∧
      HasSliceCondition (InWallHalf (k := 0) 1) (circleFamily c) := by
    have hwall : ∀ p : (circleFamily c).family.total, wallCoord p.1.1 = 0 →
        1 / 2 < p.1.1.2 0 ∧ p.1.1.2 0 ≤ 1 := fun p h0 ↦ by
      obtain ⟨x, t, h, hlt, he⟩ := mem_total_circleFamily.1 p.2
      rw [he] at h0 ⊢
      simp [planePoint, wallCoord] at h0 ⊢
      obtain rfl : x = -c p.1.2 := by linarith
      have h1 := hc p.1.2
      refine ⟨?_, by nlinarith⟩
      nlinarith [h1.1, h1.2]
    have hin : IsSliceInward (circleFamily c) := fun q hq ↦ by
      rw [value_circleFamily q]
      obtain ⟨h₁, -⟩ := hwall q hq
      change 0 < (((-1 : ℝ) * q.1.1.2 0) • planePoint (-(q.1.1.2 0)) _).1 0
      simp [planePoint]
      nlinarith
    refine ⟨fun p hp h0 ↦ ?_, hin, fun q ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := hwall ⟨p, hp⟩ h0
      have hadm := ((circleFamily c).str :
        TangentField (slicedType 1) (circleFamily c).family.total).isAdmissible ⟨p, hp⟩
      refine ⟨⟨_, hadm.1.le (Submodule.subset_span (mem_range_self (Fin.last 1))),
        (hin ⟨p, hp⟩ h0).ne'⟩, fun r j hj ↦ ?_⟩
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      obtain ⟨e₀, e₁, e₂, e₃⟩ := intervals_circleFamily c p.2
      exfalso
      fin_cases j
      · change p.1.2 0 ∈ Icc (((circleFamily c).family.intervals 0).lo 0 p.2)
          (((circleFamily c).family.intervals 0).hi 0 p.2) at hj
        rw [e₀, e₁] at hj
        linarith [hj.2]
      · change p.1.2 0 ∈ Icc (((circleFamily c).family.intervals 0).lo 1 p.2)
          (((circleFamily c).family.intervals 0).hi 1 p.2) at hj
        rw [e₂, e₃] at hj
        linarith [hj.1]
    · rw [value_circleFamily q]
      obtain ⟨x, t, h, hlt, he⟩ := mem_total_circleFamily.1 q.2
      have hne : ![t, x] ≠ (0 : Fin 2 → ℝ) := fun e ↦ by
        have h0 : t = 0 := congrFun e 0
        have h1 : x = 0 := congrFun e 1
        rw [h0, h1] at h
        norm_num at h
      have hx : q.1.1.1 0 - c q.1.2 = x := by rw [he]; simp [planePoint]
      have ht : q.1.1.2 0 = t := by rw [he]; rfl
      change InWallHalf (k := 0) 1 (wallCoord q.1.1)
        (nonzeroTimes ![q.1.1.2 0, q.1.1.1 0 - c q.1.2]).1
      rw [hx, ht, nonzeroTimes_val hne, inWallHalf_iff]
      by_cases ht0 : 0 < t
      · exact Or.inl (show 0 < 1 * t by linarith)
      refine Or.inr (Or.inr ⟨fun h0 ↦ ?_, ?_⟩)
      · have := (hwall q h0).1
        rw [ht] at this
        linarith
      · change x ≠ 0
        rintro rfl
        nlinarith
  subst hx
  exact ⟨hA.1.reindex _ _ _, hA.2.1.reindex _ _ _, hA.2.2.reindex _ _ _⟩

end CobordismProgram.Walls
