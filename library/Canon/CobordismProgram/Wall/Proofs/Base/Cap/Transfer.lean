import Canon.CobordismGeneral.Values.Proofs.CapBoundary.ShearedUpper
import Canon.CobordismGeneral.Values.Proofs.ObjectsPairs.ShearedSides
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TurnWalls
import Canon.CobordismProgram.Wall.Proofs.Overlap.Equivalence

/-!
# The spheres and hemispheres of the caps turn into sliced walls

Where the position `k` of the cut sphere, of the hemispheres with their paths of values and of
their shears vanishes, the last time at the index `k` is zero and the vector of that index is a
positive multiple of that position's.  So turned they are sliced walls, in the halves where they
are.

## Main definitions

* `CobordismProgram.Walls.TurnPlace k`, `turnableSub k`: the condition.
* `CobordismProgram.Walls.turnWall`, `turnHalf`, `turnOverlap`: turning such bordisms.

## Main results

* `CobordismProgram.Walls.turnPlace_sphereEdge`, `turnPlace_hemisphereMember`.
* `CobordismProgram.Walls.mem_turnableSub_shearedSides`, `mem_turnableSub_shearedLowerPath`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set HigherCat Canon.Bordism Matrix
open CobordismLow (Local.Index Local.Sub Local.part)
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Slices (pointVertex)
open CobordismGeneral.Slices (slicedType forgetLast)
open CobordismGeneral.Values
open CobordismGeneral.Generation (cubeCorner cubeWith cubeWith_mono cubePairIndex)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n k : ℕ}

/-- Where the position `k` vanishes, the last time at the index `k` is zero and the vector at that
index is a positive multiple of the position's. -/
def TurnPlace (k : ℕ) (z : Ambient (k + 1) × (slicedType (k + 1)).Value) : Prop :=
  z.1.1 k = 0 → z.2.2.1 (heightIndex k) = 0 ∧
    ∃ c : ℝ, 0 < c ∧ z.2.1 (heightIndex k) = (Pi.single k c, 0)

/-- Such vectors rise. -/
theorem TurnPlace.isRisingAt {z : Ambient (k + 1) × (slicedType (k + 1)).Value}
    (h : TurnPlace k z) : IsRisingAt k z.1 (z.2.1 (heightIndex k)) := fun hx ↦ by
  obtain ⟨-, c, hc, e⟩ := h hx
  rw [e]
  exact ⟨by simpa using hc, rfl⟩

/-- The condition asking nothing of families. -/
theorem isShapeProperty_true : IsShapeProperty (n := n) fun _ _ _ _ ↦ True :=
  ⟨fun _ _ _ _ ↦ trivial⟩

variable (k) in
/-- **The sliced bordisms which turn into walls.** -/
abbrev turnableSub : Local.Sub (fieldBord (slicedType (k + 1))) :=
  placeSub (slicedType (k + 1)) isShapeProperty_true (TurnPlace k)

variable (k) in
/-- **Turning such bordisms into sliced walls.** -/
def turnWall : (turnableSub k).toDiagram ⟶ (slicedWallSub (k + 1)).toDiagram :=
  Local.Sub.restrictMap (turnSliced k) _ _ fun {_ _} ρ h ↦
    turnSliced_mem_slicedWallSub ρ fun p ↦ (h.2 p).isRisingAt

variable (k) in
/-- **Turning those of a half into sliced walls of the half.** -/
def turnHalf (ε : ℝ) : (Local.Sub.inter (halfSub k ε) (turnableSub k)).toDiagram ⟶
    (slicedWallSubOn (InWallHalf (k := k) ε)).toDiagram :=
  Local.Sub.restrictMap (turnSliced k) _ _ fun {_ _} ρ h ↦
    turnSliced_mem ρ h.1 (fun p ↦ (h.2.2 p).isRisingAt) fun p hp ↦ ((h.2.2 p) hp).1

variable (k) in
/-- **Turning those of the overlap into sliced walls of both halves.** -/
def turnOverlap : (Local.Sub.inter (overlapSub k) (turnableSub k)).toDiagram ⟶
    (halvesOverlap k).toDiagram :=
  Local.Sub.restrictMap (turnSliced k) _ _ fun {d L} ρ h ↦ by
    have hh (ε : ℝ) : (slicedWallSubOn (InWallHalf (k := k) ε)).Mem
        (((turnSliced k).app d).app L ρ) :=
      turnSliced_mem ρ (overlapSub_le (n := k) (ε := ε) ρ h.1) (fun p ↦ (h.2.2 p).isRisingAt)
        fun p hp ↦ ((h.2.2 p) hp).1
    exact ⟨(hh 1).1, (hh 1).2.1, fun q ↦ ⟨(hh (-1)).2.2 q, (hh 1).2.2 q⟩⟩

section Members

variable {a : SimplexCategory}

/-- **The cut sphere turns.** -/
theorem turnPlace_sphereEdge (p : (sphereEdge k).family.total) :
    TurnPlace k (atPlace (sphereEdge k) p) := by
  obtain ⟨b, hb, he⟩ := mem_total_sphereEdge.1 p.2
  intro hx
  change p.1.1.1 k = 0 at hx
  rw [he, sphereIncl_apply, CobordismGeneral.Sites.inclLinear_fst, dif_pos (Nat.lt_succ_self k)]
    at hx
  have hx' : b (heightIndex k) = 0 := hx
  change (value (sphereEdge k) p).2.1 _ = 0 ∧
    ∃ c : ℝ, 0 < c ∧ (value (sphereEdge k) p).1 _ = _
  rw [value_sphereEdge p hb he]
  refine ⟨hx', 1, one_pos, ?_⟩
  change sphereIncl k (Pi.single (heightIndex k) 1 - b (heightIndex k) • b) = _
  rw [hx', zero_smul, sub_zero, sphereIncl_apply]
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · rw [CobordismGeneral.Sites.inclLinear_fst]
    by_cases hr : r < k + 1
    · rw [dif_pos hr]
      simp [Pi.single_apply, Fin.ext_iff]
    · rw [dif_neg hr]
      simp [Pi.single_eq_of_ne (show r ≠ k by omega)]
  · simp [inclLinear, Pi.single_apply, Fin.ext_iff]

/-- **The hemisphere with its path of values turns.** -/
theorem turnPlace_hemisphereMember (g : C(Canon.TopologicalSimplex a.len, I))
    (p : (hemisphereMember (n := k) g).family.total) :
    TurnPlace k (atPlace (hemisphereMember g) p) := by
  obtain ⟨i, u, hu, he⟩ := ((isPlaced_hemisphere k).mem_total_family_iff g p.1).1 p.2
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  intro hx
  change p.1.1.1 k = 0 at hx
  rw [← he] at hx
  change (inclLinear (k + 1) (k + 1) (capPosition (u, (1 : I)), capTimes (u, (1 : I)))).1 k = 0
    at hx
  rw [CobordismGeneral.Sites.inclLinear_fst, dif_pos (Nat.lt_succ_self k)] at hx
  change capScale ((1 : I) : ℝ) (squareSum u) * u (Fin.last k) = 0 at hx
  have hs : 0 < capScale ((1 : I) : ℝ) (squareSum u) :=
    capScale_pos (1 : I).2 (squareSum_nonneg u)
  have hu0 : u (Fin.last k) = 0 := (mul_eq_zero.1 hx).resolve_left hs.ne'
  change (value (hemisphereMember g) p).2.1 _ = 0 ∧
    ∃ c : ℝ, 0 < c ∧ (value (hemisphereMember g) p).1 _ = _
  rw [value_hemisphereMember g p hu he]
  refine ⟨?_, bentScale u (g p.1.2 : ℝ) * capScale ((1 : I) : ℝ) (squareSum u),
    mul_pos (bentScale_pos u (g p.1.2).2) hs, ?_⟩
  · change bentDirection u (g p.1.2 : ℝ) (Fin.last k).castSucc = 0
    simp [bentDirection, hu0]
  change bentScale u (g p.1.2 : ℝ) •
    hemispherePush (u, g p.1.2) (bentPart u (g p.1.2 : ℝ) (Fin.last k).castSucc) = _
  rw [show bentPart u (g p.1.2 : ℝ) (Fin.last k).castSucc = Pi.single (Fin.last k) 1 by
    simp [bentPart, hu0]]
  change bentScale u _ • inclLinear (k + 1) (k + 1)
    ((capPatches k).deriv (0 : Fin 1) (u, (1 : I)) (Pi.single (Fin.last k) 1)) = _
  rw [deriv_cap]
  refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
  · rw [Prod.smul_fst, Pi.smul_apply, CobordismGeneral.Sites.inclLinear_fst]
    by_cases hr : r < k + 1
    · rw [dif_pos hr]
      simp [Pi.single_apply, Fin.ext_iff, hu0]
    · rw [dif_neg hr]
      simp [Pi.single_eq_of_ne (show r ≠ k by omega)]
  · simp [inclLinear, hu0]

variable {D : FieldType n}

/-- The place and the value of a sheared family at a point. -/
theorem atPlace_liftStructured {r : Fin n} {m : ℕ} {g g' : Fin n → ℕ}
    {J : IntervalGrid g' a.len} {c : C(Canon.TopologicalSimplex a.len, ℝ)}
    {ρ : StructuredFamily (fieldStructure D) m g a} (h : IsLiftable r ρ.family J c)
    (p : (liftStructured ρ h).family.total) :
    ∃ q : ρ.family.total, atPlace (liftStructured ρ h) p =
      (liftTime r (c p.1.2) q.1.1,
        D.map (liftTime r (c p.1.2) : Ambient n →ₗ[ℝ] Ambient n) (value ρ q)) :=
  ⟨⟨liftPoint r (-c) p.1, ((mem_total_liftFamily h).1 p.2).1⟩,
    Prod.ext (liftTime_neg' r (c p.1.2) p.1.1).symm rfl⟩

/-- **Shears keep families which turn.** -/
theorem turnPlace_liftStructured {r : Fin (k + 1)} (hk : k ≠ 0) {m : ℕ}
    {g g' : Fin (k + 1) → ℕ} {J : IntervalGrid g' a.len}
    {c : C(Canon.TopologicalSimplex a.len, ℝ)}
    {ρ : StructuredFamily (fieldStructure (slicedType (k + 1))) m g a}
    (h : IsLiftable r ρ.family J c) (hρ : ∀ q, TurnPlace k (atPlace ρ q))
    (p : (liftStructured ρ h).family.total) : TurnPlace k (atPlace (liftStructured ρ h) p) := by
  obtain ⟨q, e⟩ := atPlace_liftStructured h p
  rw [e]
  intro hx
  rw [liftTime_fst] at hx
  obtain ⟨hb, s, hs, he⟩ := hρ q hx
  refine ⟨hb, s, hs, ?_⟩
  change liftTime r (c p.1.2) ((value ρ q).1 (heightIndex k)) = _
  rw [show (value ρ q).1 (heightIndex k) = (Pi.single k s, 0) from he]
  refine Prod.ext (liftTime_fst _ _ _) ?_
  rw [liftTime_snd]
  simp [Ne.symm hk]

end Members

/-- The sides given by a vertex lie in the subdiagrams that it lies in. -/
theorem vertexSides_mem (S : Local.Sub (fieldBord (slicedType (n + 1))))
    {x : ((forgetLast (n + 1) ⋙ fieldBord (slicedType (n + 1))).obj
      (Local.Index.mk 1 (cubeCutIndex n))) _⦋0⦌}
    (hx : IsEmptyAtEnds (SSet.const x : (Δ[0] : SSet.{0}) ⟶ _)) (h : S.Mem x)
    {d : Local.Index (n + 2)} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part (cubeWith n CobordismLow.Local.pairCorner
      CobordismLow.Local.cornerSides)).toDiagram.obj d).obj l) :
    S.Mem (((vertexSides hx).app d).app l z) := by
  rw [show ((vertexSides hx).app d).app l z = _ from cubeSidesAt_app hx
    (⟨z.1, cubeWith_mono n CobordismLow.Local.cornerSides_le z.2⟩ :
      ((Local.part (CobordismGeneral.Generation.cubeCornerBoundary n)).toDiagram.obj d).obj l)]
  unfold cubeSidesValue
  split <;>
  · rw [SSet.const_comp]
    exact S.mem_map _ (S.mem_app _ h)

variable (j : ℕ)

/-- **The sheared cut sphere turns.** -/
theorem mem_turnableSub_shearedVertex : (turnableSub (j + 1)).Mem (shearedVertex j) := by
  let ρ := sphereOver j ⦋0⦌
  have hc := abs_halfShear_lt (SimplexCategory.len ⦋0⦌)
  have hρ : ∀ q : ρ.family.total, TurnPlace (j + 1) (atPlace ρ q) := fun q ↦
    turnPlace_sphereEdge (CobordismLow.Opens.basePoint (sphereEdge (j + 1)) _ _ _ q)
  have hS : ∀ q : (shearedSphere (halfShear _) hc).family.total,
      TurnPlace (j + 1) (atPlace (shearedSphere (halfShear _) hc) q) :=
    turnPlace_liftStructured (Nat.succ_ne_zero j) (isLiftable_sphereOver hc) hρ
  exact ⟨trivial, fun p ↦ hS (CobordismLow.Opens.basePoint (shearedSphere (halfShear _) hc) some
    (fun r ↦ cutCast (j + 1) r.castSucc) (𝟙 _) p)⟩

variable {j}

/-- **The sides of the sheared cap turn.** -/
theorem mem_turnableSub_shearedSides {d : Local.Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (z : ((Local.part (cubeWith (j + 1) CobordismLow.Local.pairCorner
      CobordismLow.Local.cornerSides)).toDiagram.obj d).obj l) :
    (turnableSub (j + 1)).Mem (((shearedSides j).app d).app l z) :=
  vertexSides_mem _ _ (mem_turnableSub_shearedVertex j) z

/-- **The path of sheared hemispheres turns.** -/
theorem mem_turnableSub_shearedLowerPath {d : Local.Index (j + 2)} {L : SimplexCategoryᵒᵖ}
    (y : (((Local.part (cubeCorner j)).toDiagram ⋙ tensorRight (Δ[1] : SSet.{0})).obj d).obj L) :
    (turnableSub (j + 1)).Mem (((shearedLowerPath j).app d).app L y).1 := by
  refine ⟨trivial, fun p ↦ ?_⟩
  exact turnPlace_liftStructured (Nat.succ_ne_zero j) _
    (fun q ↦ turnPlace_hemisphereMember _ (CobordismLow.Opens.basePoint _ _ _ _ q)) p

end CobordismProgram.Walls
