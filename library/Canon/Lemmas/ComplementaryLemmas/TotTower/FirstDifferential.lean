/-
The first differential of the tower of total spaces of a based cosimplicial space.
-/
import Canon.Lemmas.ComplementaryLemmas.TotTower.ExtendFamily
import Canon.Lemmas.ComplementaryLemmas.TotTower.FirstPageGroups

/-!
# The first differential of the tower of total spaces

The homotopy spectral sequence of the tower of total spaces of a based cosimplicial space `Y`,
based at the constant maps, has `E₁^{s,t} = π_t(Yˢ)`, and for `t - s ≥ 2` its first differential is
the alternating sum of the cofaces of `Y`.

## Main results

* `ComplementaryLemmas.firstPageEquiv_differential`: the first differential on `E₁^{s,s+n+2}` is the
  alternating sum of the cofaces.
-/

universe u

open CategoryTheory Opposite unitInterval
open scoped Simplicial

noncomputable section

namespace ComplementaryLemmas

/-- The map that moves the points of a simplex towards its centre: at time `0` it is the identity,
at time `1` all points are at the centre. -/
def contractCentre (m : ℕ) : C(I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun q := ⟨fun i => (1 - q.1) * q.2 i + q.1 * ((m : ℝ) + 1)⁻¹,
    fun i => add_nonneg (mul_nonneg (sub_nonneg.2 q.1.2.2) (q.2.2.1 i))
      (mul_nonneg q.1.2.1 (by positivity)), by
    have h : ∑ i, q.2 i = 1 := stdSimplex.sum_eq_one q.2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    ring⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i => by
    have h : Continuous fun q : I × stdSimplex ℝ (Fin (m + 1)) => q.2 i :=
      (continuous_coordinate i).comp continuous_snd
    fun_prop) _

/-- At time `0` the points of the simplex are not moved. -/
theorem contractCentre_zero (m : ℕ) (w : stdSimplex ℝ (Fin (m + 1))) :
    contractCentre m (0, w) = w :=
  stdSimplex.ext (funext fun i => by
    show (1 - ((0 : I) : ℝ)) * w i + ((0 : I) : ℝ) * _ = w i
    rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero])

/-- At time `1` all points of the simplex are at the centre. -/
theorem contractCentre_one (m : ℕ) (w w' : stdSimplex ℝ (Fin (m + 1))) :
    contractCentre m (1, w) = contractCentre m (1, w') :=
  stdSimplex.ext (funext fun i => by
    show (1 - ((1 : I) : ℝ)) * w i + _ = (1 - ((1 : I) : ℝ)) * w' i + _
    rw [Set.Icc.coe_one, sub_self, zero_mul, zero_mul])

/-- The points of a face move on the segments to the centre. -/
theorem contractCentre_map {m : ℕ} (t : I) (i : Fin (m + 2)) (z : stdSimplex ℝ (Fin (m + 1))) :
    contractCentre (m + 1) (t, stdSimplex.map i.succAbove z) = facePoint m (i, σ t, z) :=
  (congrArg (fun t => towardsCentre (t, faceInclusion i z)) (symm_symm t)).symm

variable (Y : CosimplicialObject PointedTopCat.{u}) (N : ℕ∞)

/-- The space of level `k` of a based cosimplicial space. -/
abbrev pointedLevelSpace (k : ℕ) : PointedTop.{u} := PointedTop.ofPointedTopCat.obj (Y.obj ⦋k⦌)

/-- The cofaces of a based cosimplicial space, as based maps. -/
abbrev coface (k : ℕ) (i : Fin (k + 2)) : pointedLevelSpace Y k ⟶ pointedLevelSpace Y (k + 1) :=
  PointedTop.ofPointedTopCat.map (Y.δ i)

/-- The tower of total spaces of a based cosimplicial space, based at the constant maps. -/
abbrev pointedTower : ℕᵒᵖ ⥤ PointedTop.{u} := totTower (TotFamily.ofPointed Y N)

variable {N} {s : ℕ}

/-- The maps `Δˢ → Yˢ` that send the boundary to the base point, as points of the fibre of
filtration `s`. -/
def loopsToFiber (hs : (s : ℕ∞) < N) :
    simplexLoops s (pointedLevelSpace Y s) ⟶ PointedTower.fiber (pointedTower Y N) s.le_succ :=
  fillingToFiber (TotFamily.ofPointed Y N) hs

/-- The maps `Δˢ → Yˢ` that send the boundary to the base point, as points of the stage of the tower
that uses the levels up to `s`. -/
def loopsToStage (hs : (s : ℕ∞) < N) :
    simplexLoops s (pointedLevelSpace Y s) ⟶ (pointedTower Y N).obj (op (s + 1)) :=
  loopsToFiber Y hs ≫ PointedTower.fiberProj _ _

/-- The family at a time of a loop of maps `Δˢ → Yˢ`. -/
def familyAt (hs : (s : ℕ∞) < N) : C(pointedLoops (simplexLoops s (pointedLevelSpace Y s)) × I,
    (pointedTower Y N).obj (op (s + 1))) :=
  ⟨fun q => (loopsToStage Y hs).1 (loopPath q.1 q.2), (loopsToStage Y hs).1.continuous.comp
    (continuous_eval (F := Path (simplexLoops s (pointedLevelSpace Y s)).base
      (simplexLoops s (pointedLevelSpace Y s)).base))⟩

/-- The last map of the family at a time of a loop. -/
theorem topMap_familyAt (hs : (s : ℕ∞) < N)
    (p : pointedLoops (simplexLoops s (pointedLevelSpace Y s))) (t : I) :
    topMap hs (familyAt Y hs (p, t)) = (loopPath p t).1 :=
  replaceMap_self (TotFamily.ofPointed Y N) hs _ _

variable (hs : ((s + 1 : ℕ) : ℕ∞) < N)

/-- The map `Δˢ⁺¹ → Yˢ⁺¹` that the cofaces and a loop of maps `Δˢ → Yˢ` define, moved towards the
centre. -/
def faceContraction (q : I × pointedLoops (simplexLoops s (pointedLevelSpace Y s))) :
    C(stdSimplex ℝ (Fin (s + 1 + 1)), pointedLevelSpace Y (s + 1)) :=
  ((faceMap (coface Y s)).1 q.2).1.comp ((contractCentre (s + 1)).curry q.1)

/-- The moved map depends continuously on the time and the loop. -/
theorem continuous_faceContraction : Continuous (faceContraction Y (s := s)) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_eval.comp
    ((continuous_subtype_val.comp ((faceMap (coface Y s)).1.continuous.comp
      (continuous_snd.comp continuous_fst))).prodMk ((contractCentre (s + 1)).continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))

/-- On the faces the moved map is a coface after the loop at another time. -/
theorem faceContraction_map (q : I × pointedLoops (simplexLoops s (pointedLevelSpace Y s)))
    (i : Fin (s + 2)) (w : stdSimplex ℝ (Fin (s + 1))) :
    faceContraction Y q (stdSimplex.map i.succAbove w) =
      (coface Y s i).1 (topMap ((Nat.cast_lt.2 s.lt_succ_self).trans hs)
        (familyAt Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs) (q.2, σ q.1)) w) := by
  rw [topMap_familyAt]
  refine Eq.trans ?_ (faceMap_apply (coface Y s) q.2 i (σ q.1) w)
  exact congrArg ((faceMap (coface Y s)).1 q.2).1 (contractCentre_map q.1 i w)

/-- The part of a loop of families after the time `1 - t`. -/
def remainingPath (hs : (s : ℕ∞) < N) : C(I × pointedLoops (simplexLoops s (pointedLevelSpace Y s)),
    C(I, (pointedTower Y N).obj (op (s + 1)))) :=
  ContinuousMap.curry ⟨fun q => familyAt Y hs (q.1.2, σ (q.1.1 * σ q.2)),
    (familyAt Y hs).continuous.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_symm.comp ((continuous_fst.comp continuous_fst).mul
        (continuous_symm.comp continuous_snd))))⟩

/-- A loop of families ends at the base point. -/
theorem familyAt_one (hs : (s : ℕ∞) < N)
    (p : pointedLoops (simplexLoops s (pointedLevelSpace Y s))) :
    familyAt Y hs (p, 1) = ((pointedTower Y N).obj (op (s + 1))).base :=
  (congrArg (loopsToStage Y hs).1 (loopPath p).target).trans (loopsToStage Y hs).2

/-- A loop of families begins at the base point. -/
theorem familyAt_zero (hs : (s : ℕ∞) < N)
    (p : pointedLoops (simplexLoops s (pointedLevelSpace Y s))) :
    familyAt Y hs (p, 0) = ((pointedTower Y N).obj (op (s + 1))).base :=
  (congrArg (loopsToStage Y hs).1 (loopPath p).source).trans (loopsToStage Y hs).2

/-- The homotopy in the fibre of filtration `s + 1` from the map `Δˢ⁺¹ → Yˢ⁺¹` that the cofaces and
a loop of maps `Δˢ → Yˢ` define to the loop of families. -/
def fiberHomotopy : C(I × pointedLoops (simplexLoops s (pointedLevelSpace Y s)),
    PointedTower.fiber (pointedTower Y N) (s + 1).le_succ) :=
  ⟨fun q => ⟨(extendTotFamily hs (familyAt Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs) (q.2, σ q.1))
      (faceContraction Y q) (faceContraction_map Y hs q),
        remainingPath Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs) q), by
      refine Eq.trans ?_ (restrict_extendTotFamily hs _ _ _).symm
      show familyAt Y _ (q.2, σ (q.1 * σ 0)) = _
      rw [symm_zero, mul_one], by
      show familyAt Y _ (q.2, σ (q.1 * σ 1)) = _
      rw [symm_one, mul_zero, symm_zero, familyAt_one]⟩,
    Continuous.subtype_mk ((continuous_extendTotFamily hs ((familyAt Y _).continuous.comp
      (continuous_snd.prodMk (continuous_symm.comp continuous_fst)))
        (continuous_faceContraction Y) (faceContraction_map Y hs)).prodMk
          (remainingPath Y _).continuous) _⟩

/-- At time `0` the homotopy is at the map `Δˢ⁺¹ → Yˢ⁺¹` that the cofaces and the loop define. -/
theorem fiberHomotopy_zero (p : pointedLoops (simplexLoops s (pointedLevelSpace Y s))) :
    fiberHomotopy Y hs (0, p) = (loopsToFiber Y hs).1 ((faceMap (coface Y s)).1 p) := by
  refine Subtype.ext (Prod.ext (family_ext hs ?_ ?_) (ContinuousMap.ext fun t => ?_))
  · refine (restrict_extendTotFamily hs _ _ _).trans ?_
    show familyAt Y _ (p, σ 0) = _
    rw [symm_zero, familyAt_one]
    exact (restrict_replaceTop (TotFamily.ofPointed Y N) hs _).symm
  · refine (topMap_extendTotFamily hs _ _ _).trans (Eq.trans ?_
      (replaceMap_self (TotFamily.ofPointed Y N) hs _ _).symm)
    exact ContinuousMap.ext fun w =>
      congrArg ((faceMap (coface Y s)).1 p).1 (contractCentre_zero (s + 1) w)
  · show familyAt Y _ (p, σ (0 * σ t)) = _
    rw [zero_mul, symm_zero, familyAt_one]
    rfl

/-- At time `1` the homotopy is at the loop of families. -/
theorem fiberHomotopy_one (p : pointedLoops (simplexLoops s (pointedLevelSpace Y s))) :
    fiberHomotopy Y hs (1, p) = (PointedTower.ofLoops (pointedTower Y N) (s + 1).le_succ).1
      ((basedLoopMap (loopsToStage Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs))).1 p) := by
  refine Subtype.ext (Prod.ext (family_ext hs ?_ ?_) (ContinuousMap.ext fun t => ?_))
  · refine (restrict_extendTotFamily hs _ _ _).trans ?_
    show familyAt Y _ (p, σ 1) = _
    rw [symm_one, familyAt_zero]
    rfl
  · refine (topMap_extendTotFamily hs _ _ _).trans (ContinuousMap.ext fun w => ?_)
    refine (congrArg ((faceMap (coface Y s)).1 p).1 ((contractCentre_one (s + 1) w
      (stdSimplex.map (Fin.succAbove 0) (stdSimplex.vertex 0))).trans
        (contractCentre_map 1 0 (stdSimplex.vertex 0)))).trans ?_
    refine (faceMap_apply (coface Y s) p 0 (σ 1) _).trans ?_
    rw [symm_one, Path.source]
    exact (coface Y s 0).2
  · show familyAt Y _ (p, σ (1 * σ t)) = _
    rw [one_mul, symm_symm]
    rfl

/-- The homotopy keeps the base point fixed. -/
theorem fiberHomotopy_base (t : I) : fiberHomotopy Y hs (t, (pointedLoops _).base) =
    (PointedTower.fiber (pointedTower Y N) (s + 1).le_succ).base := by
  refine Subtype.ext (Prod.ext (family_ext hs ?_ ?_) (ContinuousMap.ext fun r => ?_))
  · exact (restrict_extendTotFamily hs _ _ _).trans (loopsToStage Y _).2
  · refine (topMap_extendTotFamily hs _ _ _).trans (ContinuousMap.ext fun w => ?_)
    exact congrArg (fun g : simplexLoops (s + 1) (pointedLevelSpace Y (s + 1)) =>
      g.1 (contractCentre (s + 1) (t, w))) (faceMap (coface Y s)).2
  · exact (loopsToStage Y _).2

/-- The map `Δˢ⁺¹ → Yˢ⁺¹` that the cofaces and a loop of maps `Δˢ → Yˢ` define is, in the fibre of
filtration `s + 1`, homotopic to the loop of families. -/
theorem basedHomotopyMap_faceMap_loopsToFiber (n : ℕ)
    (x : HomotopyGroup (Fin n) (pointedLoops (simplexLoops s (pointedLevelSpace Y s)))
      (pointedLoops (simplexLoops s (pointedLevelSpace Y s))).base) :
    basedHomotopyMap (loopsToFiber Y hs) n (basedHomotopyMap (faceMap (coface Y s)) n x) =
      basedHomotopyMap (PointedTower.ofLoops (pointedTower Y N) (s + 1).le_succ) n (basedHomotopyMap
        (basedLoopMap (loopsToStage Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs))) n x) := by
  rw [← basedHomotopyMap_comp, ← basedHomotopyMap_comp]
  exact basedHomotopyMap_eq_of_homotopy _ _ (fiberHomotopy Y hs) (fiberHomotopy_zero Y hs)
    (fiberHomotopy_one Y hs) (fiberHomotopy_base Y hs) n x

/-- The elements of `πₙ` of the space of maps `Δˢ → Yˢ` that send the boundary to the base point, as
elements of the first page. -/
def toFirstPage (hs : (s : ℕ∞) < N) (n : ℕ) (x : HomotopyGroup (Fin n)
    (simplexLoops s (pointedLevelSpace Y s)) (simplexLoops s (pointedLevelSpace Y s)).base) :
    PointedTower.page (pointedTower Y N) 0 s n :=
  ⟨basedHomotopyMap (loopsToFiber Y hs) n x, by
    rw [PointedTower.page_zero]
    exact Set.mem_univ _⟩

/-- All elements of the first page come from exactly one element. -/
theorem bijective_toFirstPage (hs : (s : ℕ∞) < N) (n : ℕ) :
    Function.Bijective (toFirstPage Y hs n) := by
  have h := fillingToFiber_bijective (TotFamily.ofPointed Y N) hs n
  refine ⟨fun x y hxy => h.1 (congrArg Subtype.val hxy), fun y => ?_⟩
  obtain ⟨x, hx⟩ := h.2 y.1
  exact ⟨x, Subtype.ext hx⟩

/-- The first differential of the class of a cube of maps `Δˢ → Yˢ` is the class of the maps
`Δˢ⁺¹ → Yˢ⁺¹` that the cofaces define. -/
theorem differential_toFirstPage (n : ℕ) (x : HomotopyGroup (Fin (n + 1))
    (simplexLoops s (pointedLevelSpace Y s)) (simplexLoops s (pointedLevelSpace Y s)).base) :
    PointedTower.differential (pointedTower Y N) 0 s n
      (toFirstPage Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs) (n + 1) x) =
        toFirstPage Y hs n (basedHomotopyMap (faceMap (coface Y s)) n (toBasedLoops _ n x)) := by
  refine Subtype.ext (Eq.trans ?_ (basedHomotopyMap_faceMap_loopsToFiber Y hs n _).symm)
  rw [← toBasedLoops_map]
  refine congrArg (fun z => basedHomotopyMap (PointedTower.ofLoops (pointedTower Y N)
    (s + 1).le_succ) n (toBasedLoops _ n z)) ?_
  refine (basedHomotopyMap_comp (loopsToFiber Y _) (PointedTower.fiberProj (pointedTower Y N) _ ≫
    PointedTower.restriction (pointedTower Y N) le_rfl) (n + 1) x).symm.trans ?_
  rw [PointedTower.restriction_self, Category.comp_id]
  rfl

/-- The first differential `E₁^{s,s+n+2} → E₁^{s+1,s+n+2}` of the tower of total spaces of a based
cosimplicial space `Y` is the alternating sum of the cofaces `πₙ₊ₛ₊₂(Yˢ) → πₙ₊ₛ₊₂(Yˢ⁺¹)`. -/
theorem firstPageEquiv_differential (n : ℕ)
    (x : PointedTower.page (pointedTower Y N) 0 s (n + 2)) :
    firstPageEquiv (TotFamily.ofPointed Y N) hs (n + 1) (n + s + 2) (by omega)
      (PointedTower.differential (pointedTower Y N) 0 s (n + 1) x) =
        ∏ i : Fin (s + 2), basedHomotopyMap (coface Y s i) (n + s + 2)
          (firstPageEquiv (TotFamily.ofPointed Y N) ((Nat.cast_lt.2 s.lt_succ_self).trans hs)
            (n + 2) (n + s + 2) (by omega) x) ^ (-1 : ℤ) ^ (i : ℕ) := by
  obtain ⟨x, rfl⟩ := (bijective_toFirstPage Y ((Nat.cast_lt.2 s.lt_succ_self).trans hs) (n + 2)).2 x
  rw [differential_toFirstPage Y hs, firstPageEquiv_ofPointed hs Y _ _ _ _ rfl,
    firstPageEquiv_ofPointed _ Y _ _ _ _ rfl]
  exact simplexLoopsClass_faceMap (coface Y s) n x

end ComplementaryLemmas
