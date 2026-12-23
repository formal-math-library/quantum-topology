/-
The alternating sum over the faces of a simplex.
-/
import Canon.Lemmas.ComplementaryLemmas.SimplexLoops.Faces

/-!
# The alternating sum over the faces of a simplex

Loops `pᵢ` of the space `S(m)` of maps `Δᵐ → Z` that send the boundary to the base point, one for
each face of `Δᵐ⁺¹`, define a point of `S(m + 1)`, which is the loop space of `S(m)`. On homotopy
groups of positive degree this is the alternating sum.

## Main results

* `ComplementaryLemmas.basedHomotopyMap_faceLoops`: the formula for the alternating sum.
-/

universe u

open CategoryTheory unitInterval

noncomputable section

namespace ComplementaryLemmas

variable {m : ℕ}

/-- The smallest coordinate of a point of a simplex. -/
def minCoordinate (w : stdSimplex ℝ (Fin (m + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => w i

/-- The smallest coordinate is at most every coordinate. -/
theorem minCoordinate_le (w : stdSimplex ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    minCoordinate w ≤ w i := Finset.inf'_le _ (Finset.mem_univ i)

/-- A coordinate that is at most every coordinate is the smallest one. -/
theorem minCoordinate_eq (w : stdSimplex ℝ (Fin (m + 1))) (i : Fin (m + 1)) (h : ∀ j, w i ≤ w j) :
    minCoordinate w = w i :=
  le_antisymm (minCoordinate_le w i) (Finset.le_inf' _ _ fun j _ => h j)

/-- The smallest coordinate is not negative. -/
theorem minCoordinate_nonneg (w : stdSimplex ℝ (Fin (m + 1))) : 0 ≤ minCoordinate w :=
  Finset.le_inf' _ _ fun j _ => stdSimplex.zero_le w j

/-- The smallest coordinate is continuous. -/
theorem continuous_minCoordinate : Continuous (minCoordinate (m := m)) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ => continuous_coordinate i

/-- The map that moves the share of the centre in a point `w` of `Δᵐ` towards the vertex `i`: at
time `1` it is the identity. -/
def pushToVertex (i : Fin (m + 1)) :
    C(I × stdSimplex ℝ (Fin (m + 1)), stdSimplex ℝ (Fin (m + 1))) where
  toFun q := ⟨fun k => q.2 k - (1 - q.1) * minCoordinate q.2 +
      if k = i then (1 - q.1) * ((m + 1 : ℝ) * minCoordinate q.2) else 0, fun k => by
    have h₀ := minCoordinate_nonneg q.2
    have h₁ := minCoordinate_le q.2 k
    have ht : 0 ≤ 1 - (q.1 : ℝ) := sub_nonneg.2 q.1.2.2
    have ht' : (1 - (q.1 : ℝ)) * minCoordinate q.2 ≤ minCoordinate q.2 :=
      mul_le_of_le_one_left h₀ (sub_le_self _ q.1.2.1)
    refine add_nonneg (sub_nonneg.2 (ht'.trans h₁)) ?_
    split_ifs
    exacts [by positivity, le_rfl], by
    have h : ∑ j, q.2 j = 1 := stdSimplex.sum_eq_one q.2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), nsmul_eq_mul]
    push_cast
    ring⟩
  continuous_toFun := by
    have h (k : Fin (m + 1)) : Continuous fun q : I × stdSimplex ℝ (Fin (m + 1)) => q.2 k :=
      (continuous_coordinate k).comp continuous_snd
    have hμ : Continuous fun q : I × stdSimplex ℝ (Fin (m + 1)) => minCoordinate q.2 :=
      continuous_minCoordinate.comp continuous_snd
    have ht : Continuous fun q : I × stdSimplex ℝ (Fin (m + 1)) => 1 - (q.1 : ℝ) :=
      continuous_const.sub (continuous_subtype_val.comp continuous_fst)
    refine Continuous.subtype_mk (continuous_pi fun k => ((h k).sub (ht.mul hμ)).add ?_) _
    split_ifs
    exacts [ht.mul (continuous_const.mul hμ), continuous_const]

/-- The coordinates of the moved point. -/
theorem pushToVertex_apply (i k : Fin (m + 1)) (q : I × stdSimplex ℝ (Fin (m + 1))) :
    pushToVertex i q k = q.2 k - (1 - q.1) * minCoordinate q.2 +
      if k = i then (1 - q.1) * ((m + 1 : ℝ) * minCoordinate q.2) else 0 := rfl

/-- At time `1` no point is moved. -/
theorem pushToVertex_one (i : Fin (m + 1)) (w : stdSimplex ℝ (Fin (m + 1))) :
    pushToVertex i (1, w) = w :=
  stdSimplex.ext (funext fun k => by
    refine (pushToVertex_apply i k (1, w)).trans ?_
    rw [Set.Icc.coe_one, sub_self, zero_mul, sub_zero, zero_mul, ite_self, add_zero])

/-- Points of the boundary are not moved. -/
theorem pushToVertex_of_boundary (i : Fin (m + 1)) (t : I) (w : stdSimplex ℝ (Fin (m + 1)))
    (hw : ∃ k, w k = 0) : pushToVertex i (t, w) = w := by
  obtain ⟨j, hj⟩ := hw
  have h : minCoordinate w = 0 :=
    (minCoordinate_eq w j fun k => hj.le.trans (stdSimplex.zero_le w k)).trans hj
  refine stdSimplex.ext (funext fun k => (pushToVertex_apply i k (t, w)).trans ?_)
  rw [h, mul_zero, sub_zero, mul_zero, mul_zero, ite_self, add_zero]

/-- Composing maps `Δᵐ → Z` with the maps that move points towards a vertex. -/
def pushHomotopy (i : Fin (m + 1)) (Z : PointedTop.{u}) :
    C(I × simplexLoops m Z, simplexLoops m Z) :=
  ⟨fun q => ⟨q.2.1.comp ((pushToVertex i).curry q.1), fun w hw => by
      refine (congrArg q.2.1 (pushToVertex_of_boundary i q.1 w hw)).trans (q.2.2 w hw)⟩,
    Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry
      (fun q : I × simplexLoops m Z => q.2.1.comp ((pushToVertex i).curry q.1))
      (continuous_eval.comp ((continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst)).prodMk ((pushToVertex i).continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))) _⟩

/-- The map that composes a map `Δᵐ → Z` with the map that moves the centre to a vertex. -/
def pushLoops (i : Fin (m + 1)) (Z : PointedTop.{u}) : simplexLoops m Z ⟶ simplexLoops m Z :=
  ⟨⟨fun g => pushHomotopy i Z (0, g),
    (pushHomotopy i Z).continuous.comp (continuous_const.prodMk continuous_id)⟩, rfl⟩

/-- Moving the centre to a vertex does not change elements of homotopy groups. -/
theorem basedHomotopyMap_pushLoops (i : Fin (m + 1)) (Z : PointedTop.{u}) (n : ℕ)
    (a : HomotopyGroup (Fin n) (simplexLoops m Z) (simplexLoops m Z).base) :
    basedHomotopyMap (pushLoops i Z) n a = a :=
  (basedHomotopyMap_eq_of_homotopy (pushLoops i Z) (𝟙 _) (pushHomotopy i Z) (fun _ => rfl)
    (fun g => Subtype.ext (ContinuousMap.ext fun w => congrArg g.1 (pushToVertex_one i w)))
    (fun _ => rfl) n a).trans (basedHomotopyMap_id n a)

/-- The coordinates of a point on a segment from a face to the centre. -/
theorem facePoint_apply (x : Fin (m + 2) × I × stdSimplex ℝ (Fin (m + 1))) (k : Fin (m + 2)) :
    facePoint m x k = x.2.1 * stdSimplex.map x.1.succAbove x.2.2 k +
      (1 - x.2.1) * (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := by
  show (1 - (1 - (x.2.1 : ℝ))) * _ + (1 - (x.2.1 : ℝ)) * _ = _
  rw [sub_sub_cancel]
  rfl

/-- Moving the centre to the vertex `i` makes the segments from a face to the centre end in this
vertex. -/
theorem pushToVertex_facePoint (i k : Fin (m + 2))
    (x : Fin (m + 2) × I × stdSimplex ℝ (Fin (m + 1))) :
    pushToVertex i (0, facePoint m x) k = x.2.1 * stdSimplex.map x.1.succAbove x.2.2 k +
      if k = i then 1 - (x.2.1 : ℝ) else 0 := by
  have h : minCoordinate (facePoint m x) = (1 - x.2.1) * (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    have e : facePoint m x x.1 = (1 - x.2.1) * (((m + 1 : ℕ) : ℝ) + 1)⁻¹ := by
      rw [facePoint_apply, map_succAbove_self, mul_zero, zero_add]
    refine (minCoordinate_eq _ x.1 fun j => ?_).trans e
    rw [e, facePoint_apply]
    exact le_add_of_nonneg_left (mul_nonneg x.2.1.2.1 (stdSimplex.zero_le _ j))
  have h' : (((m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
  rw [pushToVertex_apply, h, facePoint_apply, Set.Icc.coe_zero, sub_zero, one_mul, one_mul,
    add_sub_cancel_right, mul_left_comm, mul_inv_cancel₀ h', mul_one]

/-- A cyclic permutation of the vertices brings the cone over the face `i` from the vertex `i` to
the cone over the face `0` from the vertex `0`. -/
theorem simplexPerm_pushToVertex (i : Fin (m + 2)) (t : I) (z : stdSimplex ℝ (Fin (m + 1))) :
    simplexPerm i.cycleRange (pushToVertex i (0, facePoint m (i, t, z))) = conePrism m (t, z) := by
  refine stdSimplex.ext (funext fun k => ?_)
  obtain ⟨k, rfl⟩ := i.cycleRange.surjective k
  rw [simplexPerm_apply, pushToVertex_facePoint]
  induction k using i.succAboveCases with
  | x =>
    rw [if_pos rfl, map_succAbove_self, mul_zero, zero_add, Fin.cycleRange_self, conePrism_zero]
  | p k =>
    rw [if_neg (Fin.succAbove_ne i k), map_succAbove_apply, add_zero, Fin.cycleRange_succAbove,
      conePrism_succ]

/-- A loop of maps on a single face defines, up to moving the centre to a vertex and permuting the
vertices, the map that corresponds to this loop. -/
theorem basedPiSingle_faceLoops (i : Fin (m + 2)) (Z : PointedTop.{u}) :
    basedPiSingle (fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z)) i ≫ faceLoops Z m =
      (isPrism_conePrism m).ofLoops ≫ simplexLoopsPerm Z i.cycleRange ≫ pushLoops i Z := by
  refine Subtype.ext (ContinuousMap.ext fun p => Subtype.ext (ContinuousMap.ext fun w => ?_))
  obtain ⟨⟨j, t, z⟩, rfl⟩ := surjective_facePoint w
  refine (faceLoops_apply Z _ j t z).trans ?_
  show _ = ((isPrism_conePrism m).ofLoops.1 p).1
    (simplexPerm i.cycleRange (pushToVertex i (0, facePoint m (j, t, z))))
  by_cases h : j = i
  · subst h
    rw [simplexPerm_pushToVertex, IsPrism.ofLoops_apply]
    exact congrArg (fun q : pointedLoops (simplexLoops m Z) => (loopPath q t).1 z)
      (basedPiSingle_self (fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z)) j p)
  · have h₁ : ∃ k, simplexPerm i.cycleRange (pushToVertex i (0, facePoint m (j, t, z))) k = 0 := by
      refine ⟨i.cycleRange j, ?_⟩
      rw [simplexPerm_apply, pushToVertex_facePoint, if_neg h, map_succAbove_self, mul_zero,
        zero_add]
    refine Eq.trans ?_ (((isPrism_conePrism m).ofLoops.1 p).2 _ h₁).symm
    exact congrArg (fun q : pointedLoops (simplexLoops m Z) => (loopPath q t).1 z)
      (basedPiSingle_of_ne (fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z)) h p)

/-- The alternating sum over the faces: loops of `S(m)`, one for each face of `Δᵐ⁺¹`, define an
element of `S(m + 1)`, which is the loop space of `S(m)`. On homotopy groups of positive degree this
is the alternating sum. -/
theorem basedHomotopyMap_faceLoops (Z : PointedTop.{u}) (n : ℕ)
    (a : HomotopyGroup (Fin (n + 1))
      (basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z))
      (basedPi fun _ : Fin (m + 2) => pointedLoops (simplexLoops m Z)).base) :
    HomotopyGroup.loopsEquiv (w := (simplexLoops m Z).base) (n + 1) (basedHomotopyMap
      (faceLoops Z m ≫ (isPrism_conePrism m).toLoops) (n + 1) a) =
        ∏ i : Fin (m + 2), HomotopyGroup.loopsEquiv (w := (simplexLoops m Z).base) (n + 1)
          (basedHomotopyMap (basedPiProj _ i) (n + 1) a) ^ (-1 : ℤ) ^ (i : ℕ) := by
  refine (map_eq_prod ((HomotopyGroup.loopsEquiv (w := (simplexLoops m Z).base)
    (n + 1)).toMonoidHom.comp (basedHomotopyHom (faceLoops Z m ≫ (isPrism_conePrism m).toLoops) n))
      a).trans (Finset.prod_congr rfl fun i _ => ?_)
  refine Eq.trans (congrArg (HomotopyGroup.loopsEquiv (w := (simplexLoops m Z).base) (n + 1)) ?_)
    (map_zpow (HomotopyGroup.loopsEquiv (w := (simplexLoops m Z).base) (n + 1)) _ _)
  generalize basedHomotopyMap (basedPiProj _ i) (n + 1) a = b
  refine (basedHomotopyMap_comp ..).symm.trans ?_
  rw [← Category.assoc, basedPiSingle_faceLoops, basedHomotopyMap_comp, basedHomotopyMap_comp,
    basedHomotopyMap_comp, basedHomotopyMap_pushLoops, basedHomotopyMap_simplexLoopsPerm,
    Fin.sign_cycleRange]
  refine (map_zpow (basedHomotopyHom (isPrism_conePrism m).toLoops n) _ _).trans ?_
  have e : basedHomotopyMap (isPrism_conePrism m).toLoops (n + 1)
      (basedHomotopyMap (isPrism_conePrism m).ofLoops (n + 1) b) = b := by
    rw [← basedHomotopyMap_comp, IsPrism.ofLoops_toLoops, basedHomotopyMap_id]
  exact congrArg₂ (· ^ ·) e (by rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one])

end ComplementaryLemmas
