/-
Chains of polygonal links that follow a link homotopy.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.VertexMove

/-!
# From a link homotopy to a chain of moves

All vertices of a polygonal link are moved one after the other.

## Main results

* `Checks.LinkHomotopyMoves.exists_isCarried_of_near`: links with near vertices are isotopic.
* `Checks.LinkHomotopyMoves.InGeneralPosition.exists_near`: all vertices are moved.
-/

open Set Filter Real LinkHomotopy AffineMap
open scoped Topology NNReal

namespace Checks.LinkHomotopyMoves

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {N : ℕ} [NeZero N]

/-- Linear maps carry polygons to the polygons through the images of the vertices. -/
theorem polygonLink_map (A : E →ₗ[ℝ] F) (w : ι × ZMod N → E) (i : ι) (θ : ℝ) :
    polygonLink (fun z => A (w z)) i θ = A (polygonLink w i θ) := by
  obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := N) θ
  rw [polygonLink_edge _ i k h0 h1.le, polygonLink_edge _ i k h0 h1.le, lineMap_apply_module,
    lineMap_apply_module, map_add, map_smul, map_smul]

/-- **Small changes of the vertices.**  Polygons whose vertices are close to those of a link form an
ambient isotopic link. -/
theorem exists_isCarried_of_near [Finite ι] [FiniteDimensional ℝ E] {w : ι × ZMod N → E}
    (hw : AreDisjointCircles (polygonLink w)) :
    ∃ ρ > 0, ∀ v : ι × ZMod N → E, (∀ z, dist (v z) (w z) < ρ) →
      IsCarried (polygonLink w) (polygonLink v) := by
  classical
  cases nonempty_fintype ι
  -- the coordinates of the points of the polygons with respect to the vertices
  let e : ι × ZMod N → ι × ZMod N → ℝ := fun z => Pi.single z 1
  obtain ⟨C, hC, hbound⟩ := (arePolygons_polygonLink w).exists_norm_sub_le hw
    (arePolygons_polygonLink e)
  have hcard : (0 : ℝ) ≤ Fintype.card (ι × ZMod N) := Nat.cast_nonneg _
  refine ⟨1 / (lipschitzExtensionConstant E * (Fintype.card (ι × ZMod N) * C) + 1), by positivity,
    fun v hv => ?_⟩
  set ρ := 1 / (lipschitzExtensionConstant E * (Fintype.card (ι × ZMod N) * C) + 1) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : (lipschitzExtensionConstant E : ℝ) * (Fintype.card (ι × ZMod N) * C * ρ) < 1 := by
    rw [hρ, mul_one_div, mul_div_assoc', div_lt_one (by positivity)]
    exact lt_add_one _
  -- the displacement as a linear function of the coordinates
  let A : (ι × ZMod N → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ fun z => v z - w z
  have hA : ∀ f, ‖A f‖ ≤ Fintype.card (ι × ZMod N) * (ρ * ‖f‖) := fun f => by
    rw [Fintype.linearCombination_apply]
    calc ‖∑ z, f z • (v z - w z)‖ ≤ ∑ _z : ι × ZMod N, ρ * ‖f‖ := norm_sum_le_of_le _ fun z _ => by
          rw [norm_smul, mul_comm, ← dist_eq_norm]
          exact mul_le_mul (hv z).le (norm_le_pi_norm f z) (norm_nonneg _) hρ0.le
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hAe : ∀ z, A (e z) = v z - w z := fun z => by
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hdiff : ∀ i θ, polygonLink v i θ - polygonLink w i θ = A (polygonLink e i θ) := fun i θ => by
    rw [← polygonLink_map, sub_eq_iff_eq_add']
    have := polygonLink_add_smul w (fun z => A (e z)) 1 i θ
    rw [one_smul] at this
    rw [← this]
    congr 1
    funext z
    rw [hAe, one_smul, add_sub_cancel]
  obtain ⟨k, hk, hkx⟩ := exists_isotopic_of_slow (X := ι × ℝ) (f := fun x => polygonLink w x.1 x.2)
    (g := fun x => polygonLink v x.1 x.2)
    (ε := ⟨Fintype.card (ι × ZMod N) * C * ρ, by positivity⟩) (by
      rw [← NNReal.coe_lt_coe]
      exact hρ1) fun x y => by
      rw [hdiff, hdiff, ← map_sub]
      refine (hA _).trans ?_
      show _ ≤ Fintype.card (ι × ZMod N) * C * ρ * _
      have := mul_le_mul_of_nonneg_left (hbound x.1 y.1 x.2 y.2) (mul_nonneg hcard hρ0.le)
      linarith
  exact ⟨k, hk, fun i θ => hkx (i, θ)⟩

/-- **Moving all vertices.**  The vertices of a link in general position are moved, one after the
other, close to given new places.  If different components of all polygons with vertices near the
points `c z` are disjoint, and both the old and the new places are such, then the links before and
after the move are related. -/
theorem InGeneralPosition.exists_near [Finite ι] (hN : 5 ≤ N) {c w w' : ι × ZMod N → ℂ × ℝ} {ε : ℝ}
    (hdis : ∀ v : ι × ZMod N → ℂ × ℝ, (∀ z, dist (v z) (c z) < ε) → ∀ i j, i ≠ j → ∀ s t,
      polygonLink v i s ≠ polygonLink v j t)
    (hw : InGeneralPosition w) (hwc : ∀ z, dist (w z) (c z) < ε) (hwc' : ∀ z, dist (w' z) (c z) < ε)
    {η : ℝ} (hη : 0 < η) : ∃ v : ι × ZMod N → ℂ × ℝ, InGeneralPosition v ∧
      (∀ z, dist (v z) (w' z) < η) ∧ AreRelated (polygonLink w) (polygonLink v) := by
  classical
  cases nonempty_fintype ι
  have key : ∀ S : Finset (ι × ZMod N), ∃ v : ι × ZMod N → ℂ × ℝ, InGeneralPosition v ∧
      (∀ z ∈ S, dist (v z) (w' z) < η) ∧ (∀ z, dist (v z) (c z) < ε) ∧
        AreRelated (polygonLink w) (polygonLink v) := fun S => by
    induction S using Finset.induction with
    | empty => exact ⟨w, hw, fun z hz => absurd hz (Finset.notMem_empty z), hwc,
        Relation.EqvGen.refl _⟩
    | @insert x S hx ih =>
      obtain ⟨v, hv, hvS, hvc, hrel⟩ := ih
      obtain ⟨y, ⟨hy1, hy2⟩, hgen, hgood⟩ := hv.exists_good x
        (O := Metric.ball (w' x) η ∩ Metric.ball (c x) ε)
        (Metric.isOpen_ball.inter Metric.isOpen_ball) ⟨w' x, Metric.mem_ball_self hη, hwc' x⟩
      have hpath : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z,
          dist (Function.update v x ((1 - t) • v x + t • y) z) (c z) < ε := fun t ht z => by
        by_cases hz : z = x
        · subst hz
          rw [Function.update_self]
          exact (convex_ball (c z) ε) (hvc z) hy2 (by linarith [ht.2]) ht.1 (by ring)
        · rw [Function.update_of_ne hz]
          exact hvc z
      refine ⟨Function.update v x y, hgen, fun z hz => ?_, fun z => ?_, hrel.trans _ _ _
        (hv.areRelated_update hN hgen hgood fun t ht => hdis _ (hpath t ht))⟩
      · by_cases hz' : z = x
        · subst hz'
          rw [Function.update_self]
          exact hy1
        · rw [Function.update_of_ne hz']
          exact hvS z ((Finset.mem_insert.1 hz).resolve_left hz')
      · have := hpath 1 (by simp) z
        simpa using this
  obtain ⟨v, hv, hvS, -, hrel⟩ := key Finset.univ
  exact ⟨v, hv, fun z => hvS z (Finset.mem_univ z), hrel⟩

end Checks.LinkHomotopyMoves
