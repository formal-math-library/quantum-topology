/-
Closed polygons with given vertices as polygonal curves.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.ClosedPolygons
import Canon.Lemmas.LinkHomotopy.Decide.ClosedPolygon
import Mathlib.Data.ZMod.Basic

/-!
# Links with given vertices

A family of closed polygons with `N` vertices each is given by its vertices `w (i, k)`, with `k`
modulo `N`.

## Main definitions and results

* `Checks.LinkHomotopyMoves.polygonLink`, `Checks.LinkHomotopyMoves.polygonLink_edge`
* `Checks.LinkHomotopyMoves.arePolygons_polygonLink`
-/

open Set Filter Real AffineMap
open scoped Topology

namespace Checks.LinkHomotopyMoves

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

/-- The closed polygons with the vertices `w (i, 0), …, w (i, N - 1)`. -/
noncomputable def polygonLink (w : ι × ZMod N → E) (i : ι) (θ : ℝ) : E :=
  LinkHomotopy.closedPoly N (fun k : ℕ => w (i, k)) θ

/-- The polygons have period `2π`. -/
theorem periodic_polygonLink (w : ι × ZMod N → E) (i : ι) :
    Function.Periodic (polygonLink w i) (2 * π) := fun θ =>
  LinkHomotopy.closedPoly_add_two_pi _ θ

variable [NeZero N]

/-- The `k`-th edge is run through from the time `2πk/N` to the time `2π(k+1)/N`. -/
theorem polygonLink_edge (w : ι × ZMod N → E) (i : ι) (k : ℤ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    polygonLink w i ((k + r) / N * (2 * π)) = lineMap (w (i, k)) (w (i, k + 1)) r := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hN' : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
  -- the edge with a number below `N`
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k hN'.ne')
  have hlN : l < N := by
    have := Int.emod_lt_of_pos k hN'
    omega
  have hk : k = l + N * (k / N) := by
    have := Int.emod_add_mul_ediv k N
    omega
  have hkr : (k : ℝ) = l + N * (k / N : ℤ) := by exact_mod_cast hk
  have e : (k + r) / N * (2 * π) = (l + r) / N * (2 * π) + (k / N : ℤ) * (2 * π) := by
    rw [hkr]
    field_simp
    ring
  have hmod : ((k : ℤ) : ZMod N) = (l : ZMod N) := by
    have := congrArg (Int.cast : ℤ → ZMod N) hk
    simpa using this
  have hr : (l : ℝ) + r ≤ N := by
    have : (l : ℝ) + 1 ≤ N := by exact_mod_cast hlN
    linarith
  rw [e, (periodic_polygonLink w i).int_mul, polygonLink,
    LinkHomotopy.closedPoly_mul_two_pi _ (NeZero.ne N) (by positivity) ((div_le_one hN).2 hr),
    div_mul_cancel₀ _ hN.ne', LinkHomotopy.polyLine_eq _ hlN (by linarith) (by linarith),
    add_sub_cancel_left, hmod]
  congr 2
  · rw [ZMod.natCast_mod]
  · rw [ZMod.natCast_mod]
    push_cast
    rfl

/-- Every parameter lies on an edge, together with the parameters shortly after it. -/
theorem exists_edge_right (θ : ℝ) : ∃ (k : ℤ) (r : ℝ), 0 ≤ r ∧ r < 1 ∧
    θ = (k + r) / N * (2 * π) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.pi_pos
  refine ⟨⌊θ * N / (2 * π)⌋, Int.fract (θ * N / (2 * π)), Int.fract_nonneg _,
    Int.fract_lt_one _, ?_⟩
  rw [Int.floor_add_fract]
  field_simp

/-- Every parameter lies on an edge, together with the parameters shortly before it. -/
theorem exists_edge_left (θ : ℝ) : ∃ (k : ℤ) (r : ℝ), 0 < r ∧ r ≤ 1 ∧
    θ = (k + r) / N * (2 * π) := by
  obtain ⟨k, r, h0, h1, h⟩ := exists_edge_right (N := N) (-θ)
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨-k - 1, 1 - r, by linarith, by linarith, ?_⟩
  rw [← neg_neg θ, h]
  push_cast
  ring

/-- The polygons are polygonal curves. -/
theorem arePolygons_polygonLink (w : ι × ZMod N → E) : ArePolygons (polygonLink w) where
  periodic := periodic_polygonLink w
  rays i θ := by
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hpi := Real.pi_pos
    obtain ⟨k, r, h0, h1, h⟩ := exists_edge_right (N := N) θ
    obtain ⟨k', r', h0', h1', h'⟩ := exists_edge_left (N := N) θ
    refine ⟨(N / (2 * π)) • (w (i, k + 1) - w (i, k)),
      (N / (2 * π)) • (w (i, k') - w (i, k' + 1)), ?_⟩
    have e1 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), r + s * (N / (2 * π)) < 1 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa))
    have e2 : ∀ᶠ s in 𝓝[≥] (0 : ℝ), 0 < r' - s * (N / (2 * π)) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa))
    filter_upwards [e1, e2, self_mem_nhdsWithin] with s e1 e2 hs
    have hs : 0 ≤ s * (N / (2 * π)) := mul_nonneg hs (by positivity)
    constructor
    · have : θ + s = (k + (r + s * (N / (2 * π)))) / N * (2 * π) := by
        rw [h]
        field_simp
        ring
      rw [this, polygonLink_edge w i k (by linarith) e1.le, h, polygonLink_edge w i k h0 h1.le,
        lineMap_apply_module', lineMap_apply_module']
      module
    · have : θ - s = (k' + (r' - s * (N / (2 * π)))) / N * (2 * π) := by
        rw [h']
        field_simp
        ring
      rw [this, polygonLink_edge w i k' e2.le (by linarith), h', polygonLink_edge w i k' h0'.le h1',
        lineMap_apply_module', lineMap_apply_module']
      module

/-- The polygons depend linearly on their vertices. -/
theorem polygonLink_add_smul (w w' : ι × ZMod N → E) (c : ℝ) (i : ι) (θ : ℝ) :
    polygonLink (fun z => w z + c • w' z) i θ = polygonLink w i θ + c • polygonLink w' i θ := by
  obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := N) θ
  rw [polygonLink_edge _ i k h0 h1.le, polygonLink_edge _ i k h0 h1.le,
    polygonLink_edge _ i k h0 h1.le, lineMap_apply_module, lineMap_apply_module,
    lineMap_apply_module]
  module

/-- A function with a single peak of height one at the parameter `s` of the curve `i`; it falls
linearly to zero in the time `2π/N` and vanishes at all other parameters. -/
theorem exists_peak [DecidableEq ι] (hN : 2 ≤ N) (i : ι) (s : ℝ) : ∃ φ : ι → ℝ → ℝ, ArePolygons φ ∧
    (∀ r ∈ Icc (-1 : ℝ) 1, φ i (s + r * (2 * π / N)) = 1 - |r|) ∧ (∀ j θ, |φ j θ| ≤ 1) ∧
    ∀ j θ, φ j θ ≠ 0 → j = i ∧ ∃ k : ℤ, |θ - s - k * (2 * π)| ≤ 2 * π / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hpi := Real.two_pi_pos
  have h1 : Fact (1 < N) := ⟨hN⟩
  set w : ι × ZMod N → ℝ := fun x => if x = (i, 0) then 1 else 0 with hw
  have hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := fun x => by
    rw [hw]
    dsimp only
    split_ifs <;> norm_num
  refine ⟨fun j θ => polygonLink w j (θ - s), ?_, fun r hr => ?_, fun j θ => ?_, fun j θ h => ?_⟩
  · have := arePolygons_polygonLink w
    refine ⟨fun j θ => ?_, fun j θ => ?_⟩
    · rw [show θ + 2 * π - s = θ - s + 2 * π by ring]
      exact this.periodic j _
    · obtain ⟨a, b, h⟩ := this.rays j (θ - s)
      refine ⟨a, b, ?_⟩
      filter_upwards [h] with x hx
      rw [show θ + x - s = θ - s + x by ring, show θ - x - s = θ - s - x by ring]
      exact hx
  · rcases le_total 0 r with h0 | h0
    · have e : s + r * (2 * π / N) - s = ((0 : ℤ) + r) / N * (2 * π) := by
        push_cast
        ring
      dsimp only
      rw [e, polygonLink_edge w i 0 h0 hr.2, lineMap_apply_module', hw]
      simp [abs_of_nonneg h0]
      ring
    · have e : s + r * (2 * π / N) - s = ((-1 : ℤ) + (1 + r)) / N * (2 * π) := by
        push_cast
        ring
      dsimp only
      rw [e, polygonLink_edge w i (-1) (by linarith [hr.1]) (by linarith), lineMap_apply_module',
        hw]
      simp [abs_of_nonpos h0]
  · obtain ⟨k, r, h0, h1, hk⟩ := exists_edge_right (N := N) (θ - s)
    dsimp only
    rw [hk, polygonLink_edge w j k h0 h1.le, lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    have g1 := hw01 (j, (k : ZMod N))
    have g2 := hw01 (j, (k : ZMod N) + 1)
    rw [abs_le]
    constructor <;> nlinarith
  · obtain ⟨k, r, h0, h1, hk⟩ := exists_edge_right (N := N) (θ - s)
    dsimp only at h
    rw [hk, polygonLink_edge w j k h0 h1.le, lineMap_apply_module, smul_eq_mul, smul_eq_mul] at h
    by_cases e1 : (j, (k : ZMod N)) = (i, 0)
    · rw [Prod.mk.injEq, ZMod.intCast_zmod_eq_zero_iff_dvd] at e1
      obtain ⟨rfl, l, rfl⟩ := e1
      refine ⟨rfl, l, ?_⟩
      have : θ - s - l * (2 * π) = r * (2 * π / N) := by
        rw [hk]
        push_cast
        field_simp
        ring
      rw [this, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) h1.le
    · by_cases e2 : (j, (k : ZMod N) + 1) = (i, 0)
      · have e3 : ((k + 1 : ℤ) : ZMod N) = 0 := by
          push_cast
          exact (Prod.mk.inj e2).2
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e3
        obtain ⟨l, hl⟩ := e3
        refine ⟨(Prod.mk.inj e2).1, l, ?_⟩
        have hl' : (k : ℝ) = N * l - 1 := by
          have : (k : ℝ) + 1 = N * l := by exact_mod_cast hl
          linarith
        have : θ - s - l * (2 * π) = -((1 - r) * (2 * π / N)) := by
          rw [hk, hl']
          field_simp
          ring
        rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
        exact mul_le_of_le_one_left (by positivity) (by linarith)
      · refine absurd ?_ h
        rw [hw]
        simp only [if_neg e1, if_neg e2, mul_zero, add_zero]

end Checks.LinkHomotopyMoves
