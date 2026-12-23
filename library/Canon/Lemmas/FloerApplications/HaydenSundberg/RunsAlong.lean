/-
Smooth links that run along polygons are in the classes of the polygons.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.PolygonParallels
import Canon.Lemmas.FloerApplications.HaydenSundberg.SupportedRun
import Canon.Lemmas.Knot.SegmentIsotopy
import Canon.Lemmas.Knot.Reparam
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Smooth links that run along polygons

A closed curve runs along a polygon in a periodic list of sets round its edges if, for some break
points, it stays in the sets in turn and, over two intervals in a row, moves forward in a
direction in which both edges point forward.  A link whose components do so for compact convex
sets, disjoint for edges that have no vertex in common, is in the class of the polygonal link:
after a change of parameter it is joined by segments to a rounding, inside any open set that
contains the sets.

## Main definitions and results

* `FarFloer.HaydenSundberg.RunsAlong`.
* `FarFloer.HaydenSundberg.isRoundedWithin_of_runsAlong`.
* `FarFloer.HaydenSundberg.isRoundedWithin_polyLink_of_runsAlong`.
-/

open Set Filter Metric
open scoped ContDiff Topology Manifold InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A closed curve that follows the closed polygon with the vertices `v` edge by edge in the sets
`C k`, and over two intervals in a row advances in a direction in which both edges advance. -/
structure RunsAlong (N : ℕ) (v : ℤ → E3) (C : ℤ → Set E3) (e : ℤ → ℝ) (γ : ℝ → E3) : Prop where
  /-- The break points increase. -/
  lt : ∀ k, e k < e (k + 1)
  /-- They repeat with the period. -/
  periodic : ∀ k, e (k + N) = e k + 2 * Real.pi
  /-- On each interval the curve is in the set of the edge. -/
  mem : ∀ k, ∀ t ∈ Icc (e k) (e (k + 1)), γ t ∈ C k
  /-- On two intervals in a row it advances as both edges do. -/
  turn : ∀ k, ∃ w : E3, 0 < ⟪v (k + 1) - v k, w⟫_ℝ ∧ 0 < ⟪v (k + 2) - v (k + 1), w⟫_ℝ ∧
    ∀ t ∈ Icc (e k) (e (k + 2)), 0 < ⟪deriv γ t, w⟫_ℝ

/-- Two edges of a closed polygon of `N` edges that have no vertex in common. -/
def EdgesApart (N : ℕ) (k l : ℤ) : Prop :=
  ∀ z : ℤ, 2 ≤ |l - k - z * N|

/-- The staircase increases. -/
theorem monotone_stair {a b : ℝ} (hab : a < b) : Monotone (stair a b) := fun x y hxy => by
  have hbd : ∀ z, stair a b z ∈ Icc (⌊z⌋ : ℝ) (⌊z⌋ + 1) := fun z =>
    ⟨le_add_of_nonneg_right (Real.smoothTransition.nonneg _),
      add_le_add le_rfl (Real.smoothTransition.le_one _)⟩
  rcases (Int.floor_mono hxy).lt_or_eq with h | h
  · have : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast h
    linarith [(hbd x).2, (hbd y).1]
  · simp only [stair, Int.fract, h]
    exact add_le_add le_rfl (Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) (by linarith)))

/-- For increasing numbers with one step of periodicity there are smooth changes of parameter of
the circle as near as wanted to sending the equally spaced angles to them. -/
theorem exists_change_of_parameter {N : ℕ} (hN : 0 < N) {e : ℤ → ℝ} (hlt : ∀ k, e k < e (k + 1))
    (hper : ∀ k, e (k + N) = e k + 2 * Real.pi) {η : ℝ} (hη : 0 < η) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧
      (∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi) ∧
      ∀ k : ℤ, |φ (k * (2 * Real.pi / N)) - e k| ≤ η := by
  have hπ := Real.two_pi_pos
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hmono : Monotone e := monotone_int_of_le_succ fun k => (hlt k).le
  -- steps in the middle thirds of equal intervals
  let a : ℕ → ℝ := fun j => ((j : ℝ) + 1 / 3) / N
  let b : ℕ → ℝ := fun j => ((j : ℝ) + 2 / 3) / N
  let S : ℝ → ℝ := fun t => e 0 + ∑ j ∈ Finset.range N,
    stair (a j) (b j) (t / (2 * Real.pi)) * (e (j + 1) - e j)
  have hab : ∀ j < N, 0 < a j ∧ a j < b j ∧ b j < 1 := fun j hj => by
    have : (j : ℝ) + 1 ≤ N := by exact_mod_cast hj
    refine ⟨by positivity, div_lt_div_of_pos_right (by linarith) hN', ?_⟩
    rw [div_lt_one hN']
    linarith
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, (e (j + 1) - e j) = e m - e 0 := fun m => by
    simpa using Finset.sum_range_sub (fun j : ℕ => e j) m
  have hSper : ∀ t, S (t + 2 * Real.pi) = S t + 2 * Real.pi := fun t => by
    have h1 : (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 := by
      field_simp
    simp only [S, h1, stair_add_one, add_mul, one_mul, Finset.sum_add_distrib, hsum]
    have := hper 0
    rw [zero_add] at this
    linarith
  have hSsm : ContDiff ℝ ∞ S := contDiff_const.add (ContDiff.sum fun j hj =>
    ContDiff.mul (contDiff_iff_contDiffAt.2 fun t => by
      obtain ⟨h1, h2, h3⟩ := hab j (Finset.mem_range.1 hj)
      exact (contDiffAt_stair (p := (a j, b j, t / (2 * Real.pi))) h1 h2 h3).comp t
        (contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_id.div_const _))))
      contDiff_const)
  have hSmono : Monotone S := fun x y hxy => add_le_add le_rfl
    (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (monotone_stair (hab j (Finset.mem_range.1 hj)).2.1
        (div_le_div_of_nonneg_right hxy hπ.le)) (sub_nonneg.2 (hlt j).le))
  have hSval : ∀ k : ℕ, k < N → S (k * (2 * Real.pi / N)) = e k := fun k hk => by
    have hk' : (k : ℝ) / N ∈ Ico (0 : ℝ) 1 :=
      ⟨by positivity, (div_lt_one hN').2 (by exact_mod_cast hk)⟩
    have h1 : (k : ℝ) * (2 * Real.pi / N) / (2 * Real.pi) = k / N := by field_simp
    have hst : ∀ j ∈ Finset.range N, stair (a j) (b j) ((k : ℝ) / N) = if j < k then 1 else 0 := by
      intro j hj
      obtain ⟨-, h2, -⟩ := hab j (Finset.mem_range.1 hj)
      rw [stair_of_mem hk']
      split_ifs with hjk
      · refine Real.smoothTransition.one_of_one_le ?_
        rw [one_le_div (by linarith), sub_le_sub_iff_right]
        refine div_le_div_of_nonneg_right ?_ hN'.le
        have : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
        linarith
      · refine Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg ?_ (by linarith))
        rw [sub_nonpos]
        refine div_le_div_of_nonneg_right ?_ hN'.le
        have : (k : ℝ) ≤ j := by exact_mod_cast not_lt.1 hjk
        linarith
    simp only [S, h1]
    rw [Finset.sum_congr rfl fun j hj => by rw [hst j hj]]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    rw [show (Finset.range N).filter (· < k) = Finset.range k by ext j; simp; omega, hsum]
    ring
  set θ := min (1 / 2) (η / (8 * Real.pi)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let φ : ℝ → ℝ := fun t => (1 - θ) * S t + θ * (e 0 + t)
  have hφper : ∀ t, φ (t + 2 * Real.pi) = φ t + 2 * Real.pi := fun t => by
    simp only [φ, hSper]; ring
  refine ⟨φ, (contDiff_const.mul hSsm).add (contDiff_const.mul (contDiff_const.add contDiff_id)),
    fun t => ?_, hφper, fun k => ?_⟩
  · have hd : HasDerivAt φ ((1 - θ) * deriv S t + θ * 1) t :=
      (((hSsm.differentiable (by simp)) t).hasDerivAt.const_mul _).add
        (((hasDerivAt_id t).const_add _).const_mul _)
    rw [hd.deriv]
    have := mul_nonneg (sub_nonneg.2 hθ1.le) (hSmono.deriv_nonneg (x := t))
    linarith
  · obtain ⟨q, k', hk', rfl⟩ : ∃ (q : ℤ) (k' : ℕ), k' < N ∧ k = k' + q * N :=
      ⟨k / N, (k % N).toNat, by
        have := Int.emod_lt_of_pos k (Int.natCast_pos.2 hN)
        omega, by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hN.ne'))]
        linarith [Int.emod_add_mul_ediv k N]⟩
    have heq : ∀ z : ℤ, e ((k' : ℤ) + z * N) = e k' + z * (2 * Real.pi) := fun z => by
      induction z using Int.induction_on with
      | zero => simp
      | succ z ih =>
        rw [show (k' : ℤ) + ((z : ℤ) + 1) * N = k' + z * N + N by ring, hper, ih]
        push_cast; ring
      | pred z ih =>
        have h := hper ((k' : ℤ) + (-(z : ℤ) - 1) * N)
        rw [show (k' : ℤ) + (-(z : ℤ) - 1) * N + N = k' + -(z : ℤ) * N by ring, ih] at h
        push_cast at h ⊢
        linarith
    have hφq : φ (((k' : ℤ) + q * N : ℤ) * (2 * Real.pi / N)) =
        φ (k' * (2 * Real.pi / N)) + q * (2 * Real.pi) := by
      have h : Function.Periodic (fun t => φ t - t) (2 * Real.pi) := fun t => by
        simp only [hφper]; ring
      have h' := (h.int_mul q) (k' * (2 * Real.pi / N))
      have e1 : (((k' : ℤ) + q * N : ℤ) : ℝ) * (2 * Real.pi / N) =
          k' * (2 * Real.pi / N) + q * (2 * Real.pi) := by
        push_cast; field_simp
      rw [e1]
      linarith
    rw [hφq, heq, add_sub_add_right_eq_sub]
    simp only [φ, hSval k' hk']
    have h0 : e 0 ≤ e k' ∧ e k' ≤ e 0 + 2 * Real.pi :=
      ⟨hmono (Int.natCast_nonneg k'), by
        rw [← hper 0, zero_add]; exact hmono (Int.ofNat_le.2 hk'.le)⟩
    have h1 : (k' : ℝ) * (2 * Real.pi / N) ∈ Icc 0 (2 * Real.pi) := by
      refine ⟨by positivity, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ hN']
      nlinarith [show (k' : ℝ) ≤ N by exact_mod_cast hk'.le]
    have hθη : θ * (4 * Real.pi) ≤ η := by
      have h := min_le_right (1 / 2) (η / (8 * Real.pi))
      rw [← hθ, le_div_iff₀ (by positivity)] at h
      nlinarith [Real.pi_pos]
    rw [show (1 - θ) * e k' + θ * (e 0 + k' * (2 * Real.pi / N)) - e k' =
      θ * (e 0 + k' * (2 * Real.pi / N) - e k') by ring, abs_mul, abs_of_pos hθ0]
    refine (mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hθ0.le).trans hθη <;>
      linarith [h0.1, h0.2, h1.1, h1.2]

/-- Around a compact interval there is room in an open set. -/
theorem eventually_Icc_subset {a b : ℝ} {O : Set ℝ} (hO : IsOpen O) (h : Icc a b ⊆ O) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), a ≤ b → Icc (a - η) (b + η) ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := isCompact_Icc.exists_thickening_subset_open hO h
  filter_upwards [Ioo_mem_nhdsGT hδ] with η hη hab t ht
  refine hsub (mem_thickening_iff.2 ?_)
  rcases le_total t a with h1 | h1
  · exact ⟨a, ⟨le_rfl, hab⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, hη.2]⟩
  rcases le_total t b with h2 | h2
  · exact ⟨t, ⟨h1, h2⟩, by simpa using hδ⟩
  · exact ⟨b, ⟨hab, le_rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.2, hη.2]⟩

/-- Finitely many periodic lists of compact sets, disjoint for edges without a common vertex, are
so with a gap. -/
theorem exists_apart_radius {n : ℕ} {N : Fin n → ℕ} (hN : ∀ i, 0 < N i)
    {C : Fin n → ℤ → Set E3} (hC : ∀ i k, C i (k + N i) = C i k)
    (hcomp : ∀ i k, IsCompact (C i k))
    (hd : ∀ i j k l, (i ≠ j ∨ EdgesApart (N i) k l) → Disjoint (C i k) (C j l)) :
    ∃ r₁ > (0 : ℝ), ∀ i j k l, (i ≠ j ∨ EdgesApart (N i) k l) →
      ∀ p ∈ C i k, ∀ q ∈ C j l, 2 * r₁ < ‖p - q‖ := by
  have hedge : ∀ i k, C i k = C i (k % N i) := fun i k => by
    have hp : Function.Periodic (C i) (N i : ℤ) := hC i
    have h : k - (k / N i) • (N i : ℤ) = k % N i := by
      rw [smul_eq_mul, Int.emod_def]; ring
    rw [← h, hp.sub_zsmul_eq]
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ a b : Σ i : Fin n, Fin (N i),
      (a.1 ≠ b.1 ∨ EdgesApart (N a.1) (a.2 : ℕ) (b.2 : ℕ)) →
      ∀ p ∈ C a.1 (a.2 : ℕ), ∀ q ∈ C b.1 (b.2 : ℕ), 2 * δ < ‖p - q‖ := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hc : a.1 ≠ b.1 ∨ EdgesApart (N a.1) (a.2 : ℕ) (b.2 : ℕ)
    swap
    · exact Eventually.of_forall fun δ h => absurd h hc
    rcases (C a.1 (a.2 : ℕ) ×ˢ C b.1 (b.2 : ℕ)).eq_empty_or_nonempty with he | hne
    · exact Eventually.of_forall fun δ _ p hp q hq =>
        absurd (Set.mk_mem_prod hp hq) (he ▸ Set.notMem_empty _)
    obtain ⟨⟨p₀, q₀⟩, ⟨hp₀, hq₀⟩, hmin⟩ := ((hcomp _ _).prod (hcomp _ _)).exists_isMinOn hne
      (continuous_fst.sub continuous_snd).norm.continuousOn
    have h0 : 0 < ‖p₀ - q₀‖ / 2 := by
      have : p₀ - q₀ ≠ 0 := sub_ne_zero.2 fun h =>
        Set.disjoint_left.1 (hd a.1 b.1 _ _ hc) hp₀ (h ▸ hq₀)
      have := norm_pos_iff.2 this
      linarith
    filter_upwards [Ioo_mem_nhdsGT h0] with δ hδ _ p hp q hq
    have h1 : ‖p₀ - q₀‖ ≤ ‖p - q‖ := isMinOn_iff.1 hmin (p, q) ⟨hp, hq⟩
    linarith [hδ.2]
  obtain ⟨δ, hδ, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨δ, hpos, fun i j k l hc p hp q hq => ?_⟩
  rw [hedge] at hp hq
  have hmod : ∀ (i : Fin n) (k : ℤ), (((k % N i).toNat : ℕ) : ℤ) = k % N i := fun i k =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 (hN i).ne'))
  have hlt : ∀ (i : Fin n) (k : ℤ), (k % N i).toNat < N i := fun i k => by
    have := Int.emod_lt_of_pos k (Int.natCast_pos.2 (hN i))
    have := hmod i k
    omega
  refine hδ ⟨i, ⟨_, hlt i k⟩⟩ ⟨j, ⟨_, hlt j l⟩⟩ ?_ p (by rwa [hmod]) q (by rwa [hmod])
  by_cases hij : i = j
  · subst hij
    refine Or.inr fun z => ?_
    simp only [hmod]
    have h := (hc.resolve_left (fun h => h rfl)) (z + l / N i - k / N i)
    rwa [show l - k - (z + l / N i - k / N i) * N i = l % N i - k % N i - z * N i by
      rw [Int.emod_def, Int.emod_def]; ring] at h
  · exact Or.inl hij

/-- **Curves near apart sets in turn that advance are immersed and injective.**  The
curves are near each set a little beyond its interval and advance on two intervals in a row,
less a little at both ends. -/
theorem immersed_and_injective_of_near {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 4 ≤ m i)
    {C : Fin n → ℤ → Set E3} {r : ℝ}
    (hgap : ∀ i j k l, (i ≠ j ∨ EdgesApart (m i + 1) k l) →
      ∀ p ∈ C i k, ∀ q ∈ C j l, 2 * r < ‖p - q‖)
    {c : Fin n → ℝ} (hc : ∀ i, c i * (m i + 1 : ℕ) = 2 * Real.pi) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ2 : ρ ≤ 1 / 2) {G : Fin n → ℝ → E3} (hG : ∀ i, Differentiable ℝ (G i))
    (hper : ∀ i, Function.Periodic (G i) (2 * Real.pi))
    (hnear : ∀ i (k : ℤ), ∀ t ∈ Icc ((k - ρ) * c i) ((k + 1 + ρ) * c i),
      ∃ p ∈ C i k, ‖G i t - p‖ ≤ r)
    (hadv : ∀ i (k : ℤ), ∃ W : E3, ∀ t ∈ Icc ((k + ρ) * c i) ((k + 2 - ρ) * c i),
      0 < ⟪deriv (G i) t, W⟫_ℝ) :
    (∀ i t, deriv (G i) t ≠ 0) ∧
      ∀ i j s t, G i s = G j t → i = j ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) := by
  have hπ := Real.two_pi_pos
  have hcpos : ∀ i, 0 < c i := fun i => by
    have := hc i
    by_contra hcon
    nlinarith [show (0 : ℝ) < (m i + 1 : ℕ) by positivity]
  have hwin : ∀ i (t a b : ℝ), a ≤ t / c i → t / c i ≤ b → t ∈ Icc (a * c i) (b * c i) :=
    fun i t a b ha hb => ⟨(le_div_iff₀ (hcpos i)).1 ha, (div_le_iff₀ (hcpos i)).1 hb⟩
  have hclose : ∀ i j (k l : ℤ) s t, G i s = G j t →
      (k : ℝ) - ρ ≤ s / c i → s / c i ≤ k + 1 + ρ → (l : ℝ) - ρ ≤ t / c j →
      t / c j ≤ l + 1 + ρ → ¬(i ≠ j ∨ EdgesApart (m i + 1) k l) := by
    intro i j k l s t he hs hs' ht ht' hap
    obtain ⟨p, hp, hpr⟩ := hnear i k s (hwin i s _ _ hs hs')
    obtain ⟨q, hq, hqr⟩ := hnear j l t (hwin j t _ _ ht ht')
    have hg := hgap i j k l hap p hp q hq
    rw [he] at hpr
    have := norm_sub_le_norm_sub_add_norm_sub p (G j t) q
    rw [norm_sub_rev (G j t) p] at hpr
    linarith
  refine ⟨fun i t h0 => ?_, fun i j s t he => ?_⟩
  · set x := t / c i with hx
    have hl := Int.floor_le x
    have hu := Int.lt_floor_add_one x
    by_cases hf : (⌊x⌋ : ℝ) + ρ ≤ x
    · obtain ⟨W, hW⟩ := hadv i ⌊x⌋
      have := hW t (hwin i t _ _ hf (by linarith))
      rw [h0, inner_zero_left] at this
      exact lt_irrefl _ this
    · obtain ⟨W, hW⟩ := hadv i (⌊x⌋ - 1)
      have := hW t (hwin i t _ _ (by push_cast; linarith) (by push_cast; linarith))
      rw [h0, inner_zero_left] at this
      exact lt_irrefl _ this
  obtain rfl : i = j := by
    by_contra hij
    exact hclose i j ⌊s / c i⌋ ⌊t / c j⌋ s t he (by linarith [Int.floor_le (s / c i)])
      (by linarith [Int.lt_floor_add_one (s / c i)]) (by linarith [Int.floor_le (t / c j)])
      (by linarith [Int.lt_floor_add_one (t / c j)]) (Or.inl hij)
  -- two parameters at most half a period apart
  have main : ∀ s t : ℝ, s < t → t - s ≤ Real.pi → G i s ≠ G i t := by
    intro s t hlt hle he
    set x := s / c i with hxdef
    set y := t / c i with hydef
    have hxy : x < y := div_lt_div_of_pos_right hlt (hcpos i)
    have hhalf : y - x ≤ ((m i : ℝ) + 1) / 2 := by
      rw [hxdef, hydef, ← sub_div, div_le_iff₀ (hcpos i)]
      have := hc i
      push_cast at this
      linarith
    have hapart : ∀ k l : ℤ, (k : ℝ) - ρ ≤ x → x ≤ k + 1 + ρ → (l : ℝ) - ρ ≤ y →
        y ≤ l + 1 + ρ → 2 ≤ l - k → l - k ≤ (m i : ℤ) - 1 → False := by
      intro k l h1 h2 h3 h4 h5 h6
      refine hclose i i k l s t he h1 h2 h3 h4 (Or.inr fun z => ?_)
      push_cast
      rcases lt_trichotomy z 0 with hz | hz | hz
      · have : z * ((m i : ℤ) + 1) ≤ -((m i : ℤ) + 1) := by nlinarith
        rw [abs_of_nonneg (by omega)]; omega
      · subst hz
        simp only [zero_mul, sub_zero]
        rw [abs_of_nonneg (by omega)]; omega
      · have : (m i : ℤ) + 1 ≤ z * ((m i : ℤ) + 1) := by nlinarith
        rw [abs_of_nonpos (by omega)]; omega
    have hm4 : (4 : ℤ) ≤ m i := by exact_mod_cast hm i
    have hk := Int.floor_le x
    have hk' := Int.lt_floor_add_one x
    have hl := Int.floor_le y
    have hl' := Int.lt_floor_add_one y
    have hkl : ⌊x⌋ ≤ ⌊y⌋ := Int.floor_mono hxy.le
    set k := ⌊x⌋
    set l := ⌊y⌋
    have hbig : l - k ≤ (m i : ℤ) - 1 := by
      have h2 : (2 : ℝ) * ((l - k : ℤ) : ℝ) < (m i : ℝ) + 3 := by push_cast; linarith
      have h3 : 2 * (l - k) < (m i : ℤ) + 3 := by exact_mod_cast h2
      omega
    have hnext : l ≤ k + 1 := by
      by_contra hcon
      exact hapart k l (by linarith) (by linarith) (by linarith) (by linarith) (by omega) hbig
    -- a direction of advance from one parameter to the other
    have adv : ∀ j : ℤ, (j : ℝ) + ρ ≤ x → y ≤ j + 2 - ρ → False := by
      intro j h1 h2
      obtain ⟨W, hW⟩ := hadv i j
      refine Knot.ne_of_inner_deriv_pos (hG i) hlt (w := W) (fun τ hτ => hW τ ?_) he
      exact hwin i τ _ _ (h1.trans (div_le_div_of_nonneg_right hτ.1 (hcpos i).le))
        ((div_le_div_of_nonneg_right hτ.2 (hcpos i).le).trans h2)
    have hkl' : (l : ℝ) ≤ k + 1 := by exact_mod_cast hnext
    by_cases hx : (k : ℝ) + ρ ≤ x
    · by_cases hy : y ≤ k + 2 - ρ
      · exact adv k hx hy
      · exact hapart k (k + 2) (by linarith) (by linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by omega) (by omega)
    · by_cases hy : y ≤ k + 1 - ρ
      · exact adv (k - 1) (by push_cast; linarith) (by push_cast; linarith)
      · exact hapart (k - 1) (k + 1) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) (by omega) (by omega)
  refine ⟨rfl, round ((s - t) / (2 * Real.pi)), ?_⟩
  set z := round ((s - t) / (2 * Real.pi))
  have he' : G i s = G i (t + z * (2 * Real.pi)) := by rw [he, (hper i).int_mul z t]
  have hst : |s - (t + z * (2 * Real.pi))| ≤ Real.pi := by
    have h1 := abs_sub_round ((s - t) / (2 * Real.pi))
    have h2 : s - (t + z * (2 * Real.pi)) =
        ((s - t) / (2 * Real.pi) - z) * (2 * Real.pi) := by
      field_simp; ring
    rw [h2, abs_mul, abs_of_pos hπ]
    nlinarith [Real.pi_pos]
  rcases lt_trichotomy s (t + z * (2 * Real.pi)) with hlt | heq | hlt
  · exact absurd he' (main _ _ hlt (by linarith [(abs_le.1 hst).1]))
  · linarith
  · exact absurd he'.symm (main _ _ hlt (by linarith [(abs_le.1 hst).2]))

/-- **A link whose components run along an embedded polygonal link, in cells in an open set, is
in its class in the open set.** -/
theorem isRoundedWithin_of_runsAlong {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 4 ≤ m i)
    {v : Fin n → ℤ → E3} (hv : ∀ i k, v i (k + (m i + 1 : ℕ)) = v i k)
    (hE : PolyLink.Embedded fun i => List.ofFn fun a : Fin (m i + 1) => v i (a : ℕ))
    {C : Fin n → ℤ → Set E3} (hC : ∀ i k, C i (k + (m i + 1 : ℕ)) = C i k)
    (hcell : ∀ i k, IsCompact (C i k) ∧ Convex ℝ (C i k) ∧ v i k ∈ C i k ∧ v i (k + 1) ∈ C i k)
    (hd : ∀ i j k l, (i ≠ j ∨ EdgesApart (m i + 1) k l) → Disjoint (C i k) (C j l))
    {U : Set E3} (hU : IsOpen U) (hsub : ∀ i k, C i k ⊆ U)
    (L : Knot.Link 𝓘(ℝ, E3) E3 n) {e : Fin n → ℤ → ℝ}
    (hL : ∀ i, RunsAlong (m i + 1) (v i) (C i) (e i) (L i)) :
    IsRoundedWithin U (fun i => List.ofFn fun a : Fin (m i + 1) => v i (a : ℕ)) L := by
  classical
  have hπ := Real.two_pi_pos
  let u : (i : Fin n) → Fin (m i + 1) → E3 := fun i a => v i (a : ℕ)
  have hinj : ∀ i, Function.Injective (u i) := fun i => List.nodup_ofFn.1 (hE.nodup i)
  have hInj := Knot.injOn_polygonPoint hinj hE
  obtain ⟨r₀, hr₀, hgap₀⟩ :=
    exists_apart_radius (fun i => Nat.succ_pos _) hC (fun i k => (hcell i k).1) hd
  have hK : IsCompact (⋃ a : Σ i : Fin n, Fin (m i + 1), C a.1 (a.2 : ℕ)) :=
    isCompact_iUnion fun a => (hcell _ _).1
  obtain ⟨rU, hrU, hrUsub⟩ := hK.exists_cthickening_subset_open hU (iUnion_subset fun a => hsub _ _)
  obtain ⟨r₁, hr₁def⟩ : ∃ r₁, r₁ = min r₀ rU := ⟨_, rfl⟩
  have hr₁ : 0 < r₁ := hr₁def ▸ lt_min hr₀ hrU
  have hgap₁ : ∀ i j k l, (i ≠ j ∨ EdgesApart (m i + 1) k l) → ∀ p ∈ C i k, ∀ q ∈ C j l,
      2 * r₁ < ‖p - q‖ := fun i j k l hc p hp q hq => by
    have := hgap₀ i j k l hc p hp q hq
    linarith [min_le_left r₀ rU, hr₁def]
  have hperC : ∀ i k z, C i (k + z * (m i + 1 : ℕ)) = C i k := fun i k z => by
    simpa using ((show Function.Periodic (C i) ((m i + 1 : ℕ) : ℤ) from hC i).zsmul z) k
  have hroomU : ∀ i k, ∀ p ∈ C i k, ∀ y, ‖y - p‖ ≤ r₁ → y ∈ U := fun i k p hp y hy => by
    refine hrUsub (mem_cthickening_of_dist_le y p rU _ (mem_iUnion.2 ⟨⟨i,
      ⟨(k % (m i + 1 : ℕ)).toNat, ?_⟩⟩, ?_⟩) ?_)
    · have := Int.emod_lt_of_pos k (show (0 : ℤ) < (m i + 1 : ℕ) by positivity)
      omega
    · rwa [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),
        ← hperC i _ (k / (m i + 1 : ℕ)), mul_comm, Int.emod_add_mul_ediv]
    · rw [dist_eq_norm]
      linarith [min_le_right r₀ rU, hr₁def]
  -- room round the intervals
  choose w hw₁ hw₂ hw₃ using fun i k => (hL i).turn k
  have hperv : ∀ i k z, v i (k + z * (m i + 1 : ℕ)) = v i k := fun i k z => by
    simpa using ((show Function.Periodic (v i) ((m i + 1 : ℕ) : ℤ) from hv i).zsmul z) k
  have hpere : ∀ i k (z : ℤ), e i (k + z * (m i + 1 : ℕ)) = e i k + z * (2 * Real.pi) := by
    intro i k z
    induction z using Int.induction_on with
    | zero => simp
    | succ z ih =>
      rw [show k + ((z : ℤ) + 1) * (m i + 1 : ℕ) = k + z * (m i + 1 : ℕ) + (m i + 1 : ℕ) by ring,
        (hL i).periodic, ih]
      push_cast; ring
    | pred z ih =>
      have h := (hL i).periodic (k + (-(z : ℤ) - 1) * (m i + 1 : ℕ))
      rw [show k + (-(z : ℤ) - 1) * (m i + 1 : ℕ) + (m i + 1 : ℕ) =
        k + -(z : ℤ) * (m i + 1 : ℕ) by ring, ih] at h
      push_cast at h ⊢
      linarith
  have hdc : ∀ i, Continuous (deriv (L i)) := fun i => (L.contDiff i).continuous_deriv (by simp)
  set r₂ := r₁ / 2 with hr₂
  have hroom : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ a : Σ i : Fin n, Fin (m i + 1),
      (∀ t ∈ Icc (e a.1 (a.2 : ℕ) - η) (e a.1 ((a.2 : ℕ) + 1) + η),
        infDist (L a.1 t) (C a.1 (a.2 : ℕ)) < r₂) ∧
      ∀ t ∈ Icc (e a.1 (a.2 : ℕ) - η) (e a.1 ((a.2 : ℕ) + 2) + η),
        0 < ⟪deriv (L a.1) t, w a.1 (a.2 : ℕ)⟫_ℝ := by
    refine eventually_all.2 fun a => ?_
    have h1 := eventually_Icc_subset (a := e a.1 (a.2 : ℕ)) (b := e a.1 ((a.2 : ℕ) + 1))
      (isOpen_lt (f := fun t => infDist (L a.1 t) (C a.1 (a.2 : ℕ)))
        ((continuous_infDist_pt _).comp (L.contDiff a.1).continuous) (continuous_const (y := r₂)))
      fun t ht => by
        show infDist (L a.1 t) (C a.1 (a.2 : ℕ)) < r₂
        rw [infDist_zero_of_mem ((hL a.1).mem _ t ht)]
        linarith
    have h2 := eventually_Icc_subset (a := e a.1 (a.2 : ℕ)) (b := e a.1 ((a.2 : ℕ) + 2))
      (isOpen_lt (g := fun t => ⟪deriv (L a.1) t, w a.1 (a.2 : ℕ)⟫_ℝ)
        (continuous_const (y := (0 : ℝ))) ((hdc a.1).inner continuous_const))
      fun t ht => hw₃ _ _ t ht
    filter_upwards [h1, h2] with η ha hb
    have hle := (hL a.1).lt (a.2 : ℕ)
    have hle' := (hL a.1).lt ((a.2 : ℕ) + 1)
    rw [show ((a.2 : ℕ) : ℤ) + 1 + 1 = (a.2 : ℕ) + 2 by ring] at hle'
    exact ⟨fun t ht => ha hle.le ht, fun t ht => hb (by linarith) ht⟩
  obtain ⟨η, hη, hηpos⟩ := (hroom.and self_mem_nhdsWithin).exists
  -- for all integers, by periodicity
  have hkey : ∀ (i : Fin n) (k : ℤ),
      (∀ t ∈ Icc (e i k - η) (e i (k + 1) + η),
        ∃ p ∈ C i k, ‖L i t - p‖ ≤ r₂) ∧
      ∃ W : E3, 0 < ⟪v i (k + 1) - v i k, W⟫_ℝ ∧ 0 < ⟪v i (k + 2) - v i (k + 1), W⟫_ℝ ∧
        ∀ t ∈ Icc (e i k - η) (e i (k + 2) + η), 0 < ⟪deriv (L i) t, W⟫_ℝ := by
    intro i k
    obtain ⟨z, c, hc, rfl⟩ : ∃ (z : ℤ) (c : ℕ), c < m i + 1 ∧ k = c + z * (m i + 1 : ℕ) := by
      refine ⟨k / (m i + 1 : ℕ), (k % (m i + 1 : ℕ)).toNat, ?_, ?_⟩
      · have := Int.emod_lt_of_pos k (show (0 : ℤ) < (m i + 1 : ℕ) by positivity)
        omega
      · rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
        linarith [Int.emod_add_mul_ediv k (m i + 1 : ℕ)]
    have hs : ∀ j : ℤ, v i ((c : ℤ) + z * (m i + 1 : ℕ) + j) = v i (c + j) ∧
        e i ((c : ℤ) + z * (m i + 1 : ℕ) + j) = e i (c + j) + z * (2 * Real.pi) := fun j => by
      rw [show (c : ℤ) + z * (m i + 1 : ℕ) + j = c + j + z * (m i + 1 : ℕ) by ring]
      exact ⟨hperv _ _ _, hpere _ _ _⟩
    obtain ⟨ha, hb⟩ := hη ⟨i, ⟨c, hc⟩⟩
    rw [hperC, hperv, (hs 1).1, (hs 2).1, hpere, (hs 1).2, (hs 2).2]
    refine ⟨fun t ht => ?_, w i c, hw₁ i c, hw₂ i c, fun t ht => ?_⟩
    · have h := ha (t - z * (2 * Real.pi)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [(L.periodic i).sub_int_mul_eq] at h
      obtain ⟨p, hp, hpd⟩ :=
        (infDist_lt_iff ⟨v i (c : ℕ), (hcell i (c : ℕ)).2.2.1⟩).1 h
      exact ⟨p, hp, by rw [← dist_eq_norm]; exact hpd.le⟩
    · have h := hb (t - z * (2 * Real.pi)) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hp : Function.Periodic (deriv (L i)) (2 * Real.pi) := fun x => by
        rw [← deriv_comp_add_const]
        exact congrArg (fun f => deriv f x) (funext (L.periodic i))
      rwa [hp.sub_int_mul_eq] at h
  -- the change of parameter
  choose φ hφ hφd hφper hφval using fun i =>
    exists_change_of_parameter (Nat.succ_pos (m i)) (hL i).lt (hL i).periodic (half_pos hηpos)
  have hφmono : ∀ i, Monotone (φ i) := fun i =>
    monotone_of_deriv_nonneg ((hφ i).differentiable (by simp)) fun t => (hφd i t).le
  let L' := L.reparam φ hφ hφd hφper
  -- the scale of the roundings
  let h : Fin n → ℝ := fun i => 2 * Real.pi / (m i + 1 : ℕ)
  have hh : ∀ i, 0 < h i := fun i => div_pos hπ (by positivity)
  let P : Fin n → ℝ → E3 := fun i => Diagram.polygonLoop (u i)
  have hsmall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ i : Fin n,
      (∀ s t, |t - s| ≤ ρ * h i → |φ i t - φ i s| ≤ η / 2) ∧
      (∀ s t, |t - s| ≤ ρ * h i → ‖P i t - P i s‖ ≤ r₁ / 2) := by
    refine eventually_all.2 fun i => ?_
    have hp : Function.Periodic (fun t => φ i t - t) (2 * Real.pi) := fun t => by
      simp only [hφper]; ring
    obtain ⟨a, ha, Ha⟩ := Knot.exists_forall_norm_sub_le_of_periodic
      (((hφ i).continuous).sub continuous_id) hp (show 0 < η / 4 by linarith)
    obtain ⟨b, hb, Hb⟩ := Knot.exists_forall_norm_sub_le_of_periodic
      (Diagram.continuous_polygonLoop (u i)) (Diagram.polygonLoop_periodic (u i))
      (show 0 < r₁ / 2 by linarith)
    filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min (lt_min ha hb)
      (show 0 < η / 4 by linarith)) (hh i))] with ρ hρ
    have hlt : ρ * h i < min (min a b) (η / 4) := (lt_div_iff₀ (hh i)).1 hρ.2
    refine ⟨fun s t hst => ?_, fun s t hst => Hb s t (hst.trans_lt
      (hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))))⟩
    have h1 := Ha s t (hst.trans_lt (hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 (hst.trans (hlt.le.trans (min_le_right _ _)))
    have h2 : -(η / 4) ≤ φ i t - t - (φ i s - s) ∧ φ i t - t - (φ i s - s) ≤ η / 4 := h2
    rw [abs_le]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  obtain ⟨ρ, ⟨hρs, hρ2⟩, hρ⟩ :=
    ((hsmall.and (eventually_le_nhds (show (0 : ℝ) < 1 / 2 by norm_num)
      |>.filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  -- values of the path round the polygon
  have hP : ∀ i (k : ℤ), ∀ t ∈ Icc (k * h i) ((k + 1) * h i),
      ∃ θ ∈ Icc (0 : ℝ) 1, θ = t / h i - k ∧
        P i t = v i k + θ • (v i (k + 1) - v i k) := by
    intro i k t ht
    refine ⟨t / h i - k, ?_, rfl, ?_⟩
    · rw [mem_Icc, sub_nonneg, le_div_iff₀ (hh i), sub_le_iff_le_add, div_le_iff₀ (hh i)]
      exact ⟨ht.1, by linarith [ht.2]⟩
    have hang : ∀ x : ℝ, Diagram.polygonAngle (m i) x = x * h i := fun x => by
      simp [Diagram.polygonAngle, h]; ring
    have hedge : ∀ k : ℤ, Diagram.polygonRun (u i) k = v i k := fun k => by
      rw [Diagram.polygonRun_eq, Int.fract_intCast, AffineMap.lineMap_apply_zero]
      have hc := Diagram.polygonEdgeAt_coe (m i) (k : ℝ)
      rw [Int.floor_intCast] at hc
      show v i ((Diagram.polygonEdgeAt (m i) (k : ℝ) : ℕ) : ℤ) = v i k
      rw [hc]
      conv_rhs => rw [show k = k % ((m i : ℤ) + 1) + k / ((m i : ℤ) + 1) * (m i + 1 : ℕ) by
        push_cast; linarith [Int.emod_add_mul_ediv k ((m i : ℤ) + 1)]]
      rw [hperv]
    have hx1 : (k : ℝ) ≤ t / h i := by rw [le_div_iff₀ (hh i)]; exact ht.1
    have hx2 : t / h i ≤ k + 1 := by rw [div_le_iff₀ (hh i)]; exact ht.2
    have hval : P i t = Diagram.polygonRun (u i) (t / h i) := by
      show Diagram.polygonLoop (u i) t = _
      conv_lhs => rw [show t = t / h i * h i by field_simp [(hh i).ne']]
      rw [← hang, Diagram.polygonLoop_polygonAngle]
    rw [hval]
    rcases hx2.lt_or_eq with hlt | heq
    · have hf : ⌊t / h i⌋ = k := Int.floor_eq_iff.2 ⟨hx1, hlt⟩
      have he1 : Diagram.polygonEdgeAt (m i) (t / h i) = Diagram.polygonEdgeAt (m i) (k : ℝ) :=
        Diagram.polygonEdgeAt_of_floor_eq (by rw [hf, Int.floor_intCast])
      have he2 := hedge k
      have he3 := hedge (k + 1)
      rw [Diagram.polygonRun_eq, Int.fract_intCast, AffineMap.lineMap_apply_zero] at he2 he3
      rw [show ((k + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl,
        Diagram.polygonEdgeAt_add_one] at he3
      rw [Diagram.polygonRun_eq, he1, he2, he3, AffineMap.lineMap_apply_module', Int.fract, hf]
      abel
    · rw [heq, show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; rfl, hedge]
      push_cast
      simp
  -- the rounding
  obtain ⟨δ, hδ, hloc⟩ := Diagram.exists_locDir_polygonLoop hInj
  have hPU : ∀ i t, P i t ∈ U := fun i t => by
    obtain ⟨θ, hθ, -, hθP⟩ := hP i ⌊t / h i⌋ t
      ⟨(le_div_iff₀ (hh i)).1 (Int.floor_le _),
        ((div_lt_iff₀ (hh i)).1 (Int.lt_floor_add_one _)).le⟩
    exact hsub i _ ((hcell i _).2.1.segment_subset (hcell i _).2.2.1 (hcell i _).2.2.2
      (by rw [hθP, segment_eq_image']; exact ⟨θ, hθ, rfl⟩))
  obtain ⟨ρH, hρH, ε, hε, H⟩ := exists_isotopicWithin_of_isNear hU
    (fun i => Diagram.continuous_polygonLoop (u i))
    (fun i => Diagram.polygonLoop_periodic (u i)) hδ (Diagram.polygonLoop_injective hInj) hloc hPU
  obtain ⟨sc, hsc, hscle⟩ := Knot.exists_pos_forall_le_of_finite (fun i => ρ * h i)
    fun i => mul_pos hρ (hh i)
  obtain ⟨M, hM⟩ := Knot.Link.exists_isNear (fun i => Diagram.continuous_polygonLoop (u i))
    (fun i => Diagram.polygonLoop_periodic (u i)) hδ (Diagram.polygonLoop_injective hInj) hloc
    (lt_min hρH hsc) (lt_min hε (show 0 < r₁ / 2 by linarith))
  obtain ⟨γ, hR⟩ := realises_polygonLoop hinj
  refine ⟨_, γ, _, hR, ρH, hρH, min ε (r₁ / 2), lt_min hε (by linarith), fun K hK =>
    (H K M (hK.mono le_rfl (min_le_left _ _))
      (hM.mono (min_le_left _ _) (min_le_left _ _))).trans ?_⟩
  -- both curves are near the edges a little beyond the intervals
  have hnear : ∀ (g : Fin n → ℝ → E3), (g = fun i => L' i) ∨ (g = fun i => M i) →
      ∀ i (k : ℤ), ∀ t ∈ Icc ((k - ρ) * h i) ((k + 1 + ρ) * h i),
        ∃ p ∈ C i k, ‖g i t - p‖ ≤ r₁ := by
    rintro g (rfl | rfl) i k t ht
    · obtain ⟨p, hp, hpr⟩ := (hkey i k).1 (φ i t) (by
        have a1 := (hρs i).1 (k * h i) ((k - ρ) * h i)
          (le_of_eq (by rw [show (k - ρ) * h i - k * h i = -(ρ * h i) by ring, abs_neg,
            abs_of_pos (mul_pos hρ (hh i))]))
        have a2 := (hρs i).1 ((k + 1) * h i) ((k + 1 + ρ) * h i)
          (le_of_eq (by rw [show (k + 1 + ρ) * h i - (k + 1) * h i = ρ * h i by ring,
            abs_of_pos (mul_pos hρ (hh i))]))
        have b1 := hφval i k
        have b2 := hφval i (k + 1)
        push_cast at b2
        simp only [h] at a1 a2
        push_cast at a1 a2 b1
        have c1 := hφmono i ht.1
        have c2 := hφmono i ht.2
        simp only [h] at c1 c2
        push_cast at c1 c2
        constructor <;>
          linarith [(abs_le.1 a1).1, (abs_le.1 a2).2, (abs_le.1 b1).1, (abs_le.1 b2).2])
      exact ⟨p, hp, hpr.trans (by linarith)⟩
    · obtain ⟨s, hs, hst⟩ : ∃ s ∈ Icc (k * h i) ((k + 1) * h i), |t - s| ≤ ρ * h i := by
        refine ⟨max (k * h i) (min t ((k + 1) * h i)), ⟨le_max_left _ _,
          max_le (by linarith [hh i]) (min_le_right _ _)⟩, ?_⟩
        rw [abs_le]
        rcases le_total t ((k : ℝ) * h i) with h1 | h1
        · rw [min_eq_left (by linarith [hh i]), max_eq_left h1]
          constructor <;> linarith [ht.1, mul_pos hρ (hh i)]
        · rcases le_total t (((k : ℝ) + 1) * h i) with h2 | h2
          · rw [min_eq_left h2, max_eq_right h1]
            constructor <;> linarith [mul_pos hρ (hh i)]
          · rw [min_eq_right h2, max_eq_right (by linarith [hh i])]
            constructor <;> linarith [ht.2, mul_pos hρ (hh i)]
      obtain ⟨θ, hθ, -, hθP⟩ := hP i k s hs
      refine ⟨P i s, (hcell i k).2.1.segment_subset (hcell i k).2.2.1 (hcell i k).2.2.2
        (by rw [hθP, segment_eq_image']; exact ⟨θ, hθ, rfl⟩), ?_⟩
      have := (hρs i).2 s t hst
      have := (hM.1 i t).trans (min_le_right _ _)
      have := norm_sub_le_norm_sub_add_norm_sub (M i t) (P i t) (P i s)
      linarith
  -- both advance on two intervals in a row
  have hdir : ∀ i (k : ℤ), ∃ W : E3, ∀ (g : Fin n → ℝ → E3),
      (g = fun i => L' i) ∨ (g = fun i => M i) →
      ∀ t ∈ Icc ((k + ρ) * h i) ((k + 2 - ρ) * h i), 0 < ⟪deriv (g i) t, W⟫_ℝ := by
    intro i k
    obtain ⟨W, hW₁, hW₂, hW⟩ := (hkey i k).2
    refine ⟨W, ?_⟩
    rintro g (rfl | rfl) t ht
    · have hd' : HasDerivAt (L' i) (deriv (φ i) t • deriv (L i) (φ i t)) t :=
        (((L.contDiff i).differentiable (by simp)) _).hasDerivAt.scomp t
          (((hφ i).differentiable (by simp)) t).hasDerivAt
      show 0 < ⟪deriv (L' i) t, W⟫_ℝ
      rw [hd'.deriv, real_inner_smul_left]
      refine mul_pos (hφd i t) (hW _ ?_)
      have b1 := hφval i k
      have b2 := hφval i (k + 2)
      have c1 := hφmono i (show k * h i ≤ t by linarith [ht.1, mul_pos hρ (hh i)])
      have c2 := hφmono i (show t ≤ ((k + 2 : ℤ) : ℝ) * h i by
        push_cast; linarith [ht.2, mul_pos hρ (hh i)])
      simp only [h] at c1 c2
      constructor <;> linarith [(abs_le.1 b1).1, (abs_le.1 b2).2]
    · set c := min ⟪v i (k + 1) - v i k, W⟫_ℝ ⟪v i (k + 2) - v i (k + 1), W⟫_ℝ with hc
      have hc0 : 0 < c := lt_min hW₁ hW₂
      refine (hM.2 i t W (c / h i) (div_pos hc0 (hh i)) ?_)
      intro x y hx hxy hy
      have hsc' : min ρH sc ≤ ρ * h i := (min_le_right _ _).trans (hscle i)
      have hx0 : k * h i ≤ x := by linarith [ht.1]
      have hy0 : y ≤ (k + 2) * h i := by linarith [ht.2]
      -- the path advances at this rate on each of the two edges
      have hpiece : ∀ (j : ℤ), c ≤ ⟪v i (j + 1) - v i j, W⟫_ℝ → ∀ x y, j * h i ≤ x → x ≤ y →
          y ≤ (j + 1) * h i → c / h i * (y - x) ≤ ⟪P i y - P i x, W⟫_ℝ := by
        intro j hj x y hx hxy hy
        obtain ⟨a, -, ha, hPa⟩ := hP i j x ⟨hx, hxy.trans hy⟩
        obtain ⟨b, -, hb, hPb⟩ := hP i j y ⟨hx.trans hxy, hy⟩
        rw [hPa, hPb, add_sub_add_left_eq_sub, ← sub_smul, real_inner_smul_left, ha, hb,
          show y / h i - j - (x / h i - j) = (y - x) / h i by ring, div_mul_eq_mul_div,
          div_mul_eq_mul_div, mul_comm c]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hxy))
          (hh i).le
      have h1 := hpiece k (min_le_left _ _)
      have h2 := hpiece (k + 1) (by rw [show k + 1 + 1 = k + 2 by ring]; exact min_le_right _ _)
      push_cast at h2
      rcases le_total y ((k + 1) * h i) with hy1 | hy1
      · exact h1 x y hx0 hxy hy1
      rcases le_total x ((k + 1) * h i) with hx1 | hx1
      · have a := h1 x ((k + 1) * h i) hx0 hx1 le_rfl
        have b := h2 ((k + 1) * h i) y le_rfl hy1 (by linarith)
        have e1 : P i y - P i x = (P i y - P i ((k + 1) * h i)) +
            (P i ((k + 1) * h i) - P i x) := by abel
        show c / h i * (y - x) ≤ ⟪P i y - P i x, W⟫_ℝ
        rw [e1, inner_add_left]
        linarith
      · exact h2 x y hx1 hxy (by linarith)
  -- the isotopy
  have hL'U : ∀ i t, L' i t ∈ U := fun i t => by
    obtain ⟨p, hp, hpr⟩ := hnear _ (Or.inl rfl) i ⌊t / h i⌋ t
      ⟨by nlinarith [(le_div_iff₀ (hh i)).1 (Int.floor_le (t / h i)), mul_pos hρ (hh i)],
        by nlinarith [(div_lt_iff₀ (hh i)).1 (Int.lt_floor_add_one (t / h i)), mul_pos hρ (hh i)]⟩
    exact hroomU i _ p hp _ hpr
  have hLU : ∀ i t, L i t ∈ U := fun i t => by
    obtain ⟨s, rfl⟩ : ∃ s, φ i s = t := by
      have hz : ∀ z : ℤ, φ i (z * (2 * Real.pi)) = φ i 0 + z * (2 * Real.pi) := fun z => by
        have hp : Function.Periodic (fun t => φ i t - t) (2 * Real.pi) := fun t => by
          simp only [hφper]; ring
        have := hp.int_mul z 0
        simp only [zero_add, sub_zero] at this
        linarith
      set z := ⌊(t - φ i 0) / (2 * Real.pi)⌋
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc
        (show (z : ℝ) * (2 * Real.pi) ≤ ((z + 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; linarith)
        (hφ i).continuous.continuousOn
        (show t ∈ Icc (φ i (z * (2 * Real.pi))) (φ i (((z + 1 : ℤ) : ℝ) * (2 * Real.pi))) by
          rw [hz, hz]
          have h1 := (le_div_iff₀ hπ).1 (Int.floor_le ((t - φ i 0) / (2 * Real.pi)))
          have h2 := (div_lt_iff₀ hπ).1 (Int.lt_floor_add_one ((t - φ i 0) / (2 * Real.pi)))
          push_cast
          constructor <;> linarith)
      exact ⟨s, hs⟩
    exact hL'U i s
  refine IsotopicWithin.trans ?_ (IsotopicWithin.reparam hLU φ hφ hφd hφper).symm
  have comb' : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i (k : ℤ) (t : ℝ),
      t ∈ Icc ((k + ρ) * h i) ((k + 2 - ρ) * h i) →
      0 < ⟪(1 - a) • deriv (M i) t + a • deriv (L' i) t, Classical.choose (hdir i k)⟫_ℝ :=
    fun a ha i k t ht => by
    have hM' := Classical.choose_spec (hdir i k) _ (Or.inr rfl) t ht
    have hL' := Classical.choose_spec (hdir i k) _ (Or.inl rfl) t ht
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases ha.1.lt_or_eq with h0 | h0
    · nlinarith [mul_nonneg (sub_nonneg.2 ha.2) hM'.le]
    · rw [← h0]; linarith
  have stage : ∀ a ∈ Icc (0 : ℝ) 1, ∀ G : Fin n → ℝ → E3,
      (G = fun i t => (1 - a) • M i t + a • L' i t) →
      (∀ i t, deriv (G i) t = (1 - a) • deriv (M i) t + a • deriv (L' i) t) ∧
      (∀ i t, deriv (G i) t ≠ 0) ∧
      ∀ i j s t, G i s = G j t → i = j ∧ ∃ z : ℤ, s - t = z * (2 * Real.pi) := by
    rintro a ha G rfl
    have hd : ∀ i t, HasDerivAt (fun t => (1 - a) • M i t + a • L' i t)
        ((1 - a) • deriv (M i) t + a • deriv (L' i) t) t := fun i t =>
      ((((M.contDiff i).differentiable (by simp)) t).hasDerivAt.const_smul (1 - a)).add
        ((((L'.contDiff i).differentiable (by simp)) t).hasDerivAt.const_smul a)
    refine ⟨fun i t => (hd i t).deriv, immersed_and_injective_of_near hm hgap₁
      (c := h) (fun i => by simp only [h]; field_simp) hρ hρ2 (fun i t => (hd i t).differentiableAt)
      (fun i x => by simp only [M.periodic i x, L'.periodic i x]) (fun i k t ht => ?_)
      fun i k => ⟨Classical.choose (hdir i k), fun t ht => by
        rw [(hd i t).deriv]; exact comb' a ha i k t ht⟩⟩
    obtain ⟨p, hp, hpr⟩ := hnear _ (Or.inr rfl) i k t ht
    obtain ⟨q, hq, hqr⟩ := hnear _ (Or.inl rfl) i k t ht
    refine ⟨(1 - a) • p + a • q, (hcell i k).2.1 hp hq (by linarith [ha.2]) ha.1 (by ring), ?_⟩
    calc ‖(1 - a) • M i t + a • L' i t - ((1 - a) • p + a • q)‖
        = ‖(1 - a) • (M i t - p) + a • (L' i t - q)‖ := by congr 1; module
      _ ≤ (1 - a) * r₁ + a * r₁ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha.2),
            Real.norm_of_nonneg ha.1]
          exact add_le_add (mul_le_mul_of_nonneg_left hpr (sub_nonneg.2 ha.2))
            (mul_le_mul_of_nonneg_left hqr ha.1)
      _ = r₁ := by ring
  refine IsotopicWithin.of_segment (L := M) (L' := L')
    (fun a ha i t h0 => (stage a ha _ rfl).2.1 i t (((stage a ha _ rfl).1 i t).trans h0))
    (fun a ha => (stage a ha _ rfl).2.2) fun a ha i t => ?_
  have ht : t ∈ Icc ((⌊t / h i⌋ - ρ) * h i) ((⌊t / h i⌋ + 1 + ρ) * h i) :=
    ⟨by nlinarith [(le_div_iff₀ (hh i)).1 (Int.floor_le (t / h i)), mul_pos hρ (hh i)],
      by nlinarith [(div_lt_iff₀ (hh i)).1 (Int.lt_floor_add_one (t / h i)), mul_pos hρ (hh i)]⟩
  obtain ⟨p, hp, hpr⟩ := hnear _ (Or.inr rfl) i _ t ht
  obtain ⟨q, hq, hqr⟩ := hnear _ (Or.inl rfl) i _ t ht
  refine hroomU i _ _ ((hcell i _).2.1 hp hq (sub_nonneg.2 ha.2) ha.1 (by ring)) _ ?_
  have e : (1 - a) • M i t + a • L' i t - ((1 - a) • p + a • q) =
      (1 - a) • (M i t - p) + a • (L' i t - q) := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ha.2), Real.norm_of_nonneg ha.1]
  nlinarith [mul_le_mul_of_nonneg_left hpr (sub_nonneg.2 ha.2), mul_le_mul_of_nonneg_left hqr ha.1]

open Knot Knot.PolygonChain in
/-- The vertices of an integer polygon over the integers. -/
def cyclicPoint (s : ℝ) (l : List Point) (k : ℤ) : E3 :=
  point s (l.getD (k % l.length).toNat (0, 0, 0))

open Knot Knot.PolygonChain in
/-- **A link whose components run along the polygons of a checked state, in cells in an open set,
is in its class in the open set.** -/
theorem isRoundedWithin_polyLink_of_runsAlong {n : ℕ} {s : ℝ} {S : List (List Point)}
    (hS : (polyLink n s S).Embedded) (h5 : ∀ i : Fin n, 5 ≤ (S.getD i []).length)
    {C : Fin n → ℤ → Set E3} (hC : ∀ i k, C i (k + (S.getD i []).length) = C i k)
    (hcell : ∀ (i : Fin n) k, IsCompact (C i k) ∧ Convex ℝ (C i k) ∧
      cyclicPoint s (S.getD i []) k ∈ C i k ∧ cyclicPoint s (S.getD i []) (k + 1) ∈ C i k)
    (hd : ∀ (i j : Fin n) k l, (i ≠ j ∨ EdgesApart (S.getD i []).length k l) →
      Disjoint (C i k) (C j l))
    {U : Set E3} (hU : IsOpen U) (hsub : ∀ i k, C i k ⊆ U)
    (L : Link 𝓘(ℝ, E3) E3 n) {e : Fin n → ℤ → ℝ}
    (hL : ∀ i : Fin n,
      RunsAlong (S.getD i []).length (cyclicPoint s (S.getD i [])) (C i) (e i) (L i)) :
    IsRoundedWithin U (polyLink n s S) L := by
  let m : Fin n → ℕ := fun i => (S.getD i []).length - 1
  have hl : ∀ i : Fin n, m i + 1 = (S.getD i []).length := fun i => by
    have := h5 i
    simp only [m]
    omega
  have hof : (fun i => List.ofFn fun a : Fin (m i + 1) => cyclicPoint s (S.getD i []) (a : ℕ)) =
      polyLink n s S := funext fun i => by
    refine List.ext_getElem (by simp [polyLink, hl]) fun a h h' => ?_
    simp only [List.length_ofFn, hl] at h
    simp only [cyclicPoint, polyLink, List.getElem_ofFn, List.getElem_map]
    rw [show ((a : ℤ) % ((S.getD i []).length : ℤ)).toNat = a by
      rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast h)]; simp,
      List.getD_eq_getElem _ _ h]
  refine hof ▸ isRoundedWithin_of_runsAlong (fun i => by have := h5 i; have := hl i; omega)
    (fun i k => ?_) (hof.symm ▸ hS) (fun i k => (hl i).symm ▸ hC i k) hcell
    (fun i j k l hc => hd i j k l (hl i ▸ hc)) hU hsub L
    (fun i => (hl i).symm ▸ hL i)
  simp only [cyclicPoint, hl, Int.add_emod_right]

end FarFloer.HaydenSundberg

end
