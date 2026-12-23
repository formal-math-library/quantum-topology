/-
A link homotopy between polygonal links is a chain of isotopies and self-crossing changes.
-/
import Canon.Lemmas.Checks.LinkHomotopyMoves.Chains
import Canon.Lemmas.LinkHomotopy.Decide.GridChain

/-!
# Following a link homotopy

A link homotopy between polygonal links is sampled at many times and parameters.  Polygons through
points near the samples stay disjoint, and their vertices are moved from one time to the next.

## Main definitions and results

* `Checks.LinkHomotopyMoves.samples`, `Checks.LinkHomotopyMoves.polygonLink_samples`
* `Checks.LinkHomotopyMoves.areRelated_of_linkHomotopic`
-/

open Set Filter Real LinkHomotopy AffineMap
open scoped Topology

namespace Checks.LinkHomotopyMoves

variable {ι E : Type*} {M : ℕ}

/-- The points of the curves at the multiples of the `M`-th part of the period. -/
noncomputable def samples (M : ℕ) (g : ι → ℝ → E) (z : ι × ZMod M) : E :=
  g z.1 (z.2.val / M * (2 * π))

variable [NeZero M]

/-- Samples at integral multiples. -/
theorem samples_intCast {g : ι → ℝ → E} (hg : ∀ i, Function.Periodic (g i) (2 * π)) (i : ι)
    (k : ℤ) : samples M g (i, (k : ZMod M)) = g i (k / M * (2 * π)) := by
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have h1 : (k : ℝ) = (k : ZMod M).val + M * (k / M : ℤ) := by
    have h2 := ZMod.val_intCast (n := M) k
    have h3 := Int.emod_add_mul_ediv k M
    rw [← h2] at h3
    exact_mod_cast h3.symm
  have h2 : (k : ℝ) / M * (2 * π) = (k : ZMod M).val / M * (2 * π) + (k / M : ℤ) * (2 * π) := by
    conv_lhs => rw [h1]
    field_simp
  rw [h2, (hg i).int_mul, samples]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed polygon is the polygon through more of its points. -/
theorem polygonLink_samples {N : ℕ} [NeZero N] (hNM : N ∣ M) (w : ι × ZMod N → E) :
    polygonLink (samples M (polygonLink w)) = polygonLink w := by
  obtain ⟨q, rfl⟩ := hNM
  funext i θ
  obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := N * q) θ
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hq' : 0 < q := Nat.pos_of_ne_zero fun h => NeZero.ne (N * q) (by rw [h, mul_zero])
  have hq : (0 : ℝ) < q := by exact_mod_cast hq'
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq'
  have hk : (k : ℝ) = (k % q : ℤ) + q * (k / q : ℤ) := by
    exact_mod_cast (Int.emod_add_mul_ediv k q).symm
  have hJ0 : (0 : ℝ) ≤ (k % q : ℤ) := by exact_mod_cast Int.emod_nonneg k hqz.ne'
  have hJ1 : ((k % q : ℤ) : ℝ) + 1 ≤ q := by exact_mod_cast Int.emod_lt_of_pos k hqz
  -- three points on one edge
  have e : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → polygonLink w i ((k + s) / (N * q : ℕ) * (2 * π)) =
      lineMap (w (i, (k / q : ℤ))) (w (i, (k / q : ℤ) + 1)) (((k % q : ℤ) + s) / q) := by
    intro s h0 h1
    rw [← polygonLink_edge w i (k / q) (by positivity) ((div_le_one hq).2 (by linarith))]
    congr 1
    rw [hk]
    push_cast
    field_simp
    ring
  have hcast : ((k : ZMod (N * q)) + 1) = ((k + 1 : ℤ) : ZMod (N * q)) := by push_cast; rfl
  have e0 := e 0 le_rfl zero_le_one
  have e1 := e 1 zero_le_one le_rfl
  rw [add_zero] at e0
  rw [polygonLink_edge _ i k h0 h1.le, hcast, samples_intCast (periodic_polygonLink w),
    samples_intCast (periodic_polygonLink w), e r h0 h1.le, e0, Int.cast_add, Int.cast_one, e1]
  simp only [lineMap_apply_module']
  match_scalars <;> field_simp <;> ring

/-- A closed curve that moves little in short times is near the polygon through points near its
samples. -/
theorem dist_polygonLink_le {g : ι → ℝ → E} (hg : ∀ i, Function.Periodic (g i) (2 * π)) {ε ε' : ℝ}
    {i : ι} (hε : ∀ s t, |s - t| ≤ 2 * π / M → dist (g i s) (g i t) ≤ ε) {v : ι × ZMod M → E}
    (hv : ∀ z, dist (v z) (samples M g z) ≤ ε') (θ : ℝ) :
    dist (polygonLink v i θ) (g i θ) ≤ ε' + ε := by
  obtain ⟨k, r, h0, h1, rfl⟩ := exists_edge_right (N := M) θ
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hpi := Real.pi_pos
  have hcast : ((k : ZMod M) + 1) = ((k + 1 : ℤ) : ZMod M) := by push_cast; rfl
  have hvertex : ∀ l : ℤ, |(l : ℝ) - k - r| ≤ 1 →
      dist (v (i, (l : ZMod M))) (g i ((k + r) / M * (2 * π))) ≤ ε' + ε := fun l hl => by
    refine (dist_triangle _ (g i (l / M * (2 * π))) _).trans (add_le_add ?_ (hε _ _ ?_))
    · rw [← samples_intCast hg]
      exact hv _
    · have e : (l : ℝ) / M * (2 * π) - (k + r) / M * (2 * π) = (l - k - r) * (2 * π / M) := by
        field_simp
        ring
      rw [e, abs_mul, abs_of_pos (show 0 < 2 * π / M by positivity)]
      exact mul_le_of_le_one_left (by positivity) hl
  rw [polygonLink_edge v i k h0 h1.le, hcast]
  exact (convex_closedBall (g i ((k + r) / M * (2 * π))) (ε' + ε)).lineMap_mem
    (hvertex k (by rw [sub_self, zero_sub, abs_neg, abs_of_nonneg h0]; exact h1.le))
    (hvertex (k + 1) (by
      push_cast
      rw [add_sub_cancel_left, abs_of_nonneg (by linarith)]
      linarith)) ⟨h0, h1.le⟩

/-- **Link homotopies are chains of moves.**  Polygonal links of space that are link-homotopic are
related by ambient isotopies and self-crossing changes. -/
theorem areRelated_of_linkHomotopic {m N N' : ℕ} [NeZero N] [NeZero N']
    {w : Fin m × ZMod N → ℂ × ℝ} {w' : Fin m × ZMod N' → ℂ × ℝ}
    (hw : AreDisjointCircles (polygonLink w)) (hw' : AreDisjointCircles (polygonLink w'))
    (h : Knot.LinkHomotopic (polygonLink w) (polygonLink w')) :
    AreRelated (polygonLink w) (polygonLink w') := by
  obtain ⟨F, hF, hper, hF0, hF1, hdisj⟩ := h
  -- different components keep a distance
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ i j, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
      8 * ε ≤ dist (F i (u, s)) (F j (u, t)) := by
    have hpair : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t,
        8 * ε ≤ dist (F i (u, s)) (F j (u, t)) := fun i j => by
      by_cases hij : i = j
      · exact Eventually.of_forall fun ε h => absurd hij h
      obtain ⟨δ, hδ, h⟩ := exists_pos_forall_le_dist (f := fun u t => F i (u, t))
        (g := fun u t => F j (u, t)) (hF i) (hF j) fun u hu => hdisj u hu i j hij
      filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / 8 by positivity)] with ε hε _ u hu s t
      obtain ⟨s', hs', k, rfl⟩ := exists_mem_period s
      obtain ⟨t', ht', l, rfl⟩ := exists_mem_period t
      have p1 : F i (u, s' + k * (2 * π)) = F i (u, s') :=
        Function.Periodic.int_mul (f := fun t => F i (u, t)) (hper i u) k s'
      have p2 : F j (u, t' + l * (2 * π)) = F j (u, t') :=
        Function.Periodic.int_mul (f := fun t => F j (u, t)) (hper j u) l t'
      rw [p1, p2]
      linarith [h u hu s' hs' t' ht', hε.2]
    obtain ⟨ε, h, hε⟩ := ((eventually_all.2 fun i => eventually_all.2 (hpair i)).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, hε, h⟩
  -- a fine subdivision of both polygons
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (eventually_all.2 fun i : Fin m =>
    eventually_dist_le (hF i) (hper i) hε)
  have hN := NeZero.pos N
  have hN' := NeZero.pos N'
  obtain ⟨M, hM5, hMQ, hNM, hNM'⟩ : ∃ M, 5 ≤ M ∧ Q ≤ M ∧ N ∣ M ∧ N' ∣ M := by
    refine ⟨N * N' * (Q + 5), ?_, ?_, (dvd_mul_right N N').mul_right _,
      (dvd_mul_left N' N).mul_right _⟩
    · exact le_trans (by omega) (Nat.le_mul_of_pos_left (Q + 5) (Nat.mul_pos hN hN'))
    · exact le_trans (by omega) (Nat.le_mul_of_pos_left (Q + 5) (Nat.mul_pos hN hN'))
  have hM : NeZero M := ⟨by omega⟩
  have hM0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hstep := hQ M hMQ
  have hpi : 1 ≤ 2 * π := by linarith [Real.two_le_pi]
  -- the samples at the times `k / M`
  let c : ℕ → Fin m × ZMod M → ℂ × ℝ := fun k => samples M fun i t => F i (k / M, t)
  have htime : ∀ k : ℕ, k ≤ M → (k : ℝ) / M ∈ Icc (0 : ℝ) 1 := fun k hk =>
    ⟨by positivity, (div_le_one hM0).2 (by exact_mod_cast hk)⟩
  have hdis : ∀ k ≤ M, ∀ v : Fin m × ZMod M → ℂ × ℝ, (∀ z, dist (v z) (c k z) < 2 * ε) →
      ∀ i j, i ≠ j → ∀ s t, polygonLink v i s ≠ polygonLink v j t := by
    intro k hk v hv i j hij s t e
    have hnear : ∀ i θ, dist (polygonLink v i θ) (F i (k / M, θ)) ≤ 2 * ε + ε := fun i θ =>
      dist_polygonLink_le (g := fun i t => F i (k / M, t)) (fun i => hper i _)
        (fun s t hst => hstep i _ (htime k hk) _ (htime k hk) s t
          (by rw [sub_self, abs_zero]; positivity) hst) (fun z => (hv z).le) θ
    have h1 := hfar i j hij _ (htime k hk) s t
    have h2 := dist_triangle_left (F i (k / M, s)) (F j (k / M, t)) (polygonLink v i s)
    have h3 := hnear i s
    have h4 := hnear j t
    rw [← e] at h4
    linarith
  have hclose : ∀ k < M, ∀ z, dist (c (k + 1) z) (c k z) < 2 * ε := fun k hk z => by
    refine (hstep z.1 _ (htime (k + 1) hk) _ (htime k hk.le) _ _ ?_ ?_).trans_lt (by linarith)
    · have e : ((k + 1 : ℕ) : ℝ) / M - k / M = 1 / M := by
        push_cast
        ring
      rw [e, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right hpi hM0.le
    · rw [sub_self, abs_zero]
      positivity
  -- the ends of the chain
  have hc0 : polygonLink (c 0) = polygonLink w := by
    have : (fun i t => F i ((0 : ℕ) / M, t)) = polygonLink w := by
      funext i t
      rw [Nat.cast_zero, zero_div, hF0]
    simp only [c, this]
    exact polygonLink_samples hNM w
  have hcM : polygonLink (c M) = polygonLink w' := by
    have : (fun i t => F i ((M : ℕ) / M, t)) = polygonLink w' := by
      funext i t
      rw [div_self hM0.ne', hF1]
    simp only [c, this]
    exact polygonLink_samples hNM' w'
  obtain ⟨ρ, hρ, hcar⟩ := exists_isCarried_of_near (w := c 0) (by rwa [hc0])
  obtain ⟨ρ', hρ', hcar'⟩ := exists_isCarried_of_near (w := c M) (by rwa [hcM])
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η > 0, η ≤ 2 * ε ∧ η ≤ ρ ∧ η ≤ ρ' :=
    ⟨min (2 * ε) (min ρ ρ'), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have key : ∀ k ≤ M, ∃ v : Fin m × ZMod M → ℂ × ℝ, InGeneralPosition v ∧
      (∀ z, dist (v z) (c k z) < η) ∧ AreRelated (polygonLink w) (polygonLink v) := fun k => by
    induction k with
    | zero =>
      intro _
      obtain ⟨v, hv, hvc⟩ := exists_inGeneralPosition (fun z => Metric.ball (c 0 z) η)
        (fun z => Metric.isOpen_ball) fun z => ⟨c 0 z, Metric.mem_ball_self hη⟩
      refine ⟨v, hv, hvc, ?_⟩
      have := hcar v fun z => (hvc z).trans_le h2
      rw [hc0] at this
      exact IsTameFamily.areRelated ⟨N, inferInstance, w, hw, Homeomorph.refl _,
        Homeomorph.IsotopicB.refl _, fun _ _ => rfl⟩ this
    | succ k ih =>
      intro hk
      obtain ⟨v, hv, hvc, hrel⟩ := ih (by omega)
      obtain ⟨v', hv', hvc', hrel'⟩ := hv.exists_near hM5 (hdis k (by omega))
        (fun z => (hvc z).trans_le h1) (hclose k hk) hη
      exact ⟨v', hv', hvc', hrel.trans _ _ _ hrel'⟩
  obtain ⟨v, hv, hvc, hrel⟩ := key M le_rfl
  have := hcar' v fun z => (hvc z).trans_le h3
  rw [hcM] at this
  exact hrel.trans _ _ _ (IsTameFamily.areRelated ⟨N', inferInstance, w', hw', Homeomorph.refl _,
    Homeomorph.IsotopicB.refl _, fun _ _ => rfl⟩ this).symm

end Checks.LinkHomotopyMoves
