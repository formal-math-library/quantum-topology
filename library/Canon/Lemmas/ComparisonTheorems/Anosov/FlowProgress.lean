/-
The lines of a cocompact flow with geometric ends make linear progress in the group.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Linear progress of flow lines

A group acts properly discontinuously and cocompactly on a space with a commuting flow, and each
flow line runs towards a class of geodesic rays of the group.  Then two points of one flow line at
the times `0` and `t` lie in translates of the core whose distance in the group is at least linear
in `t`, with constants that do not depend on the line.

* `ComparisonTheorems.Anosov.exists_abs_le_dist`: the linear progress.
-/

open Filter Set SimpleGraph Topology

namespace ComparisonTheorems.Anosov

variable {G U : Type*} [Group G] [TopologicalSpace U] [MulAction G U]

/-- Only finitely many elements carry a point of one compact set into another, so their distance
from the unit is bounded. -/
theorem exists_dist_le_of_isCompact [ProperlyDiscontinuousSMul G U] {Γ : SimpleGraph G}
    (hinv : ∀ g a b : G, Γ.dist (g * a) (g * b) = Γ.dist a b) {K L : Set U} (hK : IsCompact K)
    (hL : IsCompact L) : ∃ N, ∀ (a b : G) (u : U), b⁻¹ • u ∈ K → a⁻¹ • u ∈ L → Γ.dist a b ≤ N := by
  obtain ⟨N, hN⟩ := ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hK hL).image
    fun g => Γ.dist 1 g).bddAbove
  refine ⟨N, fun a b u hb ha => ?_⟩
  have h : Γ.dist 1 (a⁻¹ * b) ≤ N :=
    hN ⟨a⁻¹ * b, ⟨a⁻¹ • u, ⟨b⁻¹ • u, hb, by simp [mul_smul]⟩, ha⟩, rfl⟩
  rwa [← hinv a, mul_one, mul_inv_cancel_left] at h

variable [ContinuousConstSMul G U] [ProperlyDiscontinuousSMul G U] [WeaklyLocallyCompactSpace U]
  {Γ : SimpleGraph G} {δ : ℕ} (φ : Flow ℝ U) {K : Set U} {R : U → Set (ℕ → G)}

/-- Near each point the flow lines come closer to their ends within a common time. -/
theorem exists_eventually_dist_add_le (hΓ : Γ.Connected)
    (hinv : ∀ g a b : G, Γ.dist (g * a) (g * b) = Γ.dist a b)
    (hδ : ∀ x y z w : G, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hK : IsCompact K) (hcov : ∀ u, ∃ g : G, g⁻¹ • u ∈ K)
    (hray : ∀ u, ∀ r ∈ R u, ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i)
    (hasym : ∀ u, ∀ r ∈ R u, ∀ r' ∈ R u, ∃ C, ∀ n, Γ.dist (r n) (r' n) ≤ C)
    (hstart : ∀ u a, ∃ r ∈ R u, r 0 = a)
    (hgeom : ∀ u, ∀ r ∈ R u, ∃ D, ∀ i, ∃ t, 0 ≤ t ∧ ∃ a : G, a⁻¹ • φ t u ∈ K ∧ Γ.dist a (r i) ≤ D)
    {C : ℕ} (hsemi : ∀ u, ∀ r ∈ R u, ∀ i, ∀ᶠ u' in 𝓝 u, ∀ r' ∈ R u', r' 0 = r 0 →
      Γ.dist (r' i) (r i) ≤ C) (P : ℕ) (u : U) :
    ∃ t, 0 ≤ t ∧ ∀ᶠ u' in 𝓝 u, ∀ a b : G, a⁻¹ • u' ∈ K → b⁻¹ • φ t u' ∈ K → ∀ r ∈ R u',
      ∀ᶠ n in atTop, Γ.dist b (r n) + P ≤ Γ.dist a (r n) := by
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨N, hN⟩ := exists_dist_le_of_isCompact hinv hK hK'
  obtain ⟨a₀, ha₀⟩ := hcov u
  obtain ⟨r₀, hr₀, h0⟩ := hstart u a₀
  obtain ⟨D, hD⟩ := hgeom u r₀ hr₀
  set i := P + 2 * N + D + C + δ with hi
  obtain ⟨t, ht, b₀, hb₀, hbD⟩ := hD i
  refine ⟨t, ht, ?_⟩
  have e1 : ∀ᶠ u' in 𝓝 u, a₀⁻¹ • u' ∈ K' :=
    ((continuous_const_smul a₀⁻¹).continuousAt.eventually
      (isOpen_interior.mem_nhds (hKK' ha₀))).mono fun _ h => interior_subset h
  have e2 : ∀ᶠ u' in 𝓝 u, b₀⁻¹ • φ t u' ∈ K' :=
    (((continuous_const_smul b₀⁻¹).comp (φ.continuous_toFun t)).continuousAt.eventually
      (isOpen_interior.mem_nhds (hKK' hb₀))).mono fun _ h => interior_subset h
  filter_upwards [e1, e2, hsemi u r₀ hr₀ i] with u' h1 h2 h3 a b ha hb r hr
  obtain ⟨r', hr', h0'⟩ := hstart u' a₀
  obtain ⟨C₀, hC₀⟩ := hasym u' r hr r' hr'
  have h4 := h3 r' hr' (h0'.trans h0.symm)
  have h5 := hN a₀ a u' ha h1
  have h6 := hN b₀ b _ hb h2
  filter_upwards [eventually_ge_atTop (i + N + Γ.dist a b + C₀ + δ + 1)] with n hn
  have h7 := hray u' r' hr' i n (by omega)
  have h8 := hray u' r' hr' 0 n (by omega)
  have h9 := hδ b a (r n) (r' n)
  have h10 := hC₀ n
  have t1 := hΓ.dist_triangle (u := b) (v := b₀) (w := r' n)
  have t2 := hΓ.dist_triangle (u := b₀) (v := r₀ i) (w := r' n)
  have t3 := hΓ.dist_triangle (u := r₀ i) (v := r' i) (w := r' n)
  have t4 := hΓ.dist_triangle (u := a₀) (v := a) (w := r' n)
  rw [h0'] at h8
  have c1 := Γ.dist_comm (u := b) (v := b₀)
  have c2 := Γ.dist_comm (u := r₀ i) (v := r' i)
  have c3 := Γ.dist_comm (u := b) (v := a)
  omega

/-- **Linear progress.**  The time between two points of a flow line is at most linear in the
distance between the translates of the core in which they lie. -/
theorem exists_abs_le_dist (hΓ : Γ.Connected)
    (hinv : ∀ g a b : G, Γ.dist (g * a) (g * b) = Γ.dist a b)
    (hδ : ∀ x y z w : G, Γ.dist x z + Γ.dist y w ≤
      max (Γ.dist x y + Γ.dist z w) (Γ.dist x w + Γ.dist y z) + δ)
    (hφ : ∀ (g : G) t u, φ t (g • u) = g • φ t u)
    (hK : IsCompact K) (hcov : ∀ u, ∃ g : G, g⁻¹ • u ∈ K)
    (hray : ∀ u, ∀ r ∈ R u, ∀ i j, i ≤ j → Γ.dist (r i) (r j) = j - i)
    (hRg : ∀ (g : G) u, ∀ r ∈ R u, (fun n => g * r n) ∈ R (g • u)) (hRt : ∀ u t, R (φ t u) = R u)
    (hasym : ∀ u, ∀ r ∈ R u, ∀ r' ∈ R u, ∃ C, ∀ n, Γ.dist (r n) (r' n) ≤ C)
    (hstart : ∀ u a, ∃ r ∈ R u, r 0 = a)
    (hgeom : ∀ u, ∀ r ∈ R u, ∃ D, ∀ i, ∃ t, 0 ≤ t ∧ ∃ a : G, a⁻¹ • φ t u ∈ K ∧ Γ.dist a (r i) ≤ D)
    {C : ℕ} (hsemi : ∀ u, ∀ r ∈ R u, ∀ i, ∀ᶠ u' in 𝓝 u, ∀ r' ∈ R u', r' 0 = r 0 →
      Γ.dist (r' i) (r i) ≤ C) :
    ∃ L M : ℝ, 0 < L ∧ ∀ u t (a b : G), a⁻¹ • u ∈ K → b⁻¹ • φ t u ∈ K →
      |t| ≤ L * Γ.dist a b + M := by
  -- in bounded time the flow moves a bounded distance
  have hN : ∀ T : ℝ, ∃ N, ∀ u t (a b : G), 0 ≤ t → t ≤ T → a⁻¹ • u ∈ K → b⁻¹ • φ t u ∈ K →
      Γ.dist a b ≤ N := fun T => by
    obtain ⟨N, hN⟩ := exists_dist_le_of_isCompact hinv hK
      ((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hK |>.image
        (φ.continuous continuous_fst continuous_snd))
    exact ⟨N, fun u t a b h0 hT ha hb => hN a b (φ t u) hb
      ⟨(t, a⁻¹ • u), ⟨⟨h0, hT⟩, ha⟩, hφ _ _ _⟩⟩
  obtain ⟨N₁, hN₁⟩ := hN 1
  choose τ hτ0 hτ using exists_eventually_dist_add_le φ hΓ hinv hδ hK hcov hray hasym hstart hgeom
    hsemi (N₁ + 1)
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover _ fun u _ => hτ u
  obtain ⟨T, hT⟩ := (s.finite_toSet.image τ).bddAbove
  -- within the time `T` each flow line comes closer to its end
  have hstep : ∀ u, ∃ t, 1 < t ∧ t ≤ T ∧ ∀ a b : G, a⁻¹ • u ∈ K → b⁻¹ • φ t u ∈ K → ∀ r ∈ R u,
      ∀ᶠ n in atTop, Γ.dist b (r n) + 1 ≤ Γ.dist a (r n) := by
    intro u
    obtain ⟨g, hg⟩ := hcov u
    obtain ⟨v, hv, hgv⟩ := mem_iUnion₂.1 (hs hg)
    have h : ∀ a b : G, a⁻¹ • u ∈ K → b⁻¹ • φ (τ v) u ∈ K → ∀ r ∈ R u,
        ∀ᶠ n in atTop, Γ.dist b (r n) + (N₁ + 1) ≤ Γ.dist a (r n) := by
      intro a b ha hb r hr
      have h1 := hgv (g⁻¹ * a) (g⁻¹ * b) (by simpa [mul_smul] using ha)
        (by simpa [mul_smul, hφ] using hb) _ (hRg g⁻¹ u r hr)
      simpa only [hinv] using h1
    refine ⟨τ v, ?_, hT ⟨v, hv, rfl⟩, fun a b ha hb r hr =>
      (h a b ha hb r hr).mono fun n hn => by omega⟩
    by_contra! h1
    obtain ⟨b, hb⟩ := hcov (φ (τ v) u)
    obtain ⟨r, hr, -⟩ := hstart u g
    obtain ⟨n, hn⟩ := (h g b hg hb r hr).exists
    have h2 := hN₁ u (τ v) g b (hτ0 v) h1 hg hb
    have h3 := hΓ.dist_triangle (u := g) (v := b) (w := r n)
    omega
  rcases isEmpty_or_nonempty U with h | ⟨⟨u₀⟩⟩
  · exact ⟨1, 0, one_pos, fun u => h.elim u⟩
  have hT0 : 0 < T := by
    obtain ⟨t, h1, h2, -⟩ := hstep u₀
    linarith
  obtain ⟨N, hN⟩ := hN T
  have hshort : ∀ u (t : ℝ) (a b : G), 0 ≤ t → t ≤ T → a⁻¹ • u ∈ K → b⁻¹ • φ t u ∈ K → ∀ x,
      (Γ.dist b x : ℝ) + t / T ≤ Γ.dist a x + N + 1 := by
    intro u t a b h0 ht ha hb x
    have h1 : (Γ.dist b x : ℝ) ≤ Γ.dist b a + Γ.dist a x := by exact_mod_cast hΓ.dist_triangle
    have h2 : (Γ.dist b a : ℝ) ≤ N := by
      rw [Γ.dist_comm]
      exact_mod_cast hN u t a b h0 ht ha hb
    linarith [(div_le_one hT0).2 ht]
  have key : ∀ m : ℕ, ∀ u (t : ℝ) (a b : G), 0 ≤ t → t ≤ m → a⁻¹ • u ∈ K → b⁻¹ • φ t u ∈ K →
      ∀ r ∈ R u, ∀ᶠ n in atTop, (Γ.dist b (r n) : ℝ) + t / T ≤ Γ.dist a (r n) + N + 1 := by
    intro m
    induction m with
    | zero =>
      intro u t a b h0 ht ha hb r _
      exact Eventually.of_forall fun n => hshort u t a b h0 (by norm_num at ht; linarith) ha hb _
    | succ m ih =>
      intro u t a b h0 ht ha hb r hr
      by_cases htT : t ≤ T
      · exact Eventually.of_forall fun n => hshort u t a b h0 htT ha hb _
      obtain ⟨t₁, h1, h2, h3⟩ := hstep u
      obtain ⟨c, hc⟩ := hcov (φ t₁ u)
      push_cast at ht
      filter_upwards [h3 a c ha hc r hr, ih (φ t₁ u) (t - t₁) c b (by linarith) (by linarith) hc
        (by rwa [← φ.map_add, sub_add_cancel]) r (by rwa [hRt])] with n h4 h5
      have h6 : (Γ.dist c (r n) : ℝ) + 1 ≤ Γ.dist a (r n) := by exact_mod_cast h4
      have h7 := (div_le_one hT0).2 h2
      rw [sub_div] at h5
      linarith
  have hpos : ∀ u (t : ℝ) (a b : G), 0 ≤ t → a⁻¹ • u ∈ K → b⁻¹ • φ t u ∈ K →
      t ≤ T * Γ.dist a b + T * (N + 1) := by
    intro u t a b ht ha hb
    obtain ⟨r, hr, -⟩ := hstart u a
    obtain ⟨m, hm⟩ := exists_nat_ge t
    obtain ⟨n, hn⟩ := (key m u t a b ht hm ha hb r hr).exists
    have h1 : (Γ.dist a (r n) : ℝ) ≤ Γ.dist a b + Γ.dist b (r n) := by
      exact_mod_cast hΓ.dist_triangle
    rw [← mul_add, ← div_le_iff₀' hT0]
    linarith
  refine ⟨T, T * (N + 1), hT0, fun u t a b ha hb => ?_⟩
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hpos u t a b ht ha hb
  · rw [abs_of_nonpos ht, Γ.dist_comm]
    exact hpos (φ t u) (-t) b a (by linarith) hb (by
      rwa [← φ.map_add, neg_add_cancel, φ.map_zero_apply])

end ComparisonTheorems.Anosov
