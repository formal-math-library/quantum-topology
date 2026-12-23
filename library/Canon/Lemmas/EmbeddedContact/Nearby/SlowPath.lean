/-
Paths of regular linear equations on a punctured surface that change slowly on the ends.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GluedBound
import Canon.Lemmas.EmbeddedContact.Nearby.RegularPolygon

/-!
# Slow changes of linear equations on the ends

On a punctured surface let the linear equations on a polygon be regular, and let each side belong to
a potential that is far out near the equations on the side.  We change the first corner far out, so
that there it runs slowly through the negatives of all these potentials.  The new equation is joined
with the last corner by regular equations that have the same limits at the punctures.

## Main definition

* `EmbeddedContact.HasEndLoops σ l A B`: the equation `B` has the loops `A` as limits.

## Main result

* `EmbeddedContact.exists_slow_path`: the path of regular equations.
-/

universe u

open Complex FarFloer.Taubes Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

private theorem norm_segment_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {x y : W}
    {r t : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖(1 - t) • x + t • y‖ ≤ r := by
  refine mem_closedBall_zero_iff.1 (convex_closedBall (0 : W) r (mem_closedBall_zero_iff.2 hx)
    (mem_closedBall_zero_iff.2 hy) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t))

/-- The linear equation `B` has the loops `A p` as limits at the punctures. -/
def HasEndLoops (σ : v.Domain → ℤˣ) (l : v.Domain → ℤ) (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ)
    (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) : Prop :=
  ∀ p ∈ v.punctures, ∀ ε > 0, ∀ᶠ z in 𝓝[≠] p, ∀ q,
    ‖endTurn v p (σ p) (l p) z * B z q + A p (endCoordinate v p (σ p) z).im q.1‖ ≤ ε * ‖q‖

/-- Only the equation near the punctures matters. -/
theorem HasEndLoops.congr (h : HasEndLoops σ l A B)
    (h' : ∀ p ∈ v.punctures, ∀ᶠ z in 𝓝[≠] p, B' z = B z) : HasEndLoops σ l A B' :=
  fun p hp ε hε => by
    filter_upwards [h p hp ε hε, h' p hp] with z h1 h2
    rwa [h2]

/-- The equations of a segment. -/
theorem HasEndLoops.segment (h : HasEndLoops σ l A B) (h' : HasEndLoops σ l A B') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : HasEndLoops σ l A fun z => (1 - t) • B z + t • B' z :=
  fun p hp ε hε => by
    filter_upwards [h p hp ε hε, h' p hp ε hε] with z h1 h2 q
    set w := endTurn v p (σ p) (l p) z
    set a := A p (endCoordinate v p (σ p) z).im q.1
    have h3 : w * ((1 - t) • B z + t • B' z) q + a = (1 - t) • (w * B z q + a) +
        t • (w * B' z q + a) := by
      simp only [add_apply, smul_apply, real_smul]
      push_cast
      ring
    rw [h3]
    exact norm_segment_le (h1 q) (h2 q) ht

/-- The equation `B` where `y` is zero, and nearly the potential `-T (y z)` where `y` is large. -/
private def slowTerm (T : ℝ → v.Domain → ℂ →L[ℝ] ℂ) (y : v.Domain → ℝ) (κ : ℝ → ℝ) (j : ℝ)
    (B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ) (z : v.Domain) : ℂ × ℂ × ℂ →L[ℝ] ℂ :=
  κ (y z) • B z + (κ (y z) • T j z - T (max (y z) j) z).comp (.fst ℝ ℂ (ℂ × ℂ))

section SlowTerm

variable {T : ℝ → v.Domain → ℂ →L[ℝ] ℂ} {y : v.Domain → ℝ} {κ : ℝ → ℝ} {j b η : ℝ} {z : v.Domain}

private theorem slowTerm_eq (hy : y z = 0) (hκ : κ 0 = 1) (hj : 0 ≤ j) :
    slowTerm T y κ j B z = B z := by
  rw [slowTerm, hy, hκ, max_eq_right hj]
  simp

private theorem norm_slowTerm_apply_le (hκ : κ (y z) ∈ Icc (0 : ℝ) 1)
    (hB : ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) (P : ℂ × ℂ) :
    ‖slowTerm T y κ j B z (0, P)‖ ≤ 1 / 4 * ‖P‖ := by
  have h1 : slowTerm T y κ j B z (0, P) = κ (y z) • B z (0, P) := by simp [slowTerm]
  rw [h1, norm_smul, Real.norm_of_nonneg hκ.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hκ.2).trans (hB P)

private theorem norm_slowTerm_le (hκ : κ (y z) ∈ Icc (0 : ℝ) 1) (hB : ‖B z‖ ≤ b)
    (hT : ∀ x, ‖T x z‖ ≤ b) : ‖slowTerm T y κ j B z‖ ≤ 3 * b := by
  have h1 {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (w : W) : ‖κ (y z) • w‖ ≤ ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg hκ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hκ.2
  have h2 := (κ (y z) • T j z - T (max (y z) j) z).opNorm_comp_le (.fst ℝ ℂ (ℂ × ℂ))
  have h3 := mul_le_of_le_one_right (norm_nonneg (κ (y z) • T j z - T (max (y z) j) z))
    (ContinuousLinearMap.norm_fst_le ℝ ℂ (ℂ × ℂ))
  refine (norm_add_le _ _).trans ?_
  linarith [h1 (B z), h1 (T j z), norm_sub_le (κ (y z) • T j z) (T (max (y z) j) z), hT j,
    hT (max (y z) j)]

private theorem norm_slowTerm_add_le (hκ : κ (y z) ∈ Icc (0 : ℝ) 1) (hη : 0 ≤ η)
    (hB : ∀ q, ‖B z q + T j z q.1‖ ≤ η * ‖q‖) {i : ℝ}
    (hT : ‖T i z - T (max (y z) j) z‖ ≤ 2 * η) (q : ℂ × ℂ × ℂ) :
    ‖slowTerm T y κ j B z q + T i z q.1‖ ≤ 3 * η * ‖q‖ := by
  have h1 : slowTerm T y κ j B z q + T i z q.1 =
      κ (y z) • (B z q + T j z q.1) + (T i z - T (max (y z) j) z) q.1 := by
    simp only [slowTerm, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', smul_add]
    ring
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hκ.1]
  have h2 := mul_le_of_le_one_left (norm_nonneg (B z q + T j z q.1)) hκ.2
  have h3 := ((T i z - T (max (y z) j) z).le_of_opNorm_le hT q.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le q) (by positivity))
  linarith [hB q]

end SlowTerm

/-- The height tends to infinity at the punctures. -/
theorem eventually_lt_height [T1Space v.Domain] {H : v.Domain → ℝ}
    (hH : IsHeight v σ (fun p => (σ p : ℤ)) H) {p : v.Domain} (hp : p ∈ v.punctures) (R : ℝ) :
    ∀ᶠ z in 𝓝[≠] p, R < H z := by
  obtain ⟨R', hR'⟩ := exists_endMap (σ p) (hH.eventually_eq p hp)
  filter_upwards [eventually_mem_endStrip p (σ p) (max R R')] with z hz
  obtain ⟨ζ, hζ, rfl⟩ := hz
  obtain ⟨h1, -, h2⟩ := hR' ζ ((le_max_right _ _).trans_lt hζ.1)
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h1
  rw [h2, hn]
  simpa using (le_max_left _ _).trans_lt hζ.1

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y}

/-- **Slow changes of regular equations on the ends.** -/
theorem exists_slow_path {H : v.Domain → ℝ} (hH : IsHeight v σ (fun p => (σ p : ℤ)) H)
    {θ : v.Domain → ℂ} (hθ : Continuous θ) (hθs : tsupport θ ⊆ v.interior) {η b C R₁ : ℝ}
    (hη : 0 < η) (hb : 0 ≤ b) (hC : 0 < C) {m : ℕ} (hm : 0 < m)
    {B : ℕ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    {T : ℝ → v.Domain → ℂ →L[ℝ] ℂ} {S : ℕ → v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hB : ∀ j ≤ m + 1, ContinuousOn (B j) v.interior ∧ ∀ z ∈ v.interior, ‖B j z‖ ≤ b ∧
      ∀ P, ‖B j z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (hBC : ∀ j ≤ m, ∀ t ∈ Icc (0 : ℝ) 1,
      HasTermBound hY θ (fun z => (1 - t) • B j z + t • B (j + 1) z) C)
    (hreg : IsRegularTerm hY θ (B (m + 1)))
    (hS : ∀ i ≤ m, IsSurfacePotential v σ l (T i) (S i) ∧ ∀ p ∈ v.punctures,
      HasCylinderBound (S i p) (4 * η) ∧ ∀ᶠ z in 𝓝[≠] p,
        endTurn v p (σ p) (l p) z • T i z = S i p (endCoordinate v p (σ p) z).im)
    (hT : ContinuousOn (fun x : ℝ × v.Domain => T x.1 x.2) (univ ×ˢ v.interior))
    (hTb : ∀ x, ∀ z ∈ v.interior, ‖T x z‖ ≤ b)
    (hTη : ∀ z ∈ v.interior, R₁ < H z → (∀ x y, ‖T x z - T y z‖ ≤ 2 * η * |x - y|) ∧
      ∀ j ≤ m + 1, ∀ q, ‖B j z q + T j z q.1‖ ≤ η * ‖q‖)
    (h0 : HasEndLoops σ l A fun z => B 0 z + (T 0 z - T m z).comp (.fst ℝ ℂ (ℂ × ℂ)))
    (h1 : HasEndLoops σ l A fun z => -(T m z).comp (.fst ℝ ℂ (ℂ × ℂ)))
    (h2 : HasEndLoops σ l A (B (m + 1))) :
    ∃ c > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ x ≤ 0, φ x = 0) → (∀ᶠ x in atTop, φ x = m) →
      (∀ x, 0 ≤ deriv φ x ∧ deriv φ x ≤ c) → ∃ R₀ : ℝ, ∀ R ≥ R₀,
        ∃ D : ℝ → v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ,
          (∀ z, D 0 z = B 0 z + (T 0 z - T (φ (H z - R)) z).comp (.fst ℝ ℂ (ℂ × ℂ))) ∧
          D 1 = B (m + 1) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ x y, |x - y| < δ → ∀ z ∈ v.interior, ‖D x z - D y z‖ ≤ ε) ∧
          ∀ x, IsBoundedTerm v (D x) ∧ IsRegularTerm hY θ (D x) ∧
            (∀ z ∈ v.interior, ∀ P, ‖D x z (0, P)‖ ≤ 1 / 4 * ‖P‖) ∧ HasEndLoops σ l A (D x) := by
  obtain ⟨c, hc, C', hC', h3⟩ := exists_forall_hasTermBound_of_slow (hY := hY) hH hθs hη m
    (b := 3 * b) (by positivity) hC
  obtain ⟨R₀, hR₀⟩ := h3 (fun i => T i) S hS R₁
  refine ⟨c, hc, fun φ hφ hφ0 hφm hφc => ⟨R₀, fun R hR => ?_⟩⟩
  have hφI (x : ℝ) : φ x ∈ Icc (0 : ℝ) m := by
    have h4 := monotone_of_deriv_nonneg (hφ.differentiable (by simp)) fun x => (hφc x).1
    obtain ⟨X, hX⟩ := eventually_atTop.1 hφm
    exact ⟨(hφ0 _ (min_le_right x 0)).symm.trans_le (h4 (min_le_left x 0)),
      (h4 (le_max_left x X)).trans_eq (hX _ (le_max_right x X))⟩
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  let y (z : v.Domain) : ℝ := φ (H z - R)
  let κ (j : ℕ) (x : ℝ) : ℝ := if j = 0 ∨ j = m + 1 then 1 else 1 - x / m
  let N (j : ℕ) : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ := slowTerm T y (κ j) j (B j)
  have hκ (j : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) m) : κ j x ∈ Icc (0 : ℝ) 1 := by
    by_cases hj : j = 0 ∨ j = m + 1
    · simp [κ, hj]
    · have h4 : κ j x = 1 - x / m := by simp [κ, hj]
      rw [h4]
      have h5 := div_nonneg hx.1 hm'.le
      have h6 := (div_le_one hm').2 hx.2
      constructor <;> linarith
  have hκ0 (j : ℕ) : κ j 0 = 1 := by simp [κ]
  have hκc (j : ℕ) : Continuous (κ j) := by
    by_cases hj : j = 0 ∨ j = m + 1
    · have h4 : κ j = fun _ => 1 := by simp [κ, hj]
      rw [h4]
      exact continuous_const
    · have h4 : κ j = fun x : ℝ => 1 - x / m := by simp [κ, hj]
      rw [h4]
      fun_prop
  have hyc : ContinuousOn y v.interior :=
    hφ.continuous.comp_continuousOn (hH.contMDiffOn.continuousOn.sub continuousOn_const)
  have hNb (j : ℕ) (hj : j ≤ m + 1) (z : v.Domain) (hz : z ∈ v.interior) : ‖N j z‖ ≤ 3 * b :=
    norm_slowTerm_le (hκ j (hφI _)) ((hB j hj).2 z hz).1 fun x => hTb x z hz
  have hN (j : ℕ) (hj : j ≤ m + 1) : IsBoundedTerm v (N j) := by
    refine ⟨?_, 3 * b, hNb j hj⟩
    have h4 : ContinuousOn (fun z => κ j (y z)) v.interior := (hκc j).comp_continuousOn hyc
    have h5 : ContinuousOn (fun z => T j z) v.interior :=
      hT.comp (f := fun z => ((j : ℝ), z)) (by fun_prop) fun z hz => ⟨trivial, hz⟩
    have h6 : ContinuousOn (fun z => T (max (y z) j) z) v.interior :=
      hT.comp (f := fun z => (max (y z) (j : ℝ), z)) (by fun_prop) fun z hz => ⟨trivial, hz⟩
    exact (h4.smul (hB j hj).1).add (((h4.smul h5).sub h6).clm_comp continuousOn_const)
  have hseg (j : ℕ) (hj : j < m + 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasTermBound hY θ (fun z => (1 - t) • N j z + t • N (j + 1) z) C' := by
    have hj' : j ≤ m + 1 := hj.le
    refine hR₀ R hR φ hφ hφI (fun x => abs_le.2 ⟨by linarith [(hφc x).1], (hφc x).2⟩)
      (fun z => (1 - t) • B j z + t • B (j + 1) z) _ (hBC j (by omega) t ht)
      ((hN j hj').segment (hN (j + 1) hj) t).continuousOn (fun z hz => ?_) (fun z hz hzR => ?_)
      fun i hi => ⟨max i j, by omega, fun z hz hzR hzi q => ?_⟩
    · exact norm_segment_le (hNb j hj' z hz) (hNb (j + 1) hj z hz) ht
    · have h4 : y z = 0 := hφ0 _ (by linarith)
      simp only [N]
      rw [slowTerm_eq h4 (hκ0 j) j.cast_nonneg, slowTerm_eq h4 (hκ0 _) (j + 1).cast_nonneg]
    · obtain ⟨h4, h5⟩ := hTη z hz hzR
      have h6 (k : ℕ) (hk : k ≤ m + 1) (hjk : |(j : ℝ) - k| ≤ 1) :
          ‖N k z q + T (max i j : ℕ) z q.1‖ ≤ 3 * η * ‖q‖ := by
        refine norm_slowTerm_add_le (hκ k (hφI _)) hη.le (h5 k hk) ((h4 _ _).trans
          (mul_le_of_le_one_right (by positivity) ?_)) q
        rw [Nat.cast_max]
        exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rwa [abs_sub_comm]) hjk)
      have h7 : ((1 - t) • N j z + t • N (j + 1) z) q + T (max i j : ℕ) z q.1 =
          (1 - t) • (N j z q + T (max i j : ℕ) z q.1) +
            t • (N (j + 1) z q + T (max i j : ℕ) z q.1) := by
        simp only [add_apply, smul_apply]
        module
      rw [h7]
      exact norm_segment_le (h6 j hj' (by simp)) (h6 (j + 1) hj (by simp)) ht
  have hN0 (z : v.Domain) : N 0 z = B 0 z + (T 0 z - T (y z) z).comp (.fst ℝ ℂ (ℂ × ℂ)) := by
    simp only [N, slowTerm]
    simp [κ, max_eq_left (hφI _).1, y]
  have hN1 : N (m + 1) = B (m + 1) := by
    funext z
    have h4 : y z ≤ (m + 1 : ℕ) := (hφI _).2.trans (by simp)
    simp only [N, slowTerm]
    rw [max_eq_right h4]
    simp [κ]
  obtain ⟨D, hD0, hD1, hD, hD'⟩ := exists_regular_polygon (hY := hY) hθ hθs m.succ_pos hN hC'
    hseg (by rwa [hN1])
  refine ⟨D, fun z => by rw [hD0, hN0], by rw [hD1, hN1], hD, fun x => ?_⟩
  have hNE (j : ℕ) (hj : j ≤ m + 1) : HasEndLoops σ l A (N j) := by
    obtain ⟨X, hX⟩ := eventually_atTop.1 hφm
    have h4 (p : v.Domain) (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, y z = m :=
      (eventually_lt_height hH hp (R + X)).mono fun z hz => hX _ (by linarith)
    obtain rfl | hj0 := eq_or_ne j 0
    · exact h0.congr fun p hp => (h4 p hp).mono fun z hz => by rw [hN0, hz]
    obtain rfl | hj1 := eq_or_ne j (m + 1)
    · rwa [hN1]
    · refine h1.congr fun p hp => (h4 p hp).mono fun z hz => ?_
      have h5 : (j : ℝ) ≤ m := Nat.cast_le.2 (by omega)
      have h6 : κ j m = 0 := by simp [κ, hj0, hj1, hm'.ne']
      refine ContinuousLinearMap.ext fun q => ?_
      simp only [N, slowTerm]
      rw [hz, max_eq_left h5, h6]
      simp
  obtain ⟨h4, j, hj, t, ht, h5⟩ := hD' x
  refine ⟨h5 ▸ (hN j hj.le).segment (hN (j + 1) hj) t, h4, fun z hz P => ?_,
    h5 ▸ (hNE j hj.le).segment (hNE (j + 1) hj) ht⟩
  have h6 (k : ℕ) (hk : k ≤ m + 1) : ‖N k z (0, P)‖ ≤ 1 / 4 * ‖P‖ :=
    norm_slowTerm_apply_le (hκ k (hφI _)) ((hB k hk).2 z hz).2 P
  rw [h5]
  exact norm_segment_le (h6 j hj.le) (h6 (j + 1) hj) ht

end EmbeddedContact
