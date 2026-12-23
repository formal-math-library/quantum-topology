/-
Lollipop combs of Temperley–Lieb forks with coefficients in a subring.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.IntegralPaths

/-!
# Lollipop combs of forks

The two bundles of a petal of colour `a t` are joined by a fork to a stick of colour `s t`, and the
sticks are joined in turn to a path of colours `p`.  Over a subring that holds the loop value and
the quantum integers below the order with their inverses these combs are integral, two of them
pair to zero unless their sticks and paths agree, and a comb pairs with itself to a unit.

## Main definitions

* `Canon.StrandShift.lollipopForkPath`, `Canon.StrandShift.lollipopMergePath`

## Main results

* `Canon.TL.lollipopForkPath_mem_stableIntegralHoms`,
  `Canon.TL.lollipopMergePath_mem_stableIntegralHoms`
* `Canon.TL.exists_lollipopMergePath_mul_forkPath`
* `Canon.TL.stableOf_petalIdem_mul_lollipopForkPath`
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize)

namespace Canon.StrandShift

variable {K : Type*} [Field K] {δ : K} {R : Type*} [Ring R] [Algebra K R] (S : StrandShift δ R)

/-- The pairs of bundles of colours `a` forked to sticks of colours `s`, these joined by forks
along the colours `p`. -/
def lollipopForkPath (q : Kˣ) (a s p : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | t + 1 => lollipopForkPath q a s p t * S.sh (p t) (S.forkOf q (a t) (a t) (s t)) *
      S.forkOf q (p t) (s t) (p (t + 1))

/-- The pairs of bundles of colours `a` merged to sticks of colours `s`, these joined by merges
along the colours `p`. -/
def lollipopMergePath (q : Kˣ) (a s p : ℕ → ℕ) : ℕ → R
  | 0 => 1
  | t + 1 => S.mergeOf q (p t) (s t) (p (t + 1)) *
      (S.sh (p t) (S.mergeOf q (a t) (a t) (s t)) * lollipopMergePath q a s p t)

end Canon.StrandShift

namespace Canon.TL

variable {K : Type*} [Field K] {R : Subring K} {δ : K} {q : Kˣ} {r k : ℕ}

/-- An element of the stable tangles of morphisms from `n` to `m` points commutes with what is
shifted past its points. -/
theorem sh_mul_of_mem_stableHoms {n m : ℕ} {x : StableTangle δ} (hx : x ∈ stableHoms δ n m)
    {c d : ℕ} (f : TLCat.of δ c ⟶ TLCat.of δ d) :
    (stableStrands δ).sh m (stableOf f) * x = x * (stableStrands δ).sh n (stableOf f) := by
  obtain ⟨g, rfl⟩ := hx
  have h : ∀ {i j : ℕ} (u : TLCat.of δ i ⟶ TLCat.of δ j) (l : ℕ),
      stableOf u = stableOf (padRight l rfl rfl u) := fun u l => (stableOf_padRight rfl rfl u).symm
  rw [sh_stableOf, sh_stableOf]
  conv_lhs => rw [h g c, stableOf_mul]
  conv_rhs => rw [h g d, stableOf_mul]
  simp only [padRight_apply, castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]

/-- A stable tangle of morphisms from `n` to `m` strands turns a shift by `n` into one by `m`. -/
theorem isHom_of_mem_stableHoms {n m : ℕ} {x : StableTangle δ} (hx : x ∈ stableHoms δ n m) :
    (stableStrands δ).IsHom n m x := fun y => by
  induction y using stable_induction with
  | of c d f => exact (sh_mul_of_mem_stableHoms hx f).symm
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, mul_add, add_mul, hy, hz]

section Vertex

variable (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) (hδ : δ = -qInt q 2)
  (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) (hkr : k + 2 ≤ r)
include hR hδ hq hkr

/-- A fork followed by a merge of the same two colours is a multiple of the idempotent of the
third colour: zero when the third colours differ, a unit of the subring when they agree. -/
theorem exists_mergeOf_mul_forkOf {a b c c' : ℕ} (h : truncatedCG k a b c = 1)
    (h' : truncatedCG k a b c' = 1) :
    ∃ u : K, (stableStrands δ).mergeOf q a b c' * (stableStrands δ).forkOf q a b c =
        u • (stableStrands δ).projection q c ∧
      (c' ≠ c → u = 0) ∧ (c' = c → u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R) := by
  obtain ⟨x, y, z, ha, hb, hd, hl⟩ := exists_vertex h
  obtain ⟨x', y', z', ha', hb', hd', hl'⟩ := exists_vertex h'
  rw [StrandShift.mergeOf_eq q _ ha' hb' hd', StrandShift.forkOf_eq q _ ha hb hd]
  by_cases hcc : c' = c
  · obtain ⟨rfl, rfl, rfl⟩ : x' = x ∧ y' = y ∧ z' = z := by omega
    set f := qFactorial q with hfdef
    have hf : ∀ {d}, d < k + 2 → f d ≠ 0 := fun h =>
      RobertsDouble.qFactorial_ne_zero_of_lt q hq h
    have hfR : ∀ {d}, d < k + 2 → f d ∈ R ∧ (f d)⁻¹ ∈ R := fun {d} h =>
      qFactorial_mem hR (d := d) (by omega)
    refine ⟨(-1) ^ y' * (f x' * f y' * f z' * f (x' + y' + z' + 1)) /
      (f (x' + y') * f (y' + z') * f (x' + z' + 1)), ?_, fun hne => absurd hcc hne,
      fun _ => ⟨?_, ?_, ?_⟩⟩
    · rw [(stableStrands δ).merge_mul_fork hδ hq (by omega) (by omega) (by omega), hd]
    · exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega)))
          (hf (by omega))))
        (mul_ne_zero (mul_ne_zero (hf (by omega)) (hf (by omega))) (hf (by omega)))
    · rw [div_eq_mul_inv, mul_inv, mul_inv]
      exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem R)) _) (mul_mem (mul_mem
        (mul_mem (hfR (by omega)).1 (hfR (by omega)).1) (hfR (by omega)).1) (hfR (by omega)).1))
        (mul_mem (mul_mem (hfR (by omega)).2 (hfR (by omega)).2) (hfR (by omega)).2)
    · rw [inv_div, div_eq_mul_inv, mul_inv, mul_inv, mul_inv, mul_inv]
      refine mul_mem (mul_mem (mul_mem (hfR (by omega)).1 (hfR (by omega)).1)
        (hfR (by omega)).1) (mul_mem ?_ (mul_mem (mul_mem (mul_mem (hfR (by omega)).2
          (hfR (by omega)).2) (hfR (by omega)).2) (hfR (by omega)).2))
      rw [← inv_pow, show (-1 : K)⁻¹ = -1 by norm_num]
      exact pow_mem (neg_mem (one_mem R)) _
  refine ⟨0, ?_, fun _ => rfl, fun e => absurd e hcc⟩
  obtain ⟨f, hf⟩ := mul_mem_stableHoms (merge_mem_stableHoms (δ := δ) (q := q) hδ ha' hb' hd')
    (fork_mem_stableHoms (δ := δ) (q := q) hδ ha hb hd)
  have hX : (stableStrands δ).merge q x' y' z' * (stableStrands δ).fork q x y z =
      (stableStrands δ).projection q c' * stableOf f * (stableStrands δ).projection q c := by
    rw [hf, StrandShift.merge_eq q _ ha' hb' hd', StrandShift.fork_eq q _ ha hb hd]
    simp only [mul_assoc]
    rw [(stableStrands δ).projection_mul_self hδ hq (by omega)]
    simp only [← mul_assoc]
    rw [(stableStrands δ).projection_mul_self hδ hq (by omega)]
  have hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0 := by
    intro j _ hj
    rw [show δ = -((q : K) + ((q⁻¹ : Kˣ) : K)) by
      rw [hδ]; simp [qInt, qNat, Finset.sum_range_succ], chebyshevS_eval_neg_eq_qInt]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (hq (j + 1) (by omega) (by omega))
  rw [zero_smul, hX, projection_stableStrands q hδ, projection_stableStrands q hδ, stableOf_mul,
    stableOf_mul, jonesWenzl_comp_comp_eq_zero hu (by omega) (by omega) (Ne.symm hcc) f, map_zero]

end Vertex

variable {a s s' p p' : ℕ → ℕ} {N : ℕ}

section Integral

variable (hδR : δ ∈ R) (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) (hk : k < r)
  (hp0 : p 0 = 0) (hs : ∀ t < N, truncatedCG k (a t) (a t) (s t) = 1)
  (hp : ∀ t < N, truncatedCG k (p t) (s t) (p (t + 1)) = 1)
include hδR hR hk hp0 hs hp

/-- A lollipop comb of forks is integral. -/
theorem lollipopForkPath_mem_stableIntegralHoms :
    (stableStrands δ).lollipopForkPath q a s p N ∈
      stableIntegralHoms R δ (p N) (∑ t ∈ range N, (a t + a t)) := by
  induction N with
  | zero => rw [hp0]; exact one_mem_stableIntegralHoms 0
  | succ N ih =>
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (hp N (by omega))
    obtain ⟨x', y', z', ha', hb', hc', hl'⟩ := exists_vertex (hs N (by omega))
    rw [StrandShift.lollipopForkPath, StrandShift.forkOf_eq q _ ha hb hc,
      StrandShift.forkOf_eq q _ ha' hb' hc']
    refine mul_mem_stableIntegralHoms hδR (m := p N + s N) (mul_mem_stableIntegralHoms hδR
      (pad_mem_stableIntegralHoms (k := a N + a N) rfl (sum_range_succ _ N).symm
        (ih (fun t ht => hs t (by omega)) fun t ht => hp t (by omega)))
      (sh_mem_stableIntegralHoms (p N) ?_)) ?_
    · exact fork_mem_stableIntegralHoms hδR hR ha' hb' hc' (by omega) (by omega) (by omega)
    · exact fork_mem_stableIntegralHoms hδR hR ha hb hc (by omega) (by omega) (by omega)

/-- A lollipop comb of merges is integral. -/
theorem lollipopMergePath_mem_stableIntegralHoms :
    (stableStrands δ).lollipopMergePath q a s p N ∈
      stableIntegralHoms R δ (∑ t ∈ range N, (a t + a t)) (p N) := by
  induction N with
  | zero => rw [hp0]; exact one_mem_stableIntegralHoms 0
  | succ N ih =>
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (hp N (by omega))
    obtain ⟨x', y', z', ha', hb', hc', hl'⟩ := exists_vertex (hs N (by omega))
    rw [StrandShift.lollipopMergePath, StrandShift.mergeOf_eq q _ ha hb hc,
      StrandShift.mergeOf_eq q _ ha' hb' hc']
    refine mul_mem_stableIntegralHoms hδR (m := p N + s N) ?_ (mul_mem_stableIntegralHoms hδR
      (sh_mem_stableIntegralHoms (p N) ?_)
      (pad_mem_stableIntegralHoms (k := a N + a N) (sum_range_succ _ N).symm rfl
        (ih (fun t ht => hs t (by omega)) fun t ht => hp t (by omega))))
    · exact merge_mem_stableIntegralHoms hδR hR ha hb hc (by omega) (by omega) (by omega)
    · exact merge_mem_stableIntegralHoms hδR hR ha' hb' hc' (by omega) (by omega) (by omega)

end Integral

/-- A lollipop comb of forks goes from its last colour to its bundles. -/
theorem lollipopForkPath_mem_stableHoms (hδ : δ = -qInt q 2) (hp0 : p 0 = 0)
    (hs : ∀ t < N, truncatedCG k (a t) (a t) (s t) = 1)
    (hp : ∀ t < N, truncatedCG k (p t) (s t) (p (t + 1)) = 1) :
    (stableStrands δ).lollipopForkPath q a s p N ∈
      stableHoms δ (p N) (∑ t ∈ range N, (a t + a t)) := by
  induction N with
  | zero =>
    rw [hp0]
    exact ⟨𝟙 _, stableOf_id 0⟩
  | succ N ih =>
    exact mul_mem_stableHoms (mul_mem_stableHoms
      (pad_mem_stableHoms (k := a N + a N) rfl (sum_range_succ _ N).symm
        (ih (fun t ht => hs t (by omega)) fun t ht => hp t (by omega)))
      (sh_mem_stableHoms (p N) (forkOf_mem_stableHoms hδ (hs N (by omega)))))
      (forkOf_mem_stableHoms hδ (hp N (by omega)))

section Pairing

variable (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) (hδ : δ = -qInt q 2)
  (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) (hkr : k + 2 ≤ r)
  (hp0 : p 0 = 0) (hp0' : p' 0 = 0)
  (hs : ∀ t < N, truncatedCG k (a t) (a t) (s t) = 1)
  (hs' : ∀ t < N, truncatedCG k (a t) (a t) (s' t) = 1)
  (hp : ∀ t < N, truncatedCG k (p t) (s t) (p (t + 1)) = 1)
  (hp' : ∀ t < N, truncatedCG k (p' t) (s' t) (p' (t + 1)) = 1)
include hR hδ hq hkr hp0 hp0' hs hs' hp hp'

/-- Combs on the same bundles pair to zero unless sticks and path agree, and then to a unit of
the subring times the idempotent of the last colour. -/
theorem exists_lollipopMergePath_mul_forkPath :
    ∃ u : K, (stableStrands δ).lollipopMergePath q a s' p' N *
        (stableStrands δ).lollipopForkPath q a s p N = u • (stableStrands δ).projection q (p N) ∧
      (¬((∀ t < N, s' t = s t) ∧ ∀ t ≤ N, p' t = p t) → u = 0) ∧
      ((∀ t < N, s' t = s t) ∧ (∀ t ≤ N, p' t = p t) → u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R) := by
  induction N with
  | zero =>
    refine ⟨1, ?_, fun h => (h ⟨fun t ht => absurd ht t.not_lt_zero, fun t ht => ?_⟩).elim,
      fun _ => ⟨one_ne_zero, one_mem _, by simp [one_mem]⟩⟩
    · rw [hp0, StrandShift.projection_zero]
      simp [StrandShift.lollipopMergePath, StrandShift.lollipopForkPath]
    · rw [Nat.le_zero.1 ht, hp0, hp0']
  | succ N ih =>
    obtain ⟨u, hu, hu0, hu1⟩ := ih (fun t ht => hs t (by omega)) (fun t ht => hs' t (by omega))
      (fun t ht => hp t (by omega)) fun t ht => hp' t (by omega)
    have hstep : (stableStrands δ).lollipopMergePath q a s' p' (N + 1) *
        (stableStrands δ).lollipopForkPath q a s p (N + 1) =
        u • ((stableStrands δ).mergeOf q (p' N) (s' N) (p' (N + 1)) *
          ((stableStrands δ).sh (p' N) ((stableStrands δ).mergeOf q (a N) (a N) (s' N)) *
            ((stableStrands δ).projection q (p N) *
              ((stableStrands δ).sh (p N) ((stableStrands δ).forkOf q (a N) (a N) (s N)) *
                (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)))))) := by
      simp only [StrandShift.lollipopMergePath, StrandShift.lollipopForkPath, mul_assoc]
      rw [← mul_assoc ((stableStrands δ).lollipopMergePath q a s' p' N), hu, smul_mul_assoc,
        mul_smul_comm, mul_smul_comm]
    by_cases hold : (∀ t < N, s' t = s t) ∧ ∀ t ≤ N, p' t = p t
    swap
    · refine ⟨0, ?_, fun _ => rfl, fun e => (hold ⟨fun t ht => e.1 t (by omega),
        fun t ht => e.2 t (by omega)⟩).elim⟩
      rw [hstep, hu0 hold, zero_smul, zero_smul]
    have hpN : p' N = p N := hold.2 N le_rfl
    obtain ⟨v, hv, hv0, hv1⟩ := exists_mergeOf_mul_forkOf hR hδ hq hkr (hs N (by omega))
      (hs' N (by omega))
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (hp N (by omega))
    have hfix₁ : (stableStrands δ).projection q (p N) *
        (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)) =
          (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)) := by
      rw [StrandShift.forkOf_eq q _ ha hb hc]
      exact (stableStrands δ).projection_mul_fork hδ hq ha (by omega)
    have hfix₂ : (stableStrands δ).sh (p N) ((stableStrands δ).projection q (s N)) *
        (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)) =
          (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)) := by
      rw [StrandShift.forkOf_eq q _ ha hb hc]
      exact (stableStrands δ).sh_projection_mul_fork hδ hq ha hb (by omega)
    have hmid : (stableStrands δ).sh (p N) ((stableStrands δ).mergeOf q (a N) (a N) (s' N)) *
        ((stableStrands δ).projection q (p N) *
          ((stableStrands δ).sh (p N) ((stableStrands δ).forkOf q (a N) (a N) (s N)) *
            (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)))) =
          v • (stableStrands δ).forkOf q (p N) (s N) (p (N + 1)) := by
      rw [← mul_assoc ((stableStrands δ).projection q (p N)),
        (stableStrands δ).projection_comm q _ le_rfl, mul_assoc, hfix₁, ← mul_assoc, ← map_mul,
        hv, map_smul, smul_mul_assoc, hfix₂]
    rw [hpN, hmid, mul_smul_comm, smul_smul] at hstep
    by_cases hsN : s' N = s N
    swap
    · refine ⟨0, ?_, fun _ => rfl, fun e => (hsN (e.1 N (by omega))).elim⟩
      rw [hstep, hv0 hsN, mul_zero, zero_smul, zero_smul]
    obtain ⟨w, hw, hw0, hw1⟩ := exists_mergeOf_mul_forkOf hR hδ hq hkr (hp N (by omega))
      (by rw [← hpN, ← hsN]; exact hp' N (by omega) : truncatedCG k (p N) (s N) (p' (N + 1)) = 1)
    rw [hsN, hw, smul_smul] at hstep
    refine ⟨u * v * w, hstep, fun hne => ?_, fun e => ?_⟩
    · rw [hw0 fun e => hne ⟨fun t ht => (Nat.lt_succ_iff_lt_or_eq.1 ht).elim (hold.1 t)
        (by rintro rfl; exact hsN), fun t ht => (Nat.le_succ_iff.1 ht).elim (hold.2 t)
        (by rintro rfl; exact e)⟩, mul_zero]
    · obtain ⟨u0, uR, uR'⟩ := hu1 hold
      obtain ⟨v0, vR, vR'⟩ := hv1 hsN
      obtain ⟨w0, wR, wR'⟩ := hw1 (e.2 (N + 1) le_rfl)
      exact ⟨mul_ne_zero (mul_ne_zero u0 v0) w0, mul_mem (mul_mem uR vR) wR, by
        rw [mul_inv, mul_inv]; exact mul_mem (mul_mem uR' vR') wR'⟩

end Pairing

/-- The idempotent of a row of petals fixes a lollipop comb on it. -/
theorem stableOf_petalIdem_mul_lollipopForkPath (hδ : δ = -qInt q 2)
    (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0) {g : ℕ} (b : Fin g → ℕ)
    (hab : ∀ j : Fin g, a j = b j) (hp0 : p 0 = 0)
    (hs : ∀ t < g, truncatedCG k (a t) (a t) (s t) = 1)
    (hp : ∀ t < g, truncatedCG k (p t) (s t) (p (t + 1)) = 1) :
    stableOf (petalIdem δ b) * (stableStrands δ).lollipopForkPath q a s p g =
      (stableStrands δ).lollipopForkPath q a s p g := by
  have key : ∀ T ≤ g, ∀ t < T,
      (stableStrands δ).sh (∑ i ∈ range t, (a i + a i)) ((stableStrands δ).projection q (a t)) *
          (stableStrands δ).lollipopForkPath q a s p T =
            (stableStrands δ).lollipopForkPath q a s p T ∧
        (stableStrands δ).sh (∑ i ∈ range t, (a i + a i) + a t)
            ((stableStrands δ).projection q (a t)) *
          (stableStrands δ).lollipopForkPath q a s p T =
            (stableStrands δ).lollipopForkPath q a s p T := by
    intro T hT
    induction T with
    | zero => intro t ht; omega
    | succ T ih =>
      intro t ht
      rw [StrandShift.lollipopForkPath]
      rcases Nat.lt_or_ge t T with h | h
      · obtain ⟨h₁, h₂⟩ := ih (by omega) t h
        simp only [← mul_assoc, h₁, h₂, and_self]
      · obtain rfl : t = T := by omega
        obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (hs t (by omega))
        have hF := lollipopForkPath_mem_stableHoms (δ := δ) (q := q) (a := a) hδ hp0
          (fun i hi => hs i (by omega)) (N := t) fun i hi => hp i (by omega)
        have hcomm : ∀ i, (stableStrands δ).sh (∑ j ∈ range t, (a j + a j) + i)
            ((stableStrands δ).projection q (a t)) *
              (stableStrands δ).lollipopForkPath q a s p t =
            (stableStrands δ).lollipopForkPath q a s p t * (stableStrands δ).sh (p t)
              ((stableStrands δ).sh i ((stableStrands δ).projection q (a t))) := fun i => by
          rw [← (stableStrands δ).sh_sh rfl, projection_stableStrands q hδ, sh_stableOf]
          exact sh_mul_of_mem_stableHoms hF _
        refine ⟨?_, ?_⟩
        · have h0 := hcomm 0
          rw [add_zero, StrandShift.sh_zero] at h0
          rw [← mul_assoc, ← mul_assoc, h0,
            mul_assoc ((stableStrands δ).lollipopForkPath q a s p t), ← map_mul,
            StrandShift.forkOf_eq q _ ha hb hc,
            (stableStrands δ).projection_mul_fork hδ hq ha (by omega)]
        · rw [← mul_assoc, ← mul_assoc, hcomm,
            mul_assoc ((stableStrands δ).lollipopForkPath q a s p t), ← map_mul,
            StrandShift.forkOf_eq q _ ha hb hc,
            (stableStrands δ).sh_projection_mul_fork hδ hq ha hb (by omega)]
  refine stableOf_petalIdem_mul (b := fun t => a (t / 2)) hδ b
    (fun j => ⟨by rw [show 2 * (j : ℕ) / 2 = j by omega]; exact hab j,
      by rw [show (2 * (j : ℕ) + 1) / 2 = j by omega]; exact hab j⟩) _ fun t ht => ?_
  have hsum : ∀ i, ∑ l ∈ range (2 * i), a (l / 2) = ∑ l ∈ range i, (a l + a l) := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, sum_range_succ, sum_range_succ,
        sum_range_succ _ i, ih, show (2 * i + 1) / 2 = i by omega, show 2 * i / 2 = i by omega,
        add_assoc]
  obtain ⟨h₁, h₂⟩ := key g le_rfl (t / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one t with h | h
  · rw [show range t = range (2 * (t / 2)) by rw [show 2 * (t / 2) = t by omega], hsum]
    exact h₁
  · rw [show range t = range (2 * (t / 2) + 1) by rw [show 2 * (t / 2) + 1 = t by omega],
      sum_range_succ, hsum, show 2 * (t / 2) / 2 = t / 2 by omega]
    exact h₂

end Canon.TL

end
