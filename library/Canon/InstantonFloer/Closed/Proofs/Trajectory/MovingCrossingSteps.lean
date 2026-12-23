/-
One order more for a path of fields that moves by the Hessians of a path of frames across a time.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameVariation
import Canon.InstantonFloer.Closed.Proofs.Cylinder.FrameContinuity
import Canon.InstantonFloer.Closed.Proofs.Trajectory.CrossingOrders
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.CrossingRelativeGlue

/-!
# One order more along moving frames

Near a time the Hessians of a path of frames differ little, in every order, from that of the frame
of the time.  So a path of fields with velocity `w`, glued across the time by isometries that are
bounded in the order `n`, is square integrable one order more on both sides, as soon as the
difference of `w` and the moving Hessian, carried through the gluing, is dominated in the order `n`.
In the first order that difference may also carry a term of the path itself with a square
integrable coefficient.

## Main definitions

* `FarTopology.InstantonClosed.IsFieldPath`: paths of fields with a velocity.
* `FarTopology.InstantonClosed.HasOrderAcross`: square integrability in an order up to a time.
* `FarTopology.InstantonClosed.movingForce`, `IsForceBounded`: the difference and its domination.

## Main results

* `FarTopology.InstantonClosed.IsFieldPath.hasOrderAcross_succ`: one order more.
* `FarTopology.InstantonClosed.isForceBounded_of_order`, `isForceBounded_one`: the domination.
-/

open Set Module MeasureTheory Filter InstantonFloer.Closed UniformSpace
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}

/-- A bounded path of fields with a continuous velocity and continuous powers of the Hessian, on
an interval without a time. -/
structure IsFieldPath (u w : ℝ → PairFields f) (a b t₀ : ℝ) : Prop where
  /-- The powers are continuous. -/
  continuousOn_pow : ∀ j : ℕ, ContinuousOn (fun t => ((zeroHessian f) ^ j) (u t)) (Ioo a b \ {t₀})
  /-- So is the velocity. -/
  continuousOn_deriv : ContinuousOn w (Ioo a b \ {t₀})
  /-- It is the derivative. -/
  hasDerivAt : ∀ t ∈ Ioo a b \ {t₀}, HasDerivAt u (w t) t
  /-- The path is bounded in square mean. -/
  exists_bound : ∃ R, ∀ t ∈ Ioo a b \ {t₀}, ‖u t‖ ≤ R

/-- The path is square integrable in the order `n` up to the time, inside the interval. -/
def HasOrderAcross (u : ℝ → PairFields f) (a b t₀ : ℝ) (n : ℕ) : Prop :=
  ∀ a' b', a < a' → a' < t₀ → t₀ < b' → b' < b → ∃ C, ∀ s t, s ≤ t →
    Icc s t ⊆ Ioo a' b' \ {t₀} → ∫ x in s..t, powerSum (zeroHessian f) n (u x) ^ 2 ≤ C

variable {ι : Type*} (bas : HilbertBasis ι ℝ (Completion (PairFields f))) (ek : ι → PairFields f)
  (lam : ι → ℝ) (F : ℝ → OrientedFrame o)

/-- The glued velocity less the glued moving Hessian, in a coefficient. -/
def movingForce (G : PairFields f →L[ℝ] Completion (PairFields f)) (u w : ℝ → PairFields f)
    (k : ι) (t : ℝ) : ℝ :=
  ⟪bas k, G (w t)⟫ - ⟪(Cylinder.frameHessian f (F t) (ek k) : Completion (PairFields f)), G (u t)⟫

/-- The difference is dominated in the order `n`, after smoothing, by that order of the path, and
in the first order also by a mixed term and a small multiple of the next order. -/
def IsForceBounded (G : PairFields f →L[ℝ] Completion (PairFields f)) (u w : ℝ → PairFields f)
    (a b t₀ : ℝ) (n : ℕ) : Prop :=
  ∀ a' b', a < a' → a' < t₀ → t₀ < b' → b' < b → ∃ C, 0 ≤ C ∧
    ∀ ε, 0 < ε → ε ≤ 1 → ∀ t ∈ Ioo a' b' \ {t₀}, ∀ N Z : ℝ,
      (∀ S : Finset ι, ∑ k ∈ S, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ *
        (lam k ^ n * ⟪bas k, G (u t)⟫)) ^ 2 ≤ N) →
      (∀ S : Finset ι, ∑ k ∈ S, (lam k * ((1 + ε ^ 2 * lam k ^ 2)⁻¹ *
        (lam k ^ n * ⟪bas k, G (u t)⟫))) ^ 2 ≤ Z) →
      ∀ S : Finset ι, ∑ k ∈ S, ((1 + ε ^ 2 * lam k ^ 2)⁻¹ *
          (lam k ^ n * movingForce bas ek F G u w k t)) ^ 2 ≤
        C * (1 + powerSum (zeroHessian f) n (u t) ^ 2) +
          (if n = 1 then C * (1 + powerSum (zeroHessian f) n (u t)) else 0) *
            (1 + Real.sqrt N) * Real.sqrt Z + C * ε ^ 2 * Z

/-- The orders below one are dominated by it and the order zero. -/
theorem sum_pow_mul_sq_le {κ : Type*} (lam c : κ → ℝ) {i n : ℕ} (hi : i ≤ n) (S : Finset κ) :
    ∑ k ∈ S, (lam k ^ i * c k) ^ 2 ≤ ∑ k ∈ S, c k ^ 2 + ∑ k ∈ S, (lam k ^ n * c k) ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_pow, mul_pow]
  refine (mul_le_mul_of_nonneg_right (?_ : (lam k ^ i) ^ 2 ≤ 1 + (lam k ^ n) ^ 2)
    (sq_nonneg _)).trans_eq (by ring)
  rw [← pow_mul', ← pow_mul', pow_mul, pow_mul]
  rcases le_total (lam k ^ 2) 1 with h | h
  · exact (pow_le_one₀ (sq_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
  · exact (pow_le_pow_right₀ h hi).trans (le_add_of_nonneg_left zero_le_one)

/-- A larger constant dominates as well. -/
theorem force_bound_mono {n : ℕ} {C D p q ε Z : ℝ} (hCD : C ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hZ : 0 ≤ Z) :
    C * (1 + p ^ 2) + (if n = 1 then C * (1 + p) else 0) * (1 + q) * Real.sqrt Z + C * ε ^ 2 * Z ≤
      D * (1 + p ^ 2) + (if n = 1 then D * (1 + p) else 0) * (1 + q) * Real.sqrt Z +
        D * ε ^ 2 * Z := by
  gcongr
  split_ifs
  · gcongr
  · exact le_rfl

variable {bas ek lam F} {u w : ℝ → PairFields f} {a b t₀ : ℝ}
  {G : PairFields f →L[ℝ] Completion (PairFields f)}

/-- A difference dominated in an order is dominated after smoothing. -/
theorem isForceBounded_of_order {n : ℕ}
    (h : ∀ a' b', a < a' → a' < t₀ → t₀ < b' → b' < b → ∃ C, ∀ t ∈ Ioo a' b' \ {t₀},
      ∀ S : Finset ι, ∑ k ∈ S, (lam k ^ n * movingForce bas ek F G u w k t) ^ 2 ≤
        C * (1 + powerSum (zeroHessian f) n (u t) ^ 2)) :
    IsForceBounded bas ek lam F G u w a b t₀ n := fun a' b' ha hat htb hb => by
  obtain ⟨C, hC⟩ := h a' b' ha hat htb hb
  refine ⟨|C|, abs_nonneg C, fun ε h0 h1 t ht N Z _ hZ S => ?_⟩
  refine ((Finset.sum_le_sum fun k _ => ?_).trans (hC t ht S)).trans ?_
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (smoothingWeight_bounds h0 h1 _).1.le (smoothingWeight_bounds h0 h1 _).2.1)
  · have hp := powerSum_nonneg (zeroHessian f) n (u t)
    refine le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ?_) ?_
    · refine mul_nonneg (mul_nonneg ?_ (by positivity)) (Real.sqrt_nonneg _)
      split_ifs <;> positivity
    · exact mul_nonneg (by positivity) ((by simp : (0 : ℝ) ≤ _).trans (hZ ∅))

variable (hek : ∀ k, (ek k : Completion (PairFields f)) = bas k)
  (heig : ∀ k, zeroHessian f (ek k) = lam k • ek k)

include hek heig

/-- **The first order**: the difference is a dominated field and the image of the glued path by a
map of the completion of mixed growth. -/
theorem isForceBounded_one [T2Space M] (hiso : ∀ z, ‖G z‖ = ‖z‖)
    (hp : IsFieldPath u w a b t₀)
    (h : ∀ a' b', a < a' → a' < t₀ → t₀ < b' → b' < b → ∃ C, 0 ≤ C ∧ ∀ t ∈ Ioo a' b' \ {t₀},
      ∃ (y : Completion (PairFields f))
        (Q : Completion (PairFields f) →L[ℝ] Completion (PairFields f)),
        (∀ k, movingForce bas ek F G u w k t = ⟪bas k, y⟫ + ⟪bas k, Q (G (u t))⟫) ∧
        (∀ S : Finset ι, ∑ k ∈ S, (lam k * ⟪bas k, y⟫) ^ 2 ≤
          C * (1 + powerSum (zeroHessian f) 1 (u t) ^ 2)) ∧
        (∀ x, ‖Q x‖ ≤ C * ‖x‖) ∧
        ∀ (S : Finset ι) (z : PairFields f), ∑ k ∈ S, (lam k * ⟪bas k, Q z⟫) ^ 2 ≤
          C * (1 + powerSum (zeroHessian f) 1 (u t)) *
            (powerSum (zeroHessian f) 1 z * powerSum (zeroHessian f) 2 z)) :
    IsForceBounded bas ek lam F G u w a b t₀ 1 := fun a' b' ha hat htb hb => by
  obtain ⟨C, hC, hC'⟩ := h a' b' ha hat htb hb
  obtain ⟨R₀, hR₀⟩ := hp.exists_bound
  set R := |R₀|
  refine ⟨2 * C + 16 * C * R ^ 2 + 4 * C * (3 * R + 1) + 2 * C ^ 2, by positivity,
    fun ε h0 h1 t ht N Z hN hZ S => ?_⟩
  obtain ⟨y, Q, hforce, hy, hQ, hQ1⟩ := hC' t ht
  set p := powerSum (zeroHessian f) 1 (u t)
  have hp0 : 0 ≤ p := powerSum_nonneg _ _ _
  have hR : 0 ≤ R := abs_nonneg _
  have hxR : ‖G (u t)‖ ≤ R := by
    rw [hiso]
    exact (hR₀ t ⟨⟨ha.trans ht.1.1, ht.1.2.trans hb⟩, ht.2⟩).trans (le_abs_self R₀)
  simp only [pow_one] at hN hZ ⊢
  have hQx := sum_smoothed_map_sq_le (isSymmetric_extendedHessianEnd isConnection_trivial) hek
    heig (W := C * (1 + p)) (by positivity) hQ hQ1 h0 h1 hxR hN hZ S
  refine (Finset.sum_le_sum (g := fun k => 2 * ((lam k * ⟪bas k, y⟫) ^ 2 +
    ((1 + ε ^ 2 * lam k ^ 2)⁻¹ * (lam k * ⟪bas k, Q (G (u t))⟫)) ^ 2)) fun k _ => ?_).trans ?_
  · rw [hforce, mul_add, mul_add]
    refine add_sq_le.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) zero_le_two)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (smoothingWeight_bounds h0 h1 _).1.le (smoothingWeight_bounds h0 h1 _).2.1)
  · rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [if_true]
    set P := (1 + Real.sqrt N) * Real.sqrt Z
    have hP : 0 ≤ P := by positivity
    have hZ0 : 0 ≤ ε ^ 2 * Z := mul_nonneg (sq_nonneg ε) ((by simp : (0 : ℝ) ≤ _).trans (hZ ∅))
    set K := 2 * C + 16 * C * R ^ 2 + 4 * C * (3 * R + 1) + 2 * C ^ 2
    rw [mul_assoc (K * (1 + p)), mul_assoc K (ε ^ 2)]
    have hK₁ : (2 * C + 16 * C * R ^ 2) * (1 + p ^ 2) ≤ K * (1 + p ^ 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_nonneg hC hR, sq_nonneg C]
    have hK₂ : 4 * C * (3 * R + 1) * ((1 + p) * P) ≤ K * ((1 + p) * P) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_nonneg hC (sq_nonneg R), sq_nonneg C]
    have hK₃ : 2 * C ^ 2 * (ε ^ 2 * Z) ≤ K * (ε ^ 2 * Z) := by
      refine mul_le_mul_of_nonneg_right ?_ hZ0
      nlinarith [mul_nonneg hC (sq_nonneg R), mul_nonneg hC hR]
    have hp1 : 8 * C * R ^ 2 * (1 + p) ≤ 8 * C * R ^ 2 * (2 * (1 + p ^ 2)) :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (p - 1)]) (by positivity)
    linarith [hy S]

omit hek heig

namespace IsFieldPath

variable (hp : IsFieldPath u w a b t₀)

include hp

/-- The sum of the powers is continuous. -/
theorem continuousOn_powerSum (n : ℕ) :
    ContinuousOn (fun t => powerSum (zeroHessian f) n (u t)) (Ioo a b \ {t₀}) :=
  continuousOn_finsetSum _ fun i _ => (hp.continuousOn_pow i).norm

/-- An order gives integrability across the time. -/
theorem intervalIntegrable {n : ℕ} (hn : HasOrderAcross u a b t₀ n) {a' b' : ℝ} (ha : a < a')
    (hat : a' < t₀) (htb : t₀ < b') (hb : b' < b) :
    IntervalIntegrable (fun t => powerSum (zeroHessian f) n (u t) ^ 2) volume a' b' := by
  obtain ⟨C, hC⟩ := hn a' b' ha hat htb hb
  refine IntervalIntegrable.trans (b := t₀) ?_ ?_ <;>
    refine intervalIntegrable_of_bounded_inner (C := C) (by linarith)
      (((hp.continuousOn_powerSum n).pow 2).mono ?_) (fun x _ => sq_nonneg _)
      fun s t hs hst ht => hC s t hst ?_
  all_goals
    intro x hx
    refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
    · linarith [hx.1]
    · linarith [hx.2]
    · rw [mem_singleton_iff] at h
      subst h
      linarith [hx.1, hx.2]

/-- The order zero. -/
theorem hasOrderAcross_zero : HasOrderAcross u a b t₀ 0 := fun a' b' ha _ _ hb => by
  obtain ⟨R, hR⟩ := hp.exists_bound
  refine ⟨R ^ 2 * (b' - a'), fun s t hst hI => ?_⟩
  have hI' : Icc s t ⊆ Ioo a b \ {t₀} := fun x hx =>
    ⟨⟨ha.trans (hI hx).1.1, (hI hx).1.2.trans hb⟩, (hI hx).2⟩
  refine (intervalIntegral.integral_mono_on hst
    (((hp.continuousOn_powerSum 0).pow 2).mono hI' |>.intervalIntegrable_of_Icc hst)
    (intervalIntegrable_const (c := R ^ 2)) fun x hx => ?_).trans ?_
  · show powerSum (zeroHessian f) 0 (u x) ^ 2 ≤ R ^ 2
    simp only [powerSum, Nat.reduceAdd, Finset.sum_range_one, pow_zero, Module.End.one_apply]
    exact pow_le_pow_left₀ (norm_nonneg _) (hR x (hI' hx)) 2
  · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith [(hI (left_mem_Icc.2 hst)).1.1, (hI (right_mem_Icc.2 hst)).1.2]) (sq_nonneg R)

/-- An order near the time is an order. -/
theorem hasOrderAcross_of_near {n : ℕ} {l r : ℝ} (hl : a < l) (hlt : l < t₀) (htr : t₀ < r)
    (hr : r < b) {C : ℝ} (hC : ∀ s t, s ≤ t → Icc s t ⊆ Icc l r \ {t₀} →
      ∫ x in s..t, powerSum (zeroHessian f) n (u x) ^ 2 ≤ C) :
    HasOrderAcross u a b t₀ n := fun a' b' ha hat htb hb => by
  set q := fun x => powerSum (zeroHessian f) n (u x) ^ 2
  have hq : ContinuousOn q (Ioo a b \ {t₀}) := (hp.continuousOn_powerSum n).pow 2
  obtain ⟨P₁, hP₁⟩ := (isCompact_Icc (a := a') (b := l)).exists_bound_of_continuousOn
    (hq.mono fun x hx => ⟨⟨ha.trans_le hx.1, by linarith [hx.2]⟩, by simp; linarith [hx.2]⟩)
  obtain ⟨P₂, hP₂⟩ := (isCompact_Icc (a := r) (b := b')).exists_bound_of_continuousOn
    (hq.mono fun x hx => ⟨⟨by linarith [hx.1], hx.2.trans_lt hb⟩, by simp; linarith [hx.1]⟩)
  refine ⟨|C| + (|P₁| + |P₂|) * (b' - a'), fun s t hst hI => ?_⟩
  have hI' : Icc s t ⊆ Ioo a b \ {t₀} := fun x hx =>
    ⟨⟨ha.trans (hI hx).1.1, (hI hx).1.2.trans hb⟩, (hI hx).2⟩
  set v := max s (min l t)
  set v' := max v (min r t)
  have h1 : s ≤ v := le_max_left _ _
  have h2 : v ≤ v' := le_max_left _ _
  have h3 : v' ≤ t := max_le (max_le hst (min_le_right _ _)) (min_le_right _ _)
  have hint : ∀ c d, s ≤ c → c ≤ d → d ≤ t → IntervalIntegrable q volume c d :=
    fun c d hc hcd hd =>
      ((hq.mono hI').mono (Icc_subset_Icc hc hd)).intervalIntegrable_of_Icc hcd
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint s v le_rfl h1 (h2.trans h3))
      (hint v t h1 (h2.trans h3) le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint v v' h1 h2 h3)
      (hint v' t (h1.trans h2) h3 le_rfl)]
  have hlen : ∀ c d, s ≤ c → d ≤ t → d - c ≤ b' - a' := fun c d hc hd => by
    linarith [(hI (left_mem_Icc.2 hst)).1.1, (hI (right_mem_Icc.2 hst)).1.2]
  have hout : ∀ (P : ℝ) (c d : ℝ), 0 ≤ P → s ≤ c → c ≤ d → d ≤ t →
      (c < d → ∀ x ∈ Icc c d, q x ≤ P) → ∫ x in c..d, q x ≤ P * (b' - a') :=
    fun P c d hP hc hcd hd h => by
      rcases hcd.eq_or_lt with rfl | hlt'
      · rw [intervalIntegral.integral_same]
        exact mul_nonneg hP (by linarith)
      · refine (intervalIntegral.integral_mono_on hcd (hint c d hc hcd hd)
          intervalIntegrable_const fun x hx => h hlt' x hx).trans ?_
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (hlen c d hc hd) hP
  have hsa := (hI (left_mem_Icc.2 hst)).1.1
  have htb' := (hI (right_mem_Icc.2 hst)).1.2
  have hleft : ∫ x in s..v, q x ≤ |P₁| * (b' - a') :=
    hout _ s v (abs_nonneg _) le_rfl h1 (h2.trans h3) fun hsv x hx =>
      ((le_abs_self _).trans (hP₁ x ⟨hsa.le.trans hx.1, hx.2.trans ?_⟩)).trans (le_abs_self _)
  · have hright : ∫ x in v'..t, q x ≤ |P₂| * (b' - a') :=
      hout _ v' t (abs_nonneg _) (h1.trans h2) h3 le_rfl fun hvt x hx =>
        ((le_abs_self _).trans (hP₂ x ⟨le_trans ?_ hx.1, hx.2.trans htb'.le⟩)).trans
          (le_abs_self _)
    · have hmid : ∫ x in v..v', q x ≤ |C| := by
        rcases h2.eq_or_lt with h | h
        · rw [← h, intervalIntegral.integral_same]
          exact abs_nonneg C
        · refine (hC v v' h2 fun x hx => ⟨⟨?_, ?_⟩, (hI ⟨h1.trans hx.1, hx.2.trans h3⟩).2⟩).trans
            (le_abs_self C)
          · by_contra hx'
            simp only [v', v, not_le] at hx' h hx
            rcases le_total l t with h' | h'
            · rw [min_eq_left h'] at hx
              linarith [hx.1, le_max_right s l]
            · rw [min_eq_right h', max_eq_right hst] at h
              exact (h.trans_le (max_le le_rfl (min_le_right _ _))).false
          · refine hx.2.trans (max_le ?_ (min_le_left _ _))
            by_contra hx'
            simp only [v', v, not_le] at hx' h
            rw [max_eq_left ((min_le_left r t).trans hx'.le)] at h
            exact h.false
      linarith
    · simp only [v'] at hvt ⊢
      rcases le_total r t with h' | h'
      · exact le_max_of_le_right (le_min le_rfl h')
      · rw [min_eq_right h', max_eq_right (h2.trans h3 |>.trans le_rfl)] at hvt
        exact (lt_irrefl t hvt).elim
  · simp only [v] at hsv ⊢
    rcases le_total s (min l t) with h' | h'
    · rw [max_eq_right h']
      exact min_le_left _ _
    · rw [max_eq_left h'] at hsv
      exact (lt_irrefl s hsv).elim

end IsFieldPath

omit hek heig

/-- **Near the time the Hessians are near its own**, relative to it in the orders up to a given
one. -/
theorem eventually_norm_pow_frameHessian_sub_le [ConnectedSpace M] [T2Space M]
    (hF : ∀ i j, IsSmoothFamily fun t x => f.transition (F t) x i j) (hf : F t₀ = f) (m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, ∀ j ≤ m, ∀ y,
      ‖((zeroHessian f) ^ j) (Cylinder.frameHessian f (F t) y - zeroHessian f y)‖ ≤
        δ * ∑ i ∈ Finset.range (j + 2), ‖((zeroHessian f) ^ i) y‖ := by
  set T := zeroHessian f
  have hT : Cylinder.frameHessian f (F t₀) = T := by
    rw [hf, Cylinder.frameHessian_self]
  have h : ∀ j, ∀ᶠ t in 𝓝 t₀, ∀ y, ‖(T ^ j) (Cylinder.frameHessian f (F t) y - T y)‖
      ≤ δ * powerSum T (j + 1) y := fun j => by
    obtain ⟨p, hp, hpow⟩ := exists_powerSum_le_jetNorm (e := f) isConnection_trivial j
    obtain ⟨q, hq, hjet⟩ := exists_jetNorm_le_powerSum (e := f) isConnection_trivial (j + 1)
    filter_upwards [Cylinder.eventually_jetNorm_frameHessian_sub_le F hF j t₀
      (ε := δ / (p * q + 1)) (by positivity)] with t ht y
    have h1 := ht y
    rw [hT] at h1
    refine ((norm_pow_le_powerSum _ le_rfl _).trans (hpow _)).trans
      ((mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hjet y)
        (by positivity))) hp).trans ?_)
    rw [← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (powerSum_nonneg _ _ _)
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp hq]
  filter_upwards [(eventually_all_finset (Finset.range (m + 1))).2 fun j _ => h j] with t ht j hj y
  exact ht j (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) y

/-- The moving Hessian at a field is continuous in the time. -/
theorem continuous_frameHessian_apply [T2Space M]
    (hF : ∀ i j, IsSmoothFamily fun t x => f.transition (F t) x i j) (v : PairFields f) :
    Continuous fun t => Cylinder.frameHessian f (F t) v :=
  continuous_iff_continuousAt.2 fun s => by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h0 := jetNorm_nonneg (e := f.toFun) 1 ⇑v
    filter_upwards [Cylinder.eventually_jetNorm_frameHessian_sub_le F hF 0 s
      (ε := ε / (jetNorm f.toFun 1 ⇑v + 1)) (div_pos hε (by linarith))] with t ht
    rw [dist_eq_norm, FrameFields.norm_eq]
    refine lt_of_le_of_lt (ht v) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith

include hek heig in
/-- **One order more where the map is the inclusion**, on an interval where the Hessians are near
that of the time. -/
theorem IsFieldPath.exists_side_bound [ConnectedSpace M] [T2Space M] [Countable ι]
    (hp : IsFieldPath u w a b t₀)
    (hF : ∀ i j, IsSmoothFamily fun t x => f.transition (F t) x i j) {n : ℕ}
    (hn : HasOrderAcross u a b t₀ n) {G₁ G₂ : PairFields f →L[ℝ] Completion (PairFields f)}
    (hi₁ : ∀ z, ‖G₁ z‖ = ‖z‖) (hi₂ : ∀ z, ‖G₂ z‖ = ‖z‖)
    (hn₁ : ∃ C, ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ n * ⟪bas k, G₁ z⟫) ^ 2 ≤
      C * powerSum (zeroHessian f) n z ^ 2)
    (hn₂ : ∃ C, ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ n * ⟪bas k, G₂ z⟫) ^ 2 ≤
      C * powerSum (zeroHessian f) n z ^ 2)
    (hf₁ : IsForceBounded bas ek lam F G₁ u w a b t₀ n)
    (hf₂ : IsForceBounded bas ek lam F G₂ u w a b t₀ n)
    (hlim : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k, sideMap G₁ G₂ t₀ t (u t)⟫) (𝓝[≠] t₀) (𝓝 l))
    {a₀ a₁ b₁ b₀ : ℝ} (ha₀ : a < a₀) (ha₁ : a₀ < a₁) (hat : a₁ < t₀) (htb : t₀ < b₁)
    (hb₁ : b₁ < b₀) (hb₀ : b₀ < b)
    (hHb : ∀ t ∈ Ioo a₀ b₀, ∀ j ≤ max n 1, ∀ y,
      ‖((zeroHessian f) ^ j) (Cylinder.frameHessian f (F t) y - zeroHessian f y)‖ ≤
        1 / 16 * ∑ i ∈ Finset.range (j + 2), ‖((zeroHessian f) ^ i) y‖) :
    ∃ C, ∀ s t, s ≤ t → Icc s t ⊆ Icc a₁ b₁ \ {t₀} →
      (∀ x ∈ Icc s t, ∀ z, sideMap G₁ G₂ t₀ x z = (z : Completion (PairFields f))) →
        ∫ x in s..t, powerSum (zeroHessian f) (n + 1) (u x) ^ 2 ≤ C := by
  set T := zeroHessian f
  have hsymm := isSymmetric_extendedHessianEnd (e := f) isConnection_trivial
  have hsub : Icc a₀ b₀ \ {t₀} ⊆ Ioo a b \ {t₀} :=
    sdiff_subset_sdiff_left (Icc_subset_Ioo ha₀ hb₀)
  have hpi := hp.intervalIntegrable hn ha₀ (show a₀ < t₀ by linarith)
    (show t₀ < b₀ by linarith) hb₀
  have hcont : ∀ k, ContinuousOn (fun t => Cylinder.frameHessian f (F t) (ek k))
      (Icc a₀ b₀ \ {t₀}) := fun k => (continuous_frameHessian_apply hF (ek k)).continuousOn
  obtain ⟨C₁, hC₁⟩ := hn₁
  obtain ⟨C₂, hC₂⟩ := hn₂
  obtain ⟨D₁, hD₁, hD₁'⟩ := hf₁ a₀ b₀ ha₀ (by linarith) (by linarith) hb₀
  obtain ⟨D₂, hD₂, hD₂'⟩ := hf₂ a₀ b₀ ha₀ (by linarith) (by linarith) hb₀
  obtain ⟨R, hR⟩ := hp.exists_bound
  set D := D₁ + D₂
  set B := |C₁| + |C₂| + 1
  set p := fun t => powerSum T n (u t)
  have hU : IntervalIntegrable (fun t => B * (p t ^ 2)) volume a₀ b₀ := hpi.const_mul B
  have hV : IntervalIntegrable (fun t => D * (1 + p t ^ 2)) volume a₀ b₀ :=
    (intervalIntegrable_const.add hpi).const_mul D
  set J := fun t => if n = 1 then D * (1 + p t) else 0
  have hJ : IntervalIntegrable (fun t => J t ^ 2) volume a₀ b₀ := by
    simp only [J]
    split_ifs
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
      have hres : volume.restrict (Ioo a₀ b₀ \ {t₀}) = volume.restrict (Ioc a₀ b₀) :=
        Measure.restrict_congr_set
          ((sdiff_null_ae_eq_self (measure_singleton t₀)).trans Ioo_ae_eq_Ioc)
      refine Integrable.mono' ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
        (hV.const_mul (2 * D))) ?_ (ae_of_all _ fun t => ?_)
      · rw [← hres]
        exact ((continuousOn_const.mul (continuousOn_const.add ((hp.continuousOn_powerSum n).mono
          ((sdiff_subset_sdiff_left Ioo_subset_Icc_self).trans hsub)))).pow 2).aestronglyMeasurable
            (measurableSet_Ioo.diff (measurableSet_singleton _))
      · simp only [Real.norm_eq_abs, abs_pow, sq_abs]
        nlinarith [mul_nonneg (sq_nonneg D) (sq_nonneg (1 - p t))]
    · simp
  have hside : ∀ {t}, t ≠ t₀ → sideMap G₁ G₂ t₀ t = G₁ ∨ sideMap G₁ G₂ t₀ t = G₂ := fun _ => by
    simp only [sideMap]; split_ifs <;> simp
  have hsq : ∀ (S : Finset ι) (t : ℝ), t ≠ t₀ →
      ∑ k ∈ S, ⟪bas k, sideMap G₁ G₂ t₀ t (u t)⟫ ^ 2 ≤ ‖u t‖ ^ 2 := fun S t ht => by
    rcases hside ht with h | h <;> rw [h] <;>
      refine (sum_sq_coeff_le (b := bas) S _).trans_eq ?_
    · rw [hi₁]
    · rw [hi₂]
  refine Exists.elim (exists_pow_bound_of_relative (ek := ek) (n := n) (δ := 1 / 16)
    (H := fun t => Cylinder.frameHessian f (F t)) (u := u) (w := w) (G₁ := G₁) (G₂ := G₂)
    (U := fun t => B * p t ^ 2) (V := fun t => D * (1 + p t ^ 2)) (J := J) (A := D)
    (M := R ^ 2) (a₀ := a₀) (a₁ := a₁) (b₁ := b₁) (b₀ := b₀) (t₀ := t₀)
    hsymm hek heig (by norm_num) le_rfl (by linarith) (by linarith) (by linarith)
    (fun t _ _ v v' => Cylinder.inner_frameHessian f (F t) v v')
    (fun t ht _ => hHb t ht)
    (by simpa using (hp.continuousOn_pow 0).mono hsub) (hp.continuousOn_deriv.mono hsub) hcont
    (fun t ht hne => hp.hasDerivAt t (hsub ⟨Ioo_subset_Icc_self ht, hne⟩)) hlim hU hV
    (fun i hi S t ht hne => ?_) (add_nonneg hD₁ hD₂)
    (fun t => mul_nonneg (add_nonneg hD₁ hD₂) (by positivity)) hJ
    (fun t ht hne hJt S => ?_) (fun ε h0 h1 t ht hne N Z hN hZ S => ?_)) fun E hE => ?_
  · refine (sum_pow_mul_sq_le lam _ hi S).trans ?_
    have hpu : ‖u t‖ ^ 2 ≤ p t ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      (by simpa using norm_pow_le_powerSum T (Nat.zero_le n) (u t)) 2
    have h1 := hsq S t hne
    have hp2 := sq_nonneg (p t)
    rcases hside hne with h | h <;> rw [h] at h1 ⊢
    · refine (add_le_add (h1.trans hpu) ((hC₁ S (u t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₁) hp2))).trans ?_
      simp only [B]
      linarith [mul_nonneg (abs_nonneg C₂) hp2]
    · refine (add_le_add (h1.trans hpu) ((hC₂ S (u t)).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C₂) hp2))).trans ?_
      simp only [B]
      linarith [mul_nonneg (abs_nonneg C₁) hp2]
  · have hn1 : n = 1 := by
      by_contra h
      simp [J, h] at hJt
    simp only [hn1, Nat.sub_self, pow_zero, one_mul]
    exact (hsq S t hne).trans (pow_le_pow_left₀ (norm_nonneg _)
      (hR t (hsub ⟨Ioo_subset_Icc_self ht, hne⟩)) 2)
  · have hp0 : 0 ≤ p t := powerSum_nonneg _ _ _
    have hZ0 : 0 ≤ Z := (by simp : (0 : ℝ) ≤ _).trans (hZ ∅)
    rcases hside hne with h | h <;> rw [h] at hN hZ ⊢
    · exact (hD₁' ε h0 h1 t ⟨ht, hne⟩ N Z hN hZ S).trans
        (force_bound_mono (le_add_of_nonneg_right hD₂) hp0 (Real.sqrt_nonneg _) hZ0)
    · exact (hD₂' ε h0 h1 t ⟨ht, hne⟩ N Z hN hZ S).trans
        (force_bound_mono (le_add_of_nonneg_left hD₁) hp0 (Real.sqrt_nonneg _) hZ0)
  · refine ⟨2 * E + 2 * ∫ x in a₀..b₀, p x ^ 2, fun s t hst hI hid => ?_⟩
    have hI' : Icc s t ⊆ Ioo a b \ {t₀} := fun x hx => hsub
      ⟨⟨by linarith [(hI hx).1.1], by linarith [(hI hx).1.2]⟩, (hI hx).2⟩
    have hc1 : ContinuousOn (fun x => ‖(T ^ (n + 1)) (u x)‖ ^ 2) (Icc s t) :=
      ((hp.continuousOn_pow _).mono hI').norm.pow 2
    have h1 := hE s t (hI (left_mem_Icc.2 hst)).1.1 hst (hI (right_mem_Icc.2 hst)).1.2
      (fun x hx => (hI hx).2) hid hc1
    have hc0 : IntervalIntegrable (fun x => p x ^ 2) volume s t :=
      (((hp.continuousOn_powerSum n).pow 2).mono hI').intervalIntegrable_of_Icc hst
    have hc2 := (hc1.intervalIntegrable_of_Icc (μ := volume) hst)
    refine (intervalIntegral.integral_mono_on hst
      ((((hp.continuousOn_powerSum (n + 1)).pow 2).mono hI').intervalIntegrable_of_Icc hst)
      ((hc2.const_mul 2).add (hc0.const_mul 2)) fun x _ => ?_).trans ?_
    · show powerSum T (n + 1) (u x) ^ 2 ≤ _
      rw [show powerSum T (n + 1) (u x) = p x + ‖(T ^ (n + 1)) (u x)‖ from
        Finset.sum_range_succ _ _]
      nlinarith [sq_nonneg (p x - ‖(T ^ (n + 1)) (u x)‖)]
    · rw [intervalIntegral.integral_add (hc2.const_mul 2) (hc0.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine add_le_add (by linarith) (mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_interval ?_ hst ?_
          (ae_of_all _ fun x => sq_nonneg (p x)) hpi) zero_le_two)
      · linarith [(hI (left_mem_Icc.2 hst)).1.1]
      · linarith [(hI (right_mem_Icc.2 hst)).1.2]

include hek heig in
/-- **One order more on both sides.** -/
theorem IsFieldPath.hasOrderAcross_succ [ConnectedSpace M] [T2Space M] [Countable ι]
    (hp : IsFieldPath u w a b t₀)
    (hF : ∀ i j, IsSmoothFamily fun t x => f.transition (F t) x i j) (hf : F t₀ = f)
    (hta : a < t₀) (htb : t₀ < b) {n : ℕ} (hn : HasOrderAcross u a b t₀ n)
    {H : PairFields f →L[ℝ] Completion (PairFields f)}
    (hG : ∀ z, ‖G z‖ = ‖z‖) (hH : ∀ z, ‖H z‖ = ‖z‖)
    (hGn : ∃ C, ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ n * ⟪bas k, G z⟫) ^ 2 ≤
      C * powerSum (zeroHessian f) n z ^ 2)
    (hHn : ∃ C, ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ n * ⟪bas k, H z⟫) ^ 2 ≤
      C * powerSum (zeroHessian f) n z ^ 2)
    (hid : IsForceBounded bas ek lam F Completion.toComplL u w a b t₀ n)
    (hfG : IsForceBounded bas ek lam F G u w a b t₀ n)
    (hfH : IsForceBounded bas ek lam F H u w a b t₀ n)
    (hlimG : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap Completion.toComplL G t₀ t (u t)⟫) (𝓝[≠] t₀) (𝓝 l))
    (hlimH : ∀ k, ∃ l, Tendsto (fun t => ⟪bas k,
      sideMap H Completion.toComplL t₀ t (u t)⟫) (𝓝[≠] t₀) (𝓝 l)) :
    HasOrderAcross u a b t₀ (n + 1) := by
  set T := zeroHessian f
  obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff.1 (eventually_norm_pow_frameHessian_sub_le hF hf
    (max n 1) (show (0 : ℝ) < 1 / 16 by norm_num))
  set r := min (d / 2) (min ((t₀ - a) / 2) ((b - t₀) / 2))
  have hr : 0 < r := lt_min (half_pos hd0) (lt_min (by linarith) (by linarith))
  have hr₀ : r ≤ d / 2 := min_le_left _ _
  have hr₁ : r ≤ (t₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ (b - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hHb : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), ∀ j ≤ max n 1, ∀ y,
      ‖(T ^ j) (Cylinder.frameHessian f (F t) y - T y)‖ ≤
        1 / 16 * ∑ i ∈ Finset.range (j + 2), ‖(T ^ i) y‖ := fun t ht => hd (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2])
  have hidn : ∃ C, ∀ (S : Finset ι) z, ∑ k ∈ S, (lam k ^ n *
      ⟪bas k, (Completion.toComplL : PairFields f →L[ℝ] _) z⟫) ^ 2 ≤ C * powerSum T n z ^ 2 := by
    obtain ⟨C, hC⟩ := isOrderBounded_toCompl hek heig n
    exact ⟨C, fun S z => (hC S z).1⟩
  have hiso : ∀ z : PairFields f,
      ‖(Completion.toComplL : PairFields f →L[ℝ] _) z‖ = ‖z‖ := fun z => by simp
  obtain ⟨C₁, hC₁⟩ := hp.exists_side_bound hek heig hF hn hiso hG hidn hGn hid hfG hlimG
    (show a < t₀ - r by linarith) (show t₀ - r < t₀ - r / 2 by linarith) (by linarith)
    (by linarith) (show t₀ + r / 2 < t₀ + r by linarith) (by linarith) hHb
  obtain ⟨C₂, hC₂⟩ := hp.exists_side_bound hek heig hF hn hH hiso hHn hidn hfH hid hlimH
    (show a < t₀ - r by linarith) (show t₀ - r < t₀ - r / 2 by linarith) (by linarith)
    (by linarith) (show t₀ + r / 2 < t₀ + r by linarith) (by linarith) hHb
  refine hp.hasOrderAcross_of_near (l := t₀ - r / 2) (r := t₀ + r / 2) (C := max C₁ C₂)
    (by linarith) (by linarith) (by linarith) (by linarith) fun s t hst hI => ?_
  rcases lt_or_gt_of_ne (show s ≠ t₀ from (hI (left_mem_Icc.2 hst)).2) with h | h
  · refine (hC₁ s t hst hI fun x hx z => ?_).trans (le_max_left _ _)
    have : x < t₀ := by
      by_contra hx'
      exact (hI ⟨h.le, (not_lt.1 hx').trans hx.2⟩).2 rfl
    simp [sideMap, this]
  · refine (hC₂ s t hst hI fun x hx z => ?_).trans (le_max_right _ _)
    simp [sideMap, (not_lt.2 (h.le.trans hx.1))]

end FarTopology.InstantonClosed
