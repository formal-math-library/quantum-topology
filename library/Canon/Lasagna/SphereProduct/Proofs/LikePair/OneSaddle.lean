/-
The surfaces that join and that separate two like parallels have one saddle.
-/
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Lasagna.SphereProduct.Proofs.CapCup.SaddlePoint
import Canon.Lasagna.SphereProduct.Proofs.Exchange.CoverShell
import Canon.Lasagna.SphereProduct.Proofs.Exchange.TubeFunction
import Canon.Lasagna.SphereProduct.Proofs.LikePair.SaddleCover
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.Trace

/-!
# One saddle

The saddle that merges two like parallels at one of their two crossings, and the one that grows the
two parallels out of the edge of a thin disc, have one critical point each between their ends.  It
lies in the middle of the disc of the tube over the crossing.

## Main results

* `StatementNotions.LikePair.exists_isOneSaddle_cover`: the saddle that merges the parallels.
* `StatementNotions.LikePair.exists_isOneSaddle_ribbon`: the saddle that separates them.
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Manifold

namespace StatementNotions

open Canon Canon.LinkCobordism

variable {L₀ L₁ : Canon.Link} {T : Canon.LinkCobordism L₀ L₁}
  {Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {R : Set (EuclideanSpace ℝ (Fin 3))} {t b : ℝ}

/-- A double cover with one regular zero has one saddle. -/
theorem isOneSaddle_of_cover {G : ℝ × ℝ → ℂ} {c : ℂ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hΦ : ContDiff ℝ ∞ Φ) (hi : ∀ p, Injective (fderiv ℝ Φ p))
    (hper : ∀ z, Periodic (fun θ => Φ (θ, z)) (2 * Real.pi)) (hG : ContDiff ℝ ∞ G)
    (hzero : ∀ u θ, G (u, θ) = 0 ↔ u = t ∧ ∃ k : ℤ, θ = b + k * (2 * Real.pi))
    (hreg : Surjective (fderiv ℝ G (t, b)))
    (hT : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x, ((x, u) : SpaceTime) ∈ T.carrier ↔
      x ∈ R ∨ ∃ θ z, (z - c) ^ 2 = G (u, θ) ∧ x = Φ (θ, z)) : IsOneSaddle T (Φ (b, c), t) := by
  have h0 : G (t, b) = 0 := (hzero t b).2 ⟨rfl, 0, by simp⟩
  have hbij : Bijective (fderiv ℝ G (t, b)) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ G (t, b)).toLinearMap) (by simp [Complex.finrank_real_complex])).2 hreg, hreg⟩
  obtain ⟨h1, h2, h3⟩ := isSaddle_of_cover (T := T) ht hΦ.contDiffAt (hi _) hG.contDiffAt h0 hbij
    (by
      filter_upwards [(continuous_fst.tendsto (t, b, c)).eventually (Ioo_mem_nhds ht.1 ht.2)]
        with q hq h
      exact (hT q.1 hq _).2 (.inr ⟨_, _, h, rfl⟩))
  refine ⟨h1, h2, h3, ?_⟩
  rintro ⟨x, u⟩ hq hu
  have hI := Ioo_mem_nhds hu.1 hu.2
  rcases (hT u hu x).1 hq.1 with hx | ⟨θ, z, hz, rfl⟩
  · exact absurd hq (not_isCriticalPoint_of_still
      (Filter.mem_of_superset hI fun v hv => (hT v hv x).2 (.inl hx)))
  by_cases hzc : z = c
  · rw [hzc, sub_self, zero_pow two_ne_zero] at hz
    obtain ⟨rfl, k, rfl⟩ := (hzero u θ).1 hz.symm
    rw [hzc]
    exact Prod.ext ((hper c).int_mul k b) rfl
  have hzc' : 2 * (z - c) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.2 hzc)
  refine absurd hq (not_isCriticalPoint_of_lines (q := (θ, z))
    (F := fun p : ℝ × ℝ × ℂ => (p.2.2 - c) ^ 2 - G (p.1, p.2.1)) ?_
    (fun y => ⟨(0, y / (2 * (z - c))), ?_⟩) (hΦ.differentiable (by simp) _) (sub_eq_zero.2 hz) ?_)
  · exact (((contDiff_snd.snd.sub contDiff_const).pow 2).sub ((hG.of_le (by simp)).comp
      (contDiff_fst.prodMk contDiff_snd.fst))).contDiffAt
  · have h := (((HasDerivAt.smul_const (hasDerivAt_id (0 : ℝ)) (y / (2 * (z - c)))).const_add
      z).sub_const c).pow 2 |>.sub_const (G (u, θ))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp
      field_simp
    · simp
  · filter_upwards [(continuous_fst.tendsto (u, θ, z)).eventually hI] with p hp h
    exact (hT p.1 hp _).2 (.inr ⟨_, _, sub_eq_zero.1 h, rfl⟩)

/-- A ribbon with one maximum has one saddle. -/
theorem isOneSaddle_of_ribbon {τ ψ : ℝ → ℝ} {c r : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hΦ : ContDiff ℝ ∞ Φ) (hi : ∀ p, Injective (fderiv ℝ Φ p))
    (hper : ∀ z, Periodic (fun θ => Φ (θ, z)) (2 * Real.pi)) (hr : r ≠ 0) (hτ : ContDiff ℝ ∞ τ)
    (hτ' : 0 < deriv τ t) (htime : ∀ u, (1 - τ u) * ψ b = 1 ↔ u = t) (hψ : ContDiff ℝ ∞ ψ)
    (hψp : Periodic ψ (2 * Real.pi)) (hpos : 0 < ψ b) (h1 : deriv ψ b = 0)
    (h2 : deriv (deriv ψ) b < 0)
    (hψ1 : ∀ θ, ψ θ ≠ 0 → deriv ψ θ = 0 → ∃ k : ℤ, θ = b + k * (2 * Real.pi))
    (hT : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ x, ((x, u) : SpaceTime) ∈ T.carrier ↔
      x ∈ R ∨ ∃ θ, ∃ y : ℝ, y ^ 2 = r ^ 2 * (1 - (1 - τ u) * ψ θ) ∧ x = Φ (θ, (c + y : ℝ))) :
    IsOneSaddle T (Φ (b, c), t) := by
  obtain ⟨h3, h4, h5⟩ := isSaddle_of_ribbon (T := T) ht hΦ.contDiffAt (hi _) hr hτ hτ' hψ hpos
    ((htime t).2 rfl) h1 h2 (by
      filter_upwards [(continuous_fst.tendsto (t, b, (0 : ℝ))).eventually (Ioo_mem_nhds ht.1 ht.2)]
        with q hq h
      exact (hT q.1 hq _).2 (.inr ⟨_, _, h, by push_cast; rfl⟩))
  refine ⟨h3, h4, h5, ?_⟩
  rintro ⟨x, u⟩ hq hu
  have hI := Ioo_mem_nhds hu.1 hu.2
  rcases (hT u hu x).1 hq.1 with hx | ⟨θ, y, hy, rfl⟩
  · exact absurd hq (not_isCriticalPoint_of_still
      (Filter.mem_of_superset hI fun v hv => (hT v hv x).2 (.inl hx)))
  -- the equation and its lines
  set F : ℝ × ℝ × ℝ → ℝ := fun p => p.2.2 ^ 2 - r ^ 2 * (1 - (1 - τ p.1) * ψ p.2.1)
  have hreg : (∀ a, ∃ w, HasDerivAt (fun s : ℝ => F (u, (θ, y) + s • w)) a 0) →
      ¬ T.IsCriticalPoint (Φ (θ, (c + y : ℝ)), u) := fun h => by
    refine not_isCriticalPoint_of_lines (F := F) (q := (θ, y))
      (Φ := fun q : ℝ × ℝ => Φ (q.1, (c + q.2 : ℝ))) ?_ h ?_ (sub_eq_zero.2 hy) ?_
    · exact ((contDiff_snd.snd.pow 2).sub (contDiff_const.mul (contDiff_const.sub
        ((contDiff_const.sub ((hτ.of_le (by simp)).comp contDiff_fst)).mul
          ((hψ.of_le (by simp)).comp contDiff_snd.fst))))).contDiffAt
    · exact DifferentiableAt.comp (θ, y) (g := Φ) (hΦ.differentiable (by simp) _)
        (differentiableAt_fst.prodMk (Complex.ofRealCLM.differentiableAt.comp (θ, y)
          (differentiableAt_snd.const_add c)))
    · filter_upwards [(continuous_fst.tendsto (u, θ, y)).eventually hI] with p hp h
      exact (hT p.1 hp _).2 (.inr ⟨_, _, sub_eq_zero.1 h, rfl⟩)
  by_cases hy0 : y = 0
  · subst hy0
    have hψθ : (1 - τ u) * ψ θ = 1 := by
      have h := (mul_eq_zero.1 ((zero_pow two_ne_zero).symm.trans hy).symm).resolve_left
        (pow_ne_zero 2 hr)
      linarith
    by_cases hd : deriv ψ θ = 0
    · obtain ⟨k, rfl⟩ := hψ1 θ (right_ne_zero_of_mul (hψθ.trans_ne one_ne_zero)) hd
      rw [hψp.int_mul k b] at hψθ
      obtain rfl := (htime u).1 hψθ
      rw [add_zero]
      exact Prod.ext ((hper c).int_mul k b) rfl
    · refine absurd hq (hreg fun a => ⟨(a / (r ^ 2 * ((1 - τ u) * deriv ψ θ)), 0), ?_⟩)
      have h1 : HasDerivAt (fun s : ℝ => θ + s * (a / (r ^ 2 * ((1 - τ u) * deriv ψ θ))))
          (a / (r ^ 2 * ((1 - τ u) * deriv ψ θ))) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add θ
      have h2 := ((((hψ.differentiable (by simp) θ).hasDerivAt.comp_of_eq (0 : ℝ) h1
        (by simp)).const_mul (1 - τ u)).const_sub 1).const_mul (r ^ 2) |>.const_sub (0 ^ 2)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
      · have := left_ne_zero_of_mul (hψθ.trans_ne one_ne_zero)
        field_simp
      · simp [F]
  · refine absurd hq (hreg fun a => ⟨(0, a / (2 * y)), ?_⟩)
    have h1 : HasDerivAt (fun s : ℝ => y + s * (a / (2 * y))) (a / (2 * y)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add y
    refine (((h1.pow 2).sub_const (r ^ 2 * (1 - (1 - τ u) * ψ θ))).congr_deriv
      ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp
      field_simp
    · simp [F]

namespace LikePair

variable {s d A : ℝ}

/-- The function that is zero except close to `b` stands still at `b` alone. -/
theorem exists_eq_of_deriv_bump_eq_zero (hs : 0 < s) (hs2 : s ≤ 1 / 2) {θ : ℝ}
    (h : bump s b θ ≠ 0) (hd : deriv (bump s b) θ = 0) : ∃ k : ℤ, θ = b + k * (2 * Real.pi) := by
  have hs1 : s < 1 := by linarith
  have hg : gap s b θ < 2 * s := not_le.1 fun hg => h ((bump_eq_zero_iff hs hs1).2 hg)
  rw [(hasDerivAt_bump hs hs1 b θ).deriv, mul_eq_zero, neg_eq_zero,
    or_iff_right (fall_pos hs hs1 (neg_sq_le_gap s b θ) hg).ne'] at hd
  have hc : Real.cos (θ - b) = 1 := by
    have h1 := Real.sin_sq_add_cos_sq (θ - b)
    rw [gap] at hg
    have h2 : (Real.cos (θ - b) - 1) * (Real.cos (θ - b) + 1) = 0 := by
      rw [hd] at h1
      linarith
    refine sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right fun h3 => ?_)
    nlinarith
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hc
  exact ⟨k, by linarith⟩

variable {n m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {i : Fin n} {X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {Y : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism X Y}

/-- The mirrored coordinates of a tube. -/
theorem injective_fderiv_mirror (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) :
    Injective (fderiv ℝ (fun p => Knot.mirrorMap (T i p)) p) := by
  have h := (Knot.mirrorMap.hasFDerivAt (x := T i p)).comp p
    ((T.contDiff_apply i).differentiable (by simp) p).hasFDerivAt
  rw [show (fun p => Knot.mirrorMap (T i p)) = Knot.mirrorMap ∘ T i from rfl, h.fderiv]
  exact Knot.mirrorMap.injective.comp (T.bijective_fderiv i p).1

/-- A point with given coordinates in the mirrored tube. -/
theorem eq_mirror_iff (x : EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℂ) :
    Knot.stereoInv (Knot.mirrorMap x) = T.toSphere i p ↔ x = Knot.mirrorMap (T i p) := by
  have h : ∀ x, Knot.mirrorMap (Knot.mirrorMap x) = x := fun x => by
    ext k
    fin_cases k <;> simp [Knot.mirrorMap_apply]
  rw [← Knot.mirrorMap.injective.eq_iff, h]
  exact Knot.stereoInv_injective.eq_iff

/-- **The saddle that merges two like parallels** is the only critical point of its surface. -/
theorem exists_isOneSaddle_cover {q : Fin n → ℕ} (hs : 0 < s) (hs1 : s < 1) (hd : 0 < d)
    (hd' : d < Real.pi) (hA0 : A ≠ 0) (hA : |A| < Real.pi / 4) (h0 : bump s b (b - 2 * d) = 0)
    (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔ Knot.stereoInv (Knot.mirrorMap x) ∈
      Lasagna.coverLevel T.toSphere (q, 0) i (saddleCover s b d A) t) :
    ∃ t, IsOneSaddle S.toSlab (Knot.mirrorMap (T i (b, 7 / 12)), t) := by
  obtain ⟨t, ht, hzero⟩ := exists_saddleTime (b := b) hs hs1
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨t, isOneSaddle_of_cover (G := saddleCover s b d A) ht'
    (Knot.mirrorMap.contDiff.comp (T.contDiff_apply i)) (injective_fderiv_mirror T i)
    (fun z θ => congrArg Knot.mirrorMap (T.periodic i θ z)) (contDiff_saddleCover hs hs1)
    (fun u θ => by rw [saddleCover_eq_zero_iff hA0 hA h0, hzero])
    (surjective_fderiv_saddleCover hs hs1 hd hd' hA0 hA h0
      ((saddleCover_eq_zero_iff hA0 hA h0).2 ⟨(hzero t).2 rfl, 0, by simp⟩)) (R := {x |
        ∃ a : Lasagna.Strand ((q, 0) : (Fin n → ℕ) × (Fin n → ℕ)), a.1 ≠ i ∧
          ∃ θ, Knot.stereoInv (Knot.mirrorMap x) = T.toSphere a.1 (θ, a.point)})
    fun u hu x => ?_⟩
  have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have e : ((x, u) : SpaceTime) ∈ S.toSlab.carrier ↔ (x, u) ∈ S.carrier :=
    ⟨fun h => h.1, fun h => ⟨h, hu'⟩⟩
  rw [e, hS x u hu']
  refine or_congr Iff.rfl (exists_congr fun θ => exists_congr fun z => and_congr_right fun _ => ?_)
  exact eq_mirror_iff x (θ, z)

/-- The time of the saddle that separates the parallels. -/
theorem exists_ribbonTime (hs : 0 < s) (hs1 : s < 1) :
    ContDiff ℝ ∞ (fun t => Lasagna.Saddle.profile (1 / 2) ((1 + t) / 2)) ∧
    ∃ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun t => Lasagna.Saddle.profile (1 / 2) ((1 + t) / 2)) t ∧
      ∀ u, (1 - Lasagna.Saddle.profile (1 / 2) ((1 + u) / 2)) * bump s b b = 1 ↔ u = t := by
  set τ : ℝ → ℝ := fun t => Lasagna.Saddle.profile (1 / 2) ((1 + t) / 2)
  have hp := Lasagna.Saddle.isTimeProfile_profile (r := 1 / 2) (by norm_num)
  have hτ : ContDiff ℝ ∞ τ := hp.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2)
  have hb : 1 < bump s b b := (one_lt_bump_iff hs hs1).2 (by
    rw [gap_self]
    exact neg_neg_of_pos (by positivity))
  have hb0 : 0 < bump s b b := by linarith
  have hpos : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), 0 < deriv τ t := fun t ht => by
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) t :=
      ((hasDerivAt_id t).const_add 1).div_const 2
    have h2 := ((hp.contDiff.differentiable (by simp) ((1 + t) / 2)).hasDerivAt.comp t h1).deriv
    refine lt_of_lt_of_eq (mul_pos ?_ (by norm_num)) h2.symm
    exact Lasagna.TwistModel.deriv_rise_pos (by norm_num) (by linarith [ht.1]) (by linarith [ht.2])
  have hlow : ∀ t ≤ (1 / 4 : ℝ), τ t = 0 := fun t ht =>
    Lasagna.Saddle.profile_eq_zero (by norm_num) (by linarith)
  have hhigh : ∀ t, (3 / 4 : ℝ) ≤ t → τ t = 1 := fun t ht =>
    Lasagna.Saddle.profile_eq_one (by norm_num) (by linarith)
  have hinv := inv_lt_one_of_one_lt₀ hb
  have hinv0 := inv_pos.2 hb0
  have key : ∀ u, (1 - τ u) * bump s b b = 1 ↔ τ u = 1 - (bump s b b)⁻¹ := fun u => by
    rw [mul_eq_one_iff_eq_inv₀ hb0.ne']
    constructor <;> intro <;> linarith
  have hmem : ∀ u, τ u = 1 - (bump s b b)⁻¹ → u ∈ Ioo (1 / 4 : ℝ) (3 / 4) := fun u hu => by
    constructor
    · by_contra h
      linarith [hlow u (not_lt.1 h)]
    · by_contra h
      linarith [hhigh u (not_lt.1 h)]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    hτ.continuous.continuousOn (show 1 - (bump s b b)⁻¹ ∈ Icc (τ (1 / 4)) (τ (3 / 4)) by
      rw [hlow _ le_rfl, hhigh _ le_rfl]
      exact ⟨by linarith, by linarith⟩)
  have hmono : StrictMonoOn τ (Icc (1 / 4 : ℝ) (3 / 4)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hτ.continuous.continuousOn fun u hu =>
      hpos u (by rwa [interior_Icc] at hu)
  have ht' := hmem t ht
  refine ⟨hτ, t, ⟨by linarith [ht'.1], by linarith [ht'.2]⟩, hpos t ht', fun u => ?_⟩
  rw [key]
  refine ⟨fun hu => hmono.injOn (Ioo_subset_Icc_self (hmem u hu)) (Ioo_subset_Icc_self ht')
    (hu.trans ht.symm), ?_⟩
  rintro rfl
  exact ht

/-- **The saddle that separates two like parallels** is the only critical point of its surface. -/
theorem exists_isOneSaddle_ribbon {R : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hs : 0 < s) (hs2 : s ≤ 1 / 2) (hS : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (x, t) ∈ S.carrier ↔
      Knot.stereoInv (Knot.mirrorMap x) ∈ R ∨ ∃ θ y : ℝ,
        Knot.stereoInv (Knot.mirrorMap x) = T.toSphere i (θ, (7 / 12 + y : ℝ)) ∧
          y ^ 2 = (1 / 12) ^ 2 *
            (1 - (1 - Lasagna.Saddle.profile (1 / 2) ((1 + t) / 2)) * bump s b θ)) :
    ∃ t, IsOneSaddle S.toSlab (Knot.mirrorMap (T i (b, 7 / 12)), t) := by
  have hs1 : s < 1 := by linarith
  obtain ⟨hτ, t, ht, hτ', htime⟩ := exists_ribbonTime (b := b) hs hs1
  have hb : 1 < bump s b b := (one_lt_bump_iff hs hs1).2 (by
    rw [gap_self]
    exact neg_neg_of_pos (by positivity))
  have h := isOneSaddle_of_ribbon (T := S.toSlab) (ψ := bump s b) (c := 7 / 12) (r := 1 / 12) ht
    (Knot.mirrorMap.contDiff.comp (T.contDiff_apply i)) (injective_fderiv_mirror T i)
    (fun z θ => congrArg Knot.mirrorMap (T.periodic i θ z)) (by norm_num) hτ hτ' htime
    (contDiff_bump hs hs1) (periodic_bump s b) (by linarith)
    (by rw [(hasDerivAt_bump hs hs1 b b).deriv]; simp) (by
      rw [(hasDerivAt_deriv_bump hs hs1 b).deriv, neg_lt_zero]
      exact fall_pos hs hs1 le_rfl (by nlinarith))
    (fun θ => exists_eq_of_deriv_bump_eq_zero hs hs2)
    (R := {x | Knot.stereoInv (Knot.mirrorMap x) ∈ R}) fun u hu x => ?_
  · refine ⟨t, ?_⟩
    have e : ((7 / 12 : ℝ) : ℂ) = 7 / 12 := by norm_num
    rwa [e] at h
  · have hu' : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    have e : ((x, u) : SpaceTime) ∈ S.toSlab.carrier ↔ (x, u) ∈ S.carrier :=
      ⟨fun h => h.1, fun h => ⟨h, hu'⟩⟩
    rw [e, hS x u hu']
    refine or_congr Iff.rfl (exists_congr fun θ => exists_congr fun y => ?_)
    rw [and_comm]
    exact and_congr_right fun _ => eq_mirror_iff x (θ, _)

end LikePair

end StatementNotions
