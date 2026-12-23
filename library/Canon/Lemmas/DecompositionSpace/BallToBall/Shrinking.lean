import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Shrinking a closed ball in general position

In a finite-dimensional real normed space, the closed unit ball can be shrunk into a given
neighbourhood of an interior point by a homeomorphism of the space that fixes a smaller
neighbourhood, so that a given countable set is moved, forwards and backwards, off a given
closed set with empty interior containing it.
-/

open Set Metric Topology Filter

namespace DecompositionSpace.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Moving every point by a multiple of a short vector, the factor being `1`-Lipschitz, is a
homeomorphism. -/
theorem exists_homeomorph_shift [CompleteSpace E] {φ : E → ℝ}
    (hφ : ∀ z w, |φ z - φ w| ≤ ‖z - w‖) {a : E} (ha : ‖a‖ < 1) :
    ∃ T : E ≃ₜ E, ∀ z, T z = z + φ z • a := by
  have hf : ApproximatesLinearOn (fun z => z + φ z • a)
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) univ ‖a‖₊ := by
    intro z _ w _
    have : z + φ z • a - (w + φ w • a) - (z - w) = (φ z - φ w) • a := by
      rw [sub_smul]; abel
    show ‖z + φ z • a - (w + φ w • a) - (z - w)‖ ≤ _
    rw [this, norm_smul, Real.norm_eq_abs, mul_comm, coe_nnnorm]
    exact mul_le_mul_of_nonneg_left (hφ z w) (norm_nonneg a)
  refine ⟨hf.toHomeomorph _ ?_, fun z => rfl⟩
  rcases subsingleton_or_nontrivial E with h | h
  · exact Or.inl h
  · right
    have h1 : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 :=
      Subtype.ext ContinuousLinearMap.norm_id
    rw [h1, inv_one, ← NNReal.coe_lt_coe, coe_nnnorm, NNReal.coe_one]
    exact ha

/-- The factor by which a point at distance `t` from `0` is multiplied, in shrinking the space
outside the ball of radius `r` with ratio `k`. -/
noncomputable def radialFactor (r k t : ℝ) : ℝ := (1 - k) * (r / max t r) + k

/-- Inside the radius `r` the factor is `1`. -/
theorem radialFactor_of_le {r k t : ℝ} (hr : 0 < r) (ht : t ≤ r) : radialFactor r k t = 1 := by
  rw [radialFactor, max_eq_right ht, div_self hr.ne', mul_one, sub_add_cancel]

/-- The factor is positive. -/
theorem radialFactor_pos {r k t : ℝ} (hr : 0 < r) (hk : 0 < k) : 0 < radialFactor r k t := by
  have h1 : 0 < max t r := lt_max_of_lt_right hr
  have h2 : r / max t r ≤ 1 := (div_le_one h1).2 (le_max_right _ _)
  have h3 : 0 < r / max t r := div_pos hr h1
  rw [radialFactor]
  nlinarith

/-- Outside the radius `r` the distance from the radius is multiplied by `k`. -/
theorem mul_radialFactor {r k t : ℝ} (hr : 0 < r) (ht : r ≤ t) :
    t * radialFactor r k t = r + k * (t - r) := by
  rw [radialFactor, max_eq_left ht]
  field_simp [(hr.trans_le ht).ne']
  ring

/-- The product of the factors of two reciprocal shrinkings is `1`. -/
theorem radialFactor_mul_inv {r k t : ℝ} (hr : 0 < r) (hk : 0 < k) :
    radialFactor r k⁻¹ (t * radialFactor r k t) * radialFactor r k t = 1 := by
  rcases le_total t r with ht | ht
  · simp only [radialFactor_of_le (k := k) hr ht, mul_one, radialFactor_of_le (k := k⁻¹) hr ht]
  · have hs : r ≤ t * radialFactor r k t := by
      rw [mul_radialFactor hr ht]
      nlinarith
    have h := mul_radialFactor (k := k⁻¹) hr hs
    have h1 : t * radialFactor r k t * radialFactor r k⁻¹ (t * radialFactor r k t) = t := by
      rw [h, mul_radialFactor hr ht]
      field_simp
      ring
    refine mul_left_cancel₀ (hr.trans_le ht).ne' ?_
    rw [mul_one]
    linarith [h1]

/-- A radial homeomorphism that is the identity within radius `r` and multiplies by `k` the
distance beyond it. -/
theorem exists_homeomorph_radial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {r k : ℝ}
    (hr : 0 < r) (hk : 0 < k) :
    ∃ T : E ≃ₜ E, (∀ z, ‖z‖ ≤ r → T z = z) ∧ ∀ z, r ≤ ‖z‖ → ‖T z‖ = r + k * (‖z‖ - r) := by
  have hnorm : ∀ (j : ℝ), 0 < j → ∀ z : E,
      ‖radialFactor r j ‖z‖ • z‖ = ‖z‖ * radialFactor r j ‖z‖ := by
    intro j hj z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (radialFactor_pos hr hj), mul_comm]
  have hcont : ∀ j : ℝ, Continuous fun z : E => radialFactor r j ‖z‖ • z := by
    intro j
    refine Continuous.smul ?_ continuous_id
    exact (continuous_const.mul (continuous_const.div (continuous_norm.max continuous_const)
      fun z => (lt_max_of_lt_right hr).ne')).add continuous_const
  refine ⟨{ toFun := fun z => radialFactor r k ‖z‖ • z
            invFun := fun z => radialFactor r k⁻¹ ‖z‖ • z
            left_inv := fun z => ?_
            right_inv := fun z => ?_
            continuous_toFun := hcont k
            continuous_invFun := hcont k⁻¹ }, fun z hz => ?_, fun z hz => ?_⟩
  · show radialFactor r k⁻¹ ‖radialFactor r k ‖z‖ • z‖ • radialFactor r k ‖z‖ • z = z
    rw [hnorm k hk, smul_smul, radialFactor_mul_inv hr hk, one_smul]
  · show radialFactor r k ‖radialFactor r k⁻¹ ‖z‖ • z‖ • radialFactor r k⁻¹ ‖z‖ • z = z
    rw [hnorm k⁻¹ (inv_pos.2 hk), smul_smul]
    have := radialFactor_mul_inv (t := ‖z‖) hr (inv_pos.2 hk)
    rw [inv_inv] at this
    rw [this, one_smul]
  · show radialFactor r k ‖z‖ • z = z
    rw [radialFactor_of_le hr hz, one_smul]
  · show ‖radialFactor r k ‖z‖ • z‖ = _
    rw [hnorm k hk, mul_radialFactor hr hz]

/-- A function that is positive exactly on the open shell between the radii `r₀` and `r`. -/
noncomputable def shellWeight (r₀ r : ℝ) (z : E) : ℝ := max 0 (min (‖z‖ - r₀) (r - ‖z‖))

omit [NormedSpace ℝ E] in
/-- The weight of the shell is `1`-Lipschitz. -/
theorem abs_shellWeight_sub (r₀ r : ℝ) (z w : E) :
    |shellWeight r₀ r z - shellWeight r₀ r w| ≤ ‖z - w‖ := by
  rw [shellWeight, shellWeight, max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ 0).trans
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_))
  · rw [show ‖z‖ - r₀ - (‖w‖ - r₀) = ‖z‖ - ‖w‖ by ring]
    exact abs_norm_sub_norm_le z w
  · rw [show r - ‖z‖ - (r - ‖w‖) = -(‖z‖ - ‖w‖) by ring, abs_neg]
    exact abs_norm_sub_norm_le z w

omit [NormedSpace ℝ E] in
/-- The weight is positive exactly on the open shell. -/
theorem shellWeight_pos_iff {r₀ r : ℝ} {z : E} :
    0 < shellWeight r₀ r z ↔ r₀ < ‖z‖ ∧ ‖z‖ < r := by
  rw [shellWeight, lt_max_iff, lt_min_iff, sub_pos, sub_pos]
  simp only [lt_irrefl, false_or]

omit [NormedSpace ℝ E] in
/-- Off the open shell the weight vanishes. -/
theorem shellWeight_eq_zero {r₀ r : ℝ} {z : E} (h : ¬ (r₀ < ‖z‖ ∧ ‖z‖ < r)) :
    shellWeight r₀ r z = 0 :=
  le_antisymm (not_lt.1 fun h' => h (shellWeight_pos_iff.1 h')) (le_max_left _ _)

variable [FiniteDimensional ℝ E]

/-- For a point of the shell, the pairs of vectors for which the solution `w` of
`w + χ w • b = p` has `w + χ w • a` in a given closed set with empty interior form a closed set
with empty interior, among pairs of vectors of norm at most `1`. -/
theorem isClosed_interior_eq_empty_bad {r₀ r : ℝ} {K : Set E} (hK : IsClosed K)
    (hK' : interior K = ∅) {p : E} (hp : 0 < shellWeight r₀ r p) :
    let F : Set (E × E) := {q | q ∈ closedBall (0 : E) 1 ×ˢ closedBall (0 : E) 1 ∧
      ∃ w ∈ closedBall (0 : E) r, w + shellWeight r₀ r w • q.2 = p ∧
        w + shellWeight r₀ r w • q.1 ∈ K}
    IsClosed F ∧ interior F = ∅ := by
  intro F
  have hχ : Continuous (shellWeight r₀ r : E → ℝ) := by unfold shellWeight; fun_prop
  constructor
  · have h : IsCompact ({t : (E × E) × E | t.2 + shellWeight r₀ r t.2 • t.1.2 = p ∧
        t.2 + shellWeight r₀ r t.2 • t.1.1 ∈ K} ∩
        (closedBall (0 : E) 1 ×ˢ closedBall (0 : E) 1) ×ˢ closedBall (0 : E) r) := by
      refine (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
        (isCompact_closedBall _ _)).inter_left (IsClosed.inter ?_ ?_)
      · exact isClosed_eq (by fun_prop) continuous_const
      · exact hK.preimage (by fun_prop)
    convert (h.image continuous_fst).isClosed using 1
    ext q
    constructor
    · rintro ⟨hq, w, hw, h1, h2⟩
      exact ⟨(q, w), ⟨⟨h1, h2⟩, hq, hw⟩, rfl⟩
    · rintro ⟨⟨q', w⟩, ⟨⟨h1, h2⟩, hq, hw⟩, rfl⟩
      exact ⟨hq, w, hw, h1, h2⟩
  · by_contra hne
    obtain ⟨⟨a₀, b₀⟩, hab⟩ := nonempty_iff_ne_empty.2 hne
    have hF : F ⊆ closedBall (0 : E) 1 ×ˢ closedBall (0 : E) 1 := fun q hq => hq.1
    have hb : ‖b₀‖ < 1 := by
      have := interior_mono hF hab
      rw [interior_prod_eq, interior_closedBall (0 : E) one_ne_zero] at this
      simpa [mem_ball_zero_iff] using this.2
    obtain ⟨T, hT⟩ := exists_homeomorph_shift (abs_shellWeight_sub r₀ r) hb
    set w₀ := T.symm p
    have hw₀ : w₀ + shellWeight r₀ r w₀ • b₀ = p := by rw [← hT]; exact T.apply_symm_apply p
    have hpos : shellWeight r₀ r w₀ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, add_zero] at hw₀
      rw [hw₀] at h0
      exact hp.ne' h0
    let g : E ≃ₜ E := (Homeomorph.smulOfNeZero _ hpos).trans (Homeomorph.addLeft w₀)
    have hopen : IsOpen (g '' {a | (a, b₀) ∈ interior F}) :=
      g.isOpenMap _ (isOpen_interior.preimage (continuous_id.prodMk continuous_const))
    have hsub : g '' {a | (a, b₀) ∈ interior F} ⊆ K := by
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨-, w, -, hw, hwK⟩ := interior_subset ha
      have : w = w₀ := T.injective (by rw [hT, hT, hw₀]; exact hw)
      rw [this] at hwK
      exact hwK
    exact eq_empty_iff_forall_notMem.1 hK' (g a₀)
      (interior_maximal hsub hopen ⟨a₀, hab, rfl⟩)

/-- A small pair of vectors can be chosen outside countably many closed sets with empty
interior. -/
theorem exists_small_pair {S : Set E} (hS : S.Countable) {F : E → Set (E × E)}
    (hF : ∀ p ∈ S, IsClosed (F p) ∧ interior (F p) = ∅) {G : E → Set (E × E)}
    (hG : ∀ p ∈ S, IsClosed (G p) ∧ interior (G p) = ∅) :
    ∃ a b : E, ‖a‖ < 1 ∧ ‖b‖ < 1 ∧ ∀ p ∈ S, (a, b) ∉ F p ∧ (b, a) ∉ G p := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have h1 : Dense (⋂ p ∈ S, (F p ∪ Prod.swap ⁻¹' G p)ᶜ) := by
    refine dense_biInter_of_isOpen (fun p hp => ((hF p hp).1.union
      ((hG p hp).1.preimage continuous_swap)).isOpen_compl) hS fun p hp => ?_
    have hG' : interior (Prod.swap ⁻¹' G p : Set (E × E)) = ∅ := by
      have h := (Homeomorph.prodComm E E).preimage_interior (G p)
      rw [(hG p hp).2, preimage_empty] at h
      exact h.symm
    rw [← interior_eq_empty_iff_dense_compl,
      interior_union_isClosed_of_interior_empty (hF p hp).1 hG']
    exact (hF p hp).2
  obtain ⟨⟨a, b⟩, hab, hmem⟩ := h1.inter_open_nonempty
    (ball (0 : E) 1 ×ˢ ball (0 : E) 1) (isOpen_ball.prod isOpen_ball)
    ⟨(0, 0), mem_ball_self one_pos, mem_ball_self one_pos⟩
  refine ⟨a, b, mem_ball_zero_iff.1 hab.1, mem_ball_zero_iff.1 hab.2, fun p hp => ?_⟩
  have := mem_iInter₂.1 hmem p hp
  exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩

/-- Shrinking into a neighbourhood of the centre, in general position. -/
theorem exists_shrink_centre {S K V : Set E} (hS : S.Countable) (hS1 : ∀ z ∈ S, ‖z‖ < 1)
    (hK : IsClosed K) (hK' : interior K = ∅) (hV : V ∈ 𝓝 (0 : E)) :
    ∃ (Ψ : E ≃ₜ E) (r₀ : ℝ), 0 < r₀ ∧ (∀ z, ‖z‖ ≤ r₀ → Ψ z = z) ∧ (∀ z ∈ S, ‖z‖ ≠ r₀) ∧
      (∀ z, ‖z‖ ≤ 1 → Ψ z ∈ V ∧ ‖Ψ z‖ < 1) ∧ (∀ z, ‖z‖ = 1 → Ψ z ∉ S) ∧
      (∀ z ∈ S, r₀ < ‖z‖ → Ψ z ∉ K) ∧
      ∀ z, ‖z‖ ≤ 1 → r₀ < ‖z‖ → Ψ z ∈ S → z ∉ K := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.1 hV
  have hdense : Dense ((fun z : E => ‖z‖) '' S)ᶜ := (hS.image _).dense_compl ℝ
  obtain ⟨r, hr, hr'⟩ := hdense.exists_between (lt_min hR one_pos)
  obtain ⟨r₀, hr₀, hr₀'⟩ := hdense.exists_between hr'.1
  have hr1 : r < 1 := hr'.2.trans_le (min_le_right _ _)
  set k := (r - r₀) / (1 - r₀) with hk
  have hk1 : 0 < 1 - r₀ := by linarith [hr₀'.2]
  have hkpos : 0 < k := div_pos (by linarith [hr₀'.2]) hk1
  obtain ⟨ρ, hρ, hρ'⟩ := exists_homeomorph_radial E hr₀'.1 hkpos
  have hρr : ∀ z, r₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → r₀ ≤ ‖ρ z‖ ∧ ‖ρ z‖ ≤ r := by
    intro z h1 h2
    rw [hρ' z h1]
    have h3 : k * (1 - r₀) = r - r₀ := div_mul_cancel₀ _ hk1.ne'
    constructor <;> nlinarith
  have hρs : ∀ z, r₀ < ‖z‖ → ‖z‖ < 1 → r₀ < ‖ρ z‖ ∧ ‖ρ z‖ < r := by
    intro z h1 h2
    rw [hρ' z h1.le]
    have h3 : k * (1 - r₀) = r - r₀ := div_mul_cancel₀ _ hk1.ne'
    constructor <;> nlinarith
  let χ : E → ℝ := shellWeight r₀ r
  let S₁ : Set E := ρ '' (S ∩ {z | r₀ < ‖z‖})
  let S₂ : Set E := S ∩ {z | 0 < χ z}
  have hS₁ : ∀ p ∈ S₁, 0 < χ p := by
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact shellWeight_pos_iff.2 (hρs z hz' (hS1 z hz))
  let Bad : Set E → E → Set (E × E) := fun L p =>
    {q | q ∈ closedBall (0 : E) 1 ×ˢ closedBall (0 : E) 1 ∧
      ∃ w ∈ closedBall (0 : E) r, w + χ w • q.2 = p ∧ w + χ w • q.1 ∈ L}
  have hK₂ : IsClosed (ρ '' K) ∧ interior (ρ '' K) = ∅ :=
    ⟨ρ.isClosed_image.2 hK, by rw [← ρ.image_interior, hK', image_empty]⟩
  classical
  let F : E → Set (E × E) := fun p => if 0 < χ p ∧ p ∈ S₁ then Bad K p else ∅
  let G : E → Set (E × E) := fun p => if 0 < χ p ∧ p ∈ S₂ then Bad (ρ '' K) p else ∅
  obtain ⟨a, b, ha, hb, hgood⟩ := exists_small_pair
    (S := S₁ ∪ S₂) (((hS.mono inter_subset_left).image _).union (hS.mono inter_subset_left))
    (F := F) (fun p _ => by
      by_cases h : 0 < χ p ∧ p ∈ S₁
      · simp only [F, if_pos h]
        exact isClosed_interior_eq_empty_bad hK hK' h.1
      · simp only [F, if_neg h, interior_empty, isClosed_empty, and_self])
    (G := G) fun p _ => by
      by_cases h : 0 < χ p ∧ p ∈ S₂
      · simp only [G, if_pos h]
        exact isClosed_interior_eq_empty_bad hK₂.1 hK₂.2 h.1
      · simp only [G, if_neg h, interior_empty, isClosed_empty, and_self]
  obtain ⟨τ, hτ⟩ := exists_homeomorph_shift (abs_shellWeight_sub r₀ r) ha
  obtain ⟨σ, hσ⟩ := exists_homeomorph_shift (abs_shellWeight_sub r₀ r) hb
  have hτ0 : ∀ z, χ z = 0 → τ z = z := fun z hz => by
    rw [hτ, show shellWeight r₀ r z = 0 from hz, zero_smul, add_zero]
  have hσ0 : ∀ z, χ z = 0 → σ.symm z = z := fun z hz => by
    apply σ.injective
    rw [σ.apply_symm_apply, hσ, show shellWeight r₀ r z = 0 from hz, zero_smul, add_zero]
  have hshell : ∀ p, 0 < χ p → 0 < χ (σ.symm p) ∧ 0 < χ (τ (σ.symm p)) := by
    intro p hp
    have h1 : 0 < χ (σ.symm p) := by
      refine lt_of_le_of_ne (le_max_left _ _) fun h => ?_
      have := σ.apply_symm_apply p
      rw [hσ, show shellWeight r₀ r (σ.symm p) = 0 from h.symm, zero_smul, add_zero] at this
      rw [this] at h
      exact hp.ne h
    refine ⟨h1, lt_of_le_of_ne (le_max_left _ _) fun h => ?_⟩
    have := τ.injective (hτ0 _ h.symm)
    rw [this] at h
    exact h1.ne h
  have hw : ∀ w, 0 < χ w → w ∈ closedBall (0 : E) r := fun w hw =>
    mem_closedBall_zero_iff.2 (shellWeight_pos_iff.1 hw).2.le
  have hmem : ((a, b) : E × E) ∈ closedBall (0 : E) 1 ×ˢ closedBall (0 : E) 1 :=
    ⟨mem_closedBall_zero_iff.2 ha.le, mem_closedBall_zero_iff.2 hb.le⟩
  let Ψ : E ≃ₜ E := (ρ.trans σ.symm).trans τ
  have hfix : ∀ z, ‖z‖ ≤ r₀ → Ψ z = z := by
    intro z hz
    have h0 : χ z = 0 := shellWeight_eq_zero fun h => hz.not_gt h.1
    show τ (σ.symm (ρ z)) = z
    rw [hρ z hz, hσ0 z h0, hτ0 z h0]
  have hrange : ∀ z, ‖z‖ ≤ 1 → ‖Ψ z‖ ≤ r := by
    intro z hz
    rcases le_total ‖z‖ r₀ with h | h
    · rw [hfix z h]
      exact h.trans hr₀'.2.le
    obtain ⟨h1, h2⟩ := hρr z h hz
    show ‖τ (σ.symm (ρ z))‖ ≤ r
    by_cases hp : 0 < χ (ρ z)
    · exact (shellWeight_pos_iff.1 (hshell _ hp).2).2.le
    · have h0 : χ (ρ z) = 0 := shellWeight_eq_zero fun h' => hp (shellWeight_pos_iff.2 h')
      rwa [hσ0 _ h0, hτ0 _ h0]
  refine ⟨Ψ, r₀, hr₀'.1, hfix, fun z hz h => hr₀ ⟨z, hz, h⟩, fun z hz => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact hRV (mem_ball_zero_iff.2 ((hrange z hz).trans_lt (hr'.2.trans_le (min_le_left _ _))))
  · exact (hrange z hz).trans_lt hr1
  · intro z hz hzS
    have h1 : ‖ρ z‖ = r := by
      rw [hρ' z (by linarith), hz, div_mul_cancel₀ _ hk1.ne']
      ring
    have h0 : χ (ρ z) = 0 := shellWeight_eq_zero fun h => h.2.ne h1
    refine hr ⟨ρ z, ?_, h1⟩
    change τ (σ.symm (ρ z)) ∈ S at hzS
    rwa [hσ0 _ h0, hτ0 _ h0] at hzS
  · intro z hz hz' hzK
    have hp : ρ z ∈ S₁ := ⟨z, ⟨hz, hz'⟩, rfl⟩
    have h := (hgood (ρ z) (Or.inl hp)).1
    simp only [F, if_pos (⟨hS₁ _ hp, hp⟩ : 0 < χ (ρ z) ∧ ρ z ∈ S₁)] at h
    refine h ⟨hmem, σ.symm (ρ z), hw _ (hshell _ (hS₁ _ hp)).1, ?_, ?_⟩
    · show σ.symm (ρ z) + shellWeight r₀ r (σ.symm (ρ z)) • b = ρ z
      rw [← hσ]
      exact σ.apply_symm_apply _
    · show σ.symm (ρ z) + shellWeight r₀ r (σ.symm (ρ z)) • a ∈ K
      rw [← hτ]
      exact hzK
  · intro z hz hz' hzS hzK
    obtain ⟨h1, h2⟩ := hρr z hz'.le hz
    have h1' : r₀ < ‖ρ z‖ := by
      rw [hρ' z hz'.le]
      nlinarith
    change τ (σ.symm (ρ z)) ∈ S at hzS
    rcases eq_or_lt_of_le h2 with h2 | h2
    · have h0 : χ (ρ z) = 0 := shellWeight_eq_zero fun h => h.2.ne h2
      rw [hσ0 _ h0, hτ0 _ h0] at hzS
      exact hr ⟨_, hzS, h2⟩
    obtain ⟨hs1, hs2⟩ := hshell _ (shellWeight_pos_iff.2 ⟨h1', h2⟩)
    have h := (hgood _ (Or.inr (⟨hzS, hs2⟩ : τ (σ.symm (ρ z)) ∈ S₂))).2
    simp only [G, if_pos (⟨hs2, hzS, hs2⟩ : 0 < χ (τ (σ.symm (ρ z))) ∧
      τ (σ.symm (ρ z)) ∈ S₂)] at h
    refine h ⟨⟨hmem.2, hmem.1⟩, σ.symm (ρ z), hw _ hs1, (hτ _).symm, ρ.symm (ρ z), ?_, ?_⟩
    · rwa [ρ.symm_apply_apply]
    · show ρ (ρ.symm (ρ z)) = σ.symm (ρ z) + shellWeight r₀ r (σ.symm (ρ z)) • b
      rw [ρ.apply_symm_apply, ← hσ, σ.apply_symm_apply]

/-- A homeomorphism of the space that carries `0` to a given point of the open unit ball and
keeps the unit ball and its sphere. -/
theorem exists_homeomorph_recentre {y : E} (hy : ‖y‖ < 1) :
    ∃ T : E ≃ₜ E, T 0 = y ∧ (∀ z, ‖z‖ = 1 → T z = z) ∧ ∀ z, ‖T z‖ < 1 ↔ ‖z‖ < 1 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨T, hT⟩ := exists_homeomorph_shift (φ := fun z : E => 1 - ‖z‖) (fun z w => by
    rw [show 1 - ‖z‖ - (1 - ‖w‖) = -(‖z‖ - ‖w‖) by ring, abs_neg]
    exact abs_norm_sub_norm_le z w) hy
  refine ⟨T, by rw [hT]; simp, fun z hz => by rw [hT, hz, sub_self, zero_smul, add_zero],
    fun z => ?_⟩
  rw [hT]
  constructor
  · intro h
    by_contra hz
    push Not at hz
    have h1 : ‖z‖ ≤ ‖z + (1 - ‖z‖) • y‖ + ‖(1 - ‖z‖) • y‖ :=
      norm_le_add_norm_add z ((1 - ‖z‖) • y)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)] at h1
    nlinarith [norm_nonneg y]
  · intro h
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [norm_nonneg y]

/-- Shrinking the closed unit ball into a neighbourhood of a point of the open ball, fixing a
smaller neighbourhood and in general position. -/
theorem exists_shrink {S K U : Set E} {y : E} (hy : ‖y‖ < 1) (hS : S.Countable)
    (hS1 : ∀ z ∈ S, ‖z‖ < 1) (hK : IsClosed K) (hK' : interior K = ∅) (hU : U ∈ 𝓝 y) :
    ∃ (Ψ : E ≃ₜ E) (core : Set E), IsClosed core ∧ y ∈ interior core ∧
      (∀ z ∈ core, Ψ z = z) ∧ (∀ z ∈ core, z ∈ S → z ∈ interior core) ∧
      (∀ z, ‖z‖ ≤ 1 → Ψ z ∈ U ∧ ‖Ψ z‖ < 1) ∧ (∀ z, ‖z‖ = 1 → Ψ z ∉ S) ∧
      (∀ z ∈ S, z ∉ core → Ψ z ∉ K) ∧
      ∀ z, ‖z‖ ≤ 1 → z ∉ core → Ψ z ∈ S → z ∉ K := by
  obtain ⟨T, hT0, hT1, hT⟩ := exists_homeomorph_recentre hy
  have hle : ∀ z, ‖z‖ ≤ 1 → ‖T.symm z‖ ≤ 1 := by
    intro z hz
    rcases hz.lt_or_eq with h | h
    · exact ((hT _).1 (by rwa [T.apply_symm_apply])).le
    · rw [show T.symm z = z from T.injective (by rw [T.apply_symm_apply, hT1 z h]), h]
  obtain ⟨Ψ, r₀, hr₀, hfix, hne, hin, hsph, hout, hout'⟩ := exists_shrink_centre
    (S := T ⁻¹' S) (hS.preimage T.injective) (fun z hz => (hT z).1 (hS1 _ hz))
    (hK.preimage T.continuous) (by rw [← T.preimage_interior, hK', preimage_empty])
    (V := T ⁻¹' U) (T.continuous.continuousAt.preimage_mem_nhds (hT0.symm ▸ hU))
  refine ⟨(T.symm.trans Ψ).trans T, T.symm ⁻¹' closedBall 0 r₀,
    isClosed_closedBall.preimage T.symm.continuous, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← T.symm.preimage_interior, mem_preimage,
      show T.symm y = 0 from T.injective (by rw [T.apply_symm_apply, hT0])]
    exact interior_mono ball_subset_closedBall
      (by rw [isOpen_ball.interior_eq]; exact mem_ball_self hr₀)
  · intro z hz
    show T (Ψ (T.symm z)) = z
    rw [hfix _ (mem_closedBall_zero_iff.1 hz), T.apply_symm_apply]
  · intro z hz hzS
    rw [← T.symm.preimage_interior, mem_preimage]
    refine interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_zero_iff.2 ?_)
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz) (hne _ ?_)
    rwa [mem_preimage, T.apply_symm_apply]
  · intro z hz
    obtain ⟨h1, h2⟩ := hin _ (hle z hz)
    exact ⟨h1, (hT _).2 h2⟩
  · intro z hz
    refine hsph (T.symm z) ?_
    rw [show T.symm z = z from T.injective (by rw [T.apply_symm_apply, hT1 z hz]), hz]
  · intro z hz hzc
    refine hout (T.symm z) ?_ (not_le.1 fun h => hzc (mem_closedBall_zero_iff.2 h))
    rwa [mem_preimage, T.apply_symm_apply]
  · intro z hz hzc hzS hzK
    refine hout' _ (hle z hz) (not_le.1 fun h => hzc (mem_closedBall_zero_iff.2 h)) hzS ?_
    rwa [mem_preimage, T.apply_symm_apply]

end DecompositionSpace.BallToBall
