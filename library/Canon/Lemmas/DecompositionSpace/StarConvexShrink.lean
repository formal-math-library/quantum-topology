import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Shrinking a star-shaped set among a null family

In a finite-dimensional real normed space a compact star-shaped set can be squeezed to arbitrarily
small diameter by a homeomorphism supported in a prescribed neighbourhood, in such a way that
each member of a null family of compact sets missing it is either left fixed or ends small.
The homeomorphism is a radial compression whose factor is a staircase function of the distance
to the star-shaped set.
-/

open Set Metric Function

namespace DecompositionSpace

/-- A compact subset of a metric space shrinks in null families: it can be made as small as
desired by a homeomorphism supported near it, so that every member of a given null family of
compact sets disjoint from it is either fixed pointwise or ends small. -/
def ShrinksInNullFamilies {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  ∀ 𝓛 : Set (Set X), (∀ L ∈ 𝓛, IsCompact L ∧ Disjoint L K) →
    (∀ δ : ℝ, 0 < δ → {L ∈ 𝓛 | δ ≤ diam L}.Finite) →
    ∀ U : Set X, IsOpen U → K ⊆ U → ∀ ε : ℝ, 0 < ε →
      ∃ h : X ≃ₜ X, EqOn h id Uᶜ ∧ (∀ x ∈ K, ∀ y ∈ K, dist (h x) (h y) ≤ ε) ∧
        ∀ L ∈ 𝓛, EqOn h id L ∨ ∀ x ∈ L, ∀ y ∈ L, dist (h x) (h y) ≤ ε

/-- The piecewise linear ramp from `0` at `a` to `1` at `b`. -/
noncomputable def ramp (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

theorem ramp_nonneg (a b t : ℝ) : 0 ≤ ramp a b t := le_max_left _ _

theorem ramp_le_one (a b t : ℝ) : ramp a b t ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem ramp_mono {a b : ℝ} (hab : a ≤ b) : Monotone (ramp a b) := fun s t hst =>
  max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) (by linarith)))

theorem ramp_of_le {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) : ramp a b t = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

theorem ramp_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : ramp a b t = 1 := by
  have h : 1 ≤ (t - a) / (b - a) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  simp [ramp, min_eq_left h]

@[fun_prop]
theorem continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp; fun_prop

/-- A staircase along a decreasing sequence of levels: it vanishes at zero, equals one beyond the
top level, and its increase over an interval is at most twice the reciprocal of the number of
steps, provided the interval never spans a whole step. -/
theorem exists_staircase {r : ℕ → ℝ} (hr0 : ∀ i, 0 < r i) (hr : ∀ i, r (i + 1) < r i)
    {n : ℕ} (hn : 0 < n) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ Monotone ψ ∧ ψ 0 = 0 ∧ (∀ t, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t, r 0 ≤ t → ψ t = 1) ∧
      ∀ a b, a ≤ b → (∀ i, a < r (i + 1) → b < r i) → ψ b - ψ a ≤ 2 / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hanti : Antitone r := antitone_nat_of_succ_le fun i => (hr i).le
  refine ⟨fun t => (∑ i ∈ Finset.range n, ramp (r (i + 1)) (r i) t) / n,
    by fun_prop, ?_, ?_, fun t => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro s t hst
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun i _ => ramp_mono (hr i).le hst) hn'.le
  · simp [Finset.sum_eq_zero fun i _ => ramp_of_le (hr i).le (hr0 (i + 1)).le]
  · exact div_nonneg (Finset.sum_nonneg fun i _ => ramp_nonneg _ _ _) hn'.le
  · rw [div_le_one hn']
    simpa using Finset.sum_le_card_nsmul (Finset.range n)
      (fun i => ramp (r (i + 1)) (r i) t) 1 fun i _ => ramp_le_one _ _ _
  · intro t ht
    rw [div_eq_one_iff_eq hn'.ne', Finset.sum_congr rfl fun i _ =>
      ramp_of_ge (hr i) ((hanti (Nat.zero_le i)).trans ht)]
    simp
  · intro a b hab hspan
    rw [← sub_div, ← Finset.sum_sub_distrib]
    refine div_le_div_of_nonneg_right ?_ hn'.le
    set S := (Finset.range n).filter fun i => a < r i ∧ r (i + 1) < b with hS
    have hcard : S.card ≤ 2 := by
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h]
      · obtain ⟨m, hm, hmin⟩ := S.exists_min_image id h
        refine (Finset.card_le_card (t := {m, m + 1}) fun j hj => ?_).trans Finset.card_le_two
        have hmj : m ≤ j := hmin j hj
        simp only [hS, Finset.mem_filter] at hm hj
        by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        have h2 : m + 1 + 1 ≤ j := by omega
        exact (hspan (m + 1) (hj.2.1.trans_le (hanti h2))).not_ge hm.2.2.le
    calc ∑ i ∈ Finset.range n, (ramp (r (i + 1)) (r i) b - ramp (r (i + 1)) (r i) a)
        = ∑ i ∈ S, (ramp (r (i + 1)) (r i) b - ramp (r (i + 1)) (r i) a) := by
          refine (Finset.sum_filter_of_ne fun i _ hne => ?_).symm
          by_contra hc
          apply hne
          rcases not_and_or.mp hc with h | h <;> push Not at h
          · rw [ramp_of_ge (hr i) h, ramp_of_ge (hr i) (h.trans hab), sub_self]
          · rw [ramp_of_le (hr i).le h, ramp_of_le (hr i).le (hab.trans h), sub_self]
      _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          linarith [ramp_le_one (r (i + 1)) (r i) b, ramp_nonneg (r (i + 1)) (r i) a]
      _ ≤ 2 := by
          rw [Finset.sum_const, nsmul_one]
          exact_mod_cast hcard

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance to a star-shaped set does not increase along segments towards the centre. -/
theorem infDist_add_smul_sub_le {K : Set E} {c : E} (hK : StarConvex ℝ c K) (hne : K.Nonempty)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (x : E) :
    infDist (c + t • (x - c)) K ≤ infDist x K := by
  refine (le_infDist hne).mpr fun k hk => ?_
  calc infDist (c + t • (x - c)) K
      ≤ dist (c + t • (x - c)) (c + t • (k - c)) :=
        infDist_le_dist_of_mem (hK.add_smul_sub_mem hk ht0 ht1)
    _ = t * dist x k := by
        rw [dist_add_left, dist_smul₀, dist_sub_right, Real.norm_of_nonneg ht0]
    _ ≤ dist x k := mul_le_of_le_one_left dist_nonneg ht1

/-- A radial compression, by a factor bounded below by a positive number which does not increase
towards the centre, is a homeomorphism. -/
theorem exists_radial_homeomorph [FiniteDimensional ℝ E] {s : E → ℝ} (hs : Continuous s) {c : E}
    {η : ℝ} (hη : 0 < η) (hlo : ∀ x, η ≤ s x)
    (hrad : ∀ x, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → s (c + t • (x - c)) ≤ s x) :
    ∃ h : E ≃ₜ E, ∀ x, h x = c + s x • (x - c) := by
  set φ : E → E := fun x => c + s x • (x - c) with hφ
  have hpos : ∀ x, 0 < s x := fun x => hη.trans_le (hlo x)
  have hcont : Continuous φ := by fun_prop
  have hinj : Injective φ := by
    suffices H : ∀ x y, s x ≤ s y → φ x = φ y → x = y by
      intro x y hxy
      rcases le_total (s x) (s y) with h | h
      exacts [H x y h hxy, (H y x h hxy.symm).symm]
    intro x y hle hxy
    have hxy' : s x • (x - c) = s y • (y - c) := add_left_cancel hxy
    have hy : y = c + (s x / s y) • (x - c) := by
      rw [div_eq_inv_mul, mul_smul, hxy', inv_smul_smul₀ (hpos y).ne']; abel
    have hle' : s y ≤ s x := by
      conv_lhs => rw [hy]
      exact hrad x _ (div_nonneg (hpos x).le (hpos y).le) ((div_le_one (hpos y)).mpr hle)
    rw [hy, le_antisymm hle hle', div_self (hpos y).ne', one_smul]; abel
  have hsurj : Surjective φ := by
    intro z
    obtain ⟨t, -, ht⟩ : ∃ t ∈ Icc 0 η⁻¹, t * s (c + t • (z - c)) = 1 := by
      refine intermediate_value_Icc (inv_nonneg.mpr hη.le)
        (f := fun t => t * s (c + t • (z - c))) (Continuous.continuousOn (by fun_prop))
        ⟨by simp, ?_⟩
      calc (1 : ℝ) = η⁻¹ * η := (inv_mul_cancel₀ hη.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlo _) (inv_nonneg.mpr hη.le)
    refine ⟨c + t • (z - c), ?_⟩
    simp only [hφ, add_sub_cancel_left, smul_smul, mul_comm (s _) t, ht, one_smul]
    abel
  have hproper : IsProperMap φ := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hcont, fun C hC => ?_⟩
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall c
    refine (isCompact_closedBall c (R / η)).of_isClosed_subset
      (hC.isClosed.preimage hcont) fun x hx => ?_
    have h := hR hx
    rw [mem_closedBall, dist_eq_norm, hφ] at h
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos x).le] at h
    rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hη]
    nlinarith [mul_le_mul_of_nonneg_left (hlo x) (norm_nonneg (x - c))]
  exact ⟨(Equiv.ofBijective φ ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hcont
    hproper.isClosedMap, fun x => rfl⟩

/-- The members of a null family of compact sets, all missing a compact set `K`, that get close
to `K` have small diameter. -/
theorem exists_thickening_avoids {X : Type*} [MetricSpace X] {K : Set X} (hK : IsCompact K)
    {𝓛 : Set (Set X)} (h𝓛 : ∀ L ∈ 𝓛, IsCompact L ∧ Disjoint L K)
    (hnull : ∀ δ : ℝ, 0 < δ → {L ∈ 𝓛 | δ ≤ diam L}.Finite) {δ : ℝ} (hδ : 0 < δ)
    {U : Set X} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r > 0, thickening r K ⊆ U ∧ ∀ L ∈ 𝓛, δ ≤ diam L → Disjoint (thickening r K) L := by
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open
    (hU.inter ((hnull δ hδ).isClosed_biUnion fun L hL => (h𝓛 L hL.1).1.isClosed).isOpen_compl)
    (fun x hx => ⟨hKU hx, by
      simp only [mem_compl_iff, mem_iUnion₂, not_exists]
      exact fun L hL hxL => disjoint_left.mp (h𝓛 L hL.1).2 hxL hx⟩)
  refine ⟨r, hr, fun x hx => (hsub hx).1, fun L hL hd => disjoint_left.mpr fun x hx hxL => ?_⟩
  exact (hsub hx).2 (mem_biUnion (show L ∈ {L ∈ 𝓛 | δ ≤ diam L} from ⟨hL, hd⟩) hxL)

/-- A compact star-shaped set in a finite-dimensional space shrinks in null families. -/
theorem shrinksInNullFamilies_starConvex [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K)
    {c : E} (hstar : StarConvex ℝ c K) : ShrinksInNullFamilies K := by
  intro 𝓛 h𝓛 hnull U hU hKU ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl E, fun x _ => rfl, by simp, fun L _ => Or.inl fun x _ => rfl⟩
  obtain ⟨R₀, hR₀pos, hR₀⟩ := hK.isBounded.subset_closedBall_lt 0 c
  set R := R₀ + 1 with hR
  have hRpos : 0 < R := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R / ε)
  have hn0' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hn0'
  have hnε : R * (2 / n) ≤ ε / 2 := by
    rw [div_lt_iff₀ hε] at hn
    rw [← mul_div_assoc, div_le_iff₀ hn0']
    linarith
  set f : E → ℝ := fun x => infDist x K with hf
  have hfc : Continuous f := continuous_infDist_pt K
  obtain ⟨r₁, hr₁, hr₁U, hr₁L⟩ := exists_thickening_avoids hK h𝓛 hnull (half_pos hε) hU hKU
  have step : ∀ a : {a : ℝ // 0 < a}, ∃ b : {b : ℝ // 0 < b}, b.1 < a.1 ∧
      ∀ L ∈ 𝓛, ∀ x ∈ L, ∀ y ∈ L, f x < b.1 → f y < a.1 := by
    rintro ⟨a, ha⟩
    obtain ⟨b, hb, -, hbL⟩ := exists_thickening_avoids hK h𝓛 hnull (half_pos ha) isOpen_univ
      (subset_univ K)
    refine ⟨⟨min b (a / 2), lt_min hb (half_pos ha)⟩,
      (min_le_right _ _).trans_lt (half_lt_self ha), fun L hL x hx y hy hlt => ?_⟩
    by_contra hc
    push Not at hc
    have h1 : f y ≤ f x + dist y x := infDist_le_infDist_add_dist
    have h2 : dist y x ≤ diam L := dist_le_diam_of_mem (h𝓛 L hL).1.isBounded hy hx
    have h3 : f x < a / 2 := hlt.trans_le (min_le_right _ _)
    exact disjoint_left.mp (hbL L hL (by simp only at hc; linarith))
      ((mem_thickening_iff_infDist_lt hne).mpr (hlt.trans_le (min_le_left _ _))) hx
  choose g hg1 hg2 using step
  set r : ℕ → {a : ℝ // 0 < a} := fun i => g^[i] ⟨min r₁ 1, lt_min hr₁ one_pos⟩ with hrdef
  have hrsucc : ∀ i, r (i + 1) = g (r i) := fun i => by
    simp only [hrdef, Function.iterate_succ_apply']
  obtain ⟨ψ, hψc, hψm, hψ0, hψI, hψ1, hψspan⟩ := exists_staircase (r := fun i => (r i).1)
    (fun i => (r i).2) (fun i => by simpa [hrsucc] using hg1 (r i)) hn0
  set η : ℝ := min 1 (ε / (2 * R)) with hηdef
  have hηpos : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  set s : E → ℝ := fun x => η + (1 - η) * ψ (f x) with hsdef
  have hs_lo : ∀ x, η ≤ s x := fun x =>
    le_add_of_nonneg_right (mul_nonneg (by linarith) (hψI _).1)
  have hs_hi : ∀ x, s x ≤ 1 := fun x => by
    have := mul_le_mul_of_nonneg_left (hψI (f x)).2 (by linarith : (0 : ℝ) ≤ 1 - η)
    simp only [hsdef]; linarith
  have hmono : ∀ x y, f x ≤ f y → s x ≤ s y := fun x y hle =>
    add_le_add_right (mul_le_mul_of_nonneg_left (hψm hle) (by linarith)) η
  obtain ⟨h, hh⟩ := exists_radial_homeomorph (s := s) (c := c)
    (by fun_prop) hηpos hs_lo
    fun x t ht0 ht1 => hmono _ _ (infDist_add_smul_sub_le hstar hne ht0 ht1 x)
  have hfix : ∀ x, (r 0).1 ≤ f x → h x = x := fun x hx => by
    rw [hh]; simp [hsdef, hψ1 _ hx]
  have hr0r : (r 0).1 ≤ r₁ ∧ (r 0).1 ≤ 1 := ⟨min_le_left _ _, min_le_right _ _⟩
  have hnorm : ∀ x, f x < 1 → ‖x - c‖ ≤ R := fun x hx => by
    obtain ⟨k, hk, hxk⟩ := (infDist_lt_iff hne).mp hx
    have h' := mem_closedBall.mp (hR₀ hk)
    rw [← dist_eq_norm]
    linarith [dist_triangle x k c]
  refine ⟨h, fun x hx => hfix x ?_, fun x hx y hy => ?_, fun L hL => ?_⟩
  · by_contra hc
    exact hx (hr₁U ((mem_thickening_iff_infDist_lt hne).mpr
      ((not_le.mp hc).trans_le hr0r.1)))
  · have hx0 : s x = η := by simp [hsdef, hf, infDist_zero_of_mem hx, hψ0]
    have hy0 : s y = η := by simp [hsdef, hf, infDist_zero_of_mem hy, hψ0]
    rw [hh, hh, hx0, hy0, dist_add_left, dist_smul₀, dist_sub_right,
      Real.norm_of_nonneg hηpos.le]
    calc η * dist x y ≤ (ε / (2 * R)) * (2 * R) := by
          refine mul_le_mul (min_le_right _ _) ?_ dist_nonneg (by positivity)
          linarith [dist_triangle_right x y c, mem_closedBall.mp (hR₀ hx),
            mem_closedBall.mp (hR₀ hy)]
      _ = ε := div_mul_cancel₀ _ (by positivity)
  · by_cases hfar : ∀ x ∈ L, (r 0).1 ≤ f x
    · exact Or.inl fun x hx => hfix x (hfar x hx)
    right
    push Not at hfar
    obtain ⟨z, hz, hzr⟩ := hfar
    have hsmall : diam L < ε / 2 := by
      by_contra hc
      exact disjoint_left.mp (hr₁L L hL (not_lt.mp hc))
        ((mem_thickening_iff_infDist_lt hne).mpr (hzr.trans_le hr0r.1)) hz
    suffices H : ∀ x ∈ L, ∀ y ∈ L, f x ≤ f y → dist (h x) (h y) ≤ ε by
      intro x hx y hy
      rcases le_total (f x) (f y) with hle | hle
      · exact H x hx y hy hle
      · rw [dist_comm]; exact H y hy x hx hle
    intro x hx y hy hle
    have hd : dist x y ≤ diam L := dist_le_diam_of_mem (h𝓛 L hL).1.isBounded hx hy
    rcases le_or_gt (r 0).1 (f x) with hx0 | hx0
    · rw [hfix x hx0, hfix y (hx0.trans hle)]; linarith
    have hds : |s x - s y| ≤ 2 / n := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmono x y hle))]
      have h1 := hψspan (f x) (f y) hle fun i hi =>
        hg2 (r i) L hL x hx y hy (by simpa [hrsucc] using hi)
      have h2 : (0 : ℝ) ≤ ψ (f y) - ψ (f x) := sub_nonneg.mpr (hψm hle)
      calc s y - s x = (1 - η) * (ψ (f y) - ψ (f x)) := by simp only [hsdef]; ring
        _ ≤ 1 * (ψ (f y) - ψ (f x)) := mul_le_mul_of_nonneg_right (by linarith) h2
        _ ≤ _ := by linarith
    rw [hh, hh, dist_add_left, dist_eq_norm]
    calc ‖s x • (x - c) - s y • (y - c)‖
        = ‖(s x - s y) • (x - c) + s y • (x - y)‖ := by congr 1; module
      _ ≤ |s x - s y| * ‖x - c‖ + |s y| * ‖x - y‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ 2 / n * R + 1 * dist x y := by
          rw [dist_eq_norm]
          refine add_le_add (mul_le_mul hds (hnorm x (hx0.trans_le hr0r.2)) (norm_nonneg _)
            (by positivity)) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [abs_of_nonneg (hηpos.le.trans (hs_lo y))]
          exact hs_hi y
      _ ≤ ε := by linarith

end DecompositionSpace
