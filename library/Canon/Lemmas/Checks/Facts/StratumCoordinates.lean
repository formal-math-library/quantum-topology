/-
The coordinates near a stratum of the compactified configurations reach all nearby configurations.
-/
import Canon.Manifold.ConfigurationExtension

/-!
# The coordinates near a stratum point

Axelrod and Singer describe the compactified configurations near a point of an open stratum by a
nearby point of the stratum and one scale for each set of its nested family.  Here it is proved that
every nested family has a stratum point, and that near each of them all configurations have such
coordinates: if the points of a configuration tend to those of the stratum point and its screens at
the sets of the family tend to the given screens, then its coordinates tend to those of the stratum
point, and all its scales are positive.

## Main results

* `Checks.StratumCoordinates.exists_isStratumPoint`: the open stratum of every nested family has a
  point.
* `Checks.StratumCoordinates.exists_coordinates`: near a stratum point every configuration has
  coordinates.
-/

open Filter Manifold
open scoped Topology

namespace Checks.StratumCoordinates

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {𝒮 : Finset (Finset (Fin m))}

/-- The points of the block of `i` are `i` and the points that share a set of the family with it. -/
theorem mem_nestedBlock {i j : Fin m} :
    j ∈ nestedBlock 𝒮 i ↔ j = i ∨ ∃ S ∈ 𝒮, i ∈ S ∧ j ∈ S := by
  simp [nestedBlock, and_assoc]

/-- The differences between the values at the child of `i` and at the set, summed over the sets that
contain `i`, leave the value at `i` alone less the value at its block. -/
theorem sum_nestedChild_sub {V : Type*} [AddCommGroup V]
    (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (g : Finset (Fin m) → V) (i : Fin m) :
    ∑ S ∈ 𝒮, (if i ∈ S then g (nestedChild 𝒮 S i) - g S else 0) =
      g {i} - g (nestedBlock 𝒮 i) := by
  revert hn
  refine Finset.induction_on_max_value Finset.card 𝒮 (fun _ => by simp [nestedBlock])
    fun A s hA hmax ih hn => ?_
  have hs := ih fun S hS T hT => hn S (Finset.mem_insert_of_mem hS) T (Finset.mem_insert_of_mem hT)
  have hchild : ∀ S ∈ s, nestedChild (insert A s) S i = nestedChild s S i := fun S hS => by
    rw [nestedChild, nestedChild, Finset.filter_insert, if_neg]
    exact fun h => absurd (Finset.card_lt_card h) (hmax S hS).not_gt
  rw [Finset.sum_insert hA, Finset.sum_congr rfl fun S hS => by rw [hchild S hS], hs]
  by_cases hi : i ∈ A
  · have hsub : ∀ T ∈ s, i ∈ T → T ⊂ A := fun T hT hiT => by
      rcases hn T (Finset.mem_insert_of_mem hT) A (Finset.mem_insert_self _ _) with h | h | h
      · exact h.ssubset_of_ne fun h' => hA (h' ▸ hT)
      · exact absurd (Finset.eq_of_subset_of_card_le h (hmax T hT)) fun h' => hA (h' ▸ hT)
      · exact absurd hi (Finset.disjoint_left.1 h hiT)
    have h1 : nestedChild (insert A s) A i = nestedBlock s i := by
      ext j
      simp only [nestedChild, mem_nestedBlock, Finset.mem_filter, Finset.mem_insert]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨T, ⟨rfl | hT, hTA⟩, h⟩
        · exact absurd hTA (ssubset_irrefl _)
        · exact ⟨T, hT, h⟩
      · rintro ⟨T, hT, h⟩
        exact ⟨T, ⟨Or.inr hT, hsub T hT h.1⟩, h⟩
    have h2 : nestedBlock (insert A s) i = A := by
      ext j
      rw [mem_nestedBlock]
      constructor
      · rintro (rfl | ⟨T, hT, hiT, hjT⟩)
        · exact hi
        · rcases Finset.mem_insert.1 hT with rfl | hT
          · exact hjT
          · exact (hsub T hT hiT).subset hjT
      · exact fun hj => Or.inr ⟨A, Finset.mem_insert_self _ _, hi, hj⟩
    rw [if_pos hi, h1, h2]
    abel
  · have h2 : nestedBlock (insert A s) i = nestedBlock s i := by
      ext j
      simp only [mem_nestedBlock, Finset.mem_insert]
      refine or_congr_right ⟨?_, fun ⟨T, hT, h⟩ => ⟨T, Or.inr hT, h⟩⟩
      rintro ⟨T, rfl | hT, h⟩
      · exact absurd h.1 hi
      · exact ⟨T, hT, h⟩
    rw [if_neg hi, h2, zero_add]

/-- A configuration is the sum of its means over the blocks and of its projections to the screens
of the family. -/
theorem blockMean_add_sum_screenProjection
    (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (y : Fin m → E₃) (i : Fin m) :
    blockMean (nestedBlock 𝒮 i) y + ∑ S : ↥𝒮, screenProjection 𝒮 S.1 y i = y i := by
  have h := sum_nestedChild_sub hn (fun A => blockMean A y) i
  have h1 : blockMean {i} y = y i := by simp [blockMean]
  rw [Finset.sum_coe_sort 𝒮 fun S => screenProjection 𝒮 S y i]
  simp only [screenProjection]
  rw [h, h1]
  abel

/-- Positive numbers, one for each set of a family, are the products of the scales of the larger
sets for some positive scales. -/
theorem exists_scaleProduct_eq (r : ↥𝒮 → ℝ) (hr : ∀ S, 0 < r S) :
    ∃ t : ↥𝒮 → ℝ, (∀ S, 0 < t S) ∧ ∀ S, scaleProduct t S = r S := by
  have key : ∀ ρ : Finset (Fin m) → ℝ, (∀ S, 0 < ρ S) → ∃ t : Finset (Fin m) → ℝ,
      (∀ S, 0 < t S) ∧ ∀ S ∈ 𝒮, (∏ T ∈ 𝒮, if S ⊆ T then t T else 1) = ρ S := by
    intro ρ hρ
    refine Finset.induction_on_min_value Finset.card 𝒮 ⟨fun _ => 1, by simp, by simp⟩
      fun A s hA hmin ih => ?_
    obtain ⟨t, ht, hts⟩ := ih
    have hpos : 0 < ∏ T ∈ s, if A ⊆ T then t T else 1 :=
      Finset.prod_pos fun T _ => by split_ifs <;> simp [ht]
    have hne : ∀ T ∈ s, T ≠ A := fun T hT h => hA (h ▸ hT)
    have hcongr : ∀ S, (∏ T ∈ s, if S ⊆ T then Function.update t A
        (ρ A / ∏ T ∈ s, if A ⊆ T then t T else 1) T else 1) = ∏ T ∈ s, if S ⊆ T then t T else 1 :=
      fun S => Finset.prod_congr rfl fun T hT => by rw [Function.update_of_ne (hne T hT)]
    refine ⟨Function.update t A (ρ A / ∏ T ∈ s, if A ⊆ T then t T else 1), fun S => ?_,
      fun S hS => ?_⟩
    · by_cases h : S = A
      · rw [h, Function.update_self]
        exact div_pos (hρ A) hpos
      · rw [Function.update_of_ne h]
        exact ht S
    · rw [Finset.prod_insert hA, hcongr]
      rcases Finset.mem_insert.1 hS with rfl | hS
      · rw [if_pos subset_rfl, Function.update_self, div_mul_cancel₀ _ hpos.ne']
      · rw [if_neg, one_mul, hts S hS]
        exact fun h => hne S hS (Finset.eq_of_subset_of_card_le h (hmin S hS))
  obtain ⟨t, ht, h⟩ := key (fun S => if h : S ∈ 𝒮 then r ⟨S, h⟩ else 1) fun S => by
    split_ifs <;> simp [hr]
  refine ⟨fun S => t S.1, fun S => ht _, fun S => ?_⟩
  rw [scaleProduct, Finset.prod_coe_sort 𝒮 fun T => if S.1 ⊆ T then t T else 1, h S.1 S.2,
    dif_pos S.2]

/-- The scale of a set is the quotient of the products of the scales at the set and at the next
larger set. -/
theorem lt_of_scaleProduct_lt (h2 : ∀ S ∈ 𝒮, S.Nonempty)
    (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) {t : ↥𝒮 → ℝ} (ht : ∀ S, 0 < t S) {ε : ℝ}
    (h : ∀ S, scaleProduct t S < ε)
    (h' : ∀ S T : ↥𝒮, S.1 ⊂ T.1 → scaleProduct t S < ε * scaleProduct t T) (S : ↥𝒮) : t S < ε := by
  by_cases hS : ∃ T ∈ 𝒮, S.1 ⊂ T
  · obtain ⟨R, hR, hmin⟩ := (𝒮.filter (S.1 ⊂ ·)).exists_min_image Finset.card
      (hS.imp fun T hT => Finset.mem_filter.2 hT)
    obtain ⟨hR𝒮, hSR⟩ := Finset.mem_filter.1 hR
    have hiff : ∀ T : ↥𝒮, T ≠ S → (S.1 ⊆ T.1 ↔ R ⊆ T.1) := fun T hT => by
      refine ⟨fun hST => ?_, hSR.subset.trans⟩
      have hST' : S.1 ⊂ T.1 := hST.ssubset_of_ne fun h => hT (Subtype.ext h.symm)
      rcases hn R hR𝒮 T.1 T.2 with hRT | hTR | hd
      · exact hRT
      · exact (Finset.eq_of_subset_of_card_le hTR
          (hmin T.1 (Finset.mem_filter.2 ⟨T.2, hST'⟩))).ge
      · obtain ⟨i, hi⟩ := h2 S.1 S.2
        exact absurd (hST hi) (Finset.disjoint_left.1 hd (hSR.subset hi))
    have hprod : scaleProduct t S = t S * scaleProduct t ⟨R, hR𝒮⟩ := by
      have h1 : t S = ∏ T : ↥𝒮, if T = S then t T else 1 := by simp
      rw [h1, scaleProduct, scaleProduct, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun T _ => ?_
      by_cases hT : T = S
      · rw [hT, if_pos subset_rfl, if_pos rfl, if_neg hSR.2, mul_one]
      · rw [if_neg hT, one_mul]
        exact if_congr (hiff T hT) rfl rfl
    have hpos : 0 < scaleProduct t ⟨R, hR𝒮⟩ :=
      Finset.prod_pos fun T _ => by split_ifs <;> simp [ht]
    exact lt_of_mul_lt_mul_right (hprod ▸ h' S ⟨R, hR𝒮⟩ hSR) hpos.le
  · have hprod : scaleProduct t S = t S := by
      rw [scaleProduct, Finset.prod_eq_single S, if_pos subset_rfl]
      · exact fun T _ hT => if_neg fun hST =>
          hS ⟨T.1, T.2, hST.ssubset_of_ne fun h => hT (Subtype.ext h.symm)⟩
      · simp
    exact hprod ▸ h S

/-- On a set where one configuration is another one moved and stretched, their means over a part of
the set are related in the same way. -/
theorem blockMean_affine {A : Finset (Fin m)} (hA : A.Nonempty)
    {v w : Fin m → E₃} {a : E₃} {κ : ℝ}
    (h : ∀ j ∈ A, w j = a + κ • v j) : blockMean A w = a + κ • blockMean A v := by
  have h0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  rw [blockMean, blockMean, Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const,
    ← Finset.smul_sum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h0,
    one_smul, smul_comm]

/-- The projection to the screens does not see translations. -/
theorem screenProjection_affine {S : Finset (Fin m)} {v w : Fin m → E₃}
    {a : E₃} {κ : ℝ} (h : ∀ j ∈ S, w j = a + κ • v j) (i : Fin m) :
    screenProjection 𝒮 S w i = κ • screenProjection 𝒮 S v i := by
  unfold screenProjection
  split_ifs with hi
  · have hc : nestedChild 𝒮 S i ⊆ S := fun j hj => by
      rcases mem_nestedBlock.1 hj with rfl | ⟨T, hT, -, hjT⟩
      · exact hi
      · exact (Finset.mem_filter.1 hT).2.subset hjT
    rw [blockMean_affine (A := nestedChild 𝒮 S i) ⟨i, Finset.mem_insert_self _ _⟩
        fun j hj => h j (hc hj), blockMean_affine ⟨i, hi⟩ h, smul_sub]
    abel
  · rw [smul_zero]

/-- The length of the projection to the screens at a set, by which a screen is normalised. -/
noncomputable def spread (𝒮 : Finset (Finset (Fin m))) (S : Finset (Fin m))
    (v : Fin m → E₃) : ℝ :=
  Real.sqrt (∑ j ∈ S, ‖screenProjection 𝒮 S v j‖ ^ 2)

/-- The length of the projection to the screens scales with the configuration. -/
theorem spread_affine {S : Finset (Fin m)} {v w : Fin m → E₃}
    {a : E₃} {κ : ℝ} (hκ : 0 ≤ κ) (h : ∀ j ∈ S, w j = a + κ • v j) :
    spread 𝒮 S w = κ * spread 𝒮 S v := by
  simp only [spread, screenProjection_affine h, norm_smul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg κ), Real.norm_of_nonneg hκ]

/-- The normalised screen does not see translations and positive dilations. -/
theorem normalisedScreen_affine {S : Finset (Fin m)} {v w : Fin m → E₃}
    {a : E₃} {κ : ℝ} (hκ : 0 < κ) (h : ∀ j ∈ S, w j = a + κ • v j) (i : Fin m) :
    normalisedScreen 𝒮 S w i = normalisedScreen 𝒮 S v i := by
  change (spread 𝒮 S w)⁻¹ • _ = (spread 𝒮 S v)⁻¹ • _
  rw [spread_affine hκ.le h, screenProjection_affine h, smul_smul, mul_inv, mul_right_comm,
    inv_mul_cancel₀ hκ.ne', one_mul]

/-- The projections to the screens depend continuously on the configuration. -/
theorem continuous_spread (S : Finset (Fin m)) : Continuous (spread 𝒮 S) := by
  have h : ∀ i, Continuous fun v : Fin m → E₃ => screenProjection 𝒮 S v i := by
    intro i
    unfold screenProjection blockMean
    split_ifs <;> fun_prop
  unfold spread
  fun_prop

/-- A configuration that is constant on a set has no projection to the screens there. -/
theorem spread_eq_zero {S : Finset (Fin m)} {v : Fin m → E₃}
    (h : ∀ i ∈ S, ∀ j ∈ S, v i = v j) : spread 𝒮 S v = 0 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨l, hl⟩
  · simp [spread]
  · rw [spread_affine (v := v) (a := v l) le_rfl fun j hj => by simp [h j hj l hl], zero_mul]

section StratumPoint

variable {M : Type*} {x : Fin m → M} {u : ↥𝒮 → Fin m → E₃}

/-- The screens of a stratum point have length one. -/
theorem spread_self (hp : IsStratumPoint 𝒮 x u) (S : ↥𝒮) : spread 𝒮 S.1 (u S) = 1 := by
  have h : ∀ i ∈ S.1, screenProjection 𝒮 S.1 (u S) i = u S i := fun i hi => by
    have h1 : blockMean (nestedChild 𝒮 S.1 i) (u S) = u S i := by
      rw [blockMean_affine (A := nestedChild 𝒮 S.1 i) (v := u S) (a := u S i) (κ := 0)
        ⟨i, Finset.mem_insert_self _ _⟩]
      · simp
      · intro j hj
        rcases mem_nestedBlock.1 hj with rfl | ⟨T, hT, hiT, hjT⟩
        · simp
        · obtain ⟨hT, hTS⟩ := Finset.mem_filter.1 hT
          simp [hp.constant S T hT hTS j hjT i hiT]
    rw [screenProjection, if_pos hi, h1, blockMean, hp.sum_eq_zero S, smul_zero, sub_zero]
  rw [spread, Finset.sum_congr rfl fun i hi => by rw [h i hi], hp.norm_eq_one S, Real.sqrt_one]

/-- Where the screen of a configuration at a set is not zero, the configuration is there the screen,
moved and stretched. -/
theorem exists_affine_normalisedScreen {S : Finset (Fin m)} {y : Fin m → E₃}
    {T : Finset (Finset (Fin m))} (h : 0 < spread T S (normalisedScreen ∅ S y)) :
    ∃ (a : E₃) (κ : ℝ), 0 < κ ∧
      ∀ j ∈ S, y j = a + κ • normalisedScreen ∅ S y j := by
  have hpos : 0 < spread ∅ S y := by
    refine (Real.sqrt_nonneg _).lt_of_ne fun h0 => h.ne' (spread_eq_zero fun i _ j _ => ?_)
    change (spread ∅ S y)⁻¹ • _ = (spread ∅ S y)⁻¹ • _
    rw [spread, ← h0, inv_zero, zero_smul, zero_smul]
  refine ⟨blockMean S y, spread ∅ S y, hpos, fun j hj => ?_⟩
  change _ = _ + _ • (spread ∅ S y)⁻¹ • screenProjection ∅ S y j
  rw [smul_inv_smul₀ hpos.ne', screenProjection, if_pos hj]
  simp [nestedChild, nestedBlock, blockMean]

/-- **The coordinates near a stratum point reach all nearby configurations.**  If the points of a
configuration tend to those of the stratum point and its screens at the sets of the family tend to
the given screens, then the configuration has coordinates that tend to those of the stratum point,
and all its scales are positive. -/
theorem exists_coordinates {z : Fin m → E₃} (hp : IsStratumPoint 𝒮 z u)
    {l : Filter (Fin m → E₃)} (hl : l ≤ 𝓝 z)
    (hs : ∀ S : ↥𝒮, Tendsto (normalisedScreen ∅ S.1) l (𝓝 (u S))) :
    ∃ q : (Fin m → E₃) → StratumParameters 𝒮, Tendsto q l (𝓝 (z, u, 0)) ∧
      ∀ᶠ y in l, (∀ S, 0 < (q y).2.2 S) ∧ stratumDisplacement (q y) = y := by
  classical
  have hpos : ∀ᶠ y in l, ∀ S : ↥𝒮, 0 < spread 𝒮 S.1 (normalisedScreen ∅ S.1 y) := by
    refine eventually_all.2 fun S => ((continuous_spread S.1).continuousAt.tendsto.comp
      (hs S)).eventually_const_lt ?_
    rw [spread_self hp]
    exact one_pos
  have hpos' : ∀ᶠ y in l, ∀ S : ↥𝒮, 0 < spread 𝒮 S.1 y := by
    filter_upwards [hpos] with y hy S
    obtain ⟨a, κ, hκ, h⟩ := exists_affine_normalisedScreen (hy S)
    rw [spread_affine hκ.le h]
    exact mul_pos hκ (hy S)
  have hex : ∀ y : Fin m → E₃, ∃ t : ↥𝒮 → ℝ,
      (∀ S : ↥𝒮, 0 < spread 𝒮 S.1 y) →
        (∀ S, 0 < t S) ∧ ∀ S, scaleProduct t S = spread 𝒮 S.1 y := fun y => by
    by_cases hy : ∀ S : ↥𝒮, 0 < spread 𝒮 S.1 y
    · exact (exists_scaleProduct_eq _ hy).imp fun t ht _ => ht
    · exact ⟨0, fun h => absurd h hy⟩
  choose t ht using hex
  refine ⟨fun y => (y, fun S => normalisedScreen ∅ S.1 y, t y),
    Tendsto.prodMk_nhds hl (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 hs) ?_), ?_⟩
  · refine tendsto_pi_nhds.2 fun S => Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : ∀ᶠ y in l, ∀ R : ↥𝒮, spread 𝒮 R.1 y < ε := eventually_all.2 fun R => by
      refine ((continuous_spread R.1).continuousAt.tendsto.mono_left hl).eventually_lt_const ?_
      rwa [spread_eq_zero fun i hi j hj => (hp.eq_iff i j).2 (Or.inr ⟨R.1, R.2, hi, hj⟩)]
    have h2 : ∀ᶠ y in l, ∀ R T : ↥𝒮, R.1 ⊂ T.1 → spread 𝒮 R.1 y < ε * spread 𝒮 T.1 y := by
      refine eventually_all.2 fun R => eventually_all.2 fun T => ?_
      by_cases hRT : R.1 ⊂ T.1
      · have hc : Continuous fun v => ε * spread 𝒮 T.1 v - spread 𝒮 R.1 v :=
          ((continuous_spread T.1).const_mul ε).sub (continuous_spread R.1)
        have h3 : ∀ᶠ y in l, 0 < ε * spread 𝒮 T.1 (normalisedScreen ∅ T.1 y) -
            spread 𝒮 R.1 (normalisedScreen ∅ T.1 y) := by
          refine (hc.continuousAt.tendsto.comp (hs T)).eventually_const_lt ?_
          rw [spread_self hp, spread_eq_zero (hp.constant T R.1 R.2 hRT)]
          simpa using hε
        filter_upwards [h3, hpos] with y hy hy' _
        obtain ⟨a, κ, hκ, h⟩ := exists_affine_normalisedScreen (hy' T)
        rw [spread_affine hκ.le h, spread_affine hκ.le fun j hj => h j (hRT.subset hj)]
        nlinarith
      · exact Eventually.of_forall fun _ h => absurd h hRT
    filter_upwards [h1, h2, hpos'] with y hy1 hy2 hy
    obtain ⟨h3, h4⟩ := ht y hy
    rw [Pi.zero_apply, dist_zero_right, Real.norm_of_nonneg (h3 S).le]
    exact lt_of_scaleProduct_lt (fun R hR => Finset.card_pos.1 (by linarith [hp.two_le_card R hR]))
      hp.nested h3 (fun R => by rw [h4]; exact hy1 R)
      (fun R T hRT => by rw [h4, h4]; exact hy2 R T hRT) S
  · filter_upwards [hpos, hpos'] with y hy1 hy
    obtain ⟨h3, h4⟩ := ht y hy
    refine ⟨h3, funext fun i => ?_⟩
    rw [← blockMean_add_sum_screenProjection hp.nested y i, stratumDisplacement]
    congr 1
    refine Finset.sum_congr rfl fun S _ => ?_
    obtain ⟨a, κ, hκ, h⟩ := exists_affine_normalisedScreen (hy1 S)
    rw [← normalisedScreen_affine hκ h, h4]
    exact smul_inv_smul₀ (hy S).ne' _

end StratumPoint

/-- A nested family has a labelling that is equal on two points exactly when they lie in a common
set. -/
theorem exists_label (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) :
    ∃ f : Fin m → Fin m, ∀ i j, f i = f j ↔ i = j ∨ ∃ S ∈ 𝒮, i ∈ S ∧ j ∈ S := by
  let s : Setoid (Fin m) :=
    { r := fun i j => i = j ∨ ∃ S ∈ 𝒮, i ∈ S ∧ j ∈ S
      iseqv :=
        { refl := fun i => Or.inl rfl
          symm := fun h => h.imp Eq.symm fun ⟨S, hS, hi, hj⟩ => ⟨S, hS, hj, hi⟩
          trans := by
            rintro i j l (rfl | ⟨S, hS, hi, hj⟩) (rfl | ⟨T, hT, hj', hl⟩)
            · exact Or.inl rfl
            · exact Or.inr ⟨T, hT, hj', hl⟩
            · exact Or.inr ⟨S, hS, hi, hj⟩
            · rcases hn S hS T hT with h | h | h
              · exact Or.inr ⟨T, hT, h hi, hl⟩
              · exact Or.inr ⟨S, hS, hi, h hl⟩
              · exact absurd hj' (Finset.disjoint_left.1 h hj) } }
  exact ⟨fun i => (Quotient.mk s i).out, fun i j => Quotient.out_inj.trans Quotient.eq⟩

/-- A set with a function that is not constant on it has a screen with the same equal values. -/
theorem exists_screen {S : Finset (Fin m)} {w : Fin m → ℝ} {i₀ j₀ : Fin m} (hi₀ : i₀ ∈ S)
    (hj₀ : j₀ ∈ S) (h : w i₀ ≠ w j₀) :
    ∃ v : Fin m → E₃, (∀ i ∉ S, v i = 0) ∧ ∑ i ∈ S, v i = 0 ∧
      ∑ i ∈ S, ‖v i‖ ^ 2 = 1 ∧ ∀ i ∈ S, ∀ j ∈ S, v i = v j ↔ w i = w j := by
  have hS : (S.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨i₀, hi₀⟩).ne'
  set a : ℝ := (∑ i ∈ S, w i) / S.card with ha
  set c : ℝ := Real.sqrt (∑ i ∈ S, (w i - a) ^ 2) with hc
  have hpos : 0 < ∑ i ∈ S, (w i - a) ^ 2 := by
    refine (Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h0 => h ?_
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (w i - a)).1 h0.symm
    have h2 : ∀ i ∈ S, w i = a := fun i hi => by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 (h1 i hi)
      linarith
    rw [h2 i₀ hi₀, h2 j₀ hj₀]
  have hc0 : 0 < c := Real.sqrt_pos.2 hpos
  have hsum : ∑ i ∈ S, (w i - a) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha, mul_div_cancel₀ _ hS, sub_self]
  obtain ⟨v, hv, hv'⟩ : ∃ v : Fin m → E₃,
      (∀ i ∈ S, v i = EuclideanSpace.single 0 (c⁻¹ * (w i - a))) ∧ ∀ i ∉ S, v i = 0 :=
    ⟨fun i => if i ∈ S then EuclideanSpace.single 0 (c⁻¹ * (w i - a)) else 0,
      fun i hi => if_pos hi, fun i hi => if_neg hi⟩
  refine ⟨v, hv', ?_, ?_, fun i hi j hj => ?_⟩
  · rw [Finset.sum_congr rfl hv]
    ext k
    fin_cases k
    · simpa [← Finset.mul_sum] using Or.inr hsum
    · simp
    · simp
  · have h1 : ∀ i ∈ S, ‖v i‖ ^ 2 = (c ^ 2)⁻¹ * (w i - a) ^ 2 := fun i hi => by
      rw [hv i hi, PiLp.norm_single, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hc, Real.sq_sqrt hpos.le,
      inv_mul_cancel₀ hpos.ne']
  · rw [hv i hi, hv j hj]
    constructor
    · intro h'
      have h1 := congrArg (fun v : E₃ => v 0) h'
      simp only [PiLp.single_apply, if_true] at h1
      have h2 := mul_left_cancel₀ (inv_pos.2 hc0).ne' h1
      linarith
    · intro h'
      rw [h']

/-- **Every nested family has a stratum point**, in every space with sufficiently many points. -/
theorem exists_isStratumPoint {M : Type*} {y : Fin m → M} (hy : Function.Injective y)
    (h2 : ∀ S ∈ 𝒮, 2 ≤ S.card) (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) :
    ∃ (x : Fin m → M) (u : ↥𝒮 → Fin m → E₃), IsStratumPoint 𝒮 x u := by
  obtain ⟨f, hf⟩ := exists_label hn
  have hscreen : ∀ S : ↥𝒮, ∃ v : Fin m → E₃, (∀ i ∉ S.1, v i = 0) ∧
      ∑ i ∈ S.1, v i = 0 ∧ ∑ i ∈ S.1, ‖v i‖ ^ 2 = 1 ∧ ∀ i ∈ S.1, ∀ j ∈ S.1,
        v i = v j ↔ i = j ∨ ∃ T ∈ 𝒮, T ⊂ S.1 ∧ i ∈ T ∧ j ∈ T := by
    intro S
    have hn' : ∀ A ∈ 𝒮.filter (· ⊂ S.1), ∀ B ∈ 𝒮.filter (· ⊂ S.1), A ⊆ B ∨ B ⊆ A ∨ Disjoint A B :=
      fun A hA B hB => hn A (Finset.mem_filter.1 hA).1 B (Finset.mem_filter.1 hB).1
    obtain ⟨g, hg⟩ := exists_label hn'
    obtain ⟨i₀, hi₀, j₀, hj₀, hne⟩ : ∃ i₀ ∈ S.1, ∃ j₀ ∈ S.1, g i₀ ≠ g j₀ := by
      by_contra! hcon
      rcases (𝒮.filter (· ⊂ S.1)).eq_empty_or_nonempty with he | he
      · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (h2 S.1 S.2)
        rcases (hg i j).1 (hcon i hi j hj) with h | ⟨T, hT, -⟩
        · exact hij h
        · simp [he] at hT
      · obtain ⟨T, hT, hmax⟩ := (𝒮.filter (· ⊂ S.1)).exists_max_image Finset.card he
        have hTS := (Finset.mem_filter.1 hT).2
        obtain ⟨j, hj, hjT⟩ := Finset.exists_of_ssubset hTS
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (zero_lt_two.trans_le (h2 T (Finset.mem_filter.1 hT).1))
        rcases (hg i j).1 (hcon i (hTS.subset hi) j hj) with h | ⟨R, hR, hiR, hjR⟩
        · exact hjT (h ▸ hi)
        · rcases hn' T hT R hR with h | h | h
          · exact hjT ((Finset.eq_of_subset_of_card_le h (hmax R hR)).ge hjR)
          · exact hjT (h hjR)
          · exact Finset.disjoint_left.1 h hi hiR
    obtain ⟨v, hv0, hv1, hv2, hv3⟩ := exists_screen (w := fun i => (g i : ℝ)) hi₀ hj₀
      (by simpa [Fin.ext_iff] using hne)
    refine ⟨v, hv0, hv1, hv2, fun i hi j hj => (hv3 i hi j hj).trans ?_⟩
    rw [Nat.cast_inj, ← Fin.ext_iff, hg]
    simp only [Finset.mem_filter, and_assoc]
  choose u hu0 hu1 hu2 hu3 using hscreen
  exact ⟨fun i => y (f i), u,
    { two_le_card := h2
      nested := hn
      eq_iff := fun i j => hy.eq_iff.trans (hf i j)
      eq_zero := hu0
      sum_eq_zero := hu1
      norm_eq_one := hu2
      constant := fun S T hT hTS i hi j hj =>
        (hu3 S i (hTS.subset hi) j (hTS.subset hj)).2 (Or.inr ⟨T, hT, hTS, hi, hj⟩)
      separates := fun S i hi j hj => (hu3 S i hi j hj).1 }⟩

end Checks.StratumCoordinates
