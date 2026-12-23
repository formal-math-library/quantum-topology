/-
A smooth family of transverse multicurves is, for nearby times, carried out by ambient isotopies.
-/
import Canon.Lemmas.MarkedSurface.Displacement
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyCrossingless
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Families of diagrams move by ambient isotopies

Let `Φ` be a smooth family of transverse multicurves on a marked surface and `s₀` a time.  The
parameters of the crossings move continuously with the time; changing the parameters of the curves
accordingly gives, for nearby times, a well-defined map of the diagram at `s₀` onto the diagram at
the time `s`.  In the charts its displacement has a small Lipschitz constant: along one strand as
the family is `C¹`, and across two strands as these leave their common point in different
directions.  So it is the end of an ambient isotopy.

## Main results

* `Canon.MarkedSurface.eventually_ambientIsotopic_stage`.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

/-! ### General facts -/

/-- A linear map without zeros on a closed cone, apart from the origin, is bounded below on it. -/
lemma exists_pos_forall_mul_norm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →L[ℝ] F) {K : Set E}
    (hK : IsClosed K) (hsmul : ∀ r : ℝ, 0 < r → ∀ z ∈ K, r • z ∈ K)
    (hker : ∀ z ∈ K, f z = 0 → z = 0) :
    ∃ c > (0 : ℝ), ∀ z ∈ K, c * ‖z‖ ≤ ‖f z‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcpt : IsCompact (sphere (0 : E) 1 ∩ K) := (isCompact_sphere 0 1).inter_right hK
  have hpos : ∀ z ∈ sphere (0 : E) 1 ∩ K, 0 < ‖f z‖ := fun z hz =>
    norm_pos_iff.2 fun h => by simpa [hker z hz.2 h] using hz.1
  obtain ⟨c, hc, hle⟩ := hcpt.exists_forall_le' (by fun_prop) hpos
  refine ⟨c, hc, fun z hz => ?_⟩
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  have h1 : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h2 := hle (‖z‖⁻¹ • z) ⟨by simp [norm_smul, h1.ne'], hsmul _ (inv_pos.2 h1) z hz⟩
  rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ h1] at h2
  exact h2

/-- What holds near each pair of finitely many filters holds near each pair of their supremum. -/
lemma eventually_prod_prod_iSup {ι α β : Type*} [Finite β] {l : Filter ι} {f : β → Filter α}
    {P : ι × α × α → Prop} (h : ∀ b b', ∀ᶠ z in l ×ˢ (f b ×ˢ f b'), P z) :
    ∀ᶠ z in l ×ˢ ((⨆ b, f b) ×ˢ (⨆ b, f b)), P z := by
  have h' : ∀ b b', ∃ A ∈ l, ∃ U ∈ f b, ∃ V ∈ f b', A ×ˢ (U ×ˢ V) ⊆ {z | P z} := fun b b' => by
    obtain ⟨A, hA, W, hW, hsub⟩ := mem_prod_iff.1 (h b b')
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_prod_iff.1 hW
    exact ⟨A, hA, U, hU, V, hV, (prod_mono_right hUV).trans hsub⟩
  choose A hA U hU V hV hsub using h'
  set W : β → Set α := fun b => ⋂ b', U b b' ∩ V b' b
  have hW : ∀ b, W b ∈ f b := fun b => iInter_mem.2 fun b' => inter_mem (hU b b') (hV b' b)
  have hWU : (⋃ b, W b) ∈ ⨆ b, f b :=
    mem_iSup.2 fun b => mem_of_superset (hW b) (subset_iUnion W b)
  refine mem_prod_iff.2 ⟨⋂ b, ⋂ b', A b b', iInter_mem.2 fun b => iInter_mem.2 fun b' => hA b b',
    _, prod_mem_prod hWU hWU, ?_⟩
  rintro ⟨s, x, y⟩ ⟨hs, hx, hy⟩
  obtain ⟨b, hxb⟩ := mem_iUnion.1 hx
  obtain ⟨b', hyb⟩ := mem_iUnion.1 hy
  exact hsub b b' ⟨mem_iInter.1 (mem_iInter.1 hs b) b', (mem_iInter.1 hxb b').1,
    (mem_iInter.1 hyb b).2⟩

/-- The absolute value of the sine has period `π`. -/
lemma abs_sin_add_int_mul_pi (x : ℝ) (k : ℤ) :
    |Real.sin (x + k * Real.pi)| = |Real.sin x| := by
  rw [Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

/-- A bump of the circle around zero. -/
def circleBump (r x : ℝ) : ℝ := max 0 (1 - |Real.sin (Real.pi * x)| / r)

lemma circleBump_zero (r : ℝ) : circleBump r 0 = 1 := by simp [circleBump]

lemma circleBump_eq_zero {r x : ℝ} (hr : 0 < r) (hx : r ≤ |Real.sin (Real.pi * x)|) :
    circleBump r x = 0 := by
  rw [circleBump, max_eq_left]
  have : 1 ≤ |Real.sin (Real.pi * x)| / r := (one_le_div hr).2 hx
  linarith

lemma circleBump_add_int (r x : ℝ) (k : ℤ) : circleBump r (x + k) = circleBump r x := by
  rw [circleBump, circleBump, mul_add, mul_comm Real.pi (k : ℝ), abs_sin_add_int_mul_pi]

lemma circleBump_mem {r : ℝ} (hr : 0 < r) (x : ℝ) : circleBump r x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one
    (by linarith [div_nonneg (abs_nonneg (Real.sin (Real.pi * x))) hr.le])⟩

lemma abs_circleBump_sub_le {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    |circleBump r x - circleBump r y| ≤ Real.pi / r * |x - y| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using by positivity) ?_)
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hr]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  have h := Real.abs_sin_sub_sin_le (Real.pi * y) (Real.pi * x)
  rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm y x] at h
  exact h

variable {T : Canon.MarkedSurface} {n : ℕ} {isArc : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → T.carrier}
  (hΦ : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
    (univ ×ˢ paramDomain (isArc i)))
  (hT : ∀ s, IsTransverseMulticurve T isArc fun i => Φ i s)

/-- The points on the curves at a time. -/
def familyStage (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → T.carrier) (s : ℝ) :
    Set T.carrier :=
  ⋃ i, Φ i s '' paramDomain (isArc i)

omit hΦ hT in
lemma mem_paramDomain_of_mem_Icc {c : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t ∈ paramDomain c := by
  cases c
  · trivial
  · exact ht

include hT in
/-- An integral translation between interior parameters of one curve is a symmetry of it. -/
lemma family_add_int {i : Fin n} {t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc i)) {m : ℤ} (h : t = u + m) (s x : ℝ) :
    Φ i s (x + m) = Φ i s x := by
  obtain ⟨m', hm', hΦm⟩ := exists_translate hT ht hu ⟨rfl, m, h⟩
  obtain rfl : m' = m := by exact_mod_cast (by linarith : (m' : ℝ) = m)
  exact hΦm s x

include hT in
/-- An interior parameter and its fractional part. -/
lemma fract_mem_and_floor {i : Fin n} {t : ℝ} (ht : t ∈ innerDomain (isArc i)) :
    Int.fract t ∈ Ico (0 : ℝ) 1 ∩ innerDomain (isArc i) ∧
      ∀ s x, Φ i s (x + ⌊t⌋) = Φ i s x := by
  have hm : Int.fract t ∈ innerDomain (isArc i) := by
    cases h : isArc i
    · trivial
    · rw [h] at ht
      rwa [Int.fract_eq_self.2 ⟨ht.1.le, ht.2⟩]
  exact ⟨⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hm⟩,
    family_add_int hT ht hm (Int.fract_add_floor t).symm⟩

include hΦ hT

/-- A curve passes through a point at only finitely many parameters of the unit interval. -/
lemma finite_family_preimage (i : Fin n) (s : ℝ) (x : T.carrier) :
    {t ∈ Icc (0 : ℝ) 1 | Φ i s t = x}.Finite := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 t, InjOn (Φ i s) (U ∩ paramDomain (isArc i)) :=
    fun t ht => by
      obtain ⟨ε, hε, hinj⟩ :=
        exists_injOn_family hΦ hT (i := i) (s₀ := s) (mem_paramDomain_of_mem_Icc ht)
      exact ⟨ball t ε, ball_mem_nhds t hε, hinj s (by simpa using hε)⟩
  choose! U hU hinj using h
  obtain ⟨F, hF, hcover⟩ := isCompact_Icc.elim_nhds_subcover U fun t ht => hU t ht
  refine (Set.Finite.biUnion F.finite_toSet (t := fun t => {u ∈ U t ∩ Icc (0 : ℝ) 1 | Φ i s u = x})
    fun t ht => ?_).subset fun u hu => ?_
  · refine Set.Subsingleton.finite fun u hu v hv => hinj t (hF t ht)
      ⟨hu.1.1, mem_paramDomain_of_mem_Icc hu.1.2⟩ ⟨hv.1.1, mem_paramDomain_of_mem_Icc hv.1.2⟩
      (hu.2.trans hv.2.symm)
  · obtain ⟨t, ht, hut⟩ := mem_iUnion₂.1 (hcover hu.1)
    exact mem_iUnion₂.2 ⟨t, ht, ⟨hut, hu.1⟩, hu.2⟩

/-! ### The crossings move -/

omit hΦ hT in
/-- The function `c` follows the crossing at the parameter `t` of the curve `i`, together with a
function following it on another strand. -/
def FollowsCrossing (isArc : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → T.carrier) (s₀ : ℝ) (i : Fin n)
    (t : ℝ) (c : ℝ → ℝ) : Prop :=
  ∃ j, ∃ u ∈ innerDomain (isArc j), ∃ b : ℝ → ℝ, Φ j s₀ u = Φ i s₀ t ∧
    ¬(i = j ∧ ∃ k : ℤ, u = t + k) ∧ Tendsto c (𝓝 s₀) (𝓝 t) ∧ Tendsto b (𝓝 s₀) (𝓝 u) ∧
    ∀ᶠ s in 𝓝 s₀, Φ j s (b s) = Φ i s (c s)

/-- Every crossing can be followed. -/
lemma exists_followsCrossing {i j : Fin n} {s₀ t u : ℝ} (ht : t ∈ innerDomain (isArc i))
    (hu : u ∈ innerDomain (isArc j)) (he : Φ j s₀ u = Φ i s₀ t)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k)) : ∃ c, FollowsCrossing isArc Φ s₀ i t c := by
  obtain ⟨τ, hτ, h0, hev, -⟩ := exists_crossing_param hΦ hT ht hu he hne
  have h1 : Tendsto τ (𝓝 s₀) (𝓝 (t, u)) := h0 ▸ hτ.continuousAt.tendsto
  exact ⟨fun s => (τ s).1, j, u, hu, fun s => (τ s).2, he, hne, h1.fst_nhds, h1.snd_nhds,
    hev.mono fun s hs => hs.2.2⟩

/-- The followers of the two strands of a crossing agree. -/
lemma eventually_followers_agree {i j : Fin n} {s₀ t u : ℝ} {c d : ℝ → ℝ}
    (ht : t ∈ innerDomain (isArc i)) (hu : u ∈ innerDomain (isArc j))
    (he : Φ j s₀ u = Φ i s₀ t) (hne : ¬(i = j ∧ ∃ k : ℤ, u = t + k))
    (hc : FollowsCrossing isArc Φ s₀ i t c) (hd : FollowsCrossing isArc Φ s₀ j u d) :
    ∀ᶠ s in 𝓝 s₀, Φ j s (d s) = Φ i s (c s) := by
  obtain ⟨τ, hτ, h0, hev, huniq⟩ := exists_crossing_param hΦ hT ht hu he hne
  obtain ⟨j', u', hu', b, he', hne', hct, hbu, hcb⟩ := hc
  obtain ⟨i', t', ht', a, he'', hne'', hdu, hat, hda⟩ := hd
  have h7 := (hT s₀).2.2.2.2.2.2.1
  have hj : j' = j ∧ ∃ m : ℤ, u = u' + m := by
    rcases h7 i j j' t ht u hu u' hu' he.symm (he.trans he'.symm) with h | ⟨h, m, hm⟩ | h
    · exact absurd h hne
    · exact ⟨h.symm, -m, by push_cast; linarith⟩
    · exact absurd h hne'
  obtain ⟨m, hm, hΦm⟩ := exists_translate hT hu hu' hj
  have hi : i' = i ∧ ∃ m : ℤ, t = t' + m := by
    rcases h7 j i i' u hu t ht t' ht' he (he.symm.trans he''.symm) with h | ⟨h, m, hm⟩ | h
    · exact absurd ⟨h.1.symm, -h.2.choose, by push_cast; linarith [h.2.choose_spec]⟩ hne
    · exact ⟨h.symm, -m, by push_cast; linarith⟩
    · exact absurd h hne''
  obtain ⟨m', hm', hΦm'⟩ := exists_translate hT ht ht' hi
  have h1 : Tendsto (fun s => (s, c s, b s + (m : ℝ))) (𝓝 s₀) (𝓝 (s₀, t, u)) := by
    rw [hm]
    exact tendsto_id.prodMk_nhds (hct.prodMk_nhds (hbu.add_const _))
  have h2 : Tendsto (fun s => (s, a s + (m' : ℝ), d s)) (𝓝 s₀) (𝓝 (s₀, t, u)) := by
    rw [hm']
    exact tendsto_id.prodMk_nhds ((hat.add_const _).prodMk_nhds hdu)
  filter_upwards [h1.eventually huniq, h2.eventually huniq, hcb, hda] with s hs1 hs2 hs3 hs4
  have e1 := hs1 (show Φ j s (b s + (m : ℝ)) = Φ i s (c s) by rw [hΦm, hs3])
  have e2 := hs2 (show Φ j s (d s) = Φ i s (a s + (m' : ℝ)) by rw [hΦm', hs4])
  rw [show c s = (τ s).1 from congrArg Prod.fst e1, ← show a s + (m' : ℝ) = (τ s).1 from
    congrArg Prod.fst e2, hΦm', hs4]

/-- **The change of parameters**: it moves each crossing along with the family, commutes with
the integral translations, fixes the ends of the arcs, and tends to the identity together with
its difference quotients. -/
lemma exists_reparam (s₀ : ℝ) : ∃ θ : Fin n → ℝ → ℝ → ℝ,
    (∀ i s t, ∀ k : ℤ, θ i s (t + k) = θ i s t + k) ∧
    (∀ i, isArc i = true → ∀ s b, θ i s (endParam b) = endParam b) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ i t u,
      |θ i s t - t| ≤ ε ∧ |(θ i s t - t) - (θ i s u - u)| ≤ ε * |t - u|) ∧
    ∀ᶠ s in 𝓝 s₀, ∀ i j, ∀ t ∈ innerDomain (isArc i), ∀ u ∈ innerDomain (isArc j),
      Φ i s₀ t = Φ j s₀ u → Φ i s (θ i s t) = Φ j s (θ j s u) := by
  classical
  set P : Fin n → Set ℝ := fun i => {t | t ∈ Ico (0 : ℝ) 1 ∩ innerDomain (isArc i) ∧
    ∃ j, ∃ u ∈ innerDomain (isArc j), Φ j s₀ u = Φ i s₀ t ∧ ¬(i = j ∧ ∃ k : ℤ, u = t + k)}
    with hPdef
  have hP : ∀ i, (P i).Finite := fun i => by
    refine ((CurveDiagram.finite_crossingPoints ⟨n, isArc, fun k => Φ k s₀, hT s₀⟩).biUnion
      (t := fun x => {t ∈ Icc (0 : ℝ) 1 | Φ i s₀ t = x})
      fun x _ => finite_family_preimage hΦ hT i s₀ x).subset ?_
    rintro t ⟨⟨ht, hti⟩, j, u, hu, he, hne⟩
    exact mem_iUnion₂.2 ⟨Φ i s₀ t, ⟨i, j, t, hti, u, hu, rfl, he, hne⟩, Ico_subset_Icc_self ht,
      rfl⟩
  have hc : ∀ i t, ∃ c, t ∈ P i → FollowsCrossing isArc Φ s₀ i t c := fun i t => by
    by_cases h : t ∈ P i
    · obtain ⟨⟨-, hti⟩, j, u, hu, he, hne⟩ := h
      obtain ⟨c, hc⟩ := exists_followsCrossing hΦ hT hti hu he hne
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose c hc using hc
  -- a radius separating the places
  obtain ⟨r, hr0, hr⟩ : ∃ r > (0 : ℝ), ∀ i, ∀ q ∈ (hP i).toFinset,
      (∀ q' ∈ (hP i).toFinset, q' ≠ q → r ≤ |Real.sin (Real.pi * (q' - q))|) ∧
      (isArc i = true → r ≤ |Real.sin (Real.pi * q)|) := by
    have hsin : ∀ x : ℝ, |x| < 1 → x ≠ 0 → 0 < |Real.sin (Real.pi * x)| := fun x hx hx0 =>
      abs_pos.2 fun h => by
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h
        rw [mul_comm Real.pi x] at hk
        have hk' : (k : ℝ) = x := mul_right_cancel₀ Real.pi_ne_zero hk
        rw [← hk', ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hx
        exact hx0 (by rw [← hk', hx, Int.cast_zero])
    have hle : ∀ x : ℝ, |x| < 1 → x ≠ 0 → ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ |Real.sin (Real.pi * x)| :=
      fun x hx hx0 => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hsin x hx hx0))
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ q ∈ (hP i).toFinset,
        (∀ q' ∈ (hP i).toFinset, q' ≠ q → r ≤ |Real.sin (Real.pi * (q' - q))|) ∧
        (isArc i = true → r ≤ |Real.sin (Real.pi * q)|) := by
      refine eventually_all.2 fun i => (Finset.eventually_all _).2 fun q hq => ?_
      rw [Set.Finite.mem_toFinset] at hq
      refine ((Finset.eventually_all _).2 fun q' hq' => ?_).and ?_
      · rw [Set.Finite.mem_toFinset] at hq'
        by_cases hqq : q' = q
        · exact .of_forall fun _ h => absurd hqq h
        · refine (hle _ ?_ (sub_ne_zero.2 hqq)).mono fun r hr _ => hr
          rw [abs_lt]
          constructor <;> linarith [hq.1.1.1, hq.1.1.2, hq'.1.1.1, hq'.1.1.2]
      · by_cases hi : isArc i = true
        · have h2 := hq.1.2
          rw [hi] at h2
          refine (hle q ?_ h2.1.ne').mono fun r hr _ => hr
          rw [abs_of_pos h2.1]
          exact h2.2
        · exact .of_forall fun _ h => absurd h hi
    obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr⟩
  set θ : Fin n → ℝ → ℝ → ℝ := fun i s t =>
    t + ∑ q ∈ (hP i).toFinset, (c i q s - q) * circleBump r (t - q) with hθdef
  have hadd : ∀ i s t, ∀ k : ℤ, θ i s (t + k) = θ i s t + k := fun i s t k => by
    have h1 : ∀ q : ℝ, circleBump r (t + k - q) = circleBump r (t - q) := fun q => by
      rw [add_sub_right_comm]
      exact circleBump_add_int r (t - q) k
    simp only [hθdef, h1]
    ring
  have hat : ∀ i s q, q ∈ (hP i).toFinset → θ i s q = c i q s := fun i s q hq => by
    simp only [hθdef]
    rw [Finset.sum_eq_single q (fun q' hq' hne => by
      rw [circleBump_eq_zero hr0 ((hr i q' hq').1 q hq hne.symm), mul_zero])
      fun h => absurd hq h, sub_self, circleBump_zero]
    ring
  refine ⟨θ, hadd, fun i hi s b => ?_, fun ε hε => ?_, ?_⟩
  · simp only [hθdef]
    rw [Finset.sum_eq_zero fun q hq => ?_, add_zero]
    have h1 := (hr i q hq).2 hi
    rw [circleBump_eq_zero hr0 ?_, mul_zero]
    cases b
    · rwa [show endParam false - q = -q from zero_sub q, mul_neg, Real.sin_neg, abs_neg]
    · rwa [show endParam true - q = -q + ((1 : ℤ) : ℝ) by simp [endParam]; ring, mul_add,
        mul_comm Real.pi ((1 : ℤ) : ℝ), abs_sin_add_int_mul_pi, mul_neg, Real.sin_neg,
        abs_neg]
  · have h1 : ∀ i, Tendsto (fun s => (∑ q ∈ (hP i).toFinset, |c i q s - q|) * (1 + Real.pi / r))
        (𝓝 s₀) (𝓝 0) := fun i => by
      have h2 := tendsto_finsetSum (hP i).toFinset fun q hq => by
        obtain ⟨-, -, -, -, -, -, hlim, -⟩ := hc i q ((hP i).mem_toFinset.1 hq)
        exact (hlim.sub_const q).abs
      simpa using h2.mul_const (1 + Real.pi / r)
    filter_upwards [eventually_all.2 fun i => (h1 i).eventually (Iic_mem_nhds hε)] with s hs i t u
    have hb := circleBump_mem hr0
    have hπ : 0 ≤ Real.pi / r := by positivity
    have hS : 0 ≤ ∑ q ∈ (hP i).toFinset, |c i q s - q| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    constructor
    · simp only [hθdef, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((le_trans (b := ∑ q ∈ (hP i).toFinset, |c i q s - q|) ?_ ?_).trans (hs i))
      · refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul, abs_of_nonneg (hb _).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hb _).2
      · exact le_mul_of_one_le_right hS (by linarith)
    · simp only [hθdef, add_sub_cancel_left, ← Finset.sum_sub_distrib, ← mul_sub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((le_trans (b := (∑ q ∈ (hP i).toFinset, |c i q s - q|) * (Real.pi / r * |t - u|)) ?_
          ?_).trans (mul_le_mul_of_nonneg_right (hs i) (abs_nonneg _)))
      · rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((abs_circleBump_sub_le hr0 _ _).trans ?_) (abs_nonneg _)
        rw [sub_sub_sub_cancel_right]
      · rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hS)
          (abs_nonneg _)
  · -- the crossings are carried along
    have hpair : ∀ᶠ s in 𝓝 s₀, ∀ i j, ∀ q ∈ (hP i).toFinset, ∀ q' ∈ (hP j).toFinset,
        Φ j s₀ q' = Φ i s₀ q → ¬(i = j ∧ ∃ k : ℤ, q' = q + k) →
        Φ j s (c j q' s) = Φ i s (c i q s) := by
      refine eventually_all.2 fun i => eventually_all.2 fun j => (Finset.eventually_all _).2
        fun q hq => (Finset.eventually_all _).2 fun q' hq' => ?_
      rw [Set.Finite.mem_toFinset] at hq hq'
      by_cases h : Φ j s₀ q' = Φ i s₀ q ∧ ¬(i = j ∧ ∃ k : ℤ, q' = q + k)
      · exact (eventually_followers_agree hΦ hT hq.1.2 hq'.1.2 h.1 h.2 (hc i q hq)
          (hc j q' hq')).mono fun s hs _ _ => hs
      · exact .of_forall fun s h1 h2 => absurd ⟨h1, h2⟩ h
    filter_upwards [hpair] with s hs i j t ht u hu he
    obtain ⟨ht', hmt⟩ := fract_mem_and_floor hT ht
    obtain ⟨hu', hmu⟩ := fract_mem_and_floor hT hu
    have et : Φ i s (θ i s t) = Φ i s (θ i s (Int.fract t)) := by
      conv_lhs => rw [← Int.fract_add_floor t, hadd, hmt]
    have eu : Φ j s (θ j s u) = Φ j s (θ j s (Int.fract u)) := by
      conv_lhs => rw [← Int.fract_add_floor u, hadd, hmu]
    have he' : Φ j s₀ (Int.fract u) = Φ i s₀ (Int.fract t) := by
      rw [← hmu s₀ (Int.fract u), ← hmt s₀ (Int.fract t), Int.fract_add_floor,
        Int.fract_add_floor, he]
    rw [et, eu]
    by_cases hsame : i = j ∧ ∃ k : ℤ, Int.fract u = Int.fract t + k
    · obtain ⟨rfl, k, hk⟩ := hsame
      rw [hk, hadd, family_add_int hT hu'.2 ht'.2 hk]
    · have hi : Int.fract t ∈ P i := ⟨ht', j, _, hu'.2, he', hsame⟩
      have hj : Int.fract u ∈ P j := ⟨hu', i, _, ht'.2, he'.symm, fun ⟨e, k, hk⟩ =>
        hsame ⟨e.symm, -k, by push_cast; linarith⟩⟩
      rw [← (hP i).mem_toFinset] at hi
      rw [← (hP j).mem_toFinset] at hj
      rw [hat i s _ hi, hat j s _ hj]
      exact (hs i j _ hi _ hj he' hsame).symm

/-! ### One strand and two strands at a point -/

omit hΦ hT in
/-- A change of parameters which fixes the ends of an arc and moves little maps the parameters
of a curve to themselves. -/
lemma reparam_mem_paramDomain {c : Bool} {f : ℝ → ℝ}
    (hend : c = true → ∀ b, f (endParam b) = endParam b)
    (hlip : ∀ t u, |(f t - t) - (f u - u)| ≤ 1 / 2 * |t - u|) {t : ℝ} (ht : t ∈ paramDomain c) :
    f t ∈ paramDomain c := by
  cases c
  · trivial
  · obtain ⟨ht0, ht1⟩ := ht
    have h0 : f 0 = 0 := hend rfl false
    have h1 : f 1 = 1 := hend rfl true
    have h2 := hlip t 0
    have h3 := hlip t 1
    rw [h0, sub_zero, sub_zero, sub_zero, abs_of_nonneg ht0] at h2
    rw [h1, sub_self, sub_zero, abs_sub_comm t, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)] at h3
    constructor <;> linarith [(abs_le.1 h2).1, (abs_le.1 h3).2]

omit hΦ hT in
/-- A change of parameters which fixes the ends of an arc and moves little maps the parameters
of a curve onto themselves. -/
lemma exists_reparam_eq {c : Bool} {f : ℝ → ℝ}
    (hend : c = true → ∀ b, f (endParam b) = endParam b) (hclose : ∀ t, |f t - t| ≤ 1 / 2)
    (hlip : ∀ t u, |(f t - t) - (f u - u)| ≤ 1 / 2 * |t - u|) {y : ℝ} (hy : y ∈ paramDomain c) :
    ∃ t ∈ paramDomain c, f t = y := by
  have hcont : Continuous f := by
    have h : LipschitzWith 1 fun t => f t - t := LipschitzWith.of_dist_le_mul fun t u => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
      exact (hlip t u).trans (by linarith [abs_nonneg (t - u)])
    exact (h.continuous.add continuous_id).congr fun t => by simp
  cases c
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith) hcont.continuousOn
      (show y ∈ Icc (f (y - 1)) (f (y + 1)) from
        ⟨by linarith [(abs_le.1 (hclose (y - 1))).2], by linarith [(abs_le.1 (hclose (y + 1))).1]⟩)
    exact ⟨t, trivial, ht⟩
  · have h0 : f 0 = 0 := hend rfl false
    have h1 : f 1 = 1 := hend rfl true
    obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn
      (show y ∈ Icc (f 0) (f 1) by rw [h0, h1]; exact hy)
    exact ⟨t, ht, ht'⟩

variable {θ : Fin n → ℝ → ℝ → ℝ} {s₀ : ℝ}
  (hθend : ∀ i, isArc i = true → ∀ s b, θ i s (endParam b) = endParam b)
  (hθlip : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 s₀, ∀ i t u,
    |θ i s t - t| ≤ ε ∧ |(θ i s t - t) - (θ i s u - u)| ≤ ε * |t - u|)

include hθend hθlip

omit hΦ hT in
/-- The changed parameter tends to the parameter. -/
lemma tendsto_reparam (i : Fin n) (t₀ : ℝ) :
    Tendsto (fun z : ℝ × ℝ => (z.1, θ i z.1 z.2))
      (𝓝 s₀ ×ˢ 𝓝[paramDomain (isArc i)] t₀)
      (𝓝[univ ×ˢ paramDomain (isArc i)] (s₀, t₀)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_fst.prodMk_nhds ?_, ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [tendsto_fst.eventually (hθlip (ε / 2) (half_pos hε)),
      (tendsto_snd.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds t₀ (half_pos hε))]
      with z hz hz'
    rw [Real.dist_eq] at hz'
    rw [Real.dist_eq]
    have := abs_sub_le (θ i z.1 z.2) z.2 t₀
    linarith [(hz i z.2 z.2).1]
  · filter_upwards [tendsto_fst.eventually (hθlip (1 / 2) one_half_pos),
      tendsto_snd.eventually self_mem_nhdsWithin] with z hz hz'
    exact ⟨trivial, reparam_mem_paramDomain (fun h b => hθend i h z.1 b)
      (fun t u => (hz i t u).2) hz'⟩

omit hT in
/-- Along one strand the displacement has a small Lipschitz constant, and the strand is close to
its tangent line. -/
lemma eventually_branch_estimate (i : Fin n) {t₀ : ℝ} (ht₀ : t₀ ∈ paramDomain (isArc i)) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ z : ℝ × ℝ × ℝ in
        𝓝 s₀ ×ˢ (𝓝[paramDomain (isArc i)] t₀ ×ˢ 𝓝[paramDomain (isArc i)] t₀),
      ‖(extChartAt (𝓡∂ 2) (Φ i s₀ t₀) (Φ i z.1 (θ i z.1 z.2.1)) -
          extChartAt (𝓡∂ 2) (Φ i s₀ t₀) (Φ i s₀ z.2.1)) -
        (extChartAt (𝓡∂ 2) (Φ i s₀ t₀) (Φ i z.1 (θ i z.1 z.2.2)) -
          extChartAt (𝓡∂ 2) (Φ i s₀ t₀) (Φ i s₀ z.2.2))‖ ≤ η * |z.2.1 - z.2.2| ∧
      ‖extChartAt (𝓡∂ 2) (Φ i s₀ t₀) (Φ i s₀ z.2.1) -
          extChartAt (𝓡∂ 2) (Φ i s₀ t₀) (Φ i s₀ z.2.2) -
        (z.2.1 - z.2.2) • curveVelocityWithin T (isArc i) (Φ i s₀) t₀‖ ≤ η * |z.2.1 - z.2.2| := by
  obtain ⟨Lm, hcd, hd, hv⟩ := exists_chart_family hΦ (s₀ := s₀) ht₀
  set e := extChartAt (𝓡∂ 2) (Φ i s₀ t₀)
  set D := (univ : Set ℝ) ×ˢ paramDomain (isArc i)
  set v := curveVelocityWithin T (isArc i) (Φ i s₀) t₀
  have hDu : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_paramDomain _)
  set η' : ℝ := min 1 (η / (4 + ‖v‖))
  have hη'0 : 0 < η' := lt_min one_pos (by positivity)
  have hη'1 : η' ≤ 1 := min_le_left _ _
  have hη'2 : η' * (4 + ‖v‖) ≤ η := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hstrict := _root_.MarkedSurface.eventually_norm_sub_sub_apply_le
    (convex_univ.prod (convex_paramDomain _)) hDu (hcd.of_le (by simp)) ⟨trivial, ht₀⟩ hη'0
  rw [hd.fderivWithin (hDu _ ⟨trivial, ht₀⟩)] at hstrict
  set F := 𝓝[paramDomain (isArc i)] t₀
  have hbase : Tendsto (fun t : ℝ => (s₀, t)) F (𝓝[D] (s₀, t₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_right nhdsWithin_le_nhds),
      eventually_nhdsWithin_of_forall fun t ht => ⟨trivial, ht⟩⟩
  have hlift := tendsto_reparam hθend hθlip i t₀
  have hlin : ∀ a b c : ℝ, Lm ((c, a) - (c, b)) = (a - b) • v := fun a b c => by
    rw [hv, ← map_smul]
    simp
  filter_upwards [((hlift.comp (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd))).prodMk
      (hlift.comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))).eventually hstrict,
    ((hbase.comp (tendsto_fst.comp tendsto_snd)).prodMk
      (hbase.comp (tendsto_snd.comp tendsto_snd))).eventually hstrict,
    tendsto_fst.eventually (hθlip η' hη'0)] with z h1 h2 h3
  simp only [comp_apply, Prod.mk_sub_mk, sub_self] at h1 h2
  rw [show ((0 : ℝ), θ i z.1 z.2.1 - θ i z.1 z.2.2) = (z.1, θ i z.1 z.2.1) - (z.1, θ i z.1 z.2.2)
    by simp, hlin] at h1
  rw [show ((0 : ℝ), z.2.1 - z.2.2) = (s₀, z.2.1) - (s₀, z.2.2) by simp, hlin] at h2
  simp only [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs] at h1 h2
  rw [max_eq_right (abs_nonneg _)] at h1 h2
  have h4 := (h3 i z.2.1 z.2.2).2
  have h5 : |θ i z.1 z.2.1 - θ i z.1 z.2.2| ≤ 2 * |z.2.1 - z.2.2| := by
    have := abs_sub_le (θ i z.1 z.2.1 - θ i z.1 z.2.2) (z.2.1 - z.2.2) 0
    rw [sub_zero, sub_zero, sub_sub_sub_comm] at this
    have h6 : η' * |z.2.1 - z.2.2| ≤ |z.2.1 - z.2.2| := mul_le_of_le_one_left (abs_nonneg _) hη'1
    linarith
  refine ⟨?_, h2.trans (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg v]) (abs_nonneg _))⟩
  set a := e (Φ i z.1 (θ i z.1 z.2.1))
  set b := e (Φ i z.1 (θ i z.1 z.2.2))
  set a₀ := e (Φ i s₀ z.2.1)
  set b₀ := e (Φ i s₀ z.2.2)
  set dθ := θ i z.1 z.2.1 - θ i z.1 z.2.2
  set dt := z.2.1 - z.2.2
  have h7 : a - a₀ - (b - b₀) = (a - b - dθ • v) - (a₀ - b₀ - dt • v) + (dθ - dt) • v := by
    rw [sub_smul dθ dt v]
    abel
  rw [h7]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_sub_le _ _) le_rfl) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have h8 : |dθ - dt| ≤ η' * |dt| := by
    rwa [sub_sub_sub_comm] at h4
  have h9 := mul_le_mul_of_nonneg_right h8 (norm_nonneg v)
  have h10 := mul_le_mul_of_nonneg_left h5 hη'0.le
  have h11 := mul_le_mul_of_nonneg_right hη'2 (abs_nonneg dt)
  nlinarith [mul_nonneg hη'0.le (abs_nonneg dt)]

omit hθend hθlip

omit hΦ in
/-- Two different strands at a point leave it in different directions. -/
lemma exists_cone_bound {i j : Fin n} {s t₀ u₀ : ℝ} (ht : t₀ ∈ paramDomain (isArc i))
    (hu : u₀ ∈ paramDomain (isArc j)) (he : Φ i s t₀ = Φ j s u₀)
    (hne : ¬(i = j ∧ ∃ k : ℤ, u₀ = t₀ + k ∧ (isArc i = true → k = 0))) :
    ∃ c > (0 : ℝ), ∀ t ∈ paramDomain (isArc i), ∀ u ∈ paramDomain (isArc j),
      c * (|t - t₀| + |u - u₀|) ≤
        ‖(t - t₀) • curveVelocityWithin T (isArc i) (Φ i s) t₀ -
          (u - u₀) • curveVelocityWithin T (isArc j) (Φ j s) u₀‖ := by
  set lin : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) → ℝ × ℝ →L[ℝ] (EuclideanSpace ℝ
      (Fin 2)) := fun v w =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hmax : ∀ a b : ℝ, |a| + |b| ≤ 2 * ‖(a, b)‖ := fun a b => by
    rw [Prod.norm_def]
    have := le_max_left ‖a‖ ‖b‖
    have := le_max_right ‖a‖ ‖b‖
    simp only [Real.norm_eq_abs] at *
    linarith
  rcases mem_innerDomain_or_eq_endParam ht with hti | ⟨hi, a, rfl⟩
  · have huj : u₀ ∈ innerDomain (isArc j) := by
      refine (mem_innerDomain_or_eq_endParam hu).resolve_right ?_
      rintro ⟨hj, b, rfl⟩
      exact (hT s).notMem_marked hti (he ▸ (hT s).end_mem_marked hj b)
    have hne' : ¬(i = j ∧ ∃ k : ℤ, u₀ = t₀ + k) := by
      rintro ⟨rfl, k, hk⟩
      refine hne ⟨rfl, k, hk, fun hA => ?_⟩
      rw [hA] at hti huj
      have h1 : ((k : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hti.1, huj.2]
      have h2 : (((-1) : ℤ) : ℝ) < k := by push_cast; linarith [hti.2, huj.1]
      rw [Int.cast_lt] at h1 h2
      omega
    have hli := (hT s).2.2.2.2.2.1 i j t₀ hti u₀ huj he hne'
    obtain ⟨c, hc, hle⟩ := exists_pos_forall_mul_norm_le
      (lin (curveVelocityWithin T (isArc i) (Φ i s) t₀)
        (curveVelocityWithin T (isArc j) (Φ j s) u₀)) isClosed_univ
      (fun _ _ _ _ => trivial) fun z _ hz => by
        simp [lin] at hz
        obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 hli z.1 (-z.2)
          (by rw [neg_smul, ← sub_eq_add_neg]; exact hz)
        exact Prod.ext h1 (neg_eq_zero.1 h2)
    refine ⟨c / 2, half_pos hc, fun t _ u _ => ?_⟩
    have h1 := hle (t - t₀, u - u₀) trivial
    simp [lin] at h1
    have h2 := hmax (t - t₀) (u - u₀)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at h2
    nlinarith
  · obtain ⟨hj, b, rfl⟩ := ((hT s).mem_marked_iff (i := j) hu).1
      (he ▸ (hT s).end_mem_marked hi a)
    have hab : ¬(i = j ∧ a = b) := by
      rintro ⟨rfl, rfl⟩
      exact hne ⟨rfl, 0, by simp, fun _ => rfl⟩
    have hne0 : ∀ k c, isArc k = true → endVelocity T (Φ k s) c ≠ 0 := fun k c hk h => by
      refine (hT s).2.2.1 k (endParam c) (by rw [hk]; exact endParam_mem_paramDomain c) ?_
      rw [hk]
      cases c <;> simpa [endVelocity] using h
    have hvel : ∀ k c, isArc k = true → ∀ t ∈ paramDomain (isArc k),
        (t - endParam c) • curveVelocityWithin T (isArc k) (Φ k s) (endParam c) =
          |t - endParam c| • endVelocity T (Φ k s) c := fun k c hk t ht => by
      rw [hk] at ht ⊢
      rw [endVelocity.eq_1, smul_smul]
      congr 1
      cases c
      · rw [abs_of_nonneg (show 0 ≤ t - endParam false by simpa [endParam] using ht.1)]
        simp
      · rw [abs_of_nonpos (show t - endParam true ≤ 0 by simpa [endParam] using ht.2)]
        simp
    obtain ⟨c, hc, hle⟩ := exists_pos_forall_mul_norm_le
      (lin (endVelocity T (Φ i s) a) (endVelocity T (Φ j s) b))
      (isClosed_Ici.prod isClosed_Ici : IsClosed (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)))
      (fun r hr z hz => ⟨mul_nonneg hr.le hz.1, mul_nonneg hr.le hz.2⟩) fun z hz hz0 => by
        simp [lin, sub_eq_zero] at hz0
        rcases eq_or_lt_of_le (show 0 ≤ z.1 from hz.1) with h1 | h1
        · rw [← h1, zero_smul, eq_comm, smul_eq_zero] at hz0
          exact Prod.ext h1.symm (hz0.resolve_right (hne0 j b hj))
        · exfalso
          rcases eq_or_lt_of_le (show 0 ≤ z.2 from hz.2) with h2 | h2
          · rw [← h2, zero_smul, smul_eq_zero] at hz0
            exact hne0 i a hi (hz0.resolve_left h1.ne')
          · refine (hT s).2.2.2.2.2.2.2 i j hi hj a b he hab (z.1⁻¹ * z.2) (by positivity) ?_
            change endVelocity T (Φ i s) a = _ • endVelocity T (Φ j s) b
            rw [mul_smul, ← hz0, inv_smul_smul₀ h1.ne']
    refine ⟨c / 2, half_pos hc, fun t ht u hu => ?_⟩
    have h1 := hle (|t - endParam a|, |u - endParam b|) ⟨abs_nonneg (_ : ℝ), abs_nonneg (_ : ℝ)⟩
    simp only [lin, sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1
    rw [hvel i a hi t ht, hvel j b hj u hu]
    have h2 := hmax |t - endParam a| |u - endParam b|
    rw [abs_abs, abs_abs] at h2
    nlinarith

omit hΦ in
/-- At an end of an arc the strand leaves the boundary and the other marked points linearly. -/
lemma exists_side_bound {i : Fin n} {s : ℝ} (hi : isArc i = true) (a : Bool) :
    ∃ c > (0 : ℝ), ∀ᶠ y in 𝓝[(𝓡∂ 2).boundary T.carrier ∪ ↑T.marked] Φ i s (endParam a),
      ∀ α : ℝ, c * |α| ≤ ‖α • curveVelocityWithin T (isArc i) (Φ i s) (endParam a) -
        (extChartAt (𝓡∂ 2) (Φ i s (endParam a)) y -
          extChartAt (𝓡∂ 2) (Φ i s (endParam a)) (Φ i s (endParam a)))‖ := by
  set p := Φ i s (endParam a)
  set v := curveVelocityWithin T (isArc i) (Φ i s) (endParam a) with hv
  have hothers : ∀ᶠ y in 𝓝 p, y ∈ (T.marked : Set T.carrier) → y = p := by
    filter_upwards [((T.marked.finite_toSet.subset
      (sdiff_subset : (T.marked : Set T.carrier) \ {p} ⊆ _)).isClosed.isOpen_compl).mem_nhds
      fun h => h.2 rfl] with y hy hym
    by_contra hne
    exact hy ⟨hym, hne⟩
  by_cases hp : (𝓡∂ 2).IsBoundaryPoint p
  · have hv0 : v 0 ≠ 0 := fun h => by
      refine ((hT s).2.2.2.1 i hi a).2 hp ?_
      rw [hv, hi] at h
      cases a <;> simpa [endVelocity] using h
    refine ⟨|v 0|, abs_pos.2 hv0, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hothers, mem_nhdsWithin_of_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡∂ 2) p), self_mem_nhdsWithin] with y h1 h2 h3 α
    have hyb : (𝓡∂ 2).IsBoundaryPoint y := by
      rcases h3 with h | h
      · exact h
      · rwa [h1 h]
    have hy0 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := p)
      (by rwa [extChartAt_source] at h2)).1 hyb
    have hp0 := (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (x := p)
      (mem_chart_source _ p)).1 hp
    refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ 0)
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hy0, hp0, sub_self, sub_zero,
      Real.norm_eq_abs, abs_mul]
    ring
  · have hvne : v ≠ 0 := (hT s).2.2.1 i (endParam a)
      (by rw [hi]; exact endParam_mem_paramDomain a)
    refine ⟨‖v‖, norm_pos_iff.2 hvne, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds hothers, mem_nhdsWithin_of_mem_nhds
      (((𝓡∂ 2).isClosed_boundary (M := T.carrier) (n := ∞) (by simp)).isOpen_compl.mem_nhds hp),
      self_mem_nhdsWithin] with y h1 h2 h3 α
    rw [h1 (h3.resolve_left h2), sub_self, sub_zero, norm_smul, Real.norm_eq_abs, mul_comm]

/-! ### The moving map -/

omit hΦ in
/-- The point at a parameter is also the point at a parameter in the unit interval. -/
lemma exists_mem_Icc_eq {i : Fin n} {s t : ℝ} (ht : t ∈ paramDomain (isArc i)) :
    ∃ u ∈ Icc (0 : ℝ) 1, Φ i s u = Φ i s t := by
  cases hi : isArc i
  · exact ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, by
      rw [Int.fract]; simpa using ((hT s).periodic hi).int_mul ⌊t⌋ |>.sub_eq t⟩
  · rw [hi] at ht
    exact ⟨t, ht, rfl⟩

omit hΦ in
/-- The points near `p` on the diagram, the boundary and the marked points lie on one of the
finitely many strands at `p`, or on the boundary or at a marked point. -/
lemma nhdsWithin_le_iSup_branch (p : T.carrier) :
    𝓝[familyStage isArc Φ s₀ ∪ ((𝓡∂ 2).boundary T.carrier ∪ ↑T.marked)] p ≤
      ⨆ b : Option {b : Fin n × ℝ // b.2 ∈ Icc (0 : ℝ) 1 ∧ Φ b.1 s₀ b.2 = p},
        b.elim (𝓝[(𝓡∂ 2).boundary T.carrier ∪ ↑T.marked] p)
          fun b => Filter.map (Φ b.1.1 s₀) (𝓝[paramDomain (isArc b.1.1)] b.1.2) := by
  intro U hU
  rw [mem_iSup] at hU
  have hnone := hU none
  have hsome : ∀ b : {b : Fin n × ℝ // b.2 ∈ Icc (0 : ℝ) 1 ∧ Φ b.1 s₀ b.2 = p},
      ∃ W : Set ℝ, IsOpen W ∧ b.1.2 ∈ W ∧ W ∩ paramDomain (isArc b.1.1) ⊆ Φ b.1.1 s₀ ⁻¹' U :=
    fun b => mem_nhdsWithin.1 (mem_map.1 (hU (some b)))
  choose W hWo hWm hWU using hsome
  have hC : ∀ i, ∀ᶠ x in 𝓝 p,
      x ∉ Φ i s₀ '' (Icc (0 : ℝ) 1 \ ⋃ b, ⋃ (_ : b.1.1 = i), W b) := fun i => by
    have hcpt : IsCompact (Icc (0 : ℝ) 1 \ ⋃ b, ⋃ (_ : b.1.1 = i), W b) :=
      isCompact_Icc.diff (isOpen_iUnion fun b => isOpen_iUnion fun _ => hWo b)
    refine (hcpt.image_of_continuousOn (((hT s₀).continuousOn i).mono fun t ht =>
      mem_paramDomain_of_mem_Icc ht.1)).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t, ⟨ht, htW⟩, hpt⟩
    exact htW (mem_iUnion₂.2 ⟨⟨(i, t), ht, hpt⟩, rfl, hWm _⟩)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_all.2 hC),
    mem_nhdsWithin_of_mem_nhds (mem_nhdsWithin_iff_eventually.1 hnone), self_mem_nhdsWithin] with x
        hx hxn hxL
  rcases hxL with hxs | hxb
  · obtain ⟨i, t, ht, rfl⟩ : ∃ i, ∃ t ∈ paramDomain (isArc i), Φ i s₀ t = x := by
      simpa [familyStage] using hxs
    obtain ⟨u, hu, hut⟩ := exists_mem_Icc_eq hT (s := s₀) ht
    have hmem : u ∈ ⋃ b, ⋃ (_ : b.1.1 = i), W b := by
      by_contra h
      exact hx i ⟨u, ⟨hu, h⟩, hut⟩
    obtain ⟨b, hb, hub⟩ := mem_iUnion₂.1 hmem
    subst hb
    rw [← hut]
    exact hWU b ⟨hub, mem_paramDomain_of_mem_Icc hu⟩
  · exact hxn hxb

variable {σ : ℝ → T.carrier → T.carrier}
  (hσfix : ∀ s, ∀ x ∈ (𝓡∂ 2).boundary T.carrier ∪ ↑T.marked, σ s x = x)
  (hσwd : ∀ᶠ s in 𝓝 s₀, ∀ i, ∀ t ∈ paramDomain (isArc i), σ s (Φ i s₀ t) = Φ i s (θ i s t))

include hθend hθlip hσwd

omit hT in
/-- The estimate along one strand at `p`. -/
lemma eventually_strand_estimate {i : Fin n} {t₀ : ℝ} (ht₀ : t₀ ∈ paramDomain (isArc i))
    {p : T.carrier} (hp : Φ i s₀ t₀ = p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : ℝ × ℝ × ℝ in
        𝓝 s₀ ×ˢ (𝓝[paramDomain (isArc i)] t₀ ×ˢ 𝓝[paramDomain (isArc i)] t₀),
      ‖(extChartAt (𝓡∂ 2) p (σ z.1 (Φ i s₀ z.2.1)) - extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.1)) -
        (extChartAt (𝓡∂ 2) p (σ z.1 (Φ i s₀ z.2.2)) - extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.2))‖ ≤
          η * |z.2.1 - z.2.2| ∧
      ‖extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.1) - extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.2) -
        (z.2.1 - z.2.2) • curveVelocityWithin T (isArc i) (Φ i s₀) t₀‖ ≤
          η * |z.2.1 - z.2.2| := by
  filter_upwards [eventually_branch_estimate hΦ hθend hθlip i ht₀ hη,
    tendsto_fst.eventually hσwd,
    (tendsto_fst.comp tendsto_snd).eventually self_mem_nhdsWithin,
    (tendsto_snd.comp tendsto_snd).eventually self_mem_nhdsWithin] with z h hw h1 h2
  simp only [comp_apply] at h1 h2
  rw [hp] at h
  rwa [hw _ _ h1, hw _ _ h2]

omit hT in
/-- The estimate of a strand at `p` against `p`. -/
lemma eventually_base_estimate {i : Fin n} {t₀ : ℝ} (ht₀ : t₀ ∈ paramDomain (isArc i))
    {p : T.carrier} (hp : Φ i s₀ t₀ = p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ z : ℝ × ℝ in 𝓝 s₀ ×ˢ 𝓝[paramDomain (isArc i)] t₀,
      ‖(extChartAt (𝓡∂ 2) p (σ z.1 (Φ i s₀ z.2)) - extChartAt (𝓡∂ 2) p (Φ i s₀ z.2)) -
        (extChartAt (𝓡∂ 2) p (σ z.1 p) - extChartAt (𝓡∂ 2) p p)‖ ≤ η * |z.2 - t₀| ∧
      ‖extChartAt (𝓡∂ 2) p (Φ i s₀ z.2) - extChartAt (𝓡∂ 2) p p -
        (z.2 - t₀) • curveVelocityWithin T (isArc i) (Φ i s₀) t₀‖ ≤ η * |z.2 - t₀| := by
  have h1 : Tendsto (fun _ : ℝ × ℝ => t₀)
      (𝓝 s₀ ×ˢ 𝓝[paramDomain (isArc i)] t₀) (𝓝[paramDomain (isArc i)] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds, .of_forall fun _ => ht₀⟩
  filter_upwards [(tendsto_fst.prodMk (tendsto_snd.prodMk h1)).eventually
    (eventually_strand_estimate hΦ hθend hθlip hσwd ht₀ hp hη)] with z hz
  simp only [hp] at hz
  exact hz

/-- The estimate of a strand at `p` against the boundary and the marked points. -/
lemma eventually_side_estimate (hfix : ∀ s, ∀ x ∈ (𝓡∂ 2).boundary T.carrier ∪ ↑T.marked,
      σ s x = x) {i : Fin n} {t₀ : ℝ} (ht₀ : t₀ ∈ paramDomain (isArc i))
    {p : T.carrier} (hpt : Φ i s₀ t₀ = p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ × T.carrier in
        𝓝 s₀ ×ˢ (𝓝[paramDomain (isArc i)] t₀ ×ˢ
          𝓝[(𝓡∂ 2).boundary T.carrier ∪ ↑T.marked] p),
      ‖(extChartAt (𝓡∂ 2) p (σ z.1 (Φ i s₀ z.2.1)) - extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.1)) -
        (extChartAt (𝓡∂ 2) p (σ z.1 z.2.2) - extChartAt (𝓡∂ 2) p z.2.2)‖ ≤
      ε * ‖extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.1) - extChartAt (𝓡∂ 2) p z.2.2‖ := by
  set BM : Set T.carrier := (𝓡∂ 2).boundary T.carrier ∪ ↑T.marked
  have hBM : IsClosed BM := ((𝓡∂ 2).isClosed_boundary (M := T.carrier) (n := ∞) (by simp)).union
    T.marked.finite_toSet.isClosed
  by_cases hp : p ∈ BM
  swap
  · simp [notMem_closure_iff_nhdsWithin_eq_bot.1 (hBM.closure_eq.symm ▸ hp)]
  obtain ⟨hi, a, rfl⟩ : isArc i = true ∧ ∃ a, t₀ = endParam a := by
    refine (mem_innerDomain_or_eq_endParam ht₀).resolve_left fun h => ?_
    rw [← hpt] at hp
    exact hp.elim (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      ((hT s₀).isInteriorPoint h)) ((hT s₀).notMem_marked h)
  obtain ⟨c, hc, hside⟩ := exists_side_bound hT (s := s₀) hi a
  rw [hpt] at hside
  have hη : 0 < min (c / 2) (ε * (c / 2)) := lt_min (half_pos hc) (by positivity)
  filter_upwards [(tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).eventually
      (eventually_base_estimate hΦ hθend hθlip hσwd ht₀ hpt hη),
    (tendsto_snd.comp tendsto_snd).eventually hside,
    (tendsto_snd.comp tendsto_snd).eventually (self_mem_nhdsWithin : BM ∈ 𝓝[BM] p)]
    with ⟨s, t, y⟩ ⟨h1, h2⟩ h3 h4
  simp only [comp_apply] at h1 h2 h3 h4 ⊢
  rw [hfix s p hp, sub_self, sub_zero] at h1
  rw [hfix s y h4, sub_self, sub_zero]
  set e := extChartAt (𝓡∂ 2) p
  set X := (t - endParam a) • curveVelocityWithin T (isArc i) (Φ i s₀) (endParam a)
  set δ := |t - endParam a|
  have h5 : c * δ ≤ ‖X - (e y - e p)‖ := h3 (t - endParam a)
  have h6 : ‖X - (e y - e p)‖ ≤ ‖e (Φ i s₀ t) - e p - X‖ + ‖e (Φ i s₀ t) - e y‖ := by
    rw [show X - (e y - e p) = (e (Φ i s₀ t) - e y) - (e (Φ i s₀ t) - e p - X) by abel]
    exact (norm_sub_le _ _).trans (add_comm _ _).le
  have h7 := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (ε * (c / 2)))
    (show 0 ≤ δ from abs_nonneg _)
  have h8 := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (ε * (c / 2)))
    (show 0 ≤ δ from abs_nonneg _)
  have h9 : c / 2 * δ ≤ ‖e (Φ i s₀ t) - e y‖ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h9 hε.le]

/-- The estimate of two strands at `p` against each other. -/
lemma eventually_two_estimate {i j : Fin n} {t₀ u₀ : ℝ} (ht₀ : t₀ ∈ paramDomain (isArc i))
    (hu₀ : u₀ ∈ paramDomain (isArc j)) {p : T.carrier} (hpt : Φ i s₀ t₀ = p)
    (hpu : Φ j s₀ u₀ = p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z : ℝ × ℝ × ℝ in
        𝓝 s₀ ×ˢ (𝓝[paramDomain (isArc i)] t₀ ×ˢ 𝓝[paramDomain (isArc j)] u₀),
      ‖(extChartAt (𝓡∂ 2) p (σ z.1 (Φ i s₀ z.2.1)) - extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.1)) -
        (extChartAt (𝓡∂ 2) p (σ z.1 (Φ j s₀ z.2.2)) - extChartAt (𝓡∂ 2) p (Φ j s₀ z.2.2))‖ ≤
      ε * ‖extChartAt (𝓡∂ 2) p (Φ i s₀ z.2.1) - extChartAt (𝓡∂ 2) p (Φ j s₀ z.2.2)‖ := by
  set e := extChartAt (𝓡∂ 2) p
  by_cases hsame : i = j ∧ ∃ k : ℤ, u₀ = t₀ + k ∧ (isArc i = true → k = 0)
  · obtain ⟨rfl, k, hk, hkA⟩ := hsame
    have hv : 0 < ‖curveVelocityWithin T (isArc i) (Φ i s₀) t₀‖ :=
      norm_pos_iff.2 ((hT s₀).2.2.1 i t₀ ht₀)
    set c := ‖curveVelocityWithin T (isArc i) (Φ i s₀) t₀‖ with hc
    have hη : 0 < min (c / 2) (ε * (c / 2)) := lt_min (half_pos hv) (by positivity)
    have hshift : ∀ s x, Φ i s (x - k) = Φ i s x := fun s x => by
      cases hA : isArc i
      · simpa using ((hT s).periodic hA).int_mul k |>.sub_eq x
      · simp [hkA hA]
    have hmap : Tendsto (fun u : ℝ => u - k) (𝓝[paramDomain (isArc i)] u₀)
        (𝓝[paramDomain (isArc i)] t₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact ((tendsto_id.sub_const (k : ℝ)).mono_left nhdsWithin_le_nhds).trans
          (by rw [hk, add_sub_cancel_right])
      · refine eventually_nhdsWithin_of_forall fun u hu => ?_
        cases hA : isArc i
        · trivial
        · simpa [hkA hA, hA] using hu
    filter_upwards [(tendsto_fst.prodMk ((tendsto_fst.comp tendsto_snd).prodMk
      (hmap.comp (tendsto_snd.comp tendsto_snd)))).eventually
        (eventually_strand_estimate hΦ hθend hθlip hσwd ht₀ hpt hη)]
      with ⟨s, t, u⟩ ⟨h1, h2⟩
    simp only [comp_apply, hshift] at h1 h2 ⊢
    set X := (t - (u - k)) • curveVelocityWithin T (isArc i) (Φ i s₀) t₀ with hX
    set δ := |t - (u - k)|
    have hXn : ‖X‖ = δ * c := norm_smul _ _
    have h3 : ‖X‖ ≤ ‖X - (e (Φ i s₀ t) - e (Φ i s₀ u))‖ + ‖e (Φ i s₀ t) - e (Φ i s₀ u)‖ :=
      norm_le_norm_sub_add _ _
    rw [norm_sub_rev X] at h3
    have h4 := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (ε * (c / 2)))
      (show 0 ≤ δ from abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (ε * (c / 2)))
      (show 0 ≤ δ from abs_nonneg _)
    have h6 : c / 2 * δ ≤ ‖e (Φ i s₀ t) - e (Φ i s₀ u)‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hε.le]
  · obtain ⟨c, hc, hcone⟩ := exists_cone_bound hT (s := s₀) ht₀ hu₀ (hpt.trans hpu.symm) hsame
    have hη : 0 < min (c / 2) (ε * (c / 2)) := lt_min (half_pos hc) (by positivity)
    filter_upwards [(tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).eventually
        (eventually_base_estimate hΦ hθend hθlip hσwd ht₀ hpt hη),
      (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)).eventually
        (eventually_base_estimate hΦ hθend hθlip hσwd hu₀ hpu hη),
      (tendsto_fst.comp tendsto_snd).eventually self_mem_nhdsWithin,
      (tendsto_snd.comp tendsto_snd).eventually self_mem_nhdsWithin]
      with ⟨s, t, u⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩ htd hud
    simp only [comp_apply] at h1 h2 h1' h2' ⊢
    have h3 := hcone t htd u hud
    set X := (t - t₀) • curveVelocityWithin T (isArc i) (Φ i s₀) t₀
    set Y := (u - u₀) • curveVelocityWithin T (isArc j) (Φ j s₀) u₀
    set a := |t - t₀|
    set b := |u - u₀|
    have h4 : ‖X - Y‖ ≤ ‖e (Φ i s₀ t) - e (Φ j s₀ u)‖ +
        (‖e (Φ i s₀ t) - e p - X‖ + ‖e (Φ j s₀ u) - e p - Y‖) := by
      rw [show X - Y = (e (Φ i s₀ t) - e (Φ j s₀ u)) -
        ((e (Φ i s₀ t) - e p - X) - (e (Φ j s₀ u) - e p - Y)) by abel]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
    have h5 := norm_sub_le_norm_sub_add_norm_sub
      (e (σ s (Φ i s₀ t)) - e (Φ i s₀ t)) (e (σ s p) - e p)
      (e (σ s (Φ j s₀ u)) - e (Φ j s₀ u))
    rw [norm_sub_rev (e (σ s p) - e p)] at h5
    have hab : 0 ≤ a + b := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have h7 := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (ε * (c / 2))) hab
    have h8 := mul_le_mul_of_nonneg_right (min_le_right (c / 2) (ε * (c / 2))) hab
    have h9 : c / 2 * (a + b) ≤ ‖e (Φ i s₀ t) - e (Φ j s₀ u)‖ := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h9 hε.le]

include hσfix

/-- A map which follows the family is near the identity. -/
lemma isNearId_movingMap :
    _root_.MarkedSurface.IsNearId (𝓝 s₀)
      (familyStage isArc Φ s₀ ∪ ((𝓡∂ 2).boundary T.carrier ∪ ↑T.marked)) σ := by
  set BM : Set T.carrier := (𝓡∂ 2).boundary T.carrier ∪ ↑T.marked
  set L := familyStage isArc Φ s₀ ∪ BM
  suffices key : ∀ p ∈ L,
      Tendsto (fun z : ℝ × T.carrier => σ z.1 z.2) (𝓝 s₀ ×ˢ 𝓝[L] p) (𝓝 p) ∧
      _root_.MarkedSurface.ChartEstimate (𝓝 s₀) L σ p p from
    ⟨fun p hp => (key p hp).1, fun p hp => (key p hp).2⟩
  intro p _
  set B := {b : Fin n × ℝ // b.2 ∈ Icc (0 : ℝ) 1 ∧ Φ b.1 s₀ b.2 = p}
  have : Finite B :=
    Set.Finite.to_subtype (s := {b : Fin n × ℝ | b.2 ∈ Icc (0 : ℝ) 1 ∧ Φ b.1 s₀ b.2 = p})
      ((Set.finite_univ.prod (Set.finite_iUnion fun i =>
        finite_family_preimage hΦ hT i s₀ p)).subset fun b hb =>
          ⟨trivial, mem_iUnion.2 ⟨b.1, hb⟩⟩)
  set f : Option B → Filter T.carrier := fun b => b.elim (𝓝[BM] p)
    fun b => Filter.map (Φ b.1.1 s₀) (𝓝[paramDomain (isArc b.1.1)] b.1.2) with hf
  have hle : 𝓝[L] p ≤ ⨆ b, f b := nhdsWithin_le_iSup_branch hT p
  have hpull : ∀ {Q : ℝ × T.carrier × T.carrier → Prop},
      (∀ b b', ∀ᶠ z in 𝓝 s₀ ×ˢ (f b ×ˢ f b'), Q z) →
      ∀ᶠ z in 𝓝 s₀ ×ˢ (𝓝[L] p ×ˢ 𝓝[L] p), Q z := fun h =>
    (eventually_prod_prod_iSup h).filter_mono (prod_mono le_rfl (prod_mono hle hle))
  have hdom : ∀ b : B, b.1.2 ∈ paramDomain (isArc b.1.1) := fun b =>
    mem_paramDomain_of_mem_Icc b.2.1
  refine ⟨fun U hU => ?_, fun ε hε => hpull ?_⟩
  · -- the map tends to the identity
    have h1 : ∀ b, ∀ᶠ z : ℝ × T.carrier in 𝓝 s₀ ×ˢ f b, σ z.1 z.2 ∈ U := by
      rintro (_ | b)
      · filter_upwards [tendsto_snd.eventually (mem_nhdsWithin_of_mem_nhds hU),
          tendsto_snd.eventually (self_mem_nhdsWithin : BM ∈ 𝓝[BM] p)] with z hz hz'
        rwa [hσfix z.1 z.2 hz']
      · simp only [hf, Option.elim]
        rw [← Filter.map_id (f := 𝓝 s₀), prod_map_map_eq, eventually_map]
        filter_upwards [(((hΦ b.1.1).continuousOn (s₀, b.1.2) ⟨trivial, hdom b⟩).tendsto.comp
            (tendsto_reparam hθend hθlip b.1.1 b.1.2)).eventually
              (show U ∈ 𝓝 (Φ b.1.1 s₀ b.1.2) by rw [b.2.2]; exact hU),
          tendsto_fst.eventually hσwd, tendsto_snd.eventually self_mem_nhdsWithin]
          with z hz hw hzt
        rw [id, hw _ _ hzt]
        exact hz
    have h3 := hpull (Q := fun z => σ z.1 z.2.1 ∈ U) fun b b' =>
      (tendsto_fst.prodMk (tendsto_fst.comp tendsto_snd)).eventually (h1 b)
    exact (tendsto_fst.prodMk (tendsto_snd.prodMk tendsto_snd)).eventually h3
  · rintro (_ | b) (_ | b')
    · filter_upwards [(tendsto_fst.comp tendsto_snd).eventually
          (self_mem_nhdsWithin : BM ∈ 𝓝[BM] p),
        (tendsto_snd.comp tendsto_snd).eventually (self_mem_nhdsWithin : BM ∈ 𝓝[BM] p)]
        with z h1 h2
      simp only [comp_apply] at h1 h2
      rw [hσfix z.1 _ h1, hσfix z.1 _ h2, sub_self, sub_self, sub_self, norm_zero]
      positivity
    · simp only [hf, Option.elim]
      rw [← Filter.map_id (f := 𝓝[BM] p), prod_map_map_eq, ← Filter.map_id (f := 𝓝 s₀),
        prod_map_map_eq, eventually_map]
      filter_upwards [(tendsto_fst.prodMk ((tendsto_snd.comp tendsto_snd).prodMk
        (tendsto_fst.comp tendsto_snd))).eventually
          (eventually_side_estimate hΦ hT hθend hθlip hσwd hσfix (hdom b') b'.2.2 hε)] with z hz
      simp only [comp_apply] at hz
      rw [norm_sub_rev, norm_sub_rev (extChartAt (𝓡∂ 2) p (id z.2.1))]
      exact hz
    · simp only [hf, Option.elim]
      rw [← Filter.map_id (f := 𝓝[BM] p), prod_map_map_eq, ← Filter.map_id (f := 𝓝 s₀),
        prod_map_map_eq, eventually_map]
      exact eventually_side_estimate hΦ hT hθend hθlip hσwd hσfix (hdom b) b.2.2 hε
    · simp only [hf, Option.elim]
      rw [prod_map_map_eq, ← Filter.map_id (f := 𝓝 s₀), prod_map_map_eq, eventually_map]
      exact eventually_two_estimate hΦ hT hθend hθlip hσwd (hdom b) (hdom b') b.2.2 b'.2.2 hε

omit hθend hθlip hσfix hσwd

/-- **A family of diagrams moves, for nearby times, by ambient isotopies.** -/
theorem eventually_ambientIsotopic_stage (s₀ : ℝ) :
    ∀ᶠ s in 𝓝 s₀, _root_.MarkedSurface.AmbientIsotopic (T.marked : Set T.carrier)
      (familyStage isArc Φ s₀) (familyStage isArc Φ s) := by
  classical
  obtain ⟨θ, hθadd, hθend, hθlip, hθagree⟩ := exists_reparam hΦ hT s₀
  set BM : Set T.carrier := (𝓡∂ 2).boundary T.carrier ∪ ↑T.marked with hBM
  set σ : ℝ → T.carrier → T.carrier := fun s x =>
    if x ∈ BM then x
    else if h : ∃ b : Fin n × ℝ, b.2 ∈ paramDomain (isArc b.1) ∧ Φ b.1 s₀ b.2 = x then
      Φ h.choose.1 s (θ h.choose.1 s h.choose.2)
    else x with hσ
  have hfix : ∀ s, ∀ x ∈ BM, σ s x = x := fun s x hx => if_pos hx
  -- the map does not depend on the parameter chosen
  have hwd : ∀ᶠ s in 𝓝 s₀, ∀ i, ∀ t ∈ paramDomain (isArc i),
      σ s (Φ i s₀ t) = Φ i s (θ i s t) := by
    filter_upwards [hθagree] with s hs i t ht
    rcases mem_innerDomain_or_eq_endParam ht with hti | ⟨hi, a, rfl⟩
    · have hnot : Φ i s₀ t ∉ BM := fun h => h.elim
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          ((hT s₀).isInteriorPoint hti)) ((hT s₀).notMem_marked hti)
      have hex : ∃ b : Fin n × ℝ, b.2 ∈ paramDomain (isArc b.1) ∧ Φ b.1 s₀ b.2 = Φ i s₀ t :=
        ⟨(i, t), ht, rfl⟩
      simp only [hσ, if_neg hnot, dif_pos hex]
      obtain ⟨hb, hbe⟩ := hex.choose_spec
      refine (hs i _ t hti _ ?_ hbe.symm).symm
      refine (mem_innerDomain_or_eq_endParam hb).resolve_right ?_
      rintro ⟨hj, b, hbp⟩
      refine (hT s₀).notMem_marked hti ?_
      rw [← hbe, hbp]
      exact (hT s₀).end_mem_marked hj b
    · rw [hfix s _ (Or.inr ((hT s₀).end_mem_marked hi a)), hθend i hi]
      exact family_end_eq hΦ hT hi a s₀ s
  set stage := familyStage isArc Φ s₀ with hstage
  have hLc : IsCompact (stage ∪ BM) := by
    have h1 : IsClosed stage :=
      CurveDiagram.isClosed_image (D := ⟨n, isArc, fun i => Φ i s₀, hT s₀⟩)
    exact (h1.union (((𝓡∂ 2).isClosed_boundary (M := T.carrier) (n := ∞) (by simp)).union
      T.marked.finite_toSet.isClosed)).isCompact
  filter_upwards [(isNearId_movingMap hΦ hT hθend hθlip hfix hwd).eventually_ambientIsotopic hLc
      (fun x hx => Or.inr (Or.inl hx)) (fun x hx => Or.inr (Or.inr hx))
      (.of_forall fun s => hfix s), hwd, hθlip (1 / 2) one_half_pos] with s hs hw hl
  have h := hs stage subset_union_left
  convert h using 1
  refine Subset.antisymm ?_ ?_
  · intro y hy
    obtain ⟨i, u, hu, rfl⟩ : ∃ i, ∃ u ∈ paramDomain (isArc i), Φ i s u = y := by
      simpa [familyStage] using hy
    obtain ⟨t, ht, rfl⟩ := exists_reparam_eq (fun h b => hθend i h s b) (fun t => (hl i t t).1)
      (fun t u => (hl i t u).2) hu
    exact ⟨Φ i s₀ t, mem_iUnion.2 ⟨i, t, ht, rfl⟩, hw i t ht⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.1 hx
    obtain ⟨t, ht, rfl⟩ := hxi
    rw [hw i t ht]
    exact mem_iUnion.2 ⟨i, _, reparam_mem_paramDomain (fun h b => hθend i h s b)
      (fun t u => (hl i t u).2) ht, rfl⟩

end Canon.MarkedSurface
