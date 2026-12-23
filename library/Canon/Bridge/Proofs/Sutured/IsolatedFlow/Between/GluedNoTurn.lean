/-
A field glued at the edge of a thin cut does not turn between the edges.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.FilmTime
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.LevelZero

/-!
# No turn of a glued field between the edges

Next to the edge of a thin cut the height of the cut falls along the field where the level is
positive and rises where it is negative, and the level increases where it is small, for the field
between the edges and for that of the flow of the cut, hence for every convex combination.  So a
curve between the edges passes a thin collar of that edge in a short time, once.  A field that
combines the two there, and is that between the edges elsewhere, has no turn between the edges.

## Main results

* `Canon.Sutured.BetweenData.exists_noTurn_glued`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

/-- A level that is crossed upwards stays reached. -/
private theorem le_of_crossing {f f' : ℝ → ℝ} {i j c : ℝ} (hij : i ≤ j)
    (hf : ∀ w ∈ Icc i j, HasDerivWithinAt f (f' w) (Icc i j) w)
    (hc : ∀ w ∈ Icc i j, f w = c → 0 < f' w) (hi : c ≤ f i) : c ≤ f j :=
  neg_le_neg_iff.1 (image_le_of_deriv_right_lt_deriv_boundary' (f := fun w => -f w)
    (B := fun _ => -c) (B' := fun _ => 0)
    (fun w hw => (hf w hw).continuousWithinAt.neg)
    (fun w hw => (hf w (Ico_subset_Icc_self hw)).neg.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hw)) (neg_le_neg hi) continuousOn_const
    (fun w _ => hasDerivWithinAt_const w _ _)
    (fun w hw he => neg_lt_zero.2 (hc w (Ico_subset_Icc_self hw) (neg_inj.1 he)))
    (right_mem_Icc.2 hij))

/-- A function with a rate of at least `k` grows at least so. -/
private theorem mul_le_sub_of_rate {f f' : ℝ → ℝ} {i j k : ℝ} (hij : i ≤ j)
    (hf : ∀ w ∈ Icc i j, HasDerivWithinAt f (f' w) (Icc i j) w)
    (hk : ∀ w ∈ Icc i j, k ≤ f' w) : k * (j - i) ≤ f j - f i := by
  have h1 := image_le_of_deriv_right_le_deriv_boundary (f := fun w => -f w)
    (B := fun w => -f i - k * (w - i)) (B' := fun _ => -k)
    (fun w hw => (hf w hw).continuousWithinAt.neg)
    (fun w hw => (hf w (Ico_subset_Icc_self hw)).neg.mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hw)) (by simp)
    (Continuous.continuousOn (by fun_prop))
    (fun w _ => by
      simpa using ((((hasDerivAt_id w).sub_const i).const_mul k).const_sub (-f i)).hasDerivWithinAt)
    (fun w hw => neg_le_neg (hk w (Ico_subset_Icc_self hw))) (right_mem_Icc.2 hij)
  linarith

/-- If `v` increases at a rate of at least `m` where `|v| ≤ a` and `u ≤ 0` rises at a rate of at
least `k` where `v ≤ -a` and falls so where `a ≤ v`, then `u` stays above `-d` only for a short
time. -/
private theorem sub_le_of_visit {u v u' v' : ℝ → ℝ} {i j a d m k : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hm : 0 < m) (hk : 0 < k) (hij : i ≤ j)
    (hu : ∀ w ∈ Icc i j, HasDerivWithinAt u (u' w) (Icc i j) w)
    (hv : ∀ w ∈ Icc i j, HasDerivWithinAt v (v' w) (Icc i j) w)
    (h0 : ∀ w ∈ Icc i j, u w ≤ 0) (hvm : ∀ w ∈ Icc i j, |v w| ≤ a → m ≤ v' w)
    (hlo : ∀ w ∈ Icc i j, v w ≤ -a → -d ≤ u w → k ≤ u' w)
    (hhi : ∀ w ∈ Icc i j, a ≤ v w → -d ≤ u w → u' w ≤ -k)
    (hui : -d ≤ u i) (huj : -d < u j) : j - i ≤ 2 * a / m + 2 * d / k := by
  have restr : ∀ {f f' : ℝ → ℝ} {i' j' : ℝ},
      (∀ w ∈ Icc i j, HasDerivWithinAt f (f' w) (Icc i j) w) → Icc i' j' ⊆ Icc i j →
        ∀ w ∈ Icc i' j', HasDerivWithinAt f (f' w) (Icc i' j') w :=
    fun hf hs w hw => (hf w (hs hw)).mono hs
  have hvc : ContinuousOn v (Icc i j) := fun w hw => (hv w hw).continuousWithinAt
  have stay : ∀ c, |c| = a → ∀ w ∈ Icc i j, c ≤ v w → ∀ w' ∈ Icc w j, c ≤ v w' :=
    fun c hc w hw hcw w' hw' => le_of_crossing hw'.1 (restr hv (Icc_subset_Icc hw.1 hw'.2))
      (fun y hy e => hm.trans_le (hvm y ⟨hw.1.trans hy.1, hy.2.trans hw'.2⟩ (by rw [e, hc]))) hcw
  -- the times before which the level stays below a value
  have first : ∀ c, ∃ A ∈ Icc i j, (∀ w ∈ Icc i j, w < A → v w < c) ∧
      (A = j ∨ c ≤ v A) := by
    intro c
    have hcl : IsCompact {w ∈ Icc i j | c ≤ v w ∨ w = j} := by
      refine isCompact_Icc.of_isClosed_subset ?_ fun w hw => hw.1
      rw [show {w ∈ Icc i j | c ≤ v w ∨ w = j} = Icc i j ∩ v ⁻¹' Ici c ∪ Icc i j ∩ {j} by
        ext w; simp [and_or_left]]
      exact (hvc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).union
        (isClosed_Icc.inter isClosed_singleton)
    obtain ⟨A, ⟨hA, hA'⟩, hmin⟩ :=
      hcl.exists_isLeast ⟨j, right_mem_Icc.2 hij, Or.inr rfl⟩
    refine ⟨A, hA, fun w hw hwA => ?_, hA'.symm⟩
    by_contra! hge
    exact hwA.not_ge (hmin ⟨hw, Or.inl hge⟩)
  have below : ∀ c A, A ∈ Icc i j → (∀ w ∈ Icc i j, w < A → v w < c) → i < A →
      ∀ w ∈ Icc i A, v w ≤ c := fun c A hA hlt hiA w hw => by
    rw [← closure_Ico hiA.ne] at hw
    refine le_on_closure (fun y hy => (hlt y ⟨hy.1, hy.2.le.trans hA.2⟩ hy.2).le) ?_
      continuousOn_const hw
    rw [closure_Ico hiA.ne]
    exact hvc.mono (Icc_subset_Icc le_rfl hA.2)
  obtain ⟨A, hA, hAlt, hAc⟩ := first (-a)
  obtain ⟨B, hB, hBlt, hBc⟩ := first a
  have hAB : A ≤ B := by
    by_contra! hlt
    rcases hBc with rfl | hBc
    · exact hlt.not_ge hA.2
    · linarith [hAlt B hB hlt]
  have e1 : A - i ≤ d / k := by
    rcases hA.1.eq_or_lt with he | hiA
    · rw [he, sub_self]; positivity
    have hva := below _ A hA hAlt hiA
    have hs : Icc i A ⊆ Icc i j := Icc_subset_Icc le_rfl hA.2
    have hge : ∀ w ∈ Icc i A, -d ≤ u w := fun w hw =>
      le_of_crossing hw.1 (restr hu ((Icc_subset_Icc le_rfl hw.2).trans hs))
        (fun y hy e => hk.trans_le (hlo y (hs ⟨hy.1, hy.2.trans hw.2⟩)
          (hva y ⟨hy.1, hy.2.trans hw.2⟩) e.ge)) hui
    have hr := mul_le_sub_of_rate hA.1 (restr hu hs) (k := k)
      fun w hw => hlo w (hs hw) (hva w hw) (hge w hw)
    rw [le_div_iff₀ hk]
    linarith [h0 A hA]
  have e2 : B - A ≤ 2 * a / m := by
    rcases hAB.eq_or_lt with he | hlt
    · rw [he, sub_self]; positivity
    have hAj : A < j := hlt.trans_le hB.2
    have hAv : -a ≤ v A := hAc.resolve_left hAj.ne
    have hs : Icc A B ⊆ Icc i j := Icc_subset_Icc hA.1 hB.2
    have hba := below a B hB hBlt (hA.1.trans_lt hlt)
    have habs : ∀ w ∈ Icc A B, |v w| ≤ a := fun w hw => abs_le.2
      ⟨stay (-a) (by rw [abs_neg, abs_of_pos ha]) A hA hAv w ⟨hw.1, (hs hw).2⟩,
        hba w ⟨(hs hw).1, hw.2⟩⟩
    have hr := mul_le_sub_of_rate hAB (restr hv hs) (k := m)
      fun w hw => hvm w (hs hw) (habs w hw)
    rw [le_div_iff₀ hm]
    linarith [(abs_le.1 (habs B (right_mem_Icc.2 hAB))).2]
  have e3 : j - B ≤ d / k := by
    rcases hB.2.eq_or_lt with he | hBj
    · rw [he, sub_self]; positivity
    have hBv : a ≤ v B := hBc.resolve_left hBj.ne
    have hva : ∀ w ∈ Icc B j, a ≤ v w := stay a (abs_of_pos ha) B hB hBv
    have hs : Icc B j ⊆ Icc i j := Icc_subset_Icc hB.1 le_rfl
    have hge : ∀ w ∈ Icc B j, -d ≤ u w := fun w hw => by
      by_contra! hlt
      have hs' : Icc w j ⊆ Icc B j := Icc_subset_Icc hw.1 le_rfl
      have h1 := le_of_crossing (f := fun y => -u y) hw.2
        (fun y hy => (restr hu (hs'.trans hs) y hy).neg)
        (fun y hy (e : -u y = d) => neg_pos.2 ((hhi y (hs (hs' hy)) (hva y (hs' hy))
          (by linarith)).trans_lt (neg_lt_zero.2 hk))) (c := d) (by linarith)
      linarith
    have hr := mul_le_sub_of_rate (f := fun w => -u w) hB.2 (fun w hw => (restr hu hs w hw).neg)
      (k := k) fun w hw => le_neg.1 (hhi w (hs hw) (hva w hw) (hge w hw))
    rw [le_div_iff₀ hk]
    linarith [h0 B hB]
  have e4 : d / k + d / k = 2 * d / k := by ring
  linarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h s : N → ℝ} {φ : N → ℂ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- Where a non-negative function is small another that is positive at its zeros is bounded
below. -/
private theorem exists_margin {K : Set N} (hK : IsCompact K) {g P : N → ℝ} (hg : Continuous g)
    (hP : Continuous P) (h0 : ∀ x ∈ K, g x ≤ 0 → 0 < P x) :
    ∃ η > 0, ∀ x ∈ K, g x ≤ η → η ≤ P x := by
  obtain rfl | hne := K.eq_empty_or_nonempty
  · exact ⟨1, one_pos, fun x hx => hx.elim⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (hg.max hP).continuousOn
  have hpos : 0 < max (g x₀) (P x₀) := by
    rcases le_or_gt (g x₀) 0 with h | h
    · exact lt_max_of_lt_right (h0 x₀ hx₀ h)
    · exact lt_max_of_lt_left h
  refine ⟨max (g x₀) (P x₀) / 2, half_pos hpos, fun x hx hgx => ?_⟩
  rcases le_max_iff.1 (isMinOn_iff.1 hmin x hx) with h | h <;> linarith

omit [IsManifold (𝓡 3) ∞ N] in
/-- A function along a curve of a field has its rate as derivative. -/
private theorem hasDerivWithinAt_comp_curve {c : ℝ → N} {Z : N → EuclideanSpace ℝ (Fin 3)}
    {S : Set ℝ} (hc : IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) S) {F : N → ℝ}
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun u => F (c u)) (rateAlong Z F (c t)) S t := by
  have h1 := ((hF.mdifferentiable (by simp) (c t)).hasMFDerivAt.comp_hasMFDerivWithinAt t
    (hc t ht))
  rw [hasMFDerivWithinAt_iff_hasFDerivWithinAt] at h1
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F (c t)
  have h2 : HasFDerivWithinAt (fun u => F (c u))
      (L.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (Z (c t)))) S t := h1
  exact h2.hasDerivWithinAt.congr_deriv (congrArg L (one_smul ℝ (Z (c t))))

namespace BetweenData

variable (B : BetweenData h s φ)

omit [IsManifold (𝓡 3) ∞ N] in
/-- A convex combination has its rate above those of its parts. -/
private theorem le_rate_combination {X W Z : N → EuclideanSpace ℝ (Fin 3)} {F : N → ℝ} {x : N}
    {k : ℝ} (hw : ∃ w ∈ Icc (0 : ℝ) 1, Z x = w • X x + (1 - w) • W x)
    (hX : k ≤ rateAlong X F x) (hW : k ≤ rateAlong W F x) : k ≤ rateAlong Z F x := by
  obtain ⟨w, ⟨h0, h1⟩, hZ⟩ := hw
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x
  have e : rateAlong Z F x = w * L (X x) + (1 - w) * L (W x) := by
    show L (Z x) = _
    rw [hZ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e]
  calc k = w * k + (1 - w) * k := by ring
    _ ≤ w * L (X x) + (1 - w) * L (W x) :=
      add_le_add (mul_le_mul_of_nonneg_left hX h0)
        (mul_le_mul_of_nonneg_left hW (sub_nonneg.2 h1))

omit [IsManifold (𝓡 3) ∞ N] in
/-- A convex combination has its rate below those of its parts. -/
private theorem rate_combination_le {X W Z : N → EuclideanSpace ℝ (Fin 3)} {F : N → ℝ} {x : N}
    {k : ℝ} (hw : ∃ w ∈ Icc (0 : ℝ) 1, Z x = w • X x + (1 - w) • W x)
    (hX : rateAlong X F x ≤ k) (hW : rateAlong W F x ≤ k) : rateAlong Z F x ≤ k := by
  obtain ⟨w, ⟨h0, h1⟩, hZ⟩ := hw
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x
  have e : rateAlong Z F x = w * L (X x) + (1 - w) * L (W x) := by
    show L (Z x) = _
    rw [hZ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [e]
  calc w * L (X x) + (1 - w) * L (W x) ≤ w * k + (1 - w) * k :=
      add_le_add (mul_le_mul_of_nonneg_left hX h0)
        (mul_le_mul_of_nonneg_left hW (sub_nonneg.2 h1))
    _ = k := by ring

/-- **No turn of a glued field.**  For a thin cut, every field that is that between the edges
outside a small neighbourhood of the edge of the cut, and inside it a convex combination with a
field that crosses this edge as a side flow of the cut does, has no turn between the edges: a
curve of it that is next to the sheet somewhere has positive real part of `φ` throughout. -/
theorem exists_noTurn_glued [T2Space N] [CompactSpace N] (hK : IsCompact {x | 0 ≤ h x}) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀, ∀ r : ℝ, r ≠ 0 → ∀ (f : N → ℝ), B.IsBetweenHeight ε r f →
      ∀ X : N → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) N)) →
      (∃ κ : N → ℝ, Continuous κ ∧ ∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
        0 < κ x ∧ rateAlong X (fun y => Complex.normSq (φ y - 1) * h y - ε) x =
          -(κ x * (Complex.normSq (φ x - 1) * s x - h x * (φ x).im))) →
      (∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 →
        Complex.normSq (φ x - 1) * s x - h x * (φ x).im = 0 →
          0 < rateAlong X (fun y => Complex.normSq (φ y - 1) * s y - h y * (φ y).im) x) →
      ∃ U, IsOpen U ∧ (∀ x, Complex.normSq (φ x - 1) * h x - ε = 0 → x ∈ U) ∧
        ∀ Z : N → EuclideanSpace ℝ (Fin 3), (∀ x ∈ B.between ε, x ∉ U → Z x = B.field r x) →
          (∀ x, ∃ w ∈ Icc (0 : ℝ) 1, Z x = w • X x + (1 - w) • B.field r x) →
          ∀ (c : ℝ → N) (a b : ℝ), (∀ t ∈ Icc a b, c t ∈ B.between ε) →
            IsMIntegralCurveOn (I := 𝓡 3) c (fun y => Z y) (Icc a b) →
            ∀ u ∈ Icc a b, B.zone ≤ (φ (c u)).re → ∀ t ∈ Icc a b, 0 < (φ (c t)).re := by
  obtain ⟨ε₀, hε₀, hturn⟩ := B.exists_noTurn hK
  refine ⟨ε₀, hε₀, fun ε hε r hr f hb X hX hXr hXs => ?_⟩
  set W : N → EuclideanSpace ℝ (Fin 3) := B.field r
  have hW : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) N) :=
    B.contMDiff_base.add_section (((SlabAngle.contDiff_speedShift hr).contMDiff.comp
      B.contMDiff_map).smul_section B.contMDiff_across)
  set h₀ : N → ℝ := fun y => Complex.normSq (φ y - 1) * h y - ε
  have hh₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h₀ :=
    (B.contMDiff_gauge.mul B.contMDiff_height).sub contMDiff_const
  set V := B.level r
  have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ V := B.contMDiff_level hr
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).re :=
    Complex.reCLM.contDiff.contMDiff.comp B.contMDiff_map
  have hKb : IsCompact (B.between ε) := by
    refine hK.of_isClosed_subset ?_ fun x hx => hx.1
    exact (isClosed_le continuous_const B.contMDiff_height.continuous).inter
      (isClosed_le (B.contMDiff_gauge.continuous.mul B.contMDiff_height.continuous)
        continuous_const)
  have rc : ∀ {Y : N → EuclideanSpace ℝ (Fin 3)} {F : N → ℝ},
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) N)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F → Continuous (rateAlong Y F) :=
    fun hY hF => (contMDiff_rateAlong hF hY).continuous
  -- the level increases where it is small
  obtain ⟨η₁, hη₁, hV₁⟩ := exists_margin hKb hV.continuous.abs (rc hW hV)
    fun x hx h0 => hb.level_increases x hx (abs_nonpos_iff.1 h0)
  obtain ⟨η₂, hη₂, hV₂⟩ := exists_margin hKb (hV.continuous.abs.max hh₀.continuous.abs)
    (rc hX hV) fun x hx h0 => by
      obtain ⟨h1, h2⟩ := max_le_iff.1 h0
      obtain ⟨-, hz, hrate⟩ := B.level_cut hb hr hε.1 (abs_nonpos_iff.1 h2)
      exact hrate X (abs_nonpos_iff.1 h1)
        (hXs x (abs_nonpos_iff.1 h2) (hz.1 (abs_nonpos_iff.1 h1)))
  -- a bound for the speed of the real part
  obtain ⟨C₀, hC₀⟩ := hKb.bddAbove_image
    (((rc hX hre).abs.max (rc hW hre).abs)).continuousOn
  set C := max C₀ 1
  have hC : ∀ x ∈ B.between ε, |rateAlong X (fun y => (φ y).re) x| ≤ C ∧
      |rateAlong W (fun y => (φ y).re) x| ≤ C := fun x hx =>
    max_le_iff.1 ((hC₀ (mem_image_of_mem _ hx)).trans (le_max_left _ _))
  have hC1 : 1 ≤ C := le_max_right _ _
  set m := min η₁ η₂
  have hm : 0 < m := lt_min hη₁ hη₂
  set a₀ := min m (m / (32 * C)) with ha₀
  have ha : 0 < a₀ := lt_min hm (by positivity)
  -- off the zero of the level the height of the cut moves
  obtain ⟨cW, -, hcW⟩ := hb.cut_rate
  obtain ⟨cX, -, hcX⟩ := hXr
  obtain ⟨η₃, hη₃, hlo⟩ := exists_margin (hKb.inter_right (isClosed_le hV.continuous
      (continuous_const (y := -a₀)))) hh₀.continuous.abs ((rc hX hh₀).min (rc hW hh₀))
    fun x ⟨hx, (hva : V x ≤ -a₀)⟩ h0 => by
      have h1 := abs_nonpos_iff.1 h0
      obtain ⟨hp, hz, -⟩ := B.level_cut hb hr hε.1 h1
      have hs : Complex.normSq (φ x - 1) * s x - h x * (φ x).im < 0 :=
        lt_of_le_of_ne (not_lt.1 fun hpos => absurd (hp.2 hpos) (by linarith))
          fun e => absurd (hz.2 e) (by linarith)
      refine lt_min ?_ ?_
      · rw [(hcX x h1).2]; linarith [mul_neg_of_pos_of_neg (hcX x h1).1 hs]
      · rw [(hcW x h1).2]; linarith [mul_neg_of_pos_of_neg (hcW x h1).1 hs]
  obtain ⟨η₄, hη₄, hhi⟩ := exists_margin (hKb.inter_right (isClosed_le
      (continuous_const (y := a₀)) hV.continuous)) hh₀.continuous.abs
    ((rc hX hh₀).neg.min (rc hW hh₀).neg)
    fun x ⟨hx, (hva : a₀ ≤ V x)⟩ h0 => by
      have h1 := abs_nonpos_iff.1 h0
      obtain ⟨hp, -, -⟩ := B.level_cut hb hr hε.1 h1
      have hs := hp.1 (ha.trans_le hva)
      refine lt_min ?_ ?_
      · exact neg_pos.2 ((hcX x h1).2.trans_lt (neg_neg_of_pos (mul_pos (hcX x h1).1 hs)))
      · exact neg_pos.2 ((hcW x h1).2.trans_lt (neg_neg_of_pos (mul_pos (hcW x h1).1 hs)))
  set k := min η₃ η₄
  have hk : 0 < k := lt_min hη₃ hη₄
  set d := min (min η₂ k) (k / (32 * C))
  have hd : 0 < d := lt_min (lt_min hη₂ hk) (by positivity)
  refine ⟨{x | |h₀ x| < d}, isOpen_lt hh₀.continuous.abs continuous_const,
    fun x hx => by show |h₀ x| < d; rw [show h₀ x = 0 from hx, abs_zero]; exact hd,
    fun Z hZW hZ c a b hin hc u hu hzu => ?_⟩
  have hcc : ContinuousOn c (Icc a b) := fun t ht => (hc t ht).continuousWithinAt
  have hneg : ∀ t ∈ Icc a b, h₀ (c t) ≤ 0 := fun t ht => sub_nonpos.2 (hin t ht).2
  have hout : ∀ x ∈ B.between ε, h₀ x ≤ -d → Z x = W x := fun x hx hxd =>
    hZW x hx fun (hU : |h₀ x| < d) => by linarith [(abs_lt.1 hU).1]
  have hnear : ∀ x ∈ B.between ε, -d ≤ h₀ x → |h₀ x| ≤ d := fun x hx hxd =>
    abs_le.2 ⟨hxd, (show h₀ x ≤ 0 from sub_nonpos.2 hx.2).trans hd.le⟩
  have hvm : ∀ t ∈ Icc a b, |V (c t)| ≤ a₀ → m ≤ rateAlong Z V (c t) := fun t ht hv => by
    have hx := hin t ht
    have h1 : m ≤ rateAlong W V (c t) := (min_le_left _ _).trans
      (hV₁ _ hx (hv.trans ((min_le_left _ _).trans (min_le_left _ _))))
    rcases le_or_gt (-d) (h₀ (c t)) with hd' | hd'
    · refine le_rate_combination (hZ _) ((min_le_right _ _).trans (hV₂ _ hx (max_le ?_ ?_))) h1
      · exact hv.trans ((min_le_left _ _).trans (min_le_right _ _))
      · exact (hnear _ hx hd').trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact h1.trans_eq (by rw [rateAlong, rateAlong, hout _ hx hd'.le])
  have hdk : ∀ x ∈ B.between ε, -d ≤ h₀ x → |h₀ x| ≤ k := fun x hx hxd =>
    (hnear x hx hxd).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlow : ∀ t ∈ Icc a b, V (c t) ≤ -a₀ → -d ≤ h₀ (c t) → k ≤ rateAlong Z h₀ (c t) :=
    fun t ht hv hxd => by
      have h1 := le_min_iff.1 (hlo _ ⟨hin t ht, hv⟩
        ((hdk _ (hin t ht) hxd).trans (min_le_left _ _)))
      exact le_rate_combination (hZ _) ((min_le_left _ _).trans h1.1)
        ((min_le_left _ _).trans h1.2)
  have hhigh : ∀ t ∈ Icc a b, a₀ ≤ V (c t) → -d ≤ h₀ (c t) → rateAlong Z h₀ (c t) ≤ -k :=
    fun t ht hv hxd => by
      have h1 := le_min_iff.1 (hhi _ ⟨hin t ht, hv⟩
        ((hdk _ (hin t ht) hxd).trans (min_le_right _ _)))
      exact rate_combination_le (hZ _) (le_neg.1 ((min_le_right _ _).trans h1.1))
        (le_neg.1 ((min_le_right _ _).trans h1.2))
  have hspeed : ∀ t ∈ Icc a b, |rateAlong Z (fun y => (φ y).re) (c t)| ≤ C := fun t ht => by
    obtain ⟨h1, h2⟩ := hC _ (hin t ht)
    exact abs_le.2 ⟨le_rate_combination (hZ _) (abs_le.1 h1).1 (abs_le.1 h2).1,
      rate_combination_le (hZ _) (abs_le.1 h1).2 (abs_le.1 h2).2⟩
  -- the times in the collar
  set T := {t ∈ Icc a b | -d < h₀ (c t)}
  have hfield : ∀ i j, Icc i j ⊆ Icc a b → (∀ t ∈ Icc i j, h₀ (c t) ≤ -d) →
      IsMIntegralCurveOn (I := 𝓡 3) c (fun y => W y) (Icc i j) := fun i j hs hle t ht => by
    have h1 := hc.mono hs t ht
    simpa only [hout _ (hin t (hs ht)) (hle t ht)] using h1
  have hTle : ∀ t ∈ Icc a b, t ∉ T → h₀ (c t) ≤ -d := fun t ht hT =>
    not_lt.1 fun hlt => hT ⟨ht, hlt⟩
  have hhc : ContinuousOn (fun t => h₀ (c t)) (Icc a b) := hh₀.continuous.comp_continuousOn hcc
  rcases T.eq_empty_or_nonempty with hT | hT
  · -- the collar is not met
    exact hturn ε hε r c a b b (b + 1) hcc hin
      (hfield a b subset_rfl fun t ht => hTle t ht (by rw [hT]; exact notMem_empty _))
      (by rw [Icc_eq_empty (by linarith)]; exact fun t ht => ht.elim)
      (fun t ht t' ht' => by
        rw [show t = b from le_antisymm ht.1.2 ht.2.1,
          show t' = b from le_antisymm ht'.1.2 ht'.2.1]
        simp) u hu hzu
  have hT₀ : BddBelow T := ⟨a, fun t ht => ht.1.1⟩
  have hT₁ : BddAbove T := ⟨b, fun t ht => ht.1.2⟩
  have hlen : sSup T - sInf T ≤ 2 * a₀ / m + 2 * d / k := by
    suffices hpair : ∀ i ∈ T, ∀ j ∈ T, i ≤ j → j - i ≤ 2 * a₀ / m + 2 * d / k by
      have h1 : ∀ i ∈ T, sSup T ≤ i + (2 * a₀ / m + 2 * d / k) := fun i hi =>
        csSup_le hT fun j hj => by
          rcases le_total i j with hij | hij
          · linarith [hpair i hi j hj hij]
          · have : (0 : ℝ) ≤ 2 * a₀ / m + 2 * d / k := by positivity
            linarith
      linarith [le_csInf hT fun i hi => show sSup T - (2 * a₀ / m + 2 * d / k) ≤ i by
        linarith [h1 i hi]]
    intro i hi j hj hij
    have hs : Icc i j ⊆ Icc a b := Icc_subset_Icc hi.1.1 hj.1.2
    exact sub_le_of_visit ha hd hm hk hij
      (fun w hw => hasDerivWithinAt_comp_curve (hc.mono hs) hh₀ hw)
      (fun w hw => hasDerivWithinAt_comp_curve (hc.mono hs) hV hw)
      (fun w hw => hneg w (hs hw)) (fun w hw => hvm w (hs hw))
      (fun w hw => hlow w (hs hw)) (fun w hw => hhigh w (hs hw)) hi.2.le hj.2
  set t₁ := sInf T
  set t₂ := sSup T
  have h₁ : t₁ ∈ Icc a b := ⟨le_csInf hT fun t ht => ht.1.1,
    (csInf_le hT₀ hT.some_mem).trans hT.some_mem.1.2⟩
  have h₂ : t₂ ∈ Icc a b := ⟨hT.some_mem.1.1.trans (le_csSup hT₁ hT.some_mem),
    csSup_le hT fun t ht => ht.1.2⟩
  refine hturn ε hε r c a b (if t₁ = a then a - 1 else t₁) (if t₂ = b then b + 1 else t₂) hcc hin
    ?_ ?_ ?_ u hu hzu
  · split_ifs with he
    · rw [Icc_eq_empty (by linarith)]; exact fun t ht => ht.elim
    refine hfield a t₁ (Icc_subset_Icc le_rfl h₁.2) fun t ht => ?_
    rw [← closure_Ico (Ne.symm he)] at ht
    refine le_on_closure (fun y hy => hTle y ⟨hy.1, hy.2.le.trans h₁.2⟩ fun hyT =>
      hy.2.not_ge (csInf_le hT₀ hyT)) ?_ continuousOn_const ht
    rw [closure_Ico (Ne.symm he)]
    exact hhc.mono (Icc_subset_Icc le_rfl h₁.2)
  · split_ifs with he
    · rw [Icc_eq_empty (by linarith)]; exact fun t ht => ht.elim
    refine hfield t₂ b (Icc_subset_Icc h₂.1 le_rfl) fun t ht => ?_
    rw [← closure_Ioc he] at ht
    refine le_on_closure (fun y hy => hTle y ⟨h₂.1.trans hy.1.le, hy.2⟩ fun hyT =>
      hy.1.not_ge (le_csSup hT₁ hyT)) ?_ continuousOn_const ht
    rw [closure_Ioc he]
    exact hhc.mono (Icc_subset_Icc h₂.1 le_rfl)
  intro t ht t' ht'
  -- both times are in the short interval
  have hmem : ∀ w ∈ Icc a b ∩ Icc (if t₁ = a then a - 1 else t₁) (if t₂ = b then b + 1 else t₂),
      w ∈ Icc t₁ t₂ := fun w ⟨hw, hw'⟩ => by
    constructor
    · rcases eq_or_ne t₁ a with he | he
      · rw [he]; exact hw.1
      · simpa [he] using hw'.1
    · rcases eq_or_ne t₂ b with he | he
      · rw [he]; exact hw.2
      · simpa [he] using hw'.2
  obtain ⟨hwt, hwt'⟩ := hmem t ht, hmem t' ht'
  have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (fun w hw => hasDerivWithinAt_comp_curve hc hre hw)
    (fun w hw => hspeed w hw) ht.1 ht'.1
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
  refine hbound.trans ((mul_le_mul_of_nonneg_left
    ((abs_sub_le_of_le_of_le hwt'.1 hwt'.2 hwt.1 hwt.2).trans hlen) (by linarith)).trans ?_)
  have e1 : a₀ * (32 * C) ≤ m := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have e2 : d * (32 * C) ≤ k := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  calc C * (2 * a₀ / m + 2 * d / k) = (a₀ * (32 * C)) / m / 16 + (d * (32 * C)) / k / 16 := by ring
    _ ≤ 1 / 16 + 1 / 16 := by
      gcongr <;> exact (div_le_one (by positivity)).2 ‹_›
    _ = 1 / 8 := by norm_num

end BetweenData

end Canon.Sutured

end
