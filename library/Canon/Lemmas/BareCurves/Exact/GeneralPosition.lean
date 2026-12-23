/-
Lemmas only: families of perturbations whose solutions are in general position.
-/
import Canon.Lemmas.BareCurves.Exact.GenericSolutions
import Canon.Lemmas.BareCurves.Exact.HeldClean
import Canon.Lemmas.BareCurves.Exact.NewSolutions
import Canon.Lemmas.BareCurves.Exact.RichFamilies
import Canon.Lemmas.BareCurves.Exact.SimpleExists
import Canon.Lemmas.BareCurves.Exact.SolutionAtlas
import Canon.Lemmas.BareCurves.Exact.SolutionTemplates

/-!
# General position

An exact family of perturbations has small changes whose solutions are in general position: they are
clean, or they have one node, which comes apart.  One kind of defects is removed after the other.

## Main results

* `BareCurves.Family.IsSimple.exists_isGeneric`: one step.
* `BareCurves.Family.IsExact.exists_isTransverseWith`: **general position**.
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [FiniteDimensional ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ ε : ℝ} {Λ : Family σ J J₀ (range i)} {ρ : T → BareMap (range i) → ℝ} {O : Set X} {N : ℕ}
  {R : Fin N → EndoField E X} {W : Fin N → Set X} {D : Labels σ J (range i) Λ.number (Fin N → ℝ)}

omit [T2Space X] [SecondCountableTopology X] [FiniteDimensional ℝ T] [FiniteDimensional ℝ V] in
/-- The branches and the labels of a changed family are small if those of the family are. -/
theorem Family.IsChange.isWithin (h : IsTamedFamily w σ J J₀ i) (hε₀ : 0 ≤ ε)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
    (hD : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0)
    {Λ' : Family σ J J₀ (range i)} {N' : ℕ} {R' : Fin N' → EndoField E X}
    {D' : Labels σ J (range i) Λ'.number (Fin N' → ℝ)} {δ : ℝ} (hδ : 0 ≤ δ)
    (h' : Λ.IsChange Λ' A O ρ δ R D R' D') :
    (∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) (δ + ε) x (Λ'.branch t u k p x) (J t x)) ∧
      ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) (δ + ε) x (∑ j, D'.label t u k p j • R' j x) 0 := by
  obtain ⟨n, e, h'⟩ := h'
  exact ⟨fun t ht u k p x => isWithin_add (h.isTamed t) hδ hε₀ ((h' t u k p x).2 ht).1
    (hΛ t ht u _ p x), fun t ht u k p x => isWithin_add (h.isTamed t) hδ hε₀
      ((h' t u k p x).2 ht).2 (hD t ht u _ p x)⟩

section Step

variable (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hA : IsCompact A)
  (hT : finrank ℝ T ≤ 1) (hε₀ : 0 ≤ ε) (hε : 4 * ε < ε₁) (hε' : ε < 1)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  (hρ : IsMapContinuous σ J (range i) ρ) (hO : IsOpen O) (hO' : Disjoint O (range i))
  (hOu : ∀ t u J', IsCurveWithin σ J 𝒜 m A ε₁ t u J' → ∀ p : u.carrier,
    (connectedComponent p ∩ u.toFun ⁻¹' O).Nonempty)
  (hD : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0)

include h hlim hA hT hε₀ hε hε' hΛ hρ hO hO' hOu hD

/-- **One step to general position.**  If the solutions of a simple family have no defects before
the number `k`, a small change has solutions that lie on charts in general position. -/
theorem Family.IsSimple.exists_isGeneric {c₀ : ℝ}
    {a : Labels σ J (range i) Λ.number (Fin N → ℝ)} {κ : T → BareMap (range i) → Fin N → ℝ}
    (hs : Λ.IsSimple 𝒜 m A O ρ c₀ R W D a κ) (hc₀ : 1 < c₀) {c' : ℝ} (hc' : c₀ < c') {c : ℝ}
    (hclean : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, ρ t u ∈ Icc 1 c → IsClean E u) {k : ℕ} (hk : k ≤ 6)
    (hdef : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, c₀ ≤ ρ t u →
      ∀ j < k, defects (E := E) i u.toFun j = ∅) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Λ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (D' a' : Labels σ J (range i) Λ'.number (Fin N' → ℝ))
      (κ' f : T → BareMap (range i) → Fin N' → ℝ) (τ : Fin N' → ℝ),
      Λ.IsChange Λ' A O ρ δ R D R' D' ∧ Λ'.IsSimple 𝒜 m A O ρ c₀ R' W' D' a' κ' ∧
      (∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, ρ t u ∈ Icc 1 c → IsClean E u) ∧
      IsMapContinuous σ J (range i) f ∧
      (∀ t u, c' ≤ ρ t u → ∀ j, κ' t u j = max 0 (f t u j - τ j)) ∧
      ∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, c' ≤ ρ t u → ∀ l, u.IsHolomorphic (Λ'.branch t u l) →
        ∃ α : SolutionChart i R' J₀ a' k, (∀ z ∈ ball 0 α.r, ∀ᶠ z' in 𝓝 z,
            IsNearlyHolomorphic (σ (α.t + (α.y z).1)) (J (α.t + (α.y z).1)) (α.v z')) ∧
          ∃ z ∈ ball 0 α.r, α.coeff z = κ' t u ∧ (∀ j, j ∈ range α.β ↔ κ' t u j ≠ 0) ∧
            α.IsCurve z t u l ∧ α.IsGeneric (fun z => f (α.t + (α.y z).1) (α.v z)) z τ := by
  have := ChartedSpace.locallyCompactSpace E X
  have hε1 : ε < ε₁ := by linarith
  have hc0 : 0 < c₀ := by linarith
  -- enough templates
  obtain ⟨Λ₁, N₁, R₁, W₁, D₁, a₁, κ₁, φ, hsol, hch, hs₁, hr₁⟩ :=
    hs.exists_isRich h hlim hε₀ hε1 hΛ hρ hc0 (k := k) fun t ht u hu hcu =>
      hs.exists_labelledTemplates h hlim hε₀ hε1 hε.le hΛ hρ hk hO hO' hc0 ht hu hcu (by
        obtain ⟨⟨l, hl⟩, hu1, hu2⟩ := hu
        exact hOu t u _ ⟨ht, Λ.comp_self t u l, fun p => isWithin_mono (h.isTamed t) hε₀ hε1.le
          (hΛ t ht u l p _), hl, hu1, hu2⟩) (hdef t ht u hu hcu)
  obtain ⟨hΛ₁, hD₁⟩ := hch.isWithin h hε₀ hΛ hD le_rfl
  rw [zero_add] at hΛ₁ hD₁
  -- small changes have clean solutions where `ρ` is small
  obtain ⟨-, β, -, -, hβ, -, hβR, hβW⟩ := hs₁.isWindowed.exists_smaller h.isClosed_range
  obtain ⟨s, hs0, hs⟩ := hs₁.toIsExact.exists_forall_isClean h hlim hA hε₀ hε hε' hΛ₁ hρ hD₁ hβ hβR
    hβW one_pos (c' := c) fun t ht u hu => hclean t ht u (hsol t ▸ hu)
  have hδs : 0 < min δ s := lt_min hδ hs0
  -- new coefficients
  obtain ⟨Λ', D', a', e, κ', f, τ, hch', hs', ha', hD', hf, hκ', hα⟩ :=
    hr₁.exists_isChange h hlim hA hε₀ hε1 hΛ₁ hρ hc₀ hs₁ (fun t ht u hu hcu =>
      hr₁.exists_finite_charts h hlim hε₀ hε hΛ₁ hc0 hs₁ hk ht hu hcu
        (hdef t ht u (hsol t ▸ hu) hcu)) (Q := fun α f z τ => α.IsGeneric f z τ)
      (fun α f hf => α.ae_isGeneric hT (half_le_self α.isChart.pos.le) hf) hc' hδs
  refine ⟨Λ', N₁, R₁, W₁, D', a', κ', f, τ, ?_, hs', fun t ht u hu hcu => ?_, hf, hκ',
    fun t ht u hu hcu l hl => ?_⟩
  · have h1 := hch.trans h le_rfl hδs.le hch'
    rw [zero_add] at h1
    exact h1.mono h hδs.le (min_le_left _ _)
  · have h0 : 0 < ρ t u := one_pos.trans_le hcu.1
    obtain ⟨G, -, huG, hG⟩ := hs'.exists_isMapOpen t ht u hu h0
    obtain ⟨⟨l, hl⟩, hu1, hu2⟩ := hu
    exact hs t ht u hu1 hu2 hcu (e l) (D'.label t u l)
      ⟨fun p => (hD' t u l p).trans (min_le_right _ _), fun j p hp => hG _ huG l j p (hβW j _ hp),
        (isHolomorphic_congr fun p => by rw [hs'.branch_eq t u h0]).1 hl⟩
  · obtain ⟨α, hv, z, hz, he, hβ, hcur, hgen⟩ := hα t ht u hu hcu l hl
    exact ⟨α.reindex e ha', hv, z, ball_subset_ball (half_le_self α.isChart.pos.le) hz, he, hβ,
      hcur.reindex e ha', hgen.reindex e ha'⟩

/-- **Families whose solutions have no defects** before the number `k`, near a given one. -/
private theorem exists_defects_eq_empty (he : Λ.IsExact 𝒜 m A O ρ R W D) {c₀ : ℝ} (hc₀ : 1 < c₀)
    {c : ℝ} (hc : c₀ < c)
    (hclean : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, ρ t u ∈ Icc 1 c → IsClean E u) {k : ℕ}
    (hk : k ≤ 6) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Λ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (D' a' : Labels σ J (range i) Λ'.number (Fin N' → ℝ))
      (κ' : T → BareMap (range i) → Fin N' → ℝ),
      Λ.IsChange Λ' A O ρ δ R D R' D' ∧ Λ'.IsSimple 𝒜 m A O ρ c₀ R' W' D' a' κ' ∧
      (∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, ρ t u ∈ Icc 1 c → IsClean E u) ∧
      ∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, c₀ ≤ ρ t u →
        ∀ j < k, defects (E := E) i u.toFun j = ∅ := by
  have := ChartedSpace.locallyCompactSpace E X
  have hε1 : ε < ε₁ := by linarith
  induction k generalizing δ with
  | zero =>
    obtain ⟨-, β, -, -, hβ, -, hβR, hβW⟩ := he.isWindowed.exists_smaller h.isClosed_range
    obtain ⟨s, hs0, hs⟩ := he.exists_forall_isClean h hlim hA hε₀ hε hε' hΛ hρ hD hβ hβR hβW one_pos
      hclean
    obtain ⟨Λ', N', R', W', D', a', κ', hch, hs', hheld⟩ :=
      he.exists_isSimple h hlim hε₀ hε1 hΛ hρ hA hβW hc₀ (lt_min hδ hs0)
    refine ⟨Λ', N', R', W', D', a', κ', hch.mono h (by positivity) (min_le_left _ _), hs',
      fun t ht u hu hcu => ?_, fun t ht u hu hcu j hj => absurd hj j.not_lt_zero⟩
    obtain ⟨k, g, hg⟩ := hheld t ht u hu hcu.1
    exact hs t ht u hu.2.1 hu.2.2 hcu k g ⟨fun p => (hg.norm_sub_le p).trans (min_le_right _ _),
      hg.eventually_eq, hg.isHolomorphic⟩
  | succ k ih =>
    let η := min (δ / 2) (min ((ε₁ - 4 * ε) / 8) ((1 - ε) / 2))
    have hη : 0 < η := lt_min (half_pos hδ) (lt_min (by linarith) (by linarith))
    have hη1 : η ≤ δ / 2 := min_le_left _ _
    have hη2 : η ≤ (ε₁ - 4 * ε) / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have hη3 : η ≤ (1 - ε) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨Λ₁, N₁, R₁, W₁, D₁, a₁, κ₁, hch, hs, hclean₁, hdef⟩ := ih (by omega) hη
    obtain ⟨hΛ₁, hD₁⟩ := hch.isWithin h hε₀ hΛ hD hη.le
    obtain ⟨c', hc'₀, hc'⟩ := exists_between hc
    obtain ⟨Λ', N', R', W', D', a', κ', f, τ, hch', hs', hclean', -, -, hα⟩ :=
      hs.exists_isGeneric h hlim hA hT (by positivity) (by linarith) (by linarith) hΛ₁ hρ hO hO' hOu
        hD₁ hc₀ hc'₀ hclean₁ (k := k) (by omega) hdef hη
    refine ⟨Λ', N', R', W', D', a', κ', (hch.trans h hη.le hη.le hch').mono h (by positivity)
      (by linarith), hs', hclean', fun t ht u hu hcu j hj => ?_⟩
    obtain hcu' | hcu' := le_total (ρ t u) c
    · exact (hclean' t ht u hu ⟨hc₀.le.trans hcu, hcu'⟩).defects_eq_empty j
    · obtain ⟨⟨l, hl⟩, -⟩ := id hu
      obtain ⟨α, -, z, hz, -, -, ⟨-, g, -, hgu, -⟩, hgen⟩ := hα t ht u hu (hc'.le.trans hcu') l hl
      rw [← defects_comp_eq_empty_iff g, hgu]
      obtain hjk | rfl := (Nat.lt_succ_iff.1 hj).lt_or_eq
      · exact (defects_comp_eq_empty_iff (α.θ z)).1 (α.defects_eq_empty z hz j hjk)
      · exact hgen.defects_eq_empty (by omega)

end Step

/-- **General position.**  The family `Λ` is exact where `ρ` is positive, and its solutions with
`1 ≤ ρ ≤ c` are clean.  Then there is a change of `Λ` by at most `δ`, where `ρ` is larger than `1`,
that is exact again, and whose solutions with `1 ≤ ρ` are clean or transverse. -/
theorem Family.IsExact.exists_isTransverseWith (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) (hA : IsCompact A) (hT : finrank ℝ T ≤ 1) (hε₀ : 0 ≤ ε)
    (hε : 4 * ε < ε₁) (hε' : ε ≤ 1 / 4)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
    (hρ : IsMapContinuous σ J (range i) ρ) (hO : IsOpen O) (hO' : Disjoint O (range i))
    (hOu : ∀ t u J', IsCurveWithin σ J 𝒜 m A ε₁ t u J' → ∀ p : u.carrier,
      (connectedComponent p ∩ u.toFun ⁻¹' O).Nonempty) (he : Λ.IsExact 𝒜 m A O ρ R W D)
    (hD : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (∑ j, D.label t u k p j • R j x) 0) {c : ℝ}
    (hc : 1 < c)
    (hclean : ∀ t ∈ A, ∀ u ∈ Λ.solutions 𝒜 m t, ρ t u ∈ Icc 1 c → IsClean E u) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (Λ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (D' : Labels σ J (range i) Λ'.number (Fin N' → ℝ)),
      Λ.IsChange Λ' A O ρ δ R D R' D' ∧ Λ'.IsExact 𝒜 m A O ρ R' W' D' ∧
      ∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, 1 ≤ ρ t u →
        (IsClean E u ∧ (finrank ℝ T = 0 → c ≤ ρ t u →
          IsTransverseWith Λ' R' D' O t u univ fun _ => False)) ∨
        (finrank ℝ T = 1 ∧ (∀ k < 6, defects (E := E) i u.toFun k = ∅) ∧
          (nodes i u.toFun).Nonempty ∧ IsTransverseWith Λ' R' D' O t u
            {v | (nodes i v.toFun).Nonempty} (IsMovingNode i u.toFun)) := by
  let η := min (δ / 2) (min ((ε₁ - 4 * ε) / 8) (1 / 8))
  have hη : 0 < η := lt_min (half_pos hδ) (lt_min (by linarith) (by norm_num))
  have hη1 : η ≤ δ / 2 := min_le_left _ _
  have hη2 : η ≤ (ε₁ - 4 * ε) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : η ≤ 1 / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨c', hc'1, hc'⟩ := exists_between hc
  obtain ⟨c₀, hc₀1, hc₀⟩ := exists_between hc'1
  obtain ⟨Λ₁, N₁, R₁, W₁, D₁, a₁, κ₁, hch, hs, hclean₁, hdef⟩ :=
    exists_defects_eq_empty h hlim hA hT hε₀ hε (by linarith) hΛ hρ hO hO' hOu hD he hc₀1
      (hc₀.trans hc') hclean le_rfl hη
  obtain ⟨hΛ₁, hD₁⟩ := hch.isWithin h hε₀ hΛ hD hη.le
  obtain ⟨Λ', N', R', W', D', a', κ', f, τ, hch', hs', hclean', hf, hκ', hα⟩ :=
    hs.exists_isGeneric h hlim hA hT (by positivity) (by linarith) (by linarith) hΛ₁ hρ hO hO' hOu
      hD₁ hc₀1 hc₀ hclean₁ le_rfl hdef hη
  refine ⟨Λ', N', R', W', D', (hch.trans h hη.le hη.le hch').mono h (by positivity) (by linarith),
    hs'.toIsExact, fun t ht u hu hu1 => ?_⟩
  obtain hcu | hcu := le_or_gt (ρ t u) c'
  · exact .inl ⟨hclean' t ht u hu ⟨hu1, hcu.trans hc'.le⟩, fun _ hcu' => by linarith⟩
  · obtain ⟨-, hD₂⟩ := hch'.isWithin h (by positivity) hΛ₁ hD₁ hη.le
    exact (hs'.isTransverseWith_of_isGeneric h hT hO' hρ hf hκ' ht hu (by linarith)
      hcu (fun k p x => isWithin_mono (h.isTamed t) (by positivity) (by linarith)
        (hD₂ t ht u k p x))
      (hα t ht u hu hcu.le)).imp_left fun h1 => ⟨h1.1, fun h0 _ => h1.2 h0⟩

end BareCurves
