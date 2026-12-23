/-
Lemmas only: simple families of perturbations near exact ones.
-/
import Canon.Lemmas.BareCurves.Exact.NewCoefficients
import Canon.Lemmas.BareCurves.Exact.RepeatedTemplates
import Canon.Lemmas.BareCurves.Exact.Staircases
import Canon.Lemmas.BareCurves.Exact.Windows

/-!
# Simple families near exact ones

The labels of an exact family of perturbations are replaced by combinations of labels with finitely
many values, whose coefficients are functions of maps.

## Main result

* `BareCurves.Family.IsExact.exists_isSimple`
-/

open AlgebraicTopology Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ} (h : IsTamedFamily w σ J J₀ i) (hlim : HasCurveLimits σ J 𝒜 m A ε₁)
  {Λ : Family σ J J₀ (range i)} {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε < ε₁)
  (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x))
  {ρ : T → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ)
include h hlim hε₀ hε hΛ hρ

/-- **Simple families near exact ones.**  Their solutions are curves for changed labels of the exact
family. -/
theorem Family.IsExact.exists_isSimple (hA : IsCompact A) {O : Set X} {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels σ J (range i) Λ.number (Fin N → ℝ)} (he : Λ.IsExact 𝒜 m A O ρ R W D)
    {β : Fin N → X → ℝ} (hβ : ∀ j x, β j x < 0 → x ∈ W j) {c : ℝ} (hc : 1 < c) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (Λ' : Family σ J J₀ (range i)) (N' : ℕ) (R' : Fin N' → EndoField E X) (W' : Fin N' → Set X)
      (D' a : Labels σ J (range i) Λ'.number (Fin N' → ℝ))
      (κ : T → BareMap (range i) → Fin N' → ℝ),
      Λ.IsChange Λ' A O ρ δ R D R' D' ∧ Λ'.IsSimple 𝒜 m A O ρ c R' W' D' a κ ∧
      ∀ t ∈ A, ∀ u ∈ Λ'.solutions 𝒜 m t, 1 ≤ ρ t u →
        ∃ k g, IsHeldCurve (J₀ t) R β δ u (D.label t u k) g := by
  obtain ⟨C, α, hC, hRC, hα, hα0, hαR, hαW⟩ := he.isWindowed.exists_smaller h.isClosed_range
  obtain ⟨s, hs, hstairs⟩ := he.exists_staircases h hlim hε₀ hε hΛ hρ hA hC hα hα0 hαR
    (zero_lt_one.trans hc)
  obtain ⟨δ₁, hδ₁, hexact⟩ := Family.IsExact.exists_forall_isExact h hlim hε₀ hε hΛ hρ he
  obtain ⟨δ₂, hδ₂, hconst⟩ := Family.exists_forall_mem_of_isWithin h hlim hε₀ hε hΛ hρ (c := 1)
    (fun t ht u hu hcu => he.eulerCharacteristic_eq t ht u hu (by linarith))
    (P := fun q => ∀ k j p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, D.label q.1 q.2 k p' j = D.label q.1 q.2 k p j)
    fun t ht u hu hcu => eventually_nearLevel_iff.2 (he.exists_isMapOpen t ht u hu (by linarith))
  obtain ⟨η, hη, hchange⟩ := he.toIsGivenBy.exists_isChange_comp h hA hρ
    (lt_min hδ (lt_min hδ₁ hδ₂))
  obtain ⟨r, φ, f, hφ, hφ0, hφ1, hf, hφ2⟩ := hstairs (min s (min η δ))
    (lt_min hs (lt_min hη hδ))
  -- the coefficients
  let ψ (t : T) (u : BareMap (range i)) : ℝ := min 1 (max 0 (2 * (ρ t u - 1) / (c - 1)))
  have hψ : IsMapContinuous σ J (range i) ψ := fun t u P => tendsto_const_nhds.min
    (tendsto_const_nhds.max ((((hρ t u P).sub_const 1).const_mul 2).div_const _))
  have hψ0 (t u) : ψ t u ∈ Icc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  have hψρ (t u) (h : ρ t u ≤ 1) : ψ t u = 0 := by
    have h1 : 2 * (ρ t u - 1) / (c - 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)
    simp [ψ, max_eq_left h1]
  have hψc (t u) (h : (1 + c) / 2 ≤ ρ t u) : ψ t u = 1 := by
    have h1 : 1 ≤ 2 * (ρ t u - 1) / (c - 1) := (one_le_div (by linarith)).2 (by linarith)
    simp [ψ, max_eq_right (zero_le_one.trans h1), h1]
  let ι := Option (Fin r) × Fin N
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let κ (t : T) (u : BareMap (range i)) (l : Fin (Fintype.card ι)) : ℝ :=
    (e l).1.elim (1 - ψ t u * ∑ b, φ t u b) fun b => ψ t u * φ t u b
  let g (y : Fin N → ℝ) (l : Fin (Fintype.card ι)) : ℝ :=
    (e l).1.elim (y (e l).2) fun b => f b (e l).2 (y (e l).2)
  have hκ : IsMapContinuous σ J (range i) κ := fun t u P => tendsto_pi_nhds.2 fun l => by
    have h1 (b) := tendsto_pi_nhds.1 (hφ t u P) b
    simp only [κ]
    rcases (e l).1 with - | b
    · exact tendsto_const_nhds.sub ((hψ t u P).mul (tendsto_finsetSum _ fun b _ => h1 b))
    · exact (hψ t u P).mul (h1 b)
  have hg : ContDiff ℝ ∞ g := contDiff_pi.2 fun l => by
    have h1 : ContDiff ℝ ∞ fun y : Fin N → ℝ => y (e l).2 := contDiff_apply _ _ _
    simp only [g]
    rcases (e l).1 with - | b
    · exact h1
    · exact (hf b _).1.comp h1
  have hsum (t u) (y : Fin N → ℝ) (j) : ∑ l with (e l).2 = j, (κ t u * g y) l =
      y j + ψ t u * ∑ b, φ t u b * (f b j (y j) - y j) := by
    let F (x : ι) : ℝ := (x.1.elim (1 - ψ t u * ∑ b, φ t u b) fun b => ψ t u * φ t u b) *
      x.1.elim (y x.2) fun b => f b x.2 (y x.2)
    calc _ = ∑ l, if (e l).2 = j then F (e l) else 0 := Finset.sum_filter _ _
      _ = ∑ x : ι, if x.2 = j then F x else 0 := e.sum_comp fun x => if x.2 = j then F x else 0
      _ = ∑ o, F (o, j) := by simp [Fintype.sum_prod_type, ι]
      _ = _ := by
        simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_sub, mul_assoc,
          Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
  have hdiff (t u) (y : Fin N → ℝ) (j) :
      |∑ l with (e l).2 = j, (κ t u * g y) l - y j| ≤ min s (min η δ) := by
    rw [hsum, add_sub_cancel_left, abs_mul, abs_of_nonneg (hψ0 t u).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hψ0 t u).2).trans ?_
    calc _ ≤ ∑ b, φ t u b * min s (min η δ) := (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => by
              rw [abs_mul, abs_of_nonneg (hφ0 t u b)]
              exact mul_le_mul_of_nonneg_left ((hf b j).2 _) (hφ0 t u b))
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (by positivity) (hφ1 t u)
  have hκ0 (t u l) : κ t u l ∈ Icc (0 : ℝ) 1 := by
    simp only [κ]
    rcases (e l).1 with - | b
    · have h1 : ψ t u * ∑ b, φ t u b ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hψ0 t u).1 (Finset.sum_nonneg fun b _ => hφ0 t u b),
          mul_le_one₀ (hψ0 t u).2 (Finset.sum_nonneg fun b _ => hφ0 t u b) (hφ1 t u)⟩
      exact ⟨sub_nonneg.2 h1.2, sub_le_self _ h1.1⟩
    · exact ⟨mul_nonneg (hψ0 t u).1 (hφ0 t u b), mul_le_one₀ (hψ0 t u).2 (hφ0 t u b)
        ((Finset.single_le_sum (fun b _ => hφ0 t u b) (Finset.mem_univ b)).trans (hφ1 t u))⟩
  obtain ⟨a, ha⟩ := D.exists_comp hg
  obtain ⟨D₁, hD₁⟩ := a.exists_mul hκ
  obtain ⟨B, hB⟩ : ∃ B, ∀ t u k p, ‖a.label t u k p‖ ≤ B := by
    obtain ⟨r, hr, hD⟩ := he.exists_isUnit
    refine ⟨r⁻¹ + min s (min η δ), fun t u k p =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_⟩
    have h1 := (norm_le_pi_norm _ (e l).2).trans
      (hD t u k p (D.label t u k p) (by simpa using hr.le)).1
    rw [ha]
    simp only [g]
    rcases (e l).1 with - | b
    · exact h1.trans (le_add_of_nonneg_right (by positivity))
    · have h2 := (hf b (e l).2).2 (D.label t u k p (e l).2)
      have h3 := abs_sub_abs_le_abs_sub (f b (e l).2 (D.label t u k p (e l).2))
        (D.label t u k p (e l).2)
      rw [Option.elim_some]
      rw [Real.norm_eq_abs] at h1 ⊢
      linarith
  have hD₂ (t u k p) : D₁.label t u k p = κ t u * g (D.label t u k p) := by rw [hD₁, ha]
  have hB₁ (t u k p) : ‖D₁.label t u k p‖ ≤ B := by
    refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hB t u k p))).2 fun l => ?_
    rw [hD₁, Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hκ0 t u l).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hκ0 t u l).2).trans
      ((norm_le_pi_norm _ l).trans (hB t u k p))
  obtain ⟨Λ', D', e', hD', hg', hΛ'⟩ := hchange _ (fun l => (e l).2)
    (fun l => interior (C (e l).2)) D₁ (hRC.comp _) ⟨B, hB₁⟩
    (fun t u k p j => by
      rw [hD₂]
      exact (hdiff t u _ j).trans ((min_le_right _ _).trans (min_le_left _ _)))
    fun t u hρu k p j => by
      rw [hD₂, hsum, hψρ t u hρu, zero_mul, add_zero]
  obtain ⟨a', ha'⟩ := a.exists_equiv e'
  have hexact' := hexact Λ' _ _ D' hg' (hΛ'.mono h (by positivity)
    ((min_le_right _ _).trans (min_le_left _ _))) fun t u htu k l p hp => by
      filter_upwards [htu (e' k) (e l).2 p ((hC _).2 (interior_subset hp))] with p' h1
      rw [hD', hD', hD₂, hD₂]
      simp only [Pi.mul_apply, g, h1]
  obtain ⟨_, e₂, hΛ₂⟩ := hΛ'.mono h (by positivity) ((min_le_right _ _).trans (min_le_right _ _))
  have hheld {t} (ht : t ∈ A) {u} (hu : u ∈ Λ'.solutions 𝒜 m t) (hu1 : 1 ≤ ρ t u) :
      ∃ k, ∀ β : Fin N → X → ℝ, (∀ j x, β j x < 0 → x ∈ W j) → ∃ g,
        IsHeldCurve (J₀ t) R β (min s (min η δ)) u (D.label t u k) g := by
    have hP := (hconst Λ' (fun t ht u k => ⟨(e₂ k).1, fun p x => ((hΛ₂ t u k p x).2 ht).1⟩) t ht u
      hu hu1).2
    obtain ⟨⟨k, hk⟩, -⟩ := hu
    have hG (p j) : ∑ l with (e l).2 = j, D'.label t u k p l = D.label t u (e' k) p j +
        ψ t u * ∑ b, φ t u b * (f b j (D.label t u (e' k) p j) - D.label t u (e' k) p j) := by
      rw [hD', hD₂, hsum]
    refine ⟨e' k, fun β hβ => ⟨fun p j => ∑ l with (e l).2 = j, D'.label t u k p l,
      fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_, fun j p hp => ?_,
      (isHolomorphic_congr fun p => ?_).1 hk⟩⟩
    · rw [hD', hD₂]
      exact hdiff t u _ j
    · filter_upwards [hP (e' k) j p (hβ j _ hp)] with p' h1
      rw [hG, hG, h1]
    · rw [hg'.branch_eq t u (by linarith), ← movedField_comp]
  refine ⟨Λ', _, _, _, D', a', κ, hΛ'.mono h (by positivity) (min_le_left _ _), ⟨hexact',
    fun t u k p => by rw [hD', hD₁, ha'], ⟨B, fun t u k p => by rw [ha']; exact hB t u (e' k) p⟩,
    hκ, fun t u l => (hκ0 t u l).1, fun t ht u hu hcu l => ?_⟩, fun t ht u hu hu1 => ?_⟩
  swap
  · obtain ⟨k, hk⟩ := hheld ht hu hu1
    obtain ⟨g, hg⟩ := hk β hβ
    exact ⟨k, g, fun p => (hg.norm_sub_le p).trans ((min_le_right _ _).trans (min_le_right _ _)),
      hg.eventually_eq, hg.isHolomorphic⟩
  obtain ⟨k, hk⟩ := hheld ht hu (hc.le.trans hcu)
  obtain ⟨g₀, hg₀⟩ := hk α hαW
  obtain ⟨h1, h2⟩ := hφ2 t ht u hu.2.1 hu.2.2 hcu k g₀ ⟨fun p => (hg₀.norm_sub_le p).trans
    (min_le_left _ _), hg₀.eventually_eq, hg₀.isHolomorphic⟩
  have hψ1 : ∀ᶠ q in nearLevel σ J t u, ψ q.1 q.2 = 1 := (hρ.eventually_nearLevel
    (lt_mem_nhds (show (1 + c) / 2 < ρ t u by linarith))).mono fun q hq => hψc _ _ hq.le
  rcases hl : (e l).1 with - | b
  · left
    filter_upwards [h1, hψ1] with q h3 h4
    simp only [κ, hl, Option.elim_none, h3, h4, one_mul, sub_self]
  · refine (h2 b).imp (fun h3 => ?_) fun h3 => ?_
    · filter_upwards [h3] with q h4
      simp only [κ, hl, Option.elim_some, h4, mul_zero]
    · obtain ⟨F, hF, h3⟩ := h3 (e l).2
      refine ⟨F, hF, ?_⟩
      filter_upwards [h3] with q h4 k p hp
      rw [ha', ha]
      simp only [g, hl, Option.elim_some]
      exact h4 _ p (interior_subset hp)

end BareCurves
