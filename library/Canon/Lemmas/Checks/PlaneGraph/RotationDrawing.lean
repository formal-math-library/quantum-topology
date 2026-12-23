import Canon.Lemmas.Checks.PlaneGraph.Euler
import Canon.Lemmas.Checks.PlaneGraph.LinePicture
import Canon.Lemmas.Checks.PlaneGraph.Trim
import Canon.Lemmas.Graph.PlaneFrontier

/-!
# Plane graphs with a given turn about the vertices

A combinatorial map, given by the turn `σ` of its darts about the vertices and the flip `α` of its
edges, has genus zero exactly when it is drawn in the plane in such a way that `σ` takes each half
edge to the next one counterclockwise.

## Main results

* `Checks.PlaneGraph.isGenusZero_iff_exists_straightStarts`
-/

open Set Filter Topology Jordan CombinatorialMapB Function

namespace Checks.PlaneGraph

variable {D : Type*} {σ α : Equiv.Perm D}

/-- The angle at which a half edge leaves a vertex at the height `h`, for the horizontal distance
`u`. -/
theorem sub_eq_mul_exp {u h : ℝ} (hh : 0 < h) : (⟨u, -h⟩ : ℂ) =
    (h * Real.sqrt (1 + (u / h) ^ 2) : ℝ) *
      Complex.exp ((Real.arctan (u / h) - Real.pi / 2 : ℝ) * Complex.I) := by
  have h1 : 0 < Real.sqrt (1 + (u / h) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two, Real.sin_arctan, Real.cos_arctan]
  refine Complex.ext ?_ ?_
  · simp
    field_simp
  · simp
    field_simp

/-- **Plane graphs with a given turn.** A map of genus zero is drawn in the plane with its half
edges turning about the vertices as the map says. -/
theorem exists_straightStarts_of_hasFacePotentials [Fintype D] (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) (h : HasFacePotentials σ α) :
    ∃ A : StraightStarts α, (∀ d, A.base (σ d) = A.base d) ∧
      (∀ d d', A.base d = A.base d' → σ.SameCycle d d') ∧ ∀ d, ∃ τ : ℝ, 0 < τ ∧
        A.bend (σ d) - A.base (σ d) = Complex.exp (τ * Complex.I) * (A.bend d - A.base d) ∧
          ∀ θ ∈ Ioo 0 τ, ∀ e, A.base e = A.base d →
            A.bend e - A.base e ≠ Complex.exp (θ * Complex.I) * (A.bend d - A.base d) := by
  rcases isEmpty_or_nonempty D with hD | ⟨⟨d₀⟩⟩
  · obtain ⟨A, -⟩ := exists_straightStarts (α := α) (P := isEmptyElim) (m := isEmptyElim)
      (H := isEmptyElim) isEmptyElim isEmptyElim isEmptyElim
    exact ⟨A, isEmptyElim, isEmptyElim, isEmptyElim⟩
  obtain ⟨x, hx, -, hxσ, hxα⟩ := exists_lineOrder hα h d₀
  obtain ⟨p, hpσ, hp0, -, hpd⟩ := exists_stars hx hxσ
  have hpv : ∀ d d', p d = p d' ↔ σ.SameCycle d d' := fun d d' =>
    ⟨fun h0 => by
      by_contra h1
      exact Set.disjoint_left.1 (hpd d d' h1) (left_mem_segment ℝ _ _)
        (h0 ▸ left_mem_segment ℝ _ _),
      Equiv.Perm.SameCycle.rel_of_forall_rel_apply (r := fun d d' => p d = p d')
        ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ fun d => (hpσ d).symm⟩
  -- heights
  have hup : ∀ d, ∀ z ∈ segment ℝ (p d) (x d), 0 ≤ z.im ∧ (z.im = 0 → z = x d) := by
    rintro d z ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : (a • p d + b • (x d : ℂ)).im = a * (p d).im := by simp
    rw [h1]
    refine ⟨mul_nonneg ha (hp0 d).le, fun h2 => ?_⟩
    obtain rfl := (mul_eq_zero.1 h2).resolve_right (hp0 d).ne'
    simp [show b = 1 by linarith]
  have hlow : ∀ d, (lowPoint x α d).im < 0 := fun d => by
    have h1 : (x d : ℝ) - x (α d) ≠ 0 :=
      sub_ne_zero.2 fun h0 => hα' d (hx (Nat.cast_injective h0)).symm
    have h2 := abs_pos.2 h1
    simp only [lowPoint]
    linarith
  have hdown : ∀ d, ∀ z ∈ segment ℝ (x d : ℂ) (lowPoint x α d),
      z.im ≤ 0 ∧ (z.im = 0 → z = x d) := by
    rintro d z ⟨a, b, ha, hb, hab, rfl⟩
    have h1 : (a • (x d : ℂ) + b • lowPoint x α d).im = b * (lowPoint x α d).im := by simp
    rw [h1]
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hb (hlow d).le, fun h2 => ?_⟩
    obtain rfl := (mul_eq_zero.1 h2).resolve_right (hlow d).ne
    simp [show a = 1 by linarith]
  set H : D → Set ℂ := fun d =>
    segment ℝ (p d) (x d) ∪ segment ℝ (x d : ℂ) (lowPoint x α d) with hHdef
  have hH : ∀ d, IsArc (H d) (p d) (lowPoint x α d) := fun d => by
    refine IsArc.union (isArc_segment fun h0 => ?_) (isArc_segment fun h0 => ?_)
      (subset_antisymm (fun z hz => ?_) (singleton_subset_iff.2
        ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩))
    · simpa [h0] using hp0 d
    · simpa [← h0] using hlow d
    · exact (hup d z hz.1).2 (le_antisymm (hdown d z hz.2).1 (hup d z hz.1).1)
  have hm : ∀ d, lowPoint x α (α d) = lowPoint x α d := fun d => by
    simp only [lowPoint, hα, add_comm, abs_sub_comm]
  have hd : ∀ d d', d ≠ d' → ∀ z ∈ H d, z ∈ H d' →
      z = p d ∧ z = p d' ∨ d' = α d ∧ z = lowPoint x α d := by
    intro d d' hne z hz hz'
    have hne' : (x d : ℂ) ≠ x d' := fun h0 => hne (hx (Nat.cast_injective h0))
    rcases hz with hz | hz <;> rcases hz' with hz' | hz'
    · left
      by_cases hdd : σ.SameCycle d d'
      · have h1 := (hpv d d').2 hdd
        rw [← h1] at hz' ⊢
        rw [and_self]
        obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
        obtain ⟨a', b', ha', hb', hab', h2⟩ := hz'
        have h3 := congrArg Complex.im h2
        have h4 := congrArg Complex.re h2
        simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
          Complex.natCast_re, Complex.natCast_im, mul_zero, add_zero] at h3 h4
        obtain rfl := mul_right_cancel₀ (hp0 d).ne' h3
        obtain rfl : b' = b := by linarith
        have h5 : (x d' : ℝ) ≠ x d := fun h0 => hne (hx (Nat.cast_injective h0)).symm
        obtain rfl : b' = 0 := by
          by_contra h0
          exact h5 (mul_left_cancel₀ h0 (by linarith))
        rw [show a' = 1 by linarith, one_smul, zero_smul, add_zero]
      · exact (Set.disjoint_left.1 (hpd d d' hdd) hz hz').elim
    · have h1 : z.im = 0 := le_antisymm (hdown d' z hz').1 (hup d z hz).1
      exact absurd (((hup d z hz).2 h1).symm.trans ((hdown d' z hz').2 h1)) hne'
    · have h1 : z.im = 0 := le_antisymm (hdown d z hz).1 (hup d' z hz').1
      exact absurd (((hdown d z hz).2 h1).symm.trans ((hup d' z hz').2 h1)) hne'
    · exact .inr (eq_lowPoint hx hα hxα hne.symm hz hz')
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ d, r < (p d).im := eventually_all.2 fun d => by
    filter_upwards [Ioo_mem_nhdsGT (hp0 d)] with r hr using hr.2
  obtain ⟨r, ⟨A, rfl, rfl, hAH⟩, hr⟩ := ((eventually_exists_straightStarts hH hm hd).and hr).exists
  -- the half edges leave a vertex in the order in which they stand on the line
  set θ : D → ℝ := fun d =>
    Real.arctan ((x d - (A.base d).re) / (A.base d).im) - Real.pi / 2 with hθdef
  have hθ : ∀ d, A.bend d - A.base d = A.r * Complex.exp (θ d * Complex.I) := by
    intro d
    have h1 : dist (A.bend d) (A.base d) = A.r := A.dist_bend d
    rw [dist_eq_norm] at h1
    rcases hAH d with h2 | h2
    · obtain ⟨a, b, ha, hb, hab, h3⟩ := h2
      have h4 : A.bend d - A.base d = b * ⟨x d - (A.base d).re, -(A.base d).im⟩ := by
        rw [← h3, show a = 1 - b by linarith]
        refine Complex.ext ?_ ?_ <;> simp <;> ring
      rw [sub_eq_mul_exp (hp0 d), ← mul_assoc, ← Complex.ofReal_mul] at h4
      have h5 : 0 ≤ b * ((A.base d).im * Real.sqrt (1 + ((x d - (A.base d).re) /
          (A.base d).im) ^ 2)) := mul_nonneg hb (mul_nonneg (hp0 d).le (Real.sqrt_nonneg _))
      rw [h4, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg h5] at h1
      rw [h4, h1]
    · have h3 := Complex.abs_im_le_norm (A.bend d - A.base d)
      rw [h1, Complex.sub_im] at h3
      linarith [neg_abs_le ((A.bend d).im - (A.base d).im), (hdown d _ h2).1, hr d]
  have hθx : ∀ d e, A.base e = A.base d → x d < x e → θ d < θ e := by
    intro d e he hde
    have h1 : (x d : ℝ) < x e := by exact_mod_cast hde
    simp only [hθdef, he]
    exact sub_lt_sub_right
      (Real.arctan_strictMono (div_lt_div_of_pos_right (sub_lt_sub_right h1 _) (hp0 d))) _
  have hθ0 : ∀ d, -Real.pi < θ d ∧ θ d < 0 := fun d => by
    simp only [hθdef]
    constructor
    · linarith [Real.neg_pi_div_two_lt_arctan ((x d - (A.base d).re) / (A.base d).im)]
    · linarith [Real.arctan_lt_pi_div_two ((x d - (A.base d).re) / (A.base d).im)]
  have hθx' : ∀ d e, A.base e = A.base d → θ d < θ e → x d < x e := fun d e he h1 => by
    by_contra h2
    rcases (not_lt.1 h2).eq_or_lt with h3 | h3
    · exact h1.ne (congrArg θ (hx h3)).symm
    · exact h1.not_gt (hθx e d he.symm h3)
  refine ⟨A, hpσ, fun d d' => (hpv d d').1, fun d => ?_⟩
  have hpi := Real.pi_pos
  -- no half edge of the vertex comes before the next one
  have hbtw : ∀ e, A.base e = A.base d → ¬ InCyclicOrder (x d) (x e) (x (σ d)) := fun e he h1 => by
    have h2 := hxσ.sameCycle h1 ((hpv _ _).1 he)
    unfold InCyclicOrder at h2
    omega
  have hfix : σ d = d → ∀ e, A.base e = A.base d → e = d := fun h1 e he =>
    (((hpv _ _).1 he).symm.eq_of_left h1).symm
  rw [hθ d, hθ (σ d)]
  rcases lt_or_ge (x d) (x (σ d)) with h1 | h1
  · have h2 := hθx _ _ (hpσ d) h1
    refine ⟨θ (σ d) - θ d, by linarith, (mul_exp_eq_exp_mul_iff A.r_pos.ne').2 ⟨0, by simp⟩,
      fun φ hφ e he h3 => ?_⟩
    rw [hθ e] at h3
    obtain ⟨k, hk⟩ := (mul_exp_eq_exp_mul_iff A.r_pos.ne').1 h3
    have h4 : (-1 : ℝ) < k := by nlinarith [hθ0 e, hθ0 (σ d), hφ.2]
    have h5 : (k : ℝ) < 1 := by nlinarith [hθ0 e, hθ0 d, hφ.1]
    obtain rfl : k = 0 := by
      have h6 : -1 < k := by exact_mod_cast h4
      have h7 : k < 1 := by exact_mod_cast h5
      omega
    rw [Int.cast_zero, zero_mul, add_zero] at hk
    exact hbtw e he (.inl ⟨hθx' _ _ he (by linarith [hφ.1]),
      hθx' _ _ ((hpσ d).trans he.symm) (by linarith [hφ.2])⟩)
  · refine ⟨θ (σ d) - θ d + 2 * Real.pi, by linarith [hθ0 (σ d), hθ0 d],
      (mul_exp_eq_exp_mul_iff A.r_pos.ne').2 ⟨-1, by push_cast; ring⟩, fun φ hφ e he h3 => ?_⟩
    rw [hθ e] at h3
    obtain ⟨k, hk⟩ := (mul_exp_eq_exp_mul_iff A.r_pos.ne').1 h3
    have hne : x (σ d) ≠ x d := fun h0 => by
      rw [hfix (hx h0) e he] at hk
      rw [hx h0] at hφ
      have h4 : (-1 : ℝ) < k := by nlinarith [hφ.2]
      have h5 : (k : ℝ) < 0 := by nlinarith [hφ.1]
      have h6 : -1 < k := by exact_mod_cast h4
      have h7 : k < 0 := by exact_mod_cast h5
      omega
    have h4 : (-2 : ℝ) < k := by nlinarith [hθ0 e, hθ0 (σ d), hφ.2]
    have h5 : (k : ℝ) < 1 := by nlinarith [hθ0 e, hθ0 d, hφ.1]
    obtain rfl | rfl : k = 0 ∨ k = -1 := by
      have h6 : -2 < k := by exact_mod_cast h4
      have h7 : k < 1 := by exact_mod_cast h5
      omega
    · rw [Int.cast_zero, zero_mul, add_zero] at hk
      exact hbtw e he (.inr (.inr ⟨lt_of_le_of_ne h1 hne, hθx' _ _ he (by linarith [hφ.1])⟩))
    · push_cast at hk
      exact hbtw e he (.inr (.inl ⟨hθx' _ _ ((hpσ d).trans he.symm) (by linarith [hφ.2]),
        lt_of_le_of_ne h1 hne⟩))

/-- **Genus zero and the plane.** A map has genus zero if and only if it is drawn in the plane with
its half edges turning about the vertices, counterclockwise, as the map says. -/
theorem isGenusZero_iff_exists_straightStarts [Finite D] (hα : ∀ d, α (α d) = d)
    (hα' : ∀ d, α d ≠ d) :
    IsGenusZero σ α ↔ ∃ A : StraightStarts α, (∀ d, A.base (σ d) = A.base d) ∧
      (∀ d d', A.base d = A.base d' → σ.SameCycle d d') ∧ ∀ d, ∃ τ : ℝ, 0 < τ ∧
        A.bend (σ d) - A.base (σ d) = Complex.exp (τ * Complex.I) * (A.bend d - A.base d) ∧
          ∀ θ ∈ Ioo 0 τ, ∀ e, A.base e = A.base d →
            A.bend e - A.base e ≠ Complex.exp (θ * Complex.I) * (A.bend d - A.base d) := by
  classical
  cases nonempty_fintype D
  rw [isGenusZero_iff_euler σ α hα hα']
  exact ⟨fun h => exists_straightStarts_of_hasFacePotentials hα hα'
    ((hasFacePotentials_iff_euler σ α hα hα').2 h), fun ⟨A, h1, _, h3⟩ => A.euler hα hα' h1 h3⟩

end Checks.PlaneGraph
