import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeCuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.CuspThickPart
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.Invariance

/-!
# The covolume of a group depends on its isomorphism class

Two independent commuting elements of a group of finite covolume translate one of its cusps, up to
conjugation. So an isomorphism between two such groups matches their cusps and the lattices of the
cusps, and smearing then shows that the two covolumes are equal. Nothing is asked of the spaces
that the groups uniformize beyond orientability.

## Main results

* `Canon.CuspCover.exists_conj_eq_translation`: commuting independent elements fix a cusp.
* `Canon.CuspCover.exists_of_mulEquiv`: an isomorphism carries cusp covers along.
* `Canon.IsUniformizingGroup.measure_eq_of_mulEquiv`: isomorphic groups have equal covolume.
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {Γ Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {ι κ : Type*}
  {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']

namespace CuspCover

/-- A power of a translation of a cusp. -/
theorem translation_zpow (C : CuspCover Γ ι) (i : ι) (a b m : ℤ) :
    C.translation i a b ^ m = C.translation i (a * m) (b * m) := by
  rw [C.translation_eq i a b, C.translation_eq i (a * m) (b * m),
    ((C.commute_translation i).zpow_zpow a b).mul_zpow, zpow_mul, zpow_mul]

/-- The translations of one cusp commute with one another. -/
theorem translation_commute (C : CuspCover Γ ι) (i : ι) (a b a' b' : ℤ) :
    Commute (C.translation i a b) (C.translation i a' b') := by
  rw [commute_iff_eq, C.translation_mul, C.translation_mul, add_comm a a', add_comm b b']

/-- A translation of a cusp determines its coordinates. -/
theorem translation_injective (C : CuspCover Γ ι) (i : ι) {a b a' b' : ℤ}
    (h : C.translation i a b = C.translation i a' b') : a = a' ∧ b = b' := by
  have h0 : C.translation i 0 0 = 1 :=
    mul_eq_left.1 (C.translation_mul i 0 0 0 0)
  have := C.eq_zero_of_translation_eq_one (m := a + -a') (n := b + -b') (i := i) (by
    rw [← C.translation_mul, h, C.translation_mul, add_neg_cancel, add_neg_cancel, h0])
  omega

/-- The vector of a non-trivial translation of a cusp is not zero. -/
theorem norm_vector_pos (C : CuspCover Γ ι) (i : ι) {a b : ℤ} (h : C.translation i a b ≠ 1) :
    0 < ‖(a : ℂ) * C.first i + b * C.second i‖ := by
  refine norm_pos_iff.2 fun h0 => h (Subtype.ext ?_)
  show frameTranslation (C.frame i) _ = 1
  rw [h0, frameTranslation, translationMatrix_zero', mul_one, mul_inv_cancel, map_one]

/-- What conjugates a non-trivial translation of one cusp to a translation of a cusp is a
translation of the cusp, and the cusps are one. -/
theorem eq_translation_of_conj (C : CuspCover Γ ι) {i k : ι} {d : Γ} {a b a' b' : ℤ}
    (h : d * C.translation i a b * d⁻¹ = C.translation k a' b')
    (hne : C.translation i a b ≠ 1) :
    i = k ∧ ∃ m n : ℤ, d = C.translation i m n := by
  have hu := C.norm_vector_pos i hne
  have hu' := C.norm_vector_pos k (a := a') (b := b') fun h1 =>
    hne (conj_eq_one_iff.1 (h.trans h1))
  set u := (a : ℂ) * C.first i + b * C.second i
  set u' := (a' : ℂ) * C.first k + b' * C.second k
  set r := C.height i + C.height k * (‖u‖ / ‖u'‖) + 1
  have hi := C.height_pos i
  have hk' : 0 < C.height k * (‖u‖ / ‖u'‖) := mul_pos (C.height_pos k) (div_pos hu hu')
  have hr : 0 < r := by linarith
  set p := C.frame i • (⟨0, r, hr⟩ : UpperHalfSpace3)
  have hp : (C.frame i)⁻¹ • p = (⟨0, r, hr⟩ : UpperHalfSpace3) := inv_smul_smul _ _
  set q := (C.frame k)⁻¹ • d • p
  have hd : dist (translationMatrix u • (C.frame i)⁻¹ • p) ((C.frame i)⁻¹ • p) =
      dist (translationMatrix u' • q) q := by
    rw [show translationMatrix u' • q = (C.frame k)⁻¹ • C.translation k a' b' • d • p from
      (C.inv_smul_translation_smul k a' b' _).symm, ← C.inv_smul_translation_smul i a b,
      dist_smul, dist_smul, ← mul_smul, ← h, inv_mul_cancel_right, mul_smul]
    exact (d.1.dist_eq _ _).symm
  have hc := congrArg Real.cosh hd
  rw [cosh_dist_translationMatrix_smul, cosh_dist_translationMatrix_smul, hp] at hc
  have hq := q.height_pos
  have hsq : (‖u‖ * q.height) ^ 2 = (‖u'‖ * r) ^ 2 := by
    field_simp at hc
    linear_combination hc
  have hqr : ‖u‖ * q.height = ‖u'‖ * r :=
    (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  obtain ⟨hik, m, n, hmn⟩ := C.eq_of_mem i k d p (by rw [hp]; show C.height i < r; linarith) (by
    show C.height k < q.height
    refine lt_of_mul_lt_mul_left ?_ hu.le
    rw [hqr]
    calc ‖u‖ * C.height k = ‖u'‖ * (C.height k * (‖u‖ / ‖u'‖)) := by field_simp
      _ < ‖u'‖ * r := mul_lt_mul_of_pos_left (by linarith) hu')
  exact ⟨hik, m, n, Subtype.ext hmn⟩

/-- Two independent commuting elements are translations of one cusp, up to conjugation. -/
theorem exists_conj_eq_translation [Finite ι] (C : CuspCover Γ ι) (hΓ : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {a b : Γ} (hab : Commute a b)
    (hind : ∀ m n : ℤ, a ^ m * b ^ n = 1 → m = 0 ∧ n = 0) :
    ∃ (i : ι) (γ : Γ), (∃ m n : ℤ, γ * a * γ⁻¹ = C.translation i m n) ∧
      ∃ m n : ℤ, γ * b * γ⁻¹ = C.translation i m n := by
  obtain ⟨g, v, w, -, hv, -⟩ := exists_frameTranslation hΓ hlift a b hab hind
  have ha : a ≠ 1 := fun h1 => one_ne_zero (hind 1 0 (by simp [h1])).1
  have := hΓ.properlyDiscontinuous
  obtain ⟨M, hM⟩ := (Set.finite_range C.height).bddAbove
  obtain ⟨K, hK, hcover⟩ := C.exists_isCompact_or_high (Real.exp 1 * M)
  obtain ⟨ε, hε, hmove⟩ := exists_le_dist_smul_of_isCompact hΓ.eq_one_of_smul_eq hK
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  have hS : 0 < Real.cosh δ - 1 := sub_pos.2 (Real.one_lt_cosh.2 hδ.ne')
  -- a point high in the frame is moved little
  set r := √(‖v‖ ^ 2 / (2 * (Real.cosh δ - 1))) + 1
  have hr : 0 < r := by positivity
  set p := g • (⟨0, r, hr⟩ : UpperHalfSpace3)
  have hdist : dist (a • p) p < δ := by
    rw [show dist (a • p) p = dist (a.1 p) p from rfl, hv, frameTranslation, dist_conj_smul,
      show g⁻¹ • p = (⟨0, r, hr⟩ : UpperHalfSpace3) from inv_smul_smul _ _]
    refine (abs_of_nonneg dist_nonneg).symm.trans_lt ?_ |>.trans_le (abs_of_pos hδ).le
    rw [← Real.cosh_lt_cosh, cosh_dist_translationMatrix_smul]
    have h1 : ‖v‖ ^ 2 / (2 * (Real.cosh δ - 1)) < r ^ 2 := by
      rw [← Real.sqrt_lt' hr]
      linarith
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : ‖v‖ ^ 2 / (2 * r ^ 2) < Real.cosh δ - 1 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    show 1 + ‖v‖ ^ 2 / (2 * r ^ 2) < _
    linarith
  obtain ⟨γ, hγ⟩ := hcover p
  have hmoved : dist ((γ * a * γ⁻¹) • γ • p) (γ • p) = dist (a • p) p := by
    rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    exact γ.1.dist_eq _ _
  rcases hγ with hγ | ⟨i, hi⟩
  · refine absurd (hmove _ hγ (γ * a * γ⁻¹) fun h1 => ha (conj_eq_one_iff.1 h1)) (not_le.2 ?_)
    rw [hmoved]
    exact hdist.trans_le (min_le_left _ _)
  have hMi : C.height i ≤ M := hM ⟨i, rfl⟩
  have hhigh : C.height i < ((C.frame i)⁻¹ • (γ * a * γ⁻¹) • γ • p).height := by
    have h1 := height_le_exp_dist ((C.frame i)⁻¹ • (γ * a * γ⁻¹) • γ • p) ((C.frame i)⁻¹ • γ • p)
    rw [dist_smul, hmoved] at h1
    have h2 : Real.exp 1 * C.height i < ((C.frame i)⁻¹ • γ • p).height :=
      lt_of_le_of_lt (by gcongr) hi
    have h3 : Real.exp (dist (a • p) p) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 (hdist.le.trans (min_le_right _ _))
    refine lt_of_mul_lt_mul_left (h2.trans_le (h1.trans ?_)) (Real.exp_pos 1).le
    exact mul_le_mul_of_nonneg_right h3 (UpperHalfSpace3.height_pos _).le
  have hlow : C.height i < ((C.frame i)⁻¹ • γ • p).height :=
    (hMi.trans (le_mul_of_one_le_left ((C.height_pos i).le.trans hMi)
      (Real.one_le_exp zero_le_one))).trans_lt hi
  obtain ⟨-, m, n, hmn⟩ := C.eq_of_mem i i (γ * a * γ⁻¹) (γ • p) hlow hhigh
  have hmn' : γ * a * γ⁻¹ = C.translation i m n := Subtype.ext hmn
  obtain ⟨-, hb⟩ := C.eq_translation_of_conj (i := i) (k := i) (d := γ * b * γ⁻¹)
    (a := m) (b := n) (a' := m) (b' := n) (by
      rw [← hmn', mul_inv_eq_iff_eq_mul]
      exact (((hab.symm.map (MulAut.conj γ).toMonoidHom)).eq))
    fun h1 => ha (conj_eq_one_iff.1 (hmn'.trans h1))
  exact ⟨i, γ, ⟨m, n, hmn'⟩, hb⟩

/-- An injective homomorphism carries each cusp lattice into a cusp lattice, up to conjugation,
linearly in the coordinates. -/
theorem exists_conj_lattice_map [Finite κ] (C : CuspCover Γ ι) (C' : CuspCover Γ' κ)
    (hΓ' : IsUniformizingGroup Γ' X')
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ') (i : ι) :
    ∃ (k : κ) (γ : Γ') (a₁ b₁ a₂ b₂ : ℤ), ∀ m n : ℤ, γ * θ (C.translation i m n) * γ⁻¹ =
      C'.translation k (a₁ * m + a₂ * n) (b₁ * m + b₂ * n) := by
  obtain ⟨k, γ, ⟨a₁, b₁, h₁⟩, a₂, b₂, h₂⟩ := C'.exists_conj_eq_translation hΓ' hlift'
    ((C.commute_translation i).map θ.toMonoidHom) fun m n he =>
      C.eq_zero_of_translation_eq_one (θ.injective (a₁ := C.translation i m n) (by
        rw [C.translation_eq, map_mul, map_zpow, map_zpow, map_one]; exact he))
  refine ⟨k, γ, a₁, b₁, a₂, b₂, fun m n => ?_⟩
  rw [C.translation_eq, map_mul, map_zpow, map_zpow, ← conj_mul, ← conj_zpow, ← conj_zpow]
  rw [show γ * θ (C.translation i 1 0) * γ⁻¹ = _ from h₁,
    show γ * θ (C.translation i 0 1) * γ⁻¹ = _ from h₂, C'.translation_zpow, C'.translation_zpow,
    C'.translation_mul]

/-- The two matchings of cusps along an isomorphism and its inverse undo each other, and each
lattice is carried onto a whole lattice. -/
theorem matching_inverse (C : CuspCover Γ ι) (C' : CuspCover Γ' κ) (θ : Γ ≃* Γ')
    {σ : ι → κ} {γ : ι → Γ'} {a₁ b₁ a₂ b₂ : ι → ℤ}
    (hσ : ∀ i m n, γ i * θ (C.translation i m n) * (γ i)⁻¹ =
      C'.translation (σ i) (a₁ i * m + a₂ i * n) (b₁ i * m + b₂ i * n))
    {k : κ} {j : ι} {δ : Γ} {c₁ d₁ c₂ d₂ : ℤ}
    (hτ : ∀ m n, δ * θ.symm (C'.translation k m n) * δ⁻¹ =
      C.translation j (c₁ * m + c₂ * n) (d₁ * m + d₂ * n)) :
    σ j = k ∧ ∀ m n, a₁ j * (c₁ * m + c₂ * n) + a₂ j * (d₁ * m + d₂ * n) = m ∧
      b₁ j * (c₁ * m + c₂ * n) + b₂ j * (d₁ * m + d₂ * n) = n := by
  have key : ∀ m n, (γ j * θ δ) * C'.translation k m n * (γ j * θ δ)⁻¹ =
      C'.translation (σ j) (a₁ j * (c₁ * m + c₂ * n) + a₂ j * (d₁ * m + d₂ * n))
        (b₁ j * (c₁ * m + c₂ * n) + b₂ j * (d₁ * m + d₂ * n)) := fun m n => by
    rw [← hσ, ← hτ, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
    group
  obtain ⟨hk, p, q, hd⟩ := C'.eq_translation_of_conj (key 1 0)
    fun h1 => one_ne_zero (C'.eq_zero_of_translation_eq_one h1).1
  refine ⟨hk.symm, fun m n => ?_⟩
  refine C'.translation_injective k ?_
  conv_lhs => rw [hk, ← key, hd, (C'.translation_commute k p q m n).eq, mul_inv_cancel_right]

/-- An isomorphism of groups with finitely many cusps carries a cusp cover along. -/
theorem exists_of_mulEquiv [Finite ι] [Finite κ] (C : CuspCover Γ ι) (C' : CuspCover Γ' κ)
    (hΓ : IsUniformizingGroup Γ X) (hΓ' : IsUniformizingGroup Γ' X')
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ') :
    ∃ C'' : CuspCover Γ' ι, ∀ i m n, θ (C.translation i m n) = C''.translation i m n := by
  choose σ γ a₁ b₁ a₂ b₂ hσ using fun i => C.exists_conj_lattice_map C' hΓ' hlift' θ i
  choose τ δ c₁ d₁ c₂ d₂ hτ using fun k => C'.exists_conj_lattice_map C hΓ hlift θ.symm k
  have hστ := fun k => C.matching_inverse C' θ hσ (hτ k)
  have hτσ : ∀ i, τ (σ i) = i := fun i =>
    (C'.matching_inverse C θ.symm hτ (by simpa using hσ i)).1
  have hinj : Function.Injective σ := Function.LeftInverse.injective hτσ
  have honto : ∀ i m n, ∃ x y : ℤ, a₁ i * x + a₂ i * y = m ∧ b₁ i * x + b₂ i * y = n :=
    fun i m n => by
      have h := (hστ (σ i)).2 m n
      rw [hτσ] at h
      exact ⟨_, _, h⟩
  choose A hA using fun i => hlift' (γ i)
  have hframe : ∀ i (p : UpperHalfSpace3), ((A i)⁻¹ * C'.frame (σ i))⁻¹ • p = (C'.frame (σ i))⁻¹ • γ i • p :=
    fun i p => by
      rw [mul_inv_rev, inv_inv, mul_smul, Subgroup.smul_def, ← hA]
      rfl
  set f : ι → ℂ := fun i => a₁ i * C'.first (σ i) + b₁ i * C'.second (σ i)
  set s : ι → ℂ := fun i => a₂ i * C'.first (σ i) + b₂ i * C'.second (σ i)
  have hθ : ∀ i (m n : ℤ), (θ (C.translation i m n)).1 =
      frameTranslation ((A i)⁻¹ * C'.frame (σ i)) (m * f i + n * s i) := fun i m n => by
    rw [← conj_frameTranslation, map_inv, hA, inv_inv, show θ (C.translation i m n) =
      (γ i)⁻¹ * C'.translation (σ i) (a₁ i * m + a₂ i * n) (b₁ i * m + b₂ i * n) * γ i by
        rw [← hσ]; group]
    simp only [f, s, Subgroup.coe_mul, InvMemClass.coe_inv, translation]
    congr 3
    push_cast
    ring
  refine ⟨{
    frame := fun i => (A i)⁻¹ * C'.frame (σ i)
    height := fun i => C'.height (σ i)
    first := f
    second := s
    core := C'.core
    height_pos := fun i => C'.height_pos _
    linearIndependent := fun i => ?_
    translation_mem := fun i m n => hθ i m n ▸ (θ (C.translation i m n)).2
    eq_of_mem := fun i k e p hi hk => ?_
    isCompact_core := C'.isCompact_core
    exists_smul_mem := fun p => ?_ }, fun i m n => Subtype.ext (hθ i m n)⟩
  · obtain ⟨x, y, h₁, h₁'⟩ := honto i 1 0
    obtain ⟨x', y', h₂, h₂'⟩ := honto i 0 1
    have e₁ : C'.first (σ i) = (x : ℝ) • f i + (y : ℝ) • s i := by
      simp only [f, s, Complex.real_smul, Complex.ofReal_intCast]
      have e : ((a₁ i : ℂ) * x + a₂ i * y) = 1 := by exact_mod_cast h₁
      have e' : ((b₁ i : ℂ) * x + b₂ i * y) = 0 := by exact_mod_cast h₁'
      linear_combination -(C'.first (σ i)) * e - C'.second (σ i) * e'
    have e₂ : C'.second (σ i) = (x' : ℝ) • f i + (y' : ℝ) • s i := by
      simp only [f, s, Complex.real_smul, Complex.ofReal_intCast]
      have e : ((a₁ i : ℂ) * x' + a₂ i * y') = 0 := by exact_mod_cast h₂
      have e' : ((b₁ i : ℂ) * x' + b₂ i * y') = 1 := by exact_mod_cast h₂'
      linear_combination -(C'.first (σ i)) * e - C'.second (σ i) * e'
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_
      (by simp [Complex.finrank_real_complex])
    rw [← (C'.linearIndependent (σ i)).span_eq_top_of_card_eq_finrank
      (by simp [Complex.finrank_real_complex]), Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hf : f i ∈ Submodule.span ℝ (range ![f i, s i]) := Submodule.subset_span ⟨0, rfl⟩
    have hs : s i ∈ Submodule.span ℝ (range ![f i, s i]) := Submodule.subset_span ⟨1, rfl⟩
    fin_cases j
    · exact e₁ ▸ add_mem (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hs)
    · exact e₂ ▸ add_mem (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ hs)
  · rw [hframe] at hi hk
    obtain ⟨hik, m, n, hmn⟩ := C'.eq_of_mem (σ i) (σ k) (γ k * e * (γ i)⁻¹) (γ i • p) hi (by
      rwa [← mul_smul, inv_mul_cancel_right, mul_smul])
    obtain rfl := hinj hik
    obtain ⟨x, y, hx, hy⟩ := honto i m n
    refine ⟨rfl, x, y, ?_⟩
    rw [← hθ]
    have he : γ i * e * (γ i)⁻¹ = γ i * θ (C.translation i x y) * (γ i)⁻¹ := by
      rw [hσ, hx, hy]
      exact Subtype.ext hmn
    exact congrArg Subtype.val (mul_left_cancel (mul_right_cancel he))
  · obtain ⟨e, he | ⟨k, hk⟩⟩ := C'.exists_smul_mem p
    · exact ⟨e, .inl he⟩
    refine ⟨(γ (τ k))⁻¹ * e, .inr ⟨τ k, ?_⟩⟩
    rw [hframe, ← mul_smul, mul_inv_cancel_left, (hστ k).1]
    exact hk

end CuspCover

/-- Isomorphic groups of finite covolume uniformizing orientable spaces have the same covolume. -/
theorem IsUniformizingGroup.measure_eq_of_mulEquiv (h : IsUniformizingGroup Γ X)
    (h' : IsUniformizingGroup Γ' X')
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hlift' : ∀ γ : Γ', ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (θ : Γ ≃* Γ')
    {D D' : Set UpperHalfSpace3} (hD : IsFundamentalDomain Γ D hyperbolicMeasure)
    (hD' : IsFundamentalDomain Γ' D' hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤)
    (hD'f : hyperbolicMeasure D' ≠ ⊤) :
    hyperbolicMeasure D = hyperbolicMeasure D' := by
  obtain ⟨κ, _, ⟨C⟩⟩ := h.exists_cuspCover_of_measure_ne_top hlift hD hDf
  obtain ⟨κ', _, ⟨C₀⟩⟩ := h'.exists_cuspCover_of_measure_ne_top hlift' hD' hD'f
  obtain ⟨C', hC'⟩ := C.exists_of_mulEquiv C₀ h h' hlift hlift' θ
  exact le_antisymm
    (C'.measure_le C h' h hlift' hlift θ.symm
      (fun i m n => by rw [← hC', MulEquiv.symm_apply_apply]) hD' hD hD'f hDf)
    (C.measure_le C' h h' hlift hlift' θ hC' hD hD' hDf hD'f)

end Canon

end
