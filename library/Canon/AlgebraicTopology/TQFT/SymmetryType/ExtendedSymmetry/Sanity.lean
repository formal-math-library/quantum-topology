/-
Tests for the extended symmetry group of a symmetry type.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.ExtendedSymmetry
import Canon.AlgebraicTopology.TQFT.SymmetryType.ExtendedSymmetry.Widening.PinCover
import Canon.Lemmas.SymmetryType.ExtendedKernel
import Canon.Lemmas.SymmetryType.Examples

/-!
# Tests for the extended symmetry group

The examples are those of Freed and Hopkins: the extended symmetry group of `SO(n)` is `O(n)` with
`ρ̂ = (det, id)`, that of `O(n)` is `{±1} × O(n)`, and the extension of `Spinₙ` by `Pin⁺ₙ` is
`Pin⁺ₙ`.  The general tests are the exact sequence `1 → H → Ĥ → {±1} → 1` and the pullback square
`ρ̂ ∘ j = (1, ρ)`; the group exists, is unique up to isomorphism, and depends on the stabilization
only through its group of index `3`.
-/

noncomputable section

namespace SymmetryType.ExtendedSymmetrySanity

open Matrix CliffordAlgebra IsExtendedSymmetryGroup

universe u

variable {n : ℕ}

/-! ### The sign of the determinant -/

/-- The sign of an orthogonal matrix is `1` exactly when its determinant is `1`. -/
theorem detSign_eq_one_iff (A : orthogonalGroup (Fin n) ℝ) :
    detSign n A = 1 ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  change (if (A : Matrix (Fin n) (Fin n) ℝ).det = 1 then (1 : ℤˣ) else -1) = 1 ↔ _
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- The determinant of an orthogonal matrix is `1` or `-1`. -/
theorem det_eq_one_or (A : orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2)
  rw [det_mul, det_transpose, det_one] at h
  exact mul_self_eq_one_iff.mp h

/-- The sign of an orthogonal matrix is its determinant. -/
theorem coe_detSign (A : orthogonalGroup (Fin n) ℝ) :
    ((detSign n A : ℤ) : ℝ) = (A : Matrix (Fin n) (Fin n) ℝ).det := by
  change (((if (A : Matrix (Fin n) (Fin n) ℝ).det = 1 then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) = _
  rcases det_eq_one_or A with h | h
  · rw [if_pos h, h]; simp
  · rw [if_neg (by rw [h]; norm_num), h]; simp

/-- The sign of an orthogonal matrix is its determinant `orthogonalGroup.det`, a number in
`{±1}`. -/
theorem coe_det_eq_detSign (A : orthogonalGroup (Fin n) ℝ) :
    ((orthogonalGroup.det n A : unitary ℝ) : ℝ) = ((detSign n A : ℤ) : ℝ) :=
  (coe_detSign A).symm

/-- The kernel of `π = det ∘ p : Pin⁺ₙ → {±1}` is the group `Spinₙ`. -/
theorem detSign_pinPlusCover_eq_one_iff (u : pinPlus n) :
    detSign n (pinPlusCover n u) = 1 ↔ u ∈ spinOfPinPlus n := by
  rw [detSign_eq_one_iff, mem_spinOfPinPlus_iff_det]

/-- The homomorphism `π = det ∘ p : Pin⁺ₙ → {±1}` is onto in positive dimension. -/
theorem exists_detSign_pinPlusCover_eq_neg_one (hn : 0 < n) :
    ∃ u : pinPlus n, detSign n (pinPlusCover n u) = -1 := by
  obtain ⟨u, hu⟩ := exists_det_pinPlusCover_eq_neg_one hn
  refine ⟨u, ?_⟩
  rcases Int.units_eq_one_or (detSign n (pinPlusCover n u)) with h1 | h1
  · rw [detSign_eq_one_iff, hu] at h1
    norm_num at h1
  · exact h1

/-- The diagonal matrix `diag(-1, 1, …, 1)`, the reflection in the first basis vector. -/
def reflectionZero (n : ℕ) : orthogonalGroup (Fin n) ℝ :=
  ⟨diagonal fun i => if (i : ℕ) = 0 then -1 else 1, by
    rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split_ifs <;> norm_num⟩

/-- The reflection in the first basis vector has determinant `-1` in positive dimension. -/
theorem det_reflectionZero (hn : 0 < n) :
    (reflectionZero n : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change (diagonal fun i : Fin (m + 1) => if (i : ℕ) = 0 then (-1 : ℝ) else 1).det = -1
  rw [det_diagonal, Fin.prod_univ_succ]
  simp

/-- The sign of the reflection in the first basis vector is `-1`. -/
theorem detSign_reflectionZero (hn : 0 < n) :
    detSign n (reflectionZero n) = -1 := by
  have h := coe_detSign (reflectionZero n)
  rw [det_reflectionZero hn] at h
  rcases Int.units_eq_one_or (detSign n (reflectionZero n)) with h1 | h1
  · rw [h1] at h; norm_num at h
  · exact h1

/-- The reflection in the first basis vector is an involution. -/
theorem reflectionZero_mul_self : reflectionZero n * reflectionZero n = 1 := by
  refine Subtype.ext ?_
  change (diagonal fun i : Fin n => if (i : ℕ) = 0 then (-1 : ℝ) else 1) *
    (diagonal fun i : Fin n => if (i : ℕ) = 0 then (-1 : ℝ) else 1) = 1
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

/-! ### The extension by `Pin⁺ₙ` -/

section Pin

variable {H : Type*} [Group H] {ρ : H →* orthogonalGroup (Fin n) ℝ} {s : spinOfPinPlus n →* H}
  {G : Type*} [Group G] {j : H →* G} {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ}

/-- The element `-1` of `Spinₙ` is an involution. -/
theorem spinNegOne_mul_self (n : ℕ) : spinNegOne n * spinNegOne n = 1 :=
  Subtype.ext (Subtype.ext (Units.ext (by
    change (-1 : CliffordAlgebra _) * -1 = 1
    rw [neg_mul_neg, one_mul])))

/-- The element `k₀ = s(-1)` lies in the kernel `K` of `ρ`. -/
theorem ρ_central (h : IsPinExtension ρ s j ρhat) : ρ (s (spinNegOne n)) = 1 :=
  (h.1 (spinNegOne n)).trans (MonoidHom.mem_ker.mp (pinPlusNegOne n).2)

/-- The element `k₀ = s(-1)` is an involution. -/
theorem central_mul_self (s : spinOfPinPlus n →* H) :
    s (spinNegOne n) * s (spinNegOne n) = 1 := by
  rw [← map_mul, spinNegOne_mul_self, map_one]

/-- The element `k₀ = s(-1)` commutes with the kernel `K` of `ρ`. -/
theorem central_mul_comm (h : IsPinExtension ρ s j ρhat) (k : H) (hk : ρ k = 1) :
    s (spinNegOne n) * k = k * s (spinNegOne n) :=
  h.2.1 (spinNegOne n) ⟨k, MonoidHom.mem_ker.mpr hk⟩

/-- The identification of `ρ⁻¹(SO(n))` with `(Spinₙ × K)/⟨(-1, k₀)⟩` is onto: an element of `H`
over a matrix of determinant `1` is a product `s(g) k` with `g` in `Spinₙ` and `k` in `K`. -/
theorem exists_eq_mul (h : IsPinExtension ρ s j ρhat) (x : H)
    (hx : (ρ x : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    ∃ (g : spinOfPinPlus n) (k : ρ.ker), x = s g * k := by
  obtain ⟨g, hg⟩ := exists_spin_pinPlusCover_eq (ρ x) hx
  refine ⟨g, ⟨(s g)⁻¹ * x, ?_⟩, by rw [mul_inv_cancel_left]⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, h.1, hg, inv_mul_cancel]

/-- The identification of `ρ⁻¹(SO(n))` with `(Spinₙ × K)/⟨(-1, k₀)⟩` is one to one: the product
`s(g) k` is `1` only for the pairs `(g, k)` in the group generated by `(-1, k₀)`. -/
theorem mul_eq_one_iff (h : IsPinExtension ρ s j ρhat) (g : spinOfPinPlus n) (k : ρ.ker) :
    s g * k = 1 ↔ (((g : pinPlus n), (k : H)) : pinPlus n × H) ∈
      Subgroup.zpowers ((pinPlusNegOne n : pinPlus n), s (spinNegOne n)) := by
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · intro hgk
    have hk : (k : H) = (s g)⁻¹ := eq_inv_of_mul_eq_one_right hgk
    have hg1 : pinPlusCover n g = 1 := by
      have h2 := congrArg ρ hgk
      rwa [map_mul, MonoidHom.mem_ker.mp k.2, mul_one, h.1, map_one] at h2
    rcases (pinPlusCover_eq_one_iff (g : pinPlus n)).mp hg1 with h1 | h1
    · refine ⟨0, ?_⟩
      have hg : g = 1 := Subtype.ext h1
      rw [zpow_zero, hk, hg, map_one, inv_one]
      rfl
    · refine ⟨1, ?_⟩
      have hg : g = spinNegOne n := Subtype.ext h1
      rw [zpow_one, hk, hg]
      exact Prod.ext rfl (inv_eq_of_mul_eq_one_right (central_mul_self s)).symm
  · rintro ⟨m, hm⟩
    have h1 : ((pinPlusNegOne n : pinPlus n)) ^ m = g := congrArg Prod.fst hm
    have h2 : s (spinNegOne n) ^ m = (k : H) := congrArg Prod.snd hm
    have hg : g = spinNegOne n ^ m := Subtype.ext (by rw [← h1]; rfl)
    rw [← h2, hg, map_zpow, ← (Commute.refl _).mul_zpow, central_mul_self, _root_.one_zpow]

/-- The pullback square in the first case: `ρ̂ ∘ j = (1, ρ)` on the elements of `H` over matrices
of determinant `1`. -/
theorem ρhat_j_of_det (h : IsPinExtension ρ s j ρhat) (x : H)
    (hx : (ρ x : Matrix (Fin n) (Fin n) ℝ).det = 1) : ρhat (j x) = (1, ρ x) := by
  obtain ⟨g, k, rfl⟩ := exists_eq_mul h x hx
  obtain ⟨hs, -, q, -, -, hρ, hj⟩ := h
  have hgx : pinPlusCover n g = ρ (s g * k) := by
    rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one, hs]
  rw [hj, hρ, hgx, (detSign_eq_one_iff _).mpr hx]

/-- In the first case the homomorphism `j` is injective on the elements of `H` over matrices of
determinant `1`. -/
theorem eq_one_of_j_eq_one (h : IsPinExtension ρ s j ρhat) (x : H)
    (hx : (ρ x : Matrix (Fin n) (Fin n) ℝ).det = 1) (hjx : j x = 1) : x = 1 := by
  obtain ⟨g, k, rfl⟩ := exists_eq_mul h x hx
  rw [mul_eq_one_iff h]
  obtain ⟨-, -, q, -, hker, -, hj⟩ := h
  rw [← hker, ← hj, hjx]

/-- In the first case every element of `G` of sign `1` is in the image of `j`: the kernel of the
sign is the image of `H`. -/
theorem exists_j_eq (h : IsPinExtension ρ s j ρhat) (x : G) (hx : (ρhat x).1 = 1) :
    ∃ y, j y = x := by
  obtain ⟨-, -, q, hq, -, hρ, hj⟩ := h
  obtain ⟨⟨g, k⟩, rfl⟩ := hq x
  rw [hρ] at hx
  have hg : g ∈ spinOfPinPlus n :=
    (mem_spinOfPinPlus_iff_det g).mpr ((detSign_eq_one_iff _).mp hx)
  exact ⟨s ⟨g, hg⟩ * k, hj ⟨g, hg⟩ k⟩

/-- In the first case the sign of an element of `G` is the determinant of its matrix:
`ρ̂ = (det, id)` on the component in `O(n)`. -/
theorem ρhat_fst_eq_detSign (h : IsPinExtension ρ s j ρhat) (x : G) :
    (ρhat x).1 = detSign n (ρhat x).2 := by
  obtain ⟨-, -, q, hq, -, hρ, -⟩ := h
  obtain ⟨⟨g, k⟩, rfl⟩ := hq x
  rw [hρ]

/-- In the first case every orthogonal matrix is the matrix of an element of `G`. -/
theorem exists_ρhat_snd_eq (h : IsPinExtension ρ s j ρhat) (A : orthogonalGroup (Fin n) ℝ) :
    ∃ x, (ρhat x).2 = A := by
  obtain ⟨-, -, q, -, -, hρ, -⟩ := h
  obtain ⟨g, rfl⟩ := pinPlusCover_surjective n A
  exact ⟨q (g, 1), by rw [hρ]⟩

/-- The first case splits, by the choice of a hyperplane reflection: the class `γ = [u, 1]` of
the first basis vector `u` in `Pin⁺ₙ` is an involution of `G` of sign `-1` over the reflection in
that vector, and it commutes with the image of `K`. -/
theorem exists_involution (h : IsPinExtension ρ s j ρhat) (hn : 0 < n) :
    ∃ γ : G, γ * γ = 1 ∧ ρhat γ = (-1, reflectionZero n) ∧ ∀ k : ρ.ker, γ * j k = j k * γ := by
  obtain ⟨u, hu, hw⟩ := exists_mul_self_eq_one_and_pinPlusCover_mulVec hn
  obtain ⟨-, -, q, -, -, hρ, hj⟩ := h
  have hp : pinPlusCover n u = reflectionZero n := by
    refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun w => ?_))
    rw [Matrix.toLin'_apply, hw, Matrix.toLin'_apply]
    change _ = (diagonal fun i : Fin n => if (i : ℕ) = 0 then (-1 : ℝ) else 1) *ᵥ w
    funext i
    rw [mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      rw [Pi.single_eq_same, if_pos rfl]
      ring
    · have hi' : ¬ (i : ℕ) = 0 := fun h0 => hi (Fin.ext h0)
      rw [Pi.single_eq_of_ne hi, if_neg hi']
      ring
  refine ⟨q (u, 1), ?_, ?_, fun k => ?_⟩
  · rw [← map_mul, Prod.mk_mul_mk, hu, mul_one]
    exact map_one q
  · rw [hρ, hp, detSign_reflectionZero hn]
  · have hk : j k = q (1, k) := by
      have h1 := hj 1 k
      rwa [map_one, one_mul] at h1
    rw [hk, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, mul_one,
      one_mul]

end Pin

/-! ### The pullback extension -/

section Pullback

variable {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H} {T : S.Stabilization}
  {G : Type*} [Group G] {j : H →* G} {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ}

/-- The pullback square in the second case: `ρ̂ ∘ j = (1, ρ)`. -/
theorem ρhat_j_of_pullback (h : IsPullbackExtension T j ρhat) (x : H) :
    ρhat (j x) = (1, S.ρ x) := by
  obtain ⟨e, P, he, hj⟩ := h
  obtain ⟨y, hy, hy2, -⟩ := hj x
  rw [← hy, he, hy2]

/-- In the second case the homomorphism `j` is injective. -/
theorem injective_of_pullback (h : IsPullbackExtension T j ρhat) : Function.Injective j := by
  obtain ⟨e, P, he, hj⟩ := h
  refine (injective_iff_map_eq_one j).mpr fun x hx => ?_
  obtain ⟨y, hy, -, hy3⟩ := hj x
  have hy1 : y = 1 := e.injective (by rw [hy, hx, map_one])
  rw [hy1, map_one] at hy3
  have h3 : T.incl 2 (T.incl 1 (T.incl 0 (T.equiv x))) = 1 := by
    have h4 := congrArg (fun z => P⁻¹ * z * P) hy3
    simpa [mul_assoc] using h4.symm
  have h2 : T.incl 1 (T.incl 0 (T.equiv x)) = 1 :=
    T.incl_injective 2 (h3.trans (map_one _).symm)
  have h1 : T.incl 0 (T.equiv x) = 1 := T.incl_injective 1 (h2.trans (map_one _).symm)
  have h0 : T.equiv x = 1 := T.incl_injective 0 (h1.trans (map_one _).symm)
  exact T.equiv.injective (h0.trans (map_one _).symm)

/-- In the second case, if `ρ` is onto `O(n)`, every element of `G` of sign `1` is in the image of
`j`: the kernel of the sign is the image of `H`. -/
theorem exists_j_eq_of_pullback (h : IsPullbackExtension T j ρhat)
    (hS : Function.Surjective S.ρ) (x : G) (hx : (ρhat x).1 = 1) : ∃ y, j y = x := by
  obtain ⟨e, P, he, hj⟩ := h
  obtain ⟨y, rfl⟩ := e.surjective x
  rw [he] at hx
  obtain ⟨x₀, hx₀⟩ := hS (T.extendedHom 0 y).2
  obtain ⟨y₀, hy₀, hy₀2, hy₀3⟩ := hj x₀
  have hhom : T.extendedHom 0 y = T.extendedHom 0 y₀ := by
    rw [hy₀2, hx₀]
    exact Prod.ext hx rfl
  -- the quotient of the two elements lies in the kernel of `ρ_{n+3}`, which is the image of `K`
  have hc : T.ρ (0 + 3) (P⁻¹ * ((T.extendedFst 0 y₀)⁻¹ * T.extendedFst 0 y) * P) = 1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, T.ρ_extendedFst, T.ρ_extendedFst, hhom,
      inv_mul_cancel, mul_one, inv_mul_cancel]
  obtain ⟨c₂, hc₂, hc₂'⟩ := T.exists_incl_eq_of_ρ_eq_one 2 hc
  obtain ⟨c₁, hc₁, hc₁'⟩ := T.exists_incl_eq_of_ρ_eq_one 1 hc₂
  obtain ⟨c₀, -, hc₀'⟩ := T.exists_incl_eq_of_ρ_eq_one 0 hc₁
  obtain ⟨y₁, hy₁, -, hy₁3⟩ := hj (x₀ * T.equiv.symm c₀)
  refine ⟨x₀ * T.equiv.symm c₀, ?_⟩
  rw [← hy₁]
  congr 1
  apply T.extendedFst_injective 0
  rw [hy₁3, map_mul, map_mul, map_mul, map_mul, MulEquiv.apply_symm_apply, hc₀', hc₁', hc₂',
    mul_assoc, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, ← mul_assoc, ← mul_assoc, ← hy₀3,
    mul_inv_cancel_left]

/-- In the second case, in positive dimension, some element of `G` has sign `-1`. -/
theorem exists_sign_neg_of_pullback (h : IsPullbackExtension T j ρhat) (hn : 0 < n) :
    ∃ x, (ρhat x).1 = -1 := by
  obtain ⟨e, P, he, -⟩ := h
  obtain ⟨y, hy⟩ := T.exists_extendedHom_eq 0 (-1) (reflectionZero n) (by
    rw [det_reflectionZero hn]; simp)
  exact ⟨e y, by rw [he, hy]⟩

end Pullback

/-! ### The extended symmetry group: the exact sequence and the pullback square -/

section Notion

variable {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H} {T : S.Stabilization}
  {s : spinOfPinPlus n →* H} {G : Type*} [Group G] {j : H →* G}
  {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ}

/-- The image of `ρ` is `SO(n)` if and only if every matrix `ρ(h)` has determinant `1`. -/
theorem range_eq_iff (S : SymmetryType n H) :
    Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
        (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) ↔
      ∀ h, (S.ρ h : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  constructor
  · intro hS h
    have hmem : (S.ρ h : Matrix (Fin n) (Fin n) ℝ) ∈
        (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
      rw [← hS]
      exact ⟨h, rfl⟩
    exact (mem_specialOrthogonalGroup_iff.mp hmem).2
  · intro hdet
    ext A
    constructor
    · rintro ⟨h, rfl⟩
      exact mem_specialOrthogonalGroup_iff.mpr ⟨(S.ρ h).2, hdet h⟩
    · intro hA
      exact S.specialOrthogonal_le A hA

/-- If the image of `ρ` is not `SO(n)`, it is `O(n)`. -/
theorem surjective_of_range_ne (S : SymmetryType n H)
    (hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) ≠
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))) :
    Function.Surjective S.ρ := by
  have h1 : ¬ ∀ h, (S.ρ h : Matrix (Fin n) (Fin n) ℝ).det = 1 :=
    fun h => hS ((range_eq_iff S).mpr h)
  obtain ⟨h₀, hh₀⟩ := not_forall.mp h1
  have hdet₀ : (S.ρ h₀ : Matrix (Fin n) (Fin n) ℝ).det = -1 :=
    (det_eq_one_or (S.ρ h₀)).resolve_left hh₀
  have key : ∀ A : orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∃ h, S.ρ h = A := fun A hA => by
    obtain ⟨h, hh⟩ := S.specialOrthogonal_le A (mem_specialOrthogonalGroup_iff.mpr ⟨A.2, hA⟩)
    exact ⟨h, Subtype.ext hh⟩
  intro A
  rcases det_eq_one_or A with hA | hA
  · exact key A hA
  · obtain ⟨h, hh⟩ := key (A * (S.ρ h₀)⁻¹) (by
      have h2 : ((S.ρ h₀)⁻¹ : orthogonalGroup (Fin n) ℝ).1.det = -1 := by
        have h3 : (S.ρ h₀ : Matrix (Fin n) (Fin n) ℝ).det *
            ((S.ρ h₀)⁻¹ : orthogonalGroup (Fin n) ℝ).1.det = 1 := by
          rw [← det_mul, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, det_one]
        rw [hdet₀] at h3
        linarith
      rw [Submonoid.coe_mul, det_mul, hA, h2]
      norm_num)
    exact ⟨h * h₀, by rw [map_mul, hh, inv_mul_cancel_right]⟩

/-- The pullback square of the extended symmetry group: `ρ̂ ∘ j = (1, ρ)`. -/
theorem ρhat_j (h : IsExtendedSymmetryGroup S T s j ρhat) (x : H) : ρhat (j x) = (1, S.ρ x) := by
  by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  · exact ρhat_j_of_det (h.isPinExtension hS) x ((range_eq_iff S).mp hS x)
  · exact ρhat_j_of_pullback (h.isPullbackExtension hS) x

/-- The homomorphism `j : H → Ĥ` of the extended symmetry group is injective. -/
theorem injective_j (h : IsExtendedSymmetryGroup S T s j ρhat) : Function.Injective j := by
  by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  · exact (injective_iff_map_eq_one j).mpr fun x hx =>
      eq_one_of_j_eq_one (h.isPinExtension hS) x ((range_eq_iff S).mp hS x) hx
  · exact injective_of_pullback (h.isPullbackExtension hS)

/-- The image of `j` is the kernel of the sign `Ĥ → {±1}`, the first component of `ρ̂`: the
sequence `1 → H → Ĥ → {±1}` is exact. -/
theorem range_j (h : IsExtendedSymmetryGroup S T s j ρhat) :
    Set.range j = {x | (ρhat x).1 = 1} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (ρhat (j y)).1 = 1
    rw [ρhat_j h]
  · intro hx
    by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
        (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
    · exact exists_j_eq (h.isPinExtension hS) x hx
    · exact exists_j_eq_of_pullback (h.isPullbackExtension hS) (surjective_of_range_ne S hS) x hx

/-- The square `ρ̂ ∘ j = (1, ρ)` is a pullback: an element of `Ĥ` over `(1, A)` is `j(y)` for
exactly one `y` in `H`, and `ρ(y) = A`. -/
theorem existsUnique_j_eq (h : IsExtendedSymmetryGroup S T s j ρhat) (x : G)
    (A : orthogonalGroup (Fin n) ℝ) (hx : ρhat x = (1, A)) : ∃! y, j y = x ∧ S.ρ y = A := by
  have hx1 : x ∈ Set.range j := by
    rw [range_j h]
    exact congrArg Prod.fst hx
  obtain ⟨y, rfl⟩ := hx1
  refine ⟨y, ⟨rfl, ?_⟩, fun z hz => injective_j h hz.1⟩
  have h2 := ρhat_j h y
  rw [hx] at h2
  exact (congrArg Prod.snd h2).symm

/-- In positive dimension the sign `Ĥ → {±1}` is onto: some element reverses time. -/
theorem exists_sign_neg (h : IsExtendedSymmetryGroup S T s j ρhat) (hn : 0 < n) :
    ∃ x, (ρhat x).1 = -1 := by
  by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  · obtain ⟨x, hx⟩ := exists_ρhat_snd_eq (h.isPinExtension hS) (reflectionZero n)
    exact ⟨x, by rw [ρhat_fst_eq_detSign (h.isPinExtension hS), hx, detSign_reflectionZero hn]⟩
  · exact exists_sign_neg_of_pullback (h.isPullbackExtension hS) hn

/-- In dimension `0`, which the source excludes, the homomorphism `j` is an isomorphism. -/
theorem bijective_j_of_dim_zero {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType 0 H} {T : S.Stabilization} {s : spinOfPinPlus 0 →* H} {G : Type*} [Group G]
    {j : H →* G} {ρhat : G →* ℤˣ × orthogonalGroup (Fin 0) ℝ}
    (h : IsExtendedSymmetryGroup S T s j ρhat) : Function.Bijective j := by
  refine ⟨injective_j h, fun x => ?_⟩
  have hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin 0) (Fin 0) ℝ)) =
      (specialOrthogonalGroup (Fin 0) ℝ : Set (Matrix (Fin 0) (Fin 0) ℝ)) :=
    (range_eq_iff S).mpr fun _ => det_isEmpty
  refine exists_j_eq (h.isPinExtension hS) x ?_
  rw [ρhat_fst_eq_detSign (h.isPinExtension hS), detSign_eq_one_iff]
  exact det_isEmpty

end Notion

/-! ### Examples -/

section Examples

/-- An element of the kernel of the covering of `O(n)` by `Spinₙ` is `1` or `-1`. -/
theorem eq_one_or_of_mem_ker_spinCover (k : ((pinPlusCover n).comp (spinOfPinPlus n).subtype).ker) :
    (k : spinOfPinPlus n) = 1 ∨ (k : spinOfPinPlus n) = spinNegOne n := by
  rcases (pinPlusCover_eq_one_iff ((k : spinOfPinPlus n) : pinPlus n)).mp
    (MonoidHom.mem_ker.mp k.2) with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)

/-- The element `-1` is central in `Pin⁺ₙ`. -/
theorem pinPlusNegOne_mul_comm (g : pinPlus n) :
    (pinPlusNegOne n : pinPlus n) * g = g * (pinPlusNegOne n : pinPlus n) :=
  Subtype.ext (Units.ext (by
    change (-1 : CliffordAlgebra _) * _ = _ * (-1 : CliffordAlgebra _)
    rw [neg_one_mul, mul_neg_one]))

/-- The element `-1` of `Pin⁺ₙ` is an involution. -/
theorem pinPlusNegOne_mul_self (n : ℕ) :
    (pinPlusNegOne n : pinPlus n) * (pinPlusNegOne n : pinPlus n) = 1 :=
  congrArg (fun g : spinOfPinPlus n => (g : pinPlus n)) (spinNegOne_mul_self n)

/-- An element of the kernel of the covering of `O(n)` by `Spinₙ` is central in `Pin⁺ₙ`. -/
theorem ker_spinCover_mul_comm (g : pinPlus n)
    (k : ((pinPlusCover n).comp (spinOfPinPlus n).subtype).ker) :
    g * ((k : spinOfPinPlus n) : pinPlus n) = ((k : spinOfPinPlus n) : pinPlus n) * g := by
  rcases eq_one_or_of_mem_ker_spinCover k with h | h
  · rw [h, OneMemClass.coe_one, mul_one, one_mul]
  · rw [h]
    exact (pinPlusNegOne_mul_comm g).symm

/-- The multiplication `Pin⁺ₙ × {±1} → Pin⁺ₙ`, `(g, k) ↦ g k`, where `{±1}` is the kernel of the
covering of `O(n)` by `Spinₙ`. -/
def pinMul (n : ℕ) :
    pinPlus n × ((pinPlusCover n).comp (spinOfPinPlus n).subtype).ker →* pinPlus n where
  toFun x := x.1 * ((x.2 : spinOfPinPlus n) : pinPlus n)
  map_one' := mul_one 1
  map_mul' x y := by
    change x.1 * y.1 * (((x.2 : spinOfPinPlus n) : pinPlus n) *
      ((y.2 : spinOfPinPlus n) : pinPlus n)) = x.1 * ((x.2 : spinOfPinPlus n) : pinPlus n) *
        (y.1 * ((y.2 : spinOfPinPlus n) : pinPlus n))
    rw [mul_assoc, ← mul_assoc y.1, ker_spinCover_mul_comm y.1 x.2, mul_assoc, ← mul_assoc]

/-- The extension of `Spinₙ` by `Pin⁺ₙ` is `Pin⁺ₙ`: for `H = Spinₙ` with `ρ` the covering, `s` the
identity and `k₀ = -1`, the group `(Pin⁺ₙ × {±1})/⟨(-1, -1)⟩` is `Pin⁺ₙ`, with `j` the inclusion
and `ρ̂ = (det ∘ p, p)`. -/
theorem isPinExtension_spin (n : ℕ) :
    IsPinExtension ((pinPlusCover n).comp (spinOfPinPlus n).subtype) (MonoidHom.id _)
      (spinOfPinPlus n).subtype
      (((detSign n).comp (pinPlusCover n)).prod (pinPlusCover n)) := by
  refine ⟨fun z => rfl, fun z k => Subtype.ext (ker_spinCover_mul_comm (z : pinPlus n) k), ?_⟩
  refine ⟨pinMul n, fun g => ⟨(g, 1), mul_one g⟩, ?_, ?_, ?_⟩
  · intro g k
    rw [Subgroup.mem_zpowers_iff]
    change g * ((k : spinOfPinPlus n) : pinPlus n) = 1 ↔ _
    constructor
    · intro hgk
      rcases eq_one_or_of_mem_ker_spinCover k with h | h
      · refine ⟨0, ?_⟩
        rw [h, OneMemClass.coe_one, mul_one] at hgk
        rw [zpow_zero, h, hgk]
        rfl
      · refine ⟨1, ?_⟩
        rw [h] at hgk
        have hg : g = (pinPlusNegOne n : pinPlus n) :=
          (mul_eq_one_iff_eq_inv.mp hgk).trans
            (inv_eq_of_mul_eq_one_right (pinPlusNegOne_mul_self n))
        rw [zpow_one, h, hg]
        rfl
    · rintro ⟨m, hm⟩
      have h1 : ((pinPlusNegOne n : pinPlus n)) ^ m = g := congrArg Prod.fst hm
      have h2 : spinNegOne n ^ m = (k : spinOfPinPlus n) := congrArg Prod.snd hm
      rw [← h1, ← h2, Subgroup.coe_zpow]
      change (pinPlusNegOne n : pinPlus n) ^ m * (pinPlusNegOne n : pinPlus n) ^ m = 1
      rw [← (Commute.refl _).mul_zpow, pinPlusNegOne_mul_self, _root_.one_zpow]
  · intro g k
    have hk : pinPlusCover n ((k : spinOfPinPlus n) : pinPlus n) = 1 := MonoidHom.mem_ker.mp k.2
    change ((detSign n).comp (pinPlusCover n)).prod (pinPlusCover n)
      (g * ((k : spinOfPinPlus n) : pinPlus n)) = _
    refine Prod.ext ?_ ?_
    · change detSign n (pinPlusCover n (g * ((k : spinOfPinPlus n) : pinPlus n)))
        = _
      rw [map_mul, hk, mul_one]
    · change pinPlusCover n (g * ((k : spinOfPinPlus n) : pinPlus n)) = _
      rw [map_mul, hk, mul_one]
  · intro g k
    rfl

/-- The homomorphism `Spinₙ → SO(n)` given by the covering. -/
def spinToSpecial (n : ℕ) : spinOfPinPlus n →* specialOrthogonalGroup (Fin n) ℝ where
  toFun g := ⟨(pinPlusCover n g : Matrix (Fin n) (Fin n) ℝ), mem_specialOrthogonalGroup_iff.2
    ⟨(pinPlusCover n g).2, (mem_spinOfPinPlus_iff_det (g : pinPlus n)).mp g.2⟩⟩
  map_one' := Subtype.ext (show (pinPlusCover n (1 : pinPlus n) : Matrix (Fin n) (Fin n) ℝ) = 1 by
    rw [map_one]; rfl)
  map_mul' a b := Subtype.ext (show
    (pinPlusCover n ((a : pinPlus n) * (b : pinPlus n)) : Matrix (Fin n) (Fin n) ℝ) =
      (pinPlusCover n a : Matrix (Fin n) (Fin n) ℝ) * (pinPlusCover n b : Matrix (Fin n) (Fin n) ℝ)
    by rw [map_mul]; rfl)

/-- The image of `SO(n)` in `O(n)` is `SO(n)`. -/
theorem range_special (n : ℕ) :
    Set.range (fun h : specialOrthogonalGroup (Fin n) ℝ =>
        ((SymmetryType.special n).ρ h : Matrix (Fin n) (Fin n) ℝ)) =
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) :=
  (range_eq_iff (SymmetryType.special n)).mpr fun h => (mem_specialOrthogonalGroup_iff.mp h.2).2

/-- The example of the source: the extended symmetry group of `SO(n)` is `O(n)`, with `j` the
inclusion and `ρ̂ = (det, id)`. -/
theorem isExtendedSymmetryGroup_special (n : ℕ) (T : (SymmetryType.special n).Stabilization) :
    IsExtendedSymmetryGroup (SymmetryType.special n) T (spinToSpecial n)
      (specialOrthogonalGroup.toOrthogonalGroup n)
      ((detSign n).prod (MonoidHom.id _)) := by
  refine ⟨fun _ => ?_, fun hS => absurd (range_special n) hS⟩
  have hK : ∀ k : (SymmetryType.special n).ρ.ker, (k : specialOrthogonalGroup (Fin n) ℝ) = 1 :=
    fun k => specialOrthogonalGroup.toOrthogonalGroup_injective n
      ((MonoidHom.mem_ker.mp k.2).trans (map_one _).symm)
  have hs : spinToSpecial n (spinNegOne n) = 1 :=
    specialOrthogonalGroup.toOrthogonalGroup_injective n
      ((MonoidHom.mem_ker.mp (pinPlusNegOne n).2).trans (map_one _).symm)
  refine ⟨fun z => rfl, fun z k => by rw [hK k, mul_one, one_mul], ?_⟩
  refine ⟨(pinPlusCover n).comp (MonoidHom.fst _ _), fun A => ?_, fun g k => ?_, fun g k => rfl,
    fun g k => ?_⟩
  · obtain ⟨g, hg⟩ := pinPlusCover_surjective n A
    exact ⟨(g, 1), hg⟩
  · rw [Subgroup.mem_zpowers_iff, hK k, hs]
    change pinPlusCover n g = 1 ↔ _
    rw [pinPlusCover_eq_one_iff]
    constructor
    · rintro (h | h)
      · exact ⟨0, by rw [zpow_zero, h]; rfl⟩
      · exact ⟨1, by rw [zpow_one, h]⟩
    · rintro ⟨m, hm⟩
      have h1 : ((pinPlusNegOne n : pinPlus n)) ^ m = g := congrArg Prod.fst hm
      rcases Int.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · left
        rw [← h1, _root_.zpow_add, ← (Commute.refl _).mul_zpow, pinPlusNegOne_mul_self,
          _root_.one_zpow]
      · right
        rw [← h1, _root_.zpow_add, zpow_one, two_mul, _root_.zpow_add, ← (Commute.refl _).mul_zpow,
          pinPlusNegOne_mul_self, _root_.one_zpow, one_mul]
  · change specialOrthogonalGroup.toOrthogonalGroup n (spinToSpecial n g * k) = pinPlusCover n g
    rw [hK k, mul_one]
    rfl

/-- The example of the source in dimension `3`: `H₃ = SO(3)`, `Ĥ₃ = O(3)` and `ρ̂ = (det, id)`. -/
theorem isExtendedSymmetryGroup_special_three :
    IsExtendedSymmetryGroup (SymmetryType.special 3) (Stabilization.special 3) (spinToSpecial 3)
      (specialOrthogonalGroup.toOrthogonalGroup 3)
      ((detSign 3).prod (MonoidHom.id _)) :=
  isExtendedSymmetryGroup_special 3 _

/-- The reflection `γ` in the first basis vector is an element of `Ĥ₃ = O(3)` of sign `-1` and of
order `2`. -/
theorem detId_reflectionZero :
    (detSign 3).prod (MonoidHom.id _) (reflectionZero 3) =
        (-1, reflectionZero 3) ∧
      reflectionZero 3 * reflectionZero 3 = 1 :=
  ⟨Prod.ext (detSign_reflectionZero (by norm_num)) rfl, reflectionZero_mul_self⟩

/-- The group `SO(n) × {±1}` with `ρ̂(A, ε) = (ε, A)` is not the extended symmetry group of
`SO(n)`: there the sign of an element is the determinant of its matrix. -/
theorem not_isExtendedSymmetryGroup_prod (n : ℕ) (T : (SymmetryType.special n).Stabilization)
    (s : spinOfPinPlus n →* specialOrthogonalGroup (Fin n) ℝ) :
    ¬ IsExtendedSymmetryGroup (SymmetryType.special n) T s
      (MonoidHom.inl (specialOrthogonalGroup (Fin n) ℝ) ℤˣ)
      ((MonoidHom.snd (specialOrthogonalGroup (Fin n) ℝ) ℤˣ).prod
        ((specialOrthogonalGroup.toOrthogonalGroup n).comp (MonoidHom.fst _ _))) := by
  intro h
  have h1 := ρhat_fst_eq_detSign (h.isPinExtension (range_special n))
    ((1, -1) : specialOrthogonalGroup (Fin n) ℝ × ℤˣ)
  have h2 : detSign n (specialOrthogonalGroup.toOrthogonalGroup n 1) = 1 := by
    rw [map_one, map_one]
  have h3 : (-1 : ℤˣ) = 1 := h1.trans h2
  exact absurd h3 (by decide)

/-- The image of `O(n)` is not `SO(n)` in positive dimension. -/
theorem range_full_ne (hn : 0 < n) :
    Set.range (fun h : orthogonalGroup (Fin n) ℝ =>
        ((SymmetryType.full n).ρ h : Matrix (Fin n) (Fin n) ℝ)) ≠
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := fun h => by
  have h1 := (range_eq_iff (SymmetryType.full n)).mp h (reflectionZero n)
  have h2 : (reflectionZero n : Matrix (Fin n) (Fin n) ℝ).det = 1 := h1
  rw [det_reflectionZero hn] at h2
  norm_num at h2

/-- The extended symmetry group of `O(n)` is `{±1} × O(n)` in positive dimension, with
`j(A) = (1, A)` and `ρ̂` the identity, for the stabilization `O(n) ⊂ O(n + 1) ⊂ ⋯`. -/
theorem isExtendedSymmetryGroup_full (n : ℕ) (hn : 0 < n)
    (s : spinOfPinPlus n →* orthogonalGroup (Fin n) ℝ) :
    IsExtendedSymmetryGroup (SymmetryType.full n) (Stabilization.full n) s
      (MonoidHom.inr ℤˣ (orthogonalGroup (Fin n) ℝ)) (MonoidHom.id _) := by
  refine ⟨fun hS => absurd hS (range_full_ne hn), fun _ => ?_⟩
  obtain ⟨W, -, hW⟩ := exists_conj_succEmbedding_eq_signBlock n
  let e : (Stabilization.full n).extendedGroup 0 ≃* ℤˣ × orthogonalGroup (Fin n) ℝ :=
    { toFun := fun y => y.1.2
      invFun := fun p => ⟨(signBlock n p, p), rfl⟩
      left_inv := fun y => Subtype.ext (Prod.ext y.2.symm rfl)
      right_inv := fun p => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨e, W, fun y => rfl, fun x => ⟨e.symm (1, x), e.apply_symm_apply _, rfl, ?_⟩⟩
  exact (hW x).symm

/-- The group `O(n)` with `j` the identity and `ρ̂ = (1, id)` is not the extended symmetry group
of `O(n)` in positive dimension: none of its elements reverses time. -/
theorem not_isExtendedSymmetryGroup_full_id (n : ℕ) (hn : 0 < n)
    (s : spinOfPinPlus n →* orthogonalGroup (Fin n) ℝ) :
    ¬ IsExtendedSymmetryGroup (SymmetryType.full n) (Stabilization.full n) s
      (MonoidHom.id (orthogonalGroup (Fin n) ℝ))
      ((1 : orthogonalGroup (Fin n) ℝ →* ℤˣ).prod (MonoidHom.id _)) := by
  intro h
  obtain ⟨x, hx⟩ := exists_sign_neg h hn
  have h1 : (1 : ℤˣ) = -1 := hx
  exact absurd h1 (by decide)

end Examples

/-! ### Existence -/

section Existence

/-- The first case exists: for a homomorphism `ρ : H → O(n)` with image in `SO(n)` and a
homomorphism `s : Spinₙ → H` over the covering of `SO(n)` that commutes with the kernel `K` of
`ρ`, the quotient `(Pin⁺ₙ × K)/⟨(-1, k₀)⟩` is an extension of `H` by `Pin⁺ₙ`. -/
theorem exists_isPinExtension {H : Type u} [Group H] (ρ : H →* orthogonalGroup (Fin n) ℝ)
    (s : spinOfPinPlus n →* H) (hs : ∀ z, ρ (s z) = pinPlusCover n z)
    (hK : ∀ (z : spinOfPinPlus n) (k : ρ.ker), s z * k = k * s z)
    (hρ : ∀ x, (ρ x : Matrix (Fin n) (Fin n) ℝ).det = 1) :
    ∃ (G : Type u) (_ : Group G) (j : H →* G) (ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ),
      IsPinExtension ρ s j ρhat := by
  have hk₀ : s (spinNegOne n) ∈ ρ.ker :=
    MonoidHom.mem_ker.mpr ((hs _).trans (MonoidHom.mem_ker.mp (pinPlusNegOne n).2))
  let c : pinPlus n × ρ.ker := ((pinPlusNegOne n : pinPlus n), ⟨s (spinNegOne n), hk₀⟩)
  have hc : ∀ x : pinPlus n × ρ.ker, x * c = c * x := fun x =>
    Prod.ext (pinPlusNegOne_mul_comm x.1).symm (Subtype.ext (hK (spinNegOne n) x.2).symm)
  have hN : (Subgroup.zpowers c).Normal := ⟨fun x hx g => by
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have h1 : g * c ^ m * g⁻¹ = c ^ m := by
      rw [(Commute.zpow_right (hc g) m).eq, mul_inv_cancel_right]
    rw [h1]
    exact Subgroup.zpow_mem_zpowers c m⟩
  let φ : pinPlus n × ρ.ker →* ℤˣ × orthogonalGroup (Fin n) ℝ :=
    (((detSign n).comp (pinPlusCover n)).prod (pinPlusCover n)).comp (MonoidHom.fst _ _)
  have hφ : Subgroup.zpowers c ≤ φ.ker := by
    rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
    have h1 : pinPlusCover n (pinPlusNegOne n : pinPlus n) = 1 :=
      MonoidHom.mem_ker.mp (pinPlusNegOne n).2
    exact Prod.ext (by change detSign n (pinPlusCover n (pinPlusNegOne n : pinPlus n)) = 1
                       rw [h1, map_one]) h1
  let Φ : spinOfPinPlus n × ρ.ker →* H :=
    { toFun := fun x => s x.1 * x.2
      map_one' := by simp
      map_mul' := fun x y => by
        change s (x.1 * y.1) * ((x.2 : H) * (y.2 : H)) = s x.1 * x.2 * (s y.1 * y.2)
        rw [map_mul, mul_assoc, ← mul_assoc (s y.1), hK y.1 x.2, mul_assoc, mul_assoc] }
  have hΦ : Function.Surjective Φ := fun x => by
    obtain ⟨g, hg⟩ := exists_spin_pinPlusCover_eq (ρ x) (hρ x)
    refine ⟨(g, ⟨(s g)⁻¹ * x, ?_⟩), mul_inv_cancel_left _ _⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, hs, hg, inv_mul_cancel]
  let ψ : spinOfPinPlus n × ρ.ker →* (pinPlus n × ρ.ker) ⧸ Subgroup.zpowers c :=
    (QuotientGroup.mk' (Subgroup.zpowers c)).comp
      ((spinOfPinPlus n).subtype.prodMap (MonoidHom.id _))
  have hψ : Φ.ker ≤ ψ.ker := fun x hx => by
    rw [MonoidHom.mem_ker] at hx ⊢
    change s x.1 * (x.2 : H) = 1 at hx
    change ((((x.1 : pinPlus n), x.2) : pinPlus n × ρ.ker) :
      (pinPlus n × ρ.ker) ⧸ Subgroup.zpowers c) = 1
    rw [QuotientGroup.eq_one_iff]
    have hg1 : pinPlusCover n x.1 = 1 := by
      have h2 := congrArg ρ hx
      rwa [map_mul, MonoidHom.mem_ker.mp x.2.2, mul_one, hs, map_one] at h2
    rcases (pinPlusCover_eq_one_iff (x.1 : pinPlus n)).mp hg1 with h1 | h1
    · have hg : x.1 = 1 := Subtype.ext h1
      rw [hg, map_one, one_mul] at hx
      have h2 : (((x.1 : pinPlus n), x.2) : pinPlus n × ρ.ker) = 1 :=
        Prod.ext h1 (Subtype.ext hx)
      rw [h2]
      exact one_mem _
    · have hg : x.1 = spinNegOne n := Subtype.ext h1
      rw [hg] at hx
      have h2 : (((x.1 : pinPlus n), x.2) : pinPlus n × ρ.ker) = c⁻¹ :=
        Prod.ext (h1.trans (inv_eq_of_mul_eq_one_right (pinPlusNegOne_mul_self n)).symm)
          (Subtype.ext (inv_eq_of_mul_eq_one_right hx).symm)
      rw [h2]
      exact inv_mem (Subgroup.mem_zpowers c)
  refine ⟨(pinPlus n × ρ.ker) ⧸ Subgroup.zpowers c, inferInstance,
    (QuotientGroup.lift Φ.ker ψ hψ).comp
      (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).symm.toMonoidHom,
    QuotientGroup.lift (Subgroup.zpowers c) φ hφ, hs, hK,
    QuotientGroup.mk' (Subgroup.zpowers c), QuotientGroup.mk'_surjective _, ?_, ?_, ?_⟩
  · intro g k
    change (((g, k) : pinPlus n × ρ.ker) : (pinPlus n × ρ.ker) ⧸ Subgroup.zpowers c) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨m, hm⟩
      have h1 : (pinPlusNegOne n : pinPlus n) ^ m = g := congrArg Prod.fst hm
      have h2 : (⟨s (spinNegOne n), hk₀⟩ : ρ.ker) ^ m = k := congrArg Prod.snd hm
      refine ⟨m, Prod.ext h1 ?_⟩
      change s (spinNegOne n) ^ m = (k : H)
      rw [← h2, Subgroup.coe_zpow]
    · rintro ⟨m, hm⟩
      have h1 : (pinPlusNegOne n : pinPlus n) ^ m = g := congrArg Prod.fst hm
      have h2 : s (spinNegOne n) ^ m = (k : H) := congrArg Prod.snd hm
      refine ⟨m, Prod.ext h1 (Subtype.ext ?_)⟩
      change ((⟨s (spinNegOne n), hk₀⟩ : ρ.ker) ^ m : ρ.ker) = (k : H)
      rw [Subgroup.coe_zpow, ← h2]
  · intro g k
    rfl
  · intro g k
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).symm (s g * k) =
        (((g, k) : spinOfPinPlus n × ρ.ker) : (spinOfPinPlus n × ρ.ker) ⧸ Φ.ker) :=
      (MulEquiv.symm_apply_eq _).mpr rfl
    change QuotientGroup.lift Φ.ker ψ hψ
      ((QuotientGroup.quotientKerEquivOfSurjective Φ hΦ).symm (s g * k)) = _
    rw [h1]
    rfl

/-- The second case exists: every stabilization `T` has a pullback extension, the group `Ĥ` of
the triples itself with `ρ̂` its projection. -/
theorem exists_isPullbackExtension {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType n H} (T : S.Stabilization) :
    ∃ j : H →* T.extendedGroup 0, IsPullbackExtension T j (T.extendedHom 0) := by
  obtain ⟨W, hW, hconj⟩ := exists_conj_succEmbedding_eq_signBlock (n + 0)
  obtain ⟨P, hP⟩ := T.exists_ρ_eq_of_det_eq_one (0 + 3) W hW
  have hmem : ∀ x : H,
      (P * T.inclThree 0 (T.equiv x) * P⁻¹, ((1 : ℤˣ), T.ρ 0 (T.equiv x))) ∈
        T.extendedGroup 0 := fun x => by
    rw [T.mem_extendedGroup_iff]
    show T.ρ (0 + 3) (P * T.inclThree 0 (T.equiv x) * P⁻¹) =
      signBlock (n + 0) (1, T.ρ 0 (T.equiv x))
    rw [map_mul, map_mul, map_inv, hP, T.ρ_inclThree, hconj]
  let j : H →* T.extendedGroup 0 :=
    { toFun := fun x => ⟨(P * T.inclThree 0 (T.equiv x) * P⁻¹, ((1 : ℤˣ), T.ρ 0 (T.equiv x))),
        hmem x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  refine ⟨j, MulEquiv.refl _, P, fun y => rfl, fun x => ⟨j x, rfl, ?_, rfl⟩⟩
  exact Prod.ext rfl (T.ρ_equiv x)

/-- The extended symmetry group exists: for every symmetry type `(H, ρ)` with a stabilization `T`
and a homomorphism `s : Spinₙ → H` over the covering of `SO(n)` that commutes with the kernel `K`
of `ρ`, some group `G` with homomorphisms `j` and `ρ̂` is an extended symmetry group. -/
theorem exists_isExtendedSymmetryGroup {H : Type u} [Group H] [TopologicalSpace H]
    (S : SymmetryType n H) (T : S.Stabilization) (s : spinOfPinPlus n →* H)
    (hs : ∀ z, S.ρ (s z) = pinPlusCover n z)
    (hK : ∀ (z : spinOfPinPlus n) (k : S.ρ.ker), s z * k = k * s z) :
    ∃ (G : Type u) (_ : Group G) (j : H →* G) (ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ),
      IsExtendedSymmetryGroup S T s j ρhat := by
  by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  · obtain ⟨G, _, j, ρhat, h⟩ := exists_isPinExtension S.ρ s hs hK ((range_eq_iff S).mp hS)
    exact ⟨G, _, j, ρhat, fun _ => h, fun h' => absurd hS h'⟩
  · obtain ⟨j, h⟩ := exists_isPullbackExtension T
    exact ⟨T.extendedGroup 0, inferInstance, j, T.extendedHom 0, fun h' => absurd h' hS,
      fun _ => h⟩

end Existence

/-! ### Uniqueness -/

section Unique

/-- Two extensions of `H` by `Pin⁺ₙ` for the same homomorphism `s` are isomorphic, by an
isomorphism that is compatible with the homomorphisms `ρ̂` and, on the elements of `H` over matrices
of determinant `1`, with the homomorphisms `j`. -/
theorem exists_mulEquiv_of_isPinExtension {H : Type*} [Group H]
    {ρ : H →* orthogonalGroup (Fin n) ℝ} {s : spinOfPinPlus n →* H} {G : Type*} [Group G]
    {j : H →* G} {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ} {G' : Type*} [Group G']
    {j' : H →* G'} {ρhat' : G' →* ℤˣ × orthogonalGroup (Fin n) ℝ}
    (h : IsPinExtension ρ s j ρhat) (h' : IsPinExtension ρ s j' ρhat') :
    ∃ φ : G ≃* G', (∀ x, ρhat' (φ x) = ρhat x) ∧
      ∀ x : H, (ρ x : Matrix (Fin n) (Fin n) ℝ).det = 1 → φ (j x) = j' x := by
  have hdec := exists_eq_mul h
  obtain ⟨-, -, q, hq, hker, hρ, hj⟩ := h
  obtain ⟨-, -, q', hq', hker', hρ', hj'⟩ := h'
  have hk : q.ker = q'.ker := by
    ext ⟨g, k⟩
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, hker, hker']
  let φ : G ≃* G' := (QuotientGroup.quotientKerEquivOfSurjective q hq).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).trans
      (QuotientGroup.quotientKerEquivOfSurjective q' hq'))
  have hφ : ∀ x, φ (q x) = q' x := fun x => by
    have h1 : (QuotientGroup.quotientKerEquivOfSurjective q hq).symm (q x) =
        (QuotientGroup.mk x : _ ⧸ q.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    change QuotientGroup.quotientKerEquivOfSurjective q' hq'
      (QuotientGroup.quotientMulEquivOfEq hk
        ((QuotientGroup.quotientKerEquivOfSurjective q hq).symm (q x))) = q' x
    rw [h1]
    rfl
  refine ⟨φ, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨⟨g, k⟩, rfl⟩ := hq x
    rw [hφ, hρ, hρ']
  · obtain ⟨g, k, rfl⟩ := hdec x hx
    rw [hj, hφ, hj']

/-- The block matrix `diag(I, -I₃)` is the opposite of `diag(-I, I₃)`. -/
theorem blockDiagThree_one_neg_one :
    blockDiagThree (1 : Matrix (Fin n) (Fin n) ℝ) (-1) =
      -blockDiagThree (-1 : Matrix (Fin n) (Fin n) ℝ) 1 := by
  ext i j
  simp only [blockDiagThree, reindex_apply, submatrix_apply, Matrix.neg_apply]
  rw [← Matrix.neg_apply, Matrix.fromBlocks_neg]
  simp

/-- The matrix `-I` of `O(n)`. -/
def negIdentity (n : ℕ) : orthogonalGroup (Fin n) ℝ :=
  ⟨-1, by rw [mem_orthogonalGroup_iff, transpose_neg, transpose_one, neg_mul_neg, Matrix.one_mul]⟩

/-- An orthogonal matrix of size `n + 3` that commutes with the matrices `diag(A, I₃)` for all
`A` in `O(n)` commutes with the matrices `diag(A, ε·I₃)`. -/
theorem mul_signBlock_comm (M : orthogonalGroup (Fin (n + 3)) ℝ)
    (hM : ∀ A : orthogonalGroup (Fin n) ℝ, M * signBlock n (1, A) = signBlock n (1, A) * M)
    (p : ℤˣ × orthogonalGroup (Fin n) ℝ) : M * signBlock n p = signBlock n p * M := by
  have hneg : M * signBlock n (-1, 1) = signBlock n (-1, 1) * M := by
    refine Subtype.ext ?_
    have h1 := congrArg (fun X : orthogonalGroup (Fin (n + 3)) ℝ =>
      (X : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)) (hM (negIdentity n))
    have h2 : (signBlock n (-1, 1) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) =
        -(signBlock n (1, negIdentity n) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) := by
      rw [coe_signBlock, coe_signBlock]
      simpa [negIdentity] using blockDiagThree_one_neg_one (n := n)
    rw [Submonoid.coe_mul, Submonoid.coe_mul, h2, Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg h1
  have hp : p = (p.1, 1) * (1, p.2) := by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  rcases Int.units_eq_one_or p.1 with h1 | h1
  · rw [hp, h1]
    simpa using hM p.2
  · rw [hp, h1, map_mul, ← mul_assoc, hneg, mul_assoc, hM, ← mul_assoc]

/-- Two pullback extensions of `H` for the same stabilization are isomorphic, by an isomorphism
that is compatible with the homomorphisms `j` and `ρ̂`, when `ρ` is onto `O(n)`: the extension does
not depend on the element `P` that conjugates the inclusion of `H` in `H_{n+3}`. -/
theorem exists_mulEquiv_of_isPullbackExtension {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType n H} {T : S.Stabilization} {G : Type*} [Group G] {j : H →* G}
    {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ} {G' : Type*} [Group G'] {j' : H →* G'}
    {ρhat' : G' →* ℤˣ × orthogonalGroup (Fin n) ℝ} (h : IsPullbackExtension T j ρhat)
    (h' : IsPullbackExtension T j' ρhat') (hS : Function.Surjective S.ρ) :
    ∃ φ : G ≃* G', (∀ x, ρhat' (φ x) = ρhat x) ∧ ∀ x, φ (j x) = j' x := by
  obtain ⟨e, P, he, hj⟩ := h
  obtain ⟨e', P', he', hj'⟩ := h'
  have hcomm1 : ∀ A : orthogonalGroup (Fin (n + 0)) ℝ,
      T.ρ (0 + 3) (P' * P⁻¹) * signBlock (n + 0) (1, A) =
        signBlock (n + 0) (1, A) * T.ρ (0 + 3) (P' * P⁻¹) := by
    intro A
    obtain ⟨x, rfl⟩ := hS A
    obtain ⟨y, -, hy2, hy3⟩ := hj x
    obtain ⟨y', -, hy2', hy3'⟩ := hj' x
    have h1 := T.ρ_extendedFst 0 y
    have h2 := T.ρ_extendedFst 0 y'
    rw [hy2, hy3] at h1
    rw [hy2', hy3'] at h2
    have h3 : T.ρ (0 + 3) (P' * P⁻¹) *
        T.ρ (0 + 3) (P * T.incl 2 (T.incl 1 (T.incl 0 (T.equiv x))) * P⁻¹) *
          (T.ρ (0 + 3) (P' * P⁻¹))⁻¹ =
        T.ρ (0 + 3) (P' * T.incl 2 (T.incl 1 (T.incl 0 (T.equiv x))) * P'⁻¹) := by
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
    rw [h1, h2] at h3
    rw [← h3, inv_mul_cancel_right, h3]
  have hcomm : ∀ p : ℤˣ × orthogonalGroup (Fin (n + 0)) ℝ,
      T.ρ (0 + 3) (P' * P⁻¹) * signBlock (n + 0) p =
        signBlock (n + 0) p * T.ρ (0 + 3) (P' * P⁻¹) :=
    mul_signBlock_comm (n := n + 0) _ hcomm1
  let Θ : T.extendedGroup 0 ≃* T.extendedGroup 0 :=
    { toFun := fun y => ⟨(P' * P⁻¹ * y.1.1 * (P' * P⁻¹)⁻¹, y.1.2), by
        rw [T.mem_extendedGroup_iff, map_mul, map_mul, map_inv]
        have hy : T.ρ (0 + 3) y.1.1 = signBlock (n + 0) y.1.2 := y.2
        rw [hy, hcomm, mul_inv_cancel_right]⟩
      invFun := fun y => ⟨((P' * P⁻¹)⁻¹ * y.1.1 * (P' * P⁻¹), y.1.2), by
        rw [T.mem_extendedGroup_iff, map_mul, map_mul, map_inv]
        have hy : T.ρ (0 + 3) y.1.1 = signBlock (n + 0) y.1.2 := y.2
        rw [hy, mul_assoc, ← hcomm, inv_mul_cancel_left]⟩
      left_inv := fun y => Subtype.ext (Prod.ext (by
        change (P' * P⁻¹)⁻¹ * (P' * P⁻¹ * y.1.1 * (P' * P⁻¹)⁻¹) * (P' * P⁻¹) = y.1.1
        group) rfl)
      right_inv := fun y => Subtype.ext (Prod.ext (by
        change P' * P⁻¹ * ((P' * P⁻¹)⁻¹ * y.1.1 * (P' * P⁻¹)) * (P' * P⁻¹)⁻¹ = y.1.1
        group) rfl)
      map_mul' := fun x y => Subtype.ext (Prod.ext (by
        change P' * P⁻¹ * (x.1.1 * y.1.1) * (P' * P⁻¹)⁻¹ =
          P' * P⁻¹ * x.1.1 * (P' * P⁻¹)⁻¹ * (P' * P⁻¹ * y.1.1 * (P' * P⁻¹)⁻¹)
        group) rfl) }
  refine ⟨e.symm.trans (Θ.trans e'), fun x => ?_, fun x => ?_⟩
  · obtain ⟨y, rfl⟩ := e.surjective x
    change ρhat' (e' (Θ (e.symm (e y)))) = ρhat (e y)
    rw [MulEquiv.symm_apply_apply, he', he]
    rfl
  · obtain ⟨y, hy, -, hy3⟩ := hj x
    obtain ⟨y', hy', -, hy3'⟩ := hj' x
    change e' (Θ (e.symm (j x))) = j' x
    rw [← hy, MulEquiv.symm_apply_apply, ← hy']
    congr 1
    apply T.extendedFst_injective 0
    change P' * P⁻¹ * T.extendedFst 0 y * (P' * P⁻¹)⁻¹ = T.extendedFst 0 y'
    rw [hy3, hy3']
    group

/-- The extended symmetry group is unique: two extended symmetry groups of a symmetry type, for the
same stabilization and the same homomorphism `s`, are isomorphic by an isomorphism that is
compatible with the homomorphisms `j` and `ρ̂`. -/
theorem exists_mulEquiv {H : Type u} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
    {T : S.Stabilization} {s : spinOfPinPlus n →* H} {G : Type*} [Group G] {j : H →* G}
    {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ} {G' : Type*} [Group G'] {j' : H →* G'}
    {ρhat' : G' →* ℤˣ × orthogonalGroup (Fin n) ℝ} (h : IsExtendedSymmetryGroup S T s j ρhat)
    (h' : IsExtendedSymmetryGroup S T s j' ρhat') :
    ∃ φ : G ≃* G', (∀ x, ρhat' (φ x) = ρhat x) ∧ ∀ x, φ (j x) = j' x := by
  by_cases hS : Set.range (fun h : H => (S.ρ h : Matrix (Fin n) (Fin n) ℝ)) =
      (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ))
  · obtain ⟨φ, h1, h2⟩ :=
      exists_mulEquiv_of_isPinExtension (h.isPinExtension hS) (h'.isPinExtension hS)
    exact ⟨φ, h1, fun x => h2 x ((range_eq_iff S).mp hS x)⟩
  · exact exists_mulEquiv_of_isPullbackExtension (h.isPullbackExtension hS)
      (h'.isPullbackExtension hS) (surjective_of_range_ne S hS)

end Unique

/-! ### The stabilization enters through its group of index `3` only -/

section Stabilizations

/-- One half of the next test: an isomorphism `φ : H_{n+3} ≃ H'_{n+3}` between the groups of
index `3` of two stabilizations, over `O(n + 3)` and compatible with the inclusions of `H`,
carries a pullback extension for the first stabilization to one for the second, with the same
group `G` and the same homomorphisms `j` and `ρ̂`. -/
theorem isPullbackExtension_of_mulEquiv {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType n H} (T T' : S.Stabilization) (φ : T.group 3 ≃* T'.group 3)
    (hρ : ∀ h, T'.ρ 3 (φ h) = T.ρ 3 h)
    (hi : ∀ x : H, φ (T.incl 2 (T.incl 1 (T.incl 0 (T.equiv x)))) =
      T'.incl 2 (T'.incl 1 (T'.incl 0 (T'.equiv x))))
    {G : Type*} [Group G] {j : H →* G} {ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ}
    (h : IsPullbackExtension T j ρhat) : IsPullbackExtension T' j ρhat := by
  obtain ⟨e, P, he, hj⟩ := h
  have hρ' : ∀ h', T.ρ 3 (φ.symm h') = T'.ρ 3 h' := fun h' => by
    rw [← hρ, MulEquiv.apply_symm_apply]
  let Φ : T'.extendedGroup 0 ≃* T.extendedGroup 0 :=
    { toFun := fun y => ⟨(φ.symm y.1.1, y.1.2), by
        rw [T.mem_extendedGroup_iff]
        exact (hρ' y.1.1).trans y.2⟩
      invFun := fun y => ⟨(φ y.1.1, y.1.2), by
        rw [T'.mem_extendedGroup_iff]
        exact (hρ y.1.1).trans y.2⟩
      left_inv := fun y => Subtype.ext (Prod.ext (φ.apply_symm_apply y.1.1) rfl)
      right_inv := fun y => Subtype.ext (Prod.ext (φ.symm_apply_apply y.1.1) rfl)
      map_mul' := fun x y => Subtype.ext (Prod.ext (map_mul φ.symm x.1.1 y.1.1) rfl) }
  refine ⟨Φ.trans e, φ P, fun y => (he (Φ y)).trans rfl, fun x => ?_⟩
  obtain ⟨y, hy1, hy2, hy3⟩ := hj x
  refine ⟨Φ.symm y, ?_, hy2, ?_⟩
  · change e (Φ (Φ.symm y)) = j x
    rw [MulEquiv.apply_symm_apply, hy1]
  · change φ (T.extendedFst 0 y) = _
    rw [hy3, map_mul, map_mul, map_inv, hi]

/-- Property (the choice of the stabilization is harmless). The extended symmetry group depends
on the stabilization only through its group `H_{n+3}` with the homomorphism to `O(n + 3)` and the
inclusion of `H`, up to isomorphism: if `φ : H_{n+3} ≃ H'_{n+3}` is an isomorphism between the
groups of index `3` of two stabilizations `T` and `T'` of the same symmetry type with
`ρ'_{n+3} ∘ φ = ρ_{n+3}` that carries the inclusion of `H` to the inclusion of `H`, then `G` with
`j` and `ρ̂` is an extended symmetry group for `T` if and only if it is one for `T'`.  The source
uses the stabilization that its Theorem 2.19 provides. -/
theorem isExtendedSymmetryGroup_iff_of_mulEquiv {H : Type u} [Group H] [TopologicalSpace H]
    {S : SymmetryType n H} (T T' : S.Stabilization) (φ : T.group 3 ≃* T'.group 3)
    (hρ : ∀ h, T'.ρ 3 (φ h) = T.ρ 3 h)
    (hi : ∀ x : H, φ (T.incl 2 (T.incl 1 (T.incl 0 (T.equiv x)))) =
      T'.incl 2 (T'.incl 1 (T'.incl 0 (T'.equiv x))))
    (s : spinOfPinPlus n →* H) {G : Type*} [Group G] (j : H →* G)
    (ρhat : G →* ℤˣ × orthogonalGroup (Fin n) ℝ) :
    IsExtendedSymmetryGroup S T s j ρhat ↔ IsExtendedSymmetryGroup S T' s j ρhat := by
  have hρ' : ∀ h', T.ρ 3 (φ.symm h') = T'.ρ 3 h' := fun h' => by
    rw [← hρ, MulEquiv.apply_symm_apply]
  have hi' : ∀ x : H, φ.symm (T'.incl 2 (T'.incl 1 (T'.incl 0 (T'.equiv x)))) =
      T.incl 2 (T.incl 1 (T.incl 0 (T.equiv x))) := fun x => by
    rw [← hi, MulEquiv.symm_apply_apply]
  exact ⟨fun h => ⟨h.isPinExtension, fun hS =>
      isPullbackExtension_of_mulEquiv T T' φ hρ hi (h.isPullbackExtension hS)⟩,
    fun h => ⟨h.isPinExtension, fun hS =>
      isPullbackExtension_of_mulEquiv T' T φ.symm hρ' hi' (h.isPullbackExtension hS)⟩⟩

end Stabilizations

end SymmetryType.ExtendedSymmetrySanity

end
