/-
Invariant forms: the infinitesimal and the group version, and non-degeneracy.
-/
import Canon.LieSuper.Form
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Invariant forms on Lie superalgebras

A bilinear form on a Lie superalgebra is invariant exactly when the bracket with each homogeneous
element is skew for it, up to the sign of the degrees.  On the Lie algebra `gl_n` this is
invariance under conjugation by the group `GL_n`.  On a simple Lie superalgebra an even
supersymmetric invariant form is zero or non-degenerate.

## Main results

* `Checks.LieSuper.isInvariantForm_iff_skew`: the equivalent form of the definition.
* `Checks.LieSuper.isInvariantForm_iff_conj`: invariance on `gl_n` is invariance under `GL_n`.
* `Checks.LieSuper.nondegenerate_of_isSimple`: invariant forms on a simple Lie superalgebra.
-/

namespace Checks.LieSuper

section General

variable {R : Type*} {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]

/-- A bilinear form `B` on a Lie superalgebra is invariant exactly when
`B [z, x] y + (-1)^(k i) B x [z, y] = 0` for `z` of degree `k`, `x` of degree `i` and every `y`. -/
theorem isInvariantForm_iff_skew (g : LieSuperalgebraB R L) (B : LinearMap.BilinForm R L) :
    g.IsInvariantForm B ↔ ∀ (k i : ZMod 2) (z x : L), z ∈ g.part k → x ∈ g.part i → ∀ y : L,
      B (g.bracket z x) y + (-1 : R) ^ (k.val * i.val) * B x (g.bracket z y) = 0 := by
  constructor
  · intro h k i z x hz hx y
    rw [g.bracket_skew k i z x hz hx, ← h x z y]
    simp
  · intro h x y z
    have key : ∀ (k i : ZMod 2) (y x : L), y ∈ g.part k → x ∈ g.part i → ∀ z : L,
        B (g.bracket x y) z = B x (g.bracket y z) := by
      intro k i y x hy hx z
      have h1 := h k i y x hy hx z
      have hs : (-1 : R) ^ (k.val * i.val) * (-1 : R) ^ (k.val * i.val) = 1 := by
        rw [← mul_pow]; simp
      rw [g.bracket_skew i k x y hx hy, mul_comm i.val, map_neg, map_smul, LinearMap.neg_apply,
        LinearMap.smul_apply, smul_eq_mul]
      linear_combination (-(-1 : R) ^ (k.val * i.val)) * h1 + B x (g.bracket y z) * hs
    have hsplit : ∀ x : L, ∃ a ∈ g.part 0, ∃ b ∈ g.part 1, a + b = x := fun x =>
      Submodule.mem_sup.1 (by rw [g.isCompl.sup_eq_top]; exact Submodule.mem_top)
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := hsplit x
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := hsplit y
    simp only [map_add, LinearMap.add_apply, key 0 0 y₀ x₀ hy₀ hx₀, key 0 1 y₀ x₁ hy₀ hx₁,
      key 1 0 y₁ x₀ hy₁ hx₀, key 1 1 y₁ x₁ hy₁ hx₁]

/-- On a simple Lie superalgebra an even supersymmetric invariant form is zero or
non-degenerate. -/
theorem nondegenerate_of_isSimple (g : LieSuperalgebraB R L) (hs : g.IsSimple)
    {B : LinearMap.BilinForm R L} (he : g.IsEvenForm B) (hB : g.IsSupersymmetricForm B)
    (hi : g.IsInvariantForm B) (h0 : B ≠ 0) : B.Nondegenerate := by
  have hsplit : ∀ x : L, ∃ a ∈ g.part 0, ∃ b ∈ g.part 1, a + b = x := fun x =>
    Submodule.mem_sup.1 (by rw [g.isCompl.sup_eq_top]; exact Submodule.mem_top)
  have hpart : ∀ a b : L, a ∈ g.part 0 → b ∈ g.part 1 → B (a + b) = 0 → B a = 0 ∧ B b = 0 := by
    intro a b ha hb h
    have h1 : B a = 0 := by
      ext y
      obtain ⟨c, hc, d, hd, rfl⟩ := hsplit y
      have h2 := LinearMap.congr_fun h c
      rw [map_add, LinearMap.add_apply, (he c hc b hb).2, add_zero] at h2
      rw [map_add, h2, (he a ha d hd).1, add_zero]
      rfl
    exact ⟨h1, by rwa [map_add, h1, zero_add] at h⟩
  have hbr : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j → B y = 0 →
      B (g.bracket x y) = 0 := by
    intro i j x y hx hy h
    ext z
    rw [g.bracket_skew i j x y hx hy, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply, hi y x z, h]
    simp
  have hker : LinearMap.ker B = ⊥ := by
    have hideal : g.IsIdeal (LinearMap.ker B) := by
      refine ⟨fun x hx => ?_, fun x y hy => ?_⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := hsplit x
        obtain ⟨h1, h2⟩ := hpart a b ha hb hx
        exact Submodule.add_mem_sup ⟨h1, ha⟩ ⟨h2, hb⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := hsplit x
        obtain ⟨c, hc, d, hd, rfl⟩ := hsplit y
        obtain ⟨h1, h2⟩ := hpart c d hc hd hy
        rw [LinearMap.mem_ker]
        simp only [map_add, LinearMap.add_apply, hbr 0 0 a c ha hc h1, hbr 0 1 a d ha hd h2,
          hbr 1 0 b c hb hc h1, hbr 1 1 b d hb hd h2, add_zero]
    exact (hs.2 _ hideal).resolve_right fun h => h0 (LinearMap.ker_eq_top.1 h)
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · rw [← Submodule.mem_bot R, ← hker]
    exact LinearMap.ext hx
  · rw [← Submodule.mem_bot R, ← hker]
    refine LinearMap.ext fun x => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := hsplit y
    obtain ⟨c, hc, d, hd, rfl⟩ := hsplit x
    have h1 := hy c
    have h2 := hy d
    rw [map_add, (he c hc b hb).1, add_zero] at h1
    rw [map_add, (he a ha d hd).2, zero_add] at h2
    have h3 := hB 0 0 a c ha hc
    have h4 := hB 1 1 b d hb hd
    rw [h1, mul_zero] at h3
    rw [h2, mul_zero] at h4
    simp [h3, h4, (he a ha d hd).1, (he c hc b hb).2]

end General

section Conj

variable {K : Type*} {n : Type*} [Field K] [CharZero K] [Fintype n] [DecidableEq n]

open Matrix

/-- On the Lie algebra `gl_n` of all square matrices over a field of characteristic zero, a
bilinear form is invariant exactly when it is invariant under conjugation by the group `GL_n`. -/
theorem isInvariantForm_iff_conj (g : LieSuperalgebraB K (Matrix n n K))
    (hg : ∀ x y, g.bracket x y = x * y - y * x) (B : LinearMap.BilinForm K (Matrix n n K)) :
    g.IsInvariantForm B ↔ ∀ (u : GL n K) (x y : Matrix n n K),
      B (u * x * (u⁻¹ : GL n K)) (u * y * (u⁻¹ : GL n K)) = B x y := by
  classical
  have hinv : g.IsInvariantForm B ↔ ∀ z x y : Matrix n n K,
      B (z * x) y + B x (z * y) = B (x * z) y + B x (y * z) := by
    constructor
    · intro h z x y
      have h1 := h x z y
      rw [hg, hg, map_sub, map_sub, LinearMap.sub_apply] at h1
      linear_combination -h1
    · intro h x z y
      rw [hg, hg, map_sub, map_sub, LinearMap.sub_apply]
      linear_combination -(h z x y)
  have hconj : (∀ (u : GL n K) (x y : Matrix n n K),
      B (u * x * (u⁻¹ : GL n K)) (u * y * (u⁻¹ : GL n K)) = B x y) ↔
      ∀ M : Matrix n n K, M.det ≠ 0 → ∀ x y, B (M * x) (M * y) = B (x * M) (y * M) := by
    constructor
    · intro h M hM x y
      have h1 := h (GeneralLinearGroup.mkOfDetNeZero M hM) (x * M) (y * M)
      rw [← h1]
      have hu : M * ((GeneralLinearGroup.mkOfDetNeZero M hM)⁻¹ : GL n K) = 1 :=
        Units.mul_inv (GeneralLinearGroup.mkOfDetNeZero M hM)
      have hv : (GeneralLinearGroup.mkOfDetNeZero M hM : Matrix n n K) = M := rfl
      rw [hv, mul_assoc, mul_assoc, mul_assoc, mul_assoc, hu, mul_one, mul_one]
    · intro h u x y
      have h1 := h u u.det.ne_zero (x * (u⁻¹ : GL n K)) (y * (u⁻¹ : GL n K))
      have hu : ((u⁻¹ : GL n K) : Matrix n n K) * u = 1 := Units.inv_mul u
      rwa [mul_assoc x, mul_assoc y, hu, mul_one, mul_one, ← mul_assoc, ← mul_assoc] at h1
  rw [hinv, hconj]
  constructor
  · intro h M hM
    refine diagonal_transvection_induction_of_det_ne_zero
      (fun M => ∀ x y, B (M * x) (M * y) = B (x * M) (y * M)) M hM ?_ ?_ ?_
    · intro D _ x y
      have hB : B.compl₁₂ (LinearMap.mulLeft K (diagonal D)) (LinearMap.mulLeft K (diagonal D)) =
          B.compl₁₂ (LinearMap.mulRight K (diagonal D)) (LinearMap.mulRight K (diagonal D)) := by
        refine LinearMap.ext_basis (stdBasis K n n) (stdBasis K n n) fun p q => ?_
        obtain ⟨i, j⟩ := p
        obtain ⟨k, l⟩ := q
        have hl : ∀ (d : n → K) (a b : n),
            diagonal d * single a b 1 = d a • single a b (1 : K) := by
          intro d a b
          ext a' b'
          by_cases ha : a = a' <;> simp [single_apply, ha]
        have hr : ∀ (d : n → K) (a b : n),
            single a b 1 * diagonal d = d b • single a b (1 : K) := by
          intro d a b
          ext a' b'
          by_cases hb : b = b' <;> simp [single_apply, hb]
        have hw : ∀ d : n → K, (d i + d k - d j - d l) * B (single i j 1) (single k l 1) = 0 :=
          fun d => by
            have h1 := h (diagonal d) (single i j 1) (single k l 1)
            simp only [hl, hr, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
            linear_combination h1
        simp only [LinearMap.compl₁₂_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
          stdBasis_eq_single, hl, hr, map_smul, LinearMap.smul_apply, smul_eq_mul]
        linear_combination (1 / 2) * (D i + D k + D j + D l) * hw D - (1 / 2) * hw fun a => D a ^ 2
      exact LinearMap.congr_fun₂ hB x y
    · intro t x y
      have hN : single t.i t.j t.c * single t.i t.j t.c = 0 := by
        simp [t.hij.symm]
      rw [TransvectionStruct.toMatrix, transvection]
      generalize single t.i t.j t.c = N at hN
      have e := h N x y
      have e1 := h N x (y * N)
      have e2 := h N x (N * y)
      have e3 := h N (N * x) y
      have e4 := h N (x * N) y
      simp only [add_mul, mul_add, one_mul, mul_one, map_add, LinearMap.add_apply]
      simp only [← mul_assoc, hN, zero_mul, map_zero, LinearMap.zero_apply] at e1 e2 e3 e4
      simp only [mul_assoc, hN, mul_zero, map_zero, LinearMap.zero_apply] at e1 e2 e3 e4
      linear_combination e + (1 / 2) * (e1 + e2 + e3 + e4)
    · intro A C _ _ hA hC x y
      rw [mul_assoc, mul_assoc, hA, mul_assoc, mul_assoc, hC, mul_assoc, mul_assoc]
  · intro h z x y
    have hs : ∀ s : K, s ∉ z.charpoly.roots.toFinset →
        -s * (B (z * x) y + B x (z * y) - B (x * z) y - B x (y * z)) + B (z * x) (z * y) -
          B (x * z) (y * z) = 0 := fun s hs => by
      have h1 := h (scalar n s - z) (fun h0 => hs (by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots z.charpoly_monic.ne_zero,
          Polynomial.IsRoot, eval_charpoly, h0])) x y
      simp only [scalar_apply, ← smul_one_eq_diagonal, sub_mul, mul_sub, smul_mul_assoc, one_mul,
        mul_smul_comm, mul_one, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul] at h1
      linear_combination h1
    obtain ⟨s, h1⟩ := Infinite.exists_notMem_finset z.charpoly.roots.toFinset
    obtain ⟨t, h2⟩ := Infinite.exists_notMem_finset (insert s z.charpoly.roots.toFinset)
    rw [Finset.mem_insert, not_or] at h2
    have h3 : (s - t) * (B (z * x) y + B x (z * y) - B (x * z) y - B x (y * z)) = 0 := by
      linear_combination hs t h2.2 - hs s h1
    have h4 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (Ne.symm h2.1))
    linear_combination h4

end Conj

end Checks.LieSuper
