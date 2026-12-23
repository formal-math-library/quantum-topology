/-
An orthogonal family of planes of a maximal torus, with non-proportional rotations.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.RootPlanes
import Canon.Goldman.Ergodicity.Proofs.Compact.Torus.Regular
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The family of planes of a maximal torus

The bracket with a rotated pair moves another pair to two pairs, rotated by the difference and
by the sum, and the difference of their squared norms is the value of the second rotation at the
coroot.  So no rotation is a proper multiple of another one: next to a largest one only its half
could occur, and the largest would then commute with the half's plane.  With a regular vector of
`t` this gives an orthonormal family of pairs that with `t` spans the Lie algebra.

## Main results

* `Goldman.CompactErgodicity.eq_one_of_rotation_eq_mul`: no rotation is a proper multiple of
  another one.
* `Goldman.CompactErgodicity.exists_rootFamily`: the orthonormal family.
-/

open LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]

/-- A pair `v, w` is **rotated by `φ`** on `t` when the bracket with `x ∈ t` turns `v` into
`φ x • w` and `w` into `-φ x • v`. -/
structure IsRotated (β : E →L[ℝ] E →L[ℝ] E) (t : Submodule ℝ E) (φ : E → ℝ) (v w : E) :
    Prop where
  fst : ∀ x ∈ t, β x v = φ x • w
  snd : ∀ x ∈ t, β x w = -(φ x • v)

variable {t : Submodule ℝ E} {φ μ : E → ℝ} {v w p p' : E}

omit [FiniteDimensional ℝ E] in
/-- The same pair, turned the other way. -/
theorem IsRotated.neg {β : E →L[ℝ] E →L[ℝ] E} (h : IsRotated β t φ v w) {ψ : E → ℝ}
    (hψ : ∀ x ∈ t, ψ x = -φ x) : IsRotated β t ψ v (-w) :=
  ⟨fun x hx => by rw [h.fst x hx, hψ x hx, neg_smul_neg],
    fun x hx => by rw [map_neg, h.snd x hx, hψ x hx, neg_smul]⟩

omit [FiniteDimensional ℝ E] in
/-- A pair rotated by a function that agrees on `t`. -/
theorem IsRotated.congr {β : E →L[ℝ] E →L[ℝ] E} (h : IsRotated β t φ v w) {ψ : E → ℝ}
    (hψ : ∀ x ∈ t, ψ x = φ x) : IsRotated β t ψ v w :=
  ⟨fun x hx => by rw [h.fst x hx, hψ x hx], fun x hx => by rw [h.snd x hx, hψ x hx]⟩

/-- The bracket with a rotated pair moves a rotated pair to one rotated by the difference. -/
theorem IsRotated.lower (hv : IsRotated (structureForm 𝓘(ℝ, E) G) t φ v w)
    (hp : IsRotated (structureForm 𝓘(ℝ, E) G) t μ p p') {ν : E → ℝ}
    (hν : ∀ x ∈ t, ν x = μ x - φ x) :
    IsRotated (structureForm 𝓘(ℝ, E) G) t ν
      (structureForm 𝓘(ℝ, E) G v p + structureForm 𝓘(ℝ, E) G w p')
      (structureForm 𝓘(ℝ, E) G v p' - structureForm 𝓘(ℝ, E) G w p) := by
  constructor <;> intro x hx
  · rw [map_add, structureForm_derivation x v p, structureForm_derivation x w p', hv.fst x hx,
      hv.snd x hx, hp.fst x hx, hp.snd x hx, hν x hx]
    simp only [map_smul, map_neg, smul_apply, neg_apply]
    module
  · rw [map_sub, structureForm_derivation x v p', structureForm_derivation x w p, hv.fst x hx,
      hv.snd x hx, hp.fst x hx, hp.snd x hx, hν x hx]
    simp only [map_smul, map_neg, smul_apply, neg_apply]
    module

variable (Bc : E →L[ℝ] E →L[ℝ] ℝ)
  (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
  (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)

include hB in
/-- Difference of the squared norms of the lowered and the raised pair, at the coroot. -/
theorem IsRotated.norm_identity (hp : IsRotated (structureForm 𝓘(ℝ, E) G) t μ p p')
    (hh : structureForm 𝓘(ℝ, E) G v w ∈ t) :
    Bc (structureForm 𝓘(ℝ, E) G v p) (structureForm 𝓘(ℝ, E) G w p') -
        Bc (structureForm 𝓘(ℝ, E) G w p) (structureForm 𝓘(ℝ, E) G v p') =
      μ (structureForm 𝓘(ℝ, E) G v w) * Bc p p := by
  have h1 := structureForm_invariant 𝓘(ℝ, E) Bc hB v p (structureForm 𝓘(ℝ, E) G w p')
  have h2 := structureForm_invariant 𝓘(ℝ, E) Bc hB w p (structureForm 𝓘(ℝ, E) G v p')
  rw [structureForm_derivation v w p', hp.snd _ hh, map_add, map_neg, map_smul, smul_eq_mul] at h1
  linarith

variable (habel : ∀ x ∈ t, ∀ y ∈ t, structureForm 𝓘(ℝ, E) G x y = 0)
  (hmax : ∀ y, (∀ x ∈ t, structureForm 𝓘(ℝ, E) G x y = 0) → y ∈ t)
  {x₀ : E} (hx₀ : x₀ ∈ t)

include hB hsym hpos hmax hx₀ in
/-- The coroot of a rotated pair lies in `t`, and the rotation is positive at it. -/
theorem IsRotated.coroot (hv : IsRotated (structureForm 𝓘(ℝ, E) G) t φ v w) (hφ : φ x₀ ≠ 0)
    (hv0 : v ≠ 0) :
    structureForm 𝓘(ℝ, E) G v w ∈ t ∧ 0 < φ (structureForm 𝓘(ℝ, E) G v w) := by
  obtain ⟨-, hww, -⟩ :=
    rotation_pair_orthogonal Bc hB hsym hφ (hv.fst x₀ hx₀) (hv.snd x₀ hx₀)
  have hht : structureForm 𝓘(ℝ, E) G v w ∈ t := hmax _ fun x hx => by
    rw [structureForm_derivation x v w, hv.fst x hx, hv.snd x hx]
    simp [structureForm_self]
  have hform : ∀ x ∈ t, Bc (structureForm 𝓘(ℝ, E) G v w) x = φ x * Bc v v := fun x hx => by
    have h := structureForm_invariant 𝓘(ℝ, E) Bc hB v w x
    rw [structureForm_swap 𝓘(ℝ, E) G v x, hv.fst x hx, map_neg, map_smul, smul_eq_mul, hww] at h
    linarith
  have hne : structureForm 𝓘(ℝ, E) G v w ≠ 0 := fun h0 => by
    have h := hform x₀ hx₀
    rw [h0, map_zero, zero_apply] at h
    exact (mul_ne_zero hφ (hpos v hv0).ne') h.symm
  exact ⟨hht, pos_of_mul_pos_left (by rw [← hform _ hht]; exact hpos _ hne) (hpos v hv0).le⟩

include hB hsym hpos hmax hx₀ in
/-- No rotation is a proper multiple of a largest one in the same direction. -/
theorem eq_one_of_rotation_maximal (hv : IsRotated (structureForm 𝓘(ℝ, E) G) t φ v w)
    (hφ : φ x₀ ≠ 0) (hv0 : v ≠ 0)
    (hmaxφ : ∀ (d : ℝ) (ν : E → ℝ) (a a' : E), IsRotated (structureForm 𝓘(ℝ, E) G) t ν a a' →
      (∀ x ∈ t, ν x = d * φ x) → a ≠ 0 → d ≤ 1)
    {c : ℝ} (hp : IsRotated (structureForm 𝓘(ℝ, E) G) t μ p p') (hc : 0 < c)
    (hμ : ∀ x ∈ t, μ x = c * φ x) (hp0 : p ≠ 0) : c = 1 := by
  have hzero : ∀ (d : ℝ) (ν : E → ℝ) (a a' : E), IsRotated (structureForm 𝓘(ℝ, E) G) t ν a a' →
      (∀ x ∈ t, ν x = d * φ x) → 1 < d → a = 0 ∧ a' = 0 := fun d ν a a' ha hν hd => by
    have ha0 : a = 0 := by_contra fun h => hd.not_ge (hmaxφ d ν a a' ha hν h)
    have h := ha.fst x₀ hx₀
    rw [ha0, map_zero, hν x₀ hx₀, eq_comm, smul_eq_zero] at h
    exact ⟨ha0, h.resolve_left (mul_ne_zero (by linarith) hφ)⟩
  by_contra hne
  have hc1 : c < 1 := lt_of_le_of_ne (hmaxφ c μ p p' hp hμ hp0) hne
  obtain ⟨hh, hH⟩ := hv.coroot Bc hB hsym hpos hmax hx₀ hφ hv0
  have hμ0 : μ x₀ ≠ 0 := by rw [hμ x₀ hx₀]; exact mul_ne_zero hc.ne' hφ
  -- the raised pair vanishes
  obtain ⟨hr, hr'⟩ := hzero (1 + c) (fun x => μ x + φ x) _ _
    ((hv.neg (ψ := fun x => -φ x) fun _ _ => rfl).lower hp fun x _ => (sub_neg_eq_add _ _).symm)
    (fun x hx => by simp only [hμ x hx]; ring) (by linarith)
  rw [map_neg, neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hr
  rw [map_neg, neg_apply, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at hr'
  -- the lowered pair, lowered again, vanishes
  have hq := hv.lower hp (ν := fun x => μ x - φ x) fun _ _ => rfl
  have hqq := hv.lower hq (ν := fun x => μ x - φ x - φ x) fun _ _ => rfl
  obtain ⟨hl, hl'⟩ := hzero (2 - c) (fun x => -(μ x - φ x - φ x)) _ _
    (hqq.neg fun _ _ => rfl) (fun x hx => by simp only [hμ x hx]; ring) (by linarith)
  -- so the multiple is one half
  have e1 := hp.norm_identity Bc hB hh
  have e2 := hq.norm_identity Bc hB hh
  rw [neg_eq_zero, sub_eq_zero] at hl'
  rw [eq_neg_of_add_eq_zero_left hl, hl', map_neg, neg_apply] at e2
  have hqv : structureForm 𝓘(ℝ, E) G v p + structureForm 𝓘(ℝ, E) G w p' =
      (2 : ℝ) • structureForm 𝓘(ℝ, E) G v p := by rw [two_smul, hr]
  have hqw : structureForm 𝓘(ℝ, E) G v p' - structureForm 𝓘(ℝ, E) G w p =
      (-2 : ℝ) • structureForm 𝓘(ℝ, E) G w p := by rw [hr']; module
  rw [hqv, hqw] at e2 hl hl'
  rw [map_smul, map_smul, ← sub_neg_eq_add, ← neg_smul, neg_neg] at hl
  rw [← hr, hr', map_neg, sub_neg_eq_add] at e1
  simp only [hμ _ hh, map_smul, smul_apply, smul_eq_mul] at e1 e2
  have hvw : structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G w p) -
      structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G v p) =
      (c * φ (structureForm 𝓘(ℝ, E) G v w)) • p' := by
    rw [structureForm_derivation v w p, hp.fst _ hh, hμ _ hh, add_sub_cancel_right]
  have hvv : structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G v p) +
      structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G w p) =
      -((c * φ (structureForm 𝓘(ℝ, E) G v w)) • p) := by
    have hj := structureForm_derivation (G := G) v w p'
    rw [← hr, hr', map_neg, hp.snd _ hh, hμ _ hh] at hj
    rw [hj]
    abel
  -- one half
  have hnorm : Bc (structureForm 𝓘(ℝ, E) G v p) (structureForm 𝓘(ℝ, E) G v p) =
      Bc (structureForm 𝓘(ℝ, E) G w p) (structureForm 𝓘(ℝ, E) G w p) := by
    obtain ⟨-, hn, -⟩ := rotation_pair_orthogonal Bc hB hsym
      (c := μ x₀ - φ x₀) (by rw [hμ x₀ hx₀, ← sub_one_mul]; exact mul_ne_zero (by linarith) hφ)
      (hq.fst x₀ hx₀) (hq.snd x₀ hx₀)
    rw [hqv, hqw] at hn
    simp only [map_smul, smul_apply, smul_eq_mul] at hn
    linarith
  obtain ⟨-, hpp, -⟩ := rotation_pair_orthogonal Bc hB hsym hμ0 (hp.fst x₀ hx₀) (hp.snd x₀ hx₀)
  have hhalf : c = 1 / 2 := by
    set X := Bc (structureForm 𝓘(ℝ, E) G v p) (structureForm 𝓘(ℝ, E) G v p)
    set H := φ (structureForm 𝓘(ℝ, E) G v w)
    have hX : 2 * X = c * H * Bc p p := by linarith
    have hA : structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G v p) =
        structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G w p) :=
      smul_right_injective E (two_ne_zero (α := ℝ)) (sub_eq_zero.1 hl)
    have hA' : structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G v p) =
        -((c * H / 2) • p) := by
      refine smul_right_injective E (two_ne_zero (α := ℝ)) ?_
      change (2 : ℝ) • _ = (2 : ℝ) • _
      rw [smul_neg, smul_smul, mul_div_cancel₀ _ two_ne_zero, two_smul, ← hvv]
      nth_rw 2 [hA]
    have hB' : structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G w p) =
        -structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G v p) :=
      smul_right_injective E (two_ne_zero (α := ℝ)) (by
        change (2 : ℝ) • _ = (2 : ℝ) • _
        rw [map_smul, map_smul, neg_smul, neg_eq_iff_eq_neg] at hl'
        rw [smul_neg]
        exact hl')
    have hB'' : structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G v p) =
        -((c * H / 2) • p') := by
      refine smul_right_injective E (two_ne_zero (α := ℝ)) ?_
      change (2 : ℝ) • _ = (2 : ℝ) • _
      rw [smul_neg, smul_smul, mul_div_cancel₀ _ two_ne_zero, two_smul, ← hvw, hB']
      abel
    have e3 : Bc (structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G v p))
        (structureForm 𝓘(ℝ, E) G v (structureForm 𝓘(ℝ, E) G v p)) +
        Bc (structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G v p))
        (structureForm 𝓘(ℝ, E) G w (structureForm 𝓘(ℝ, E) G v p)) = (1 - c) * H * X := by
      rw [hA]
      linear_combination (-1 / 4 : ℝ) * e2
    rw [hA', hB''] at e3
    simp only [map_neg, map_smul, neg_apply, smul_apply, smul_eq_mul, hpp] at e3
    have h2 : c * H ^ 2 * Bc p p * (2 * c - 1) = 0 := by
      linear_combination 2 * e3 + (1 - c) * H * hX
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by have := hpos p hp0; positivity)
    · linarith
  -- the largest pair commutes with the plane of its half
  obtain ⟨hh', hH'⟩ := hp.coroot Bc hB hsym hpos hmax hx₀ hμ0 hp0
  obtain ⟨hr, hr'⟩ := hzero (3 / 2) (fun x => φ x + μ x) _ _
    ((hp.neg (ψ := fun x => -μ x) fun _ _ => rfl).lower hv fun x _ => (sub_neg_eq_add _ _).symm)
    (fun x hx => by simp only [hμ x hx, hhalf]; ring) (by norm_num)
  have hlo := hp.lower hv (ν := μ) fun x hx => by rw [hμ x hx, hhalf]; ring
  rw [map_neg, neg_apply, ← sub_eq_add_neg, sub_eq_zero] at hr
  rw [map_neg, neg_apply, sub_neg_eq_add, add_eq_zero_iff_eq_neg] at hr'
  have hbr : ∀ a b e : E, Bc (structureForm 𝓘(ℝ, E) G a b) e =
      -Bc b (structureForm 𝓘(ℝ, E) G a e) := fun a b e =>
    eq_neg_of_add_eq_zero_left (structureForm_invariant 𝓘(ℝ, E) Bc hB a b e)
  obtain ⟨-, -, hperp⟩ := rotation_pair_orthogonal Bc hB hsym hφ (hv.fst x₀ hx₀) (hv.snd x₀ hx₀)
  obtain ⟨hvh, hwh⟩ := hperp (structureForm 𝓘(ℝ, E) G p p') (by
    rw [structureForm_derivation x₀ p p', hp.fst x₀ hx₀, hp.snd x₀ hx₀]
    simp [structureForm_self])
  -- the lowered pair is orthogonal to the plane of the half in which it lies
  have horth : Bc (structureForm 𝓘(ℝ, E) G p v + structureForm 𝓘(ℝ, E) G p' w) p = 0 ∧
      Bc (structureForm 𝓘(ℝ, E) G p v + structureForm 𝓘(ℝ, E) G p' w) p' = 0 := by
    simp only [map_add, add_apply, hbr, structureForm_self, map_zero,
      structureForm_swap 𝓘(ℝ, E) G p' p, map_neg]
    exact ⟨by linarith, by linarith⟩
  have hmem := mem_span_pair_of_rotation Bc hB hsym hpos hmax hx₀ hμ0 hp0 hp.fst hp.snd
    hlo.fst hlo.snd
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
  have hlo0 : structureForm 𝓘(ℝ, E) G p v + structureForm 𝓘(ℝ, E) G p' w = 0 := by
    obtain ⟨hpo, -, -⟩ := rotation_pair_orthogonal Bc hB hsym hμ0 (hp.fst x₀ hx₀) (hp.snd x₀ hx₀)
    obtain ⟨ha, hb⟩ := horth
    rw [← hab] at ha hb ⊢
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym p' p, hpo, hpp,
      mul_zero, add_zero, zero_add, mul_eq_zero, (hpos p hp0).ne', or_false] at ha hb
    rw [ha, hb, zero_smul, zero_smul, add_zero]
  have hlo0' : structureForm 𝓘(ℝ, E) G p w - structureForm 𝓘(ℝ, E) G p' v = 0 := by
    have h := hlo.fst x₀ hx₀
    rw [hlo0, map_zero, eq_comm, smul_eq_zero] at h
    exact h.resolve_left hμ0
  rw [← hr, ← two_smul ℝ, smul_eq_zero, or_iff_right (two_ne_zero (α := ℝ))] at hlo0
  rw [hr', ← neg_add', ← two_smul ℝ, neg_eq_zero, smul_eq_zero,
    or_iff_right (two_ne_zero (α := ℝ))] at hlo0'
  have e4 := hv.norm_identity Bc hB hh'
  rw [hlo0, hlo0'] at e4
  simp only [map_zero, zero_apply, sub_zero] at e4
  refine mul_ne_zero ?_ (hpos v hv0).ne' e4.symm
  intro h0
  rw [hμ _ hh', h0, mul_zero] at hH'
  exact hH'.false

include hB hsym hpos hmax hx₀ in
/-- **No rotation is a proper positive multiple of another one.** -/
theorem eq_one_of_rotation_eq_mul (hv : IsRotated (structureForm 𝓘(ℝ, E) G) t φ v w)
    (hφ : φ x₀ ≠ 0) (hv0 : v ≠ 0) {c : ℝ}
    (hp : IsRotated (structureForm 𝓘(ℝ, E) G) t μ p p') (hc : 0 < c)
    (hμ : ∀ x ∈ t, μ x = c * φ x) (hp0 : p ≠ 0) : c = 1 := by
  let S : Set ℝ := {d | 0 < d ∧ ∃ ν a a', IsRotated (structureForm 𝓘(ℝ, E) G) t ν a a' ∧
    (∀ x ∈ t, ν x = d * φ x) ∧ a ≠ 0}
  -- finitely many, as they give eigenvalues of the square of a bracket
  let L : E →ₗ[ℝ] E :=
    (structureForm 𝓘(ℝ, E) G x₀ ∘L structureForm 𝓘(ℝ, E) G x₀).toLinearMap
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun d : ℝ => -(d * φ x₀) ^ 2)
      ((Module.End.finite_hasEigenvalue L).subset ?_) ?_
    · rintro _ ⟨d, ⟨hd, ν, a, a', ha, hν, ha0⟩, rfl⟩
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := a)
        ⟨Module.End.mem_eigenspace_iff.2 ?_, ha0⟩
      change structureForm 𝓘(ℝ, E) G x₀ (structureForm 𝓘(ℝ, E) G x₀ a) = _
      rw [ha.fst x₀ hx₀, map_smul, ha.snd x₀ hx₀, hν x₀ hx₀, smul_neg, smul_smul, ← neg_smul]
      ring_nf
    · intro d hd e he h
      have h' : d ^ 2 = e ^ 2 := mul_right_cancel₀ (pow_ne_zero 2 hφ)
        (by rw [← mul_pow, ← mul_pow]; exact neg_injective h)
      exact (sq_eq_sq₀ hd.1.le he.1.le).1 h'
  obtain ⟨m, ⟨hm, ν, a, a', ha, hν, ha0⟩, hmmax⟩ :=
    hS.exists_maximal ⟨1, one_pos, φ, v, w, hv, fun x _ => (one_mul _).symm, hv0⟩
  have hν0 : ν x₀ ≠ 0 := by rw [hν x₀ hx₀]; exact mul_ne_zero hm.ne' hφ
  have hle : ∀ (d : ℝ) (ρ : E → ℝ) (b b' : E), IsRotated (structureForm 𝓘(ℝ, E) G) t ρ b b' →
      (∀ x ∈ t, ρ x = d * ν x) → b ≠ 0 → d ≤ 1 := fun d ρ b b' hb hρ hb0 => by
    by_contra hd
    rw [not_le] at hd
    have hmem : d * m ∈ S :=
      ⟨mul_pos (by linarith) hm, ρ, b, b', hb, fun x hx => by rw [hρ x hx, hν x hx, mul_assoc],
        hb0⟩
    nlinarith [hmmax hmem (by nlinarith)]
  have key : ∀ d, d ∈ S → d = m := by
    rintro d ⟨hd, ρ, b, b', hb, hρ, hb0⟩
    have h := eq_one_of_rotation_maximal Bc hB hsym hpos hmax hx₀ ha hν0 ha0 hle hb
      (div_pos hd hm) (fun x hx => by rw [hρ x hx, hν x hx]; field_simp) hb0
    exact (div_eq_one_iff_eq hm.ne').1 h
  rw [key c ⟨hc, μ, p, p', hp, hμ, hp0⟩,
    ← key 1 ⟨one_pos, φ, v, w, hv, fun x _ => (one_mul _).symm, hv0⟩]

include hB hsym hpos habel hmax hx₀ in
/-- A plane of `t` has an orthonormal pair rotated by a linear function positive at a regular
vector. -/
theorem IsRootPlane.exists_orthonormal_pair (hreg : ∀ y, structureForm 𝓘(ℝ, E) G x₀ y = 0 → y ∈ t)
    {P : Submodule ℝ E} (hP : IsRootPlane (structureForm 𝓘(ℝ, E) G) t P) :
    ∃ z w : E, ∃ α : E →L[ℝ] ℝ, P = Submodule.span ℝ {z, w} ∧ Bc z z = 1 ∧ Bc w w = 1 ∧
      Bc z w = 0 ∧ 0 < α x₀ ∧ (∀ x ∈ t, Bc z x = 0 ∧ Bc w x = 0) ∧
      IsRotated (structureForm 𝓘(ℝ, E) G) t (fun x => α x) z w := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP.ne_bot
  set r := (√(Bc u u))⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (hpos u hu0)).ne'
  have hz1 : Bc (r • u) (r • u) = 1 := by
    simp only [map_smul, smul_apply, smul_eq_mul, r]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hpos u hu0).le,
      inv_mul_cancel₀ (hpos u hu0).ne']
  have hz0 : r • u ≠ 0 := smul_ne_zero hr hu0
  obtain ⟨φ, w, -, -, hPs, h1, h2⟩ :=
    hP.exists_rotation Bc hB hsym hpos habel hmax (P.smul_mem r hu) hz0
  have hφ : φ x₀ ≠ 0 := fun h => by
    have h' := h1 x₀ hx₀
    rw [h, zero_smul] at h'
    exact hz0 (Submodule.disjoint_def.1 hP.disjoint _ (P.smul_mem r hu) (hreg _ h'))
  obtain ⟨hzw, hww, hperp⟩ := rotation_pair_orthogonal Bc hB hsym hφ (h1 x₀ hx₀) (h2 x₀ hx₀)
  rw [hz1] at hww
  -- the rotation as a linear function
  let α : E →L[ℝ] ℝ := Bc.flip w ∘L (structureForm 𝓘(ℝ, E) G).flip (r • u)
  have hα : ∀ x ∈ t, α x = φ x := fun x hx => by
    change Bc (structureForm 𝓘(ℝ, E) G x (r • u)) w = φ x
    rw [h1 x hx, map_smul, smul_apply, hww, smul_eq_mul, mul_one]
  have hrot : IsRotated (structureForm 𝓘(ℝ, E) G) t (fun x => α x) (r • u) w :=
    (IsRotated.mk h1 h2).congr hα
  have ht : ∀ x ∈ t, Bc (r • u) x = 0 ∧ Bc w x = 0 := fun x hx => hperp x (habel x₀ hx₀ x hx)
  rcases lt_or_gt_of_ne hφ with hneg | hposφ
  · refine ⟨r • u, -w, -α, ?_, hz1, by simp [hww], by simp only [map_neg, hzw, neg_zero],
      by rw [neg_apply, hα x₀ hx₀]; linarith,
      fun x hx => ⟨(ht x hx).1, by rw [map_neg, neg_apply, (ht x hx).2, neg_zero]⟩,
      hrot.neg fun _ _ => rfl⟩
    rw [hPs, Submodule.span_insert, Submodule.span_insert (s := {-w}),
      ← Set.neg_singleton, Submodule.span_neg]
  · exact ⟨r • u, w, α, hPs, hz1, hww, hzw, by rwa [hα x₀ hx₀], ht, hrot⟩

include hB hsym hpos habel hmax hx₀ in
/-- **The family of planes.** With a regular vector, finitely many orthonormal pairs, each
rotated by a linear function positive at the vector, span the Lie algebra with `t`, and no two
of the functions are proportional on `t`. -/
theorem exists_rootFamily (hreg : ∀ y, structureForm 𝓘(ℝ, E) G x₀ y = 0 → y ∈ t) :
    ∃ (n : ℕ) (z w : Fin n → E) (α : Fin n → E →L[ℝ] ℝ),
      (∀ i, Bc (z i) (z i) = 1 ∧ Bc (w i) (w i) = 1 ∧ Bc (z i) (w i) = 0 ∧ 0 < α i x₀) ∧
      (∀ i, ∀ x ∈ t, Bc (z i) x = 0 ∧ Bc (w i) x = 0) ∧
      (∀ i j, i ≠ j →
        Bc (z i) (z j) = 0 ∧ Bc (z i) (w j) = 0 ∧ Bc (w i) (w j) = 0) ∧
      (∀ i, IsRotated (structureForm 𝓘(ℝ, E) G) t (fun x => α i x) (z i) (w i)) ∧
      t ⊔ Submodule.span ℝ (Set.range z ∪ Set.range w) = ⊤ ∧
      ∀ i j, i ≠ j → ∀ c : ℝ, ∃ x ∈ t, α i x ≠ c * α j x := by
  have : Finite {P : Submodule ℝ E // IsRootPlane (structureForm 𝓘(ℝ, E) G) t P} :=
    (finite_setOf_isRootPlane Bc hB hsym hpos habel hmax).to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {P : Submodule ℝ E // IsRootPlane (structureForm 𝓘(ℝ, E) G) t P}
  choose z w α hspan hzz hww hzw hα ht hrot using fun i : Fin n =>
    IsRootPlane.exists_orthonormal_pair Bc hB hsym hpos habel hmax hx₀ hreg (e.symm i).2
  have horth : ∀ i j, i ≠ j →
      ∀ u ∈ Submodule.span ℝ {z i, w i}, ∀ v ∈ Submodule.span ℝ {z j, w j}, Bc u v = 0 :=
    fun i j hij => by
      rw [← hspan i, ← hspan j]
      exact (IsRootPlane.eq_or_orthogonal Bc hB hsym hpos habel hmax (e.symm i).2
        (e.symm j).2).resolve_left fun h => hij (e.symm.injective (Subtype.ext h))
  have hzmem : ∀ i, z i ∈ Submodule.span ℝ {z i, w i} := fun i =>
    Submodule.subset_span (by simp)
  have hwmem : ∀ i, w i ∈ Submodule.span ℝ {z i, w i} := fun i =>
    Submodule.subset_span (by simp)
  refine ⟨n, z, w, α, fun i => ⟨hzz i, hww i, hzw i, hα i⟩, ht,
    fun i j hij => ⟨horth i j hij _ (hzmem i) _ (hzmem j), horth i j hij _ (hzmem i) _ (hwmem j),
      horth i j hij _ (hwmem i) _ (hwmem j)⟩, hrot, ?_, fun i j hij c => ?_⟩
  · refine sup_eq_top_of_forall_isRootPlane Bc hB hsym hpos habel hmax
      (fun x hx u hu => ?_) fun P hP => ?_
    · refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hu
      · rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · rw [(hrot i).fst x hx]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
        · rw [(hrot i).snd x hx]
          exact neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩)))
      · simp
      · rw [map_add]; exact add_mem ha hb
      · rw [map_smul]; exact Submodule.smul_mem _ c ha
    · refine ⟨z (e ⟨P, hP⟩), ?_, z (e ⟨P, hP⟩),
        Submodule.subset_span (Or.inl ⟨_, rfl⟩), by rw [hzz]; exact one_ne_zero⟩
      have hP' := hspan (e ⟨P, hP⟩)
      rw [Equiv.symm_apply_apply] at hP'
      exact (le_of_eq hP'.symm) (hzmem _)
  · by_contra h
    push Not at h
    have hne : ∀ k, z k ≠ 0 := fun k h0 => by simpa [h0] using hzz k
    have hc : 0 < c := pos_of_mul_pos_left (by rw [← h x₀ hx₀]; exact hα i) (hα j).le
    have hc1 : c = 1 := eq_one_of_rotation_eq_mul Bc hB hsym hpos hmax hx₀ (hrot j) (hα j).ne'
      (hne j) (hrot i) hc h (hne i)
    have hmem := mem_span_pair_of_rotation Bc hB hsym hpos hmax hx₀ (hα j).ne' (hne j)
      (hrot j).fst (hrot j).snd
      (fun x hx => by rw [(hrot i).fst x hx, h x hx, hc1, one_mul])
      (fun x hx => by rw [(hrot i).snd x hx, h x hx, hc1, one_mul])
    exact one_ne_zero ((hzz i).symm.trans (horth i j hij _ (hzmem i) _ hmem))

end Goldman.CompactErgodicity
