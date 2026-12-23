import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Abel

/-!
# Localised modules on a cover by two elements

For coprime elements `a` and `b` of a ring, a module is the fibre product of its localisations at
`a` and at `b` over that at `a * b`, and the difference of the two maps to the latter is
surjective.

## Main results

* `IsLocalizedModule.comp_powers`: localising twice.
* `IsLocalizedModule.existsUnique_of_isCoprime`: the fibre product.
* `IsLocalizedModule.exists_sub_eq_of_isCoprime`: the surjectivity.
-/

namespace IsLocalizedModule

variable {R M N N' P : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup P] [Module R M] [Module R N] [Module R N'] [Module R P] {a b : R}

/-- The element at which a module is localised acts bijectively. -/
theorem bijective_smul_pow (f : M →ₗ[R] N) [IsLocalizedModule (.powers a) f] (n : ℕ) :
    Function.Bijective (a ^ n • · : N → N) :=
  (Module.End.isUnit_iff _).1 (map_units (S := .powers a) f ⟨a ^ n, n, rfl⟩)

/-- A localisation at `b` of a localisation at `a` is one at `a * b`. -/
theorem comp_powers (f : M →ₗ[R] N) (g : N →ₗ[R] P) [IsLocalizedModule (.powers a) f]
    [IsLocalizedModule (.powers b) g] : IsLocalizedModule (.powers (a * b)) (g ∘ₗ f) where
  map_units := by
    rintro ⟨_, n, rfl⟩
    refine (Module.End.isUnit_iff _).2 ?_
    have ha : Function.Bijective (a ^ n • · : P → P) := by
      refine ⟨fun y y' h => ?_, fun y => ?_⟩
      · rw [← sub_eq_zero] at h ⊢
        simp only [← smul_sub] at h
        obtain ⟨⟨x, _, m, rfl⟩, hx⟩ := surj (.powers b) g (y - y')
        replace hx : b ^ m • (y - y') = g x := hx
        have h₁ : g (a ^ n • x) = g 0 := by
          rw [map_smul, ← hx, smul_comm, h, smul_zero, map_zero]
        obtain ⟨⟨_, l, rfl⟩, hl⟩ := exists_of_eq (S := .powers b) h₁
        replace hl : b ^ l • a ^ n • x = b ^ l • (0 : N) := hl
        rw [smul_zero, smul_comm] at hl
        have h₂ : b ^ l • x = 0 :=
          (bijective_smul_pow (a := a) f n).1 (show a ^ n • b ^ l • x = a ^ n • 0 by rw [hl, smul_zero])
        refine (bijective_smul_pow (a := b) g m).1 ((bijective_smul_pow (a := b) g l).1 ?_)
        show b ^ l • b ^ m • (y - y') = b ^ l • b ^ m • 0
        rw [hx, ← map_smul, h₂, map_zero, smul_zero, smul_zero]
      · obtain ⟨⟨x, _, m, rfl⟩, hx⟩ := surj (.powers b) g y
        replace hx : b ^ m • y = g x := hx
        obtain ⟨x', hx'⟩ := (bijective_smul_pow (a := a) f n).2 x
        obtain ⟨z, hz⟩ := (bijective_smul_pow (a := b) g m).2 (g x')
        refine ⟨z, (bijective_smul_pow (a := b) g m).1 ?_⟩
        show b ^ m • a ^ n • z = b ^ m • y
        rw [smul_comm, hx, show b ^ m • z = g x' from hz, ← map_smul,
          show a ^ n • x' = x from hx']
    have hb := bijective_smul_pow (a := b) g n
    have e : (fun y : P => (a * b) ^ n • y) = (a ^ n • ·) ∘ (b ^ n • ·) := by
      funext y
      rw [mul_pow, mul_smul]
      rfl
    exact (show Function.Bijective fun y : P => (a * b) ^ n • y from e ▸ ha.comp hb)
  surj y := by
    obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := surj (.powers b) g y
    obtain ⟨⟨z, _, m, rfl⟩, hz⟩ := surj (.powers a) f x
    replace hx : b ^ n • y = g x := hx
    replace hz : a ^ m • x = f z := hz
    refine ⟨⟨(a ^ n * b ^ m) • z, _, n + m, rfl⟩, ?_⟩
    show (a * b) ^ (n + m) • y = g (f ((a ^ n * b ^ m) • z))
    rw [map_smul, map_smul, ← hz, map_smul, ← hx, smul_smul, smul_smul]
    congr 1
    ring
  exists_of_eq {x₁ x₂} h := by
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := exists_of_eq (S := .powers b) (f := g) h
    replace hn : b ^ n • f x₁ = b ^ n • f x₂ := hn
    rw [← map_smul, ← map_smul] at hn
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := exists_of_eq (S := .powers a) hn
    replace hm : a ^ m • b ^ n • x₁ = a ^ m • b ^ n • x₂ := hm
    refine ⟨⟨(a * b) ^ (n + m), n + m, rfl⟩, ?_⟩
    have e : (a * b) ^ (n + m) = (a ^ n * b ^ m) * (a ^ m * b ^ n) := by ring
    show (a * b) ^ (n + m) • x₁ = (a * b) ^ (n + m) • x₂
    rw [e, mul_smul (a ^ n * b ^ m), mul_smul (a ^ n * b ^ m), mul_smul (a ^ m),
      mul_smul (a ^ m), hm]

variable (fa : M →ₗ[R] N) (fb : M →ₗ[R] N') (hab : IsCoprime a b)
  [IsLocalizedModule (.powers a) fa] [IsLocalizedModule (.powers b) fb]

include hab in
/-- An element is known from its images in the localisations at `a` and at `b`. -/
theorem eq_of_isCoprime {z z' : M} (ha : fa z = fa z') (hb : fb z = fb z') : z = z' := by
  obtain ⟨⟨_, p, rfl⟩, hp⟩ := exists_of_eq (S := .powers a) ha
  obtain ⟨⟨_, q, rfl⟩, hq⟩ := exists_of_eq (S := .powers b) hb
  replace hp : a ^ p • z = a ^ p • z' := hp
  replace hq : b ^ q • z = b ^ q • z' := hq
  obtain ⟨c, d, hcd⟩ := hab.pow (m := p) (n := q)
  rw [← one_smul R z, ← one_smul R z', ← hcd, add_smul, add_smul, mul_smul, mul_smul, mul_smul,
    mul_smul, hp, hq]

variable (u : N →ₗ[R] P) (v : N' →ₗ[R] P) (hcomm : u ∘ₗ fa = v ∘ₗ fb)
  [IsLocalizedModule (.powers (a * b)) (u ∘ₗ fa)]

include hcomm hab

/-- Every element of the localisation at `a * b` is a difference of images from those at `a` and
at `b`. -/
theorem exists_sub_eq_of_isCoprime (e : P) : ∃ x y, u x - v y = e := by
  obtain ⟨⟨z, _, n, rfl⟩, hz⟩ := surj (.powers (a * b)) (u ∘ₗ fa) e
  replace hz : (a * b) ^ n • e = u (fa z) := hz
  obtain ⟨c, d, hcd⟩ := hab.pow (m := n) (n := n)
  obtain ⟨x, hx⟩ := (bijective_smul_pow (a := a) fa n).2 (fa (d • z))
  obtain ⟨y, hy⟩ := (bijective_smul_pow (a := b) fb n).2 (-fb (c • z))
  refine ⟨x, y, (bijective_smul_pow (a := a * b) (u ∘ₗ fa) n).1 ?_⟩
  show (a * b) ^ n • (u x - v y) = (a * b) ^ n • e
  have e₁ : (a * b) ^ n • u x = b ^ n • d • u (fa z) := by
    rw [mul_pow, mul_comm, mul_smul, ← map_smul u (a ^ n),
      show a ^ n • x = fa (d • z) from hx, map_smul, map_smul]
  have e₂ : (a * b) ^ n • v y = -(a ^ n • c • u (fa z)) := by
    rw [mul_pow, mul_smul, ← map_smul v (b ^ n), show b ^ n • y = -fb (c • z) from hy, map_neg,
      smul_neg, map_smul, map_smul, show v (fb z) = u (fa z) from (LinearMap.congr_fun hcomm z).symm]
  rw [smul_sub, e₁, e₂, sub_neg_eq_add, hz, smul_smul, smul_smul, ← add_smul, mul_comm (b ^ n),
    mul_comm (a ^ n), add_comm, hcd, one_smul]

/-- A module is the fibre product of its localisations at `a` and at `b` over that at `a * b`. -/
theorem existsUnique_of_isCoprime {x : N} {y : N'} (h : u x = v y) :
    ∃! z, fa z = x ∧ fb z = y := by
  obtain ⟨⟨z₁, _, n, rfl⟩, h₁⟩ := surj (.powers a) fa x
  obtain ⟨⟨z₂, _, m, rfl⟩, h₂⟩ := surj (.powers b) fb y
  replace h₁ : a ^ n • x = fa z₁ := h₁
  replace h₂ : b ^ m • y = fb z₂ := h₂
  have h₀ : (u ∘ₗ fa) (b ^ m • z₁) = (u ∘ₗ fa) (a ^ n • z₂) := by
    rw [map_smul, map_smul, LinearMap.comp_apply, ← h₁, LinearMap.congr_fun hcomm z₂,
      LinearMap.comp_apply, ← h₂, map_smul, map_smul, h, smul_comm]
  obtain ⟨⟨_, l, rfl⟩, hl⟩ := exists_of_eq (S := .powers (a * b)) h₀
  replace hl : (a * b) ^ l • b ^ m • z₁ = (a * b) ^ l • a ^ n • z₂ := hl
  obtain ⟨c, d, hcd⟩ := hab.pow (m := n + l) (n := m + l)
  suffices h' : fa ((c * a ^ l) • z₁ + (d * b ^ l) • z₂) = x ∧
      fb ((c * a ^ l) • z₁ + (d * b ^ l) • z₂) = y from
    ⟨_, h', fun z hz => eq_of_isCoprime fa fb hab (hz.1.trans h'.1.symm) (hz.2.trans h'.2.symm)⟩
  refine ⟨?_, ?_⟩
  · refine (bijective_smul_pow (a := a) fa (n + l)).1 ?_
    show a ^ (n + l) • fa _ = a ^ (n + l) • x
    rw [← map_smul, smul_add, smul_smul, smul_smul,
      show a ^ (n + l) * (d * b ^ l) = d * ((a * b) ^ l * a ^ n) by ring,
      mul_smul d, mul_smul _ (a ^ n), ← hl, smul_smul, smul_smul, ← add_smul,
      show a ^ (n + l) * (c * a ^ l) + d * (a * b) ^ l * b ^ m =
        a ^ l * (c * a ^ (n + l) + d * b ^ (m + l)) by ring, hcd, mul_one, map_smul, ← h₁,
      smul_smul, ← pow_add, add_comm]
  · refine (bijective_smul_pow (a := b) fb (m + l)).1 ?_
    show b ^ (m + l) • fb _ = b ^ (m + l) • y
    rw [← map_smul, smul_add, smul_smul, smul_smul,
      show b ^ (m + l) * (c * a ^ l) = c * ((a * b) ^ l * b ^ m) by ring,
      mul_smul c, mul_smul _ (b ^ m), hl, smul_smul, smul_smul, ← add_smul,
      show c * (a * b) ^ l * a ^ n + b ^ (m + l) * (d * b ^ l) =
        b ^ l * (c * a ^ (n + l) + d * b ^ (m + l)) by ring, hcd, mul_one, map_smul, ← h₂,
      smul_smul, ← pow_add, add_comm]

end IsLocalizedModule
