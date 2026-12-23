/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistingPower.Exterior.Sanity
import Canon.KTheory.TwistingPower.Power
import Canon.Lemmas.KTheory.UnitalSections

/-!
# Tests for `Canon.KTheory.TwistingPower.Power`

Sections `a i` of a twisting have a section `a₀ ⊗ ⋯ ⊗ a_{k-1}` of its power.  At a fixed point the
`k`-th power of a twisting with the cocycle `c` has the product of the `c (g i) (h i)` as its
cocycle.  For the twisting of order two by the Pauli matrices its restriction to the diagonal is
that of a representation if and only if `k` is even.
-/

noncomputable section

open scoped TensorProduct

namespace KTheory.TwistingPowersSanity

open CompactOperatorBundle ExteriorSanity Twisting

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-! ### Sections -/

section sections

variable (t : Twisting G X)

/-- The frame `q₀ ⊗ ⋯ ⊗ q_{k-1}` of a power. -/
def tensorFrame : (k : ℕ) → (Fin k → t.Frames) → (t.power k).Frames
  | 0, _ => (default, Frame.one)
  | k + 1, q => frameProduct ((t.power k).along (powerHom G (Fin.castSucc (n := k))))
      (t.along (factorHom G (Fin.last k))) (snocMap G X k) (isHomeomorph_snocMap k)
      (tensorFrame k (Fin.init q)) (q (Fin.last k))

/-- The vector `v₀ ⊗ ⋯ ⊗ v_{k-1}` of the fibre of a power. -/
def tensorVector : (k : ℕ) → (Fin k → t.Fibre) → (t.power k).Fibre
  | 0, _ => (1 : ℂ)
  | k + 1, v => tensorVectors _ _ (tensorVector k (Fin.init v)) (v (Fin.last k))

/-- A tensor product of frames lies over the family of their points. -/
theorem proj_tensorFrame (k : ℕ) (q : Fin k → t.Frames) :
    (t.power k).bundle.proj (tensorFrame t k q) = fun i => t.bundle.proj (q i) := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    refine (congrArg (fun x => Fin.snoc (α := fun _ => X) x (t.bundle.proj (q (Fin.last k))))
      (ih (Fin.init q))).trans (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]
    | cast i => rw [Fin.snoc_castSucc]; rfl

/-- **Sections `a i` of a twisting have a tensor product** `a₀ ⊗ ⋯ ⊗ a_{k-1}`, a section of its
power. -/
theorem exists_section_power (k : ℕ) (a : Fin k → t.bundle.sectionAlgebra) :
    ∃ s : (t.power k).bundle.sectionAlgebra, ∀ q v, s.1 (tensorFrame t k q) (tensorVector t k v) =
      tensorVector t k fun i => (a i).1 (q i) (v i) := by
  induction k with
  | zero =>
    exact ⟨⟨1, (trivialTwisting (Fin 0 → G) (Fin 0 → X) ℂ).isSection_one⟩, fun _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨s, hs⟩ := ih (Fin.init a)
    obtain ⟨r, hr⟩ := exists_section ((t.power k).along (powerHom G (Fin.castSucc (n := k))))
      (t.along (factorHom G (Fin.last k))) (snocMap G X k) (isHomeomorph_snocMap k) ⟨s.1, s.2⟩
      ⟨(a (Fin.last k)).1, (a (Fin.last k)).2⟩
    refine ⟨r, fun q v => (hr _ _ _ _).trans ?_⟩
    exact congrArg (fun x => tensorVectors _ _ x _) (hs (Fin.init q) (Fin.init v))

end sections

/-! ### Cocycles -/

/-- Restriction along a homomorphism `φ` pulls cocycles back. -/
theorem hasCocycle_along {G' : Type} [Group G'] [TopologicalSpace G'] {t : Twisting G X}
    {c : G → G → ℂ} (h : HasCocycle t c) (φ : G' →ₜ* G) :
    HasCocycle (t.along φ) fun g h => c (φ g) (φ h) := by
  obtain ⟨p, s, hp, hs⟩ := h
  exact ⟨p, fun g => s (φ g), fun g => hp (φ g), fun g h =>
    (congrArg (fun a => (s a).1) (map_mul φ g h)).trans (hs _ _)⟩

/-- **The class of a power is the sum of those of the factors**: the `k`-th power of a twisting with
the cocycle `c` has the cocycle `c(g₀, h₀) ⋯ c(g_{k-1}, h_{k-1})`. -/
theorem hasCocycle_power {t : Twisting G X} {c : G → G → ℂ} (h : HasCocycle t c) (k : ℕ) :
    HasCocycle (t.power k) fun g h => ∏ i, c (g i) (h i) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasCocycle_untwisted ℂ (G := Fin 0 → G) (X := Fin 0 → X) (x := default)
      fun g => Subsingleton.elim _ _
  | succ k ih =>
    simp only [Fin.prod_univ_castSucc]
    exact (hasCocycle_along ih (powerHom G (Fin.castSucc (n := k)))).exterior
      (hasCocycle_along h (factorHom G (Fin.last k))) _ (isHomeomorph_snocMap k)

/-- **Restricted to the diagonal, the sum of `k` copies of the twisting of order two comes from a
representation if and only if `k` is even.** -/
theorem hasCocycle_diagonal_iff (k : ℕ) :
    HasCocycle ((pauli.power k).along (powerHom V fun _ : Fin k => (0 : Fin 1))) (fun _ _ => 1) ↔
      Even k := by
  obtain ⟨c, hc, hs, hn⟩ := exists_hasCocycle_pauli
  have h := hasCocycle_along (hasCocycle_power hc k) (powerHom V fun _ : Fin k => (0 : Fin 1))
  have hpow : ∀ g h : Fin 1 → V, ∏ i : Fin k, c (powerHom V (fun _ : Fin k => (0 : Fin 1)) g i)
      (powerHom V (fun _ : Fin k => (0 : Fin 1)) h i) = c (g 0) (h 0) ^ k := fun g h =>
    Fin.prod_const k (c (g 0) (h 0))
  simp only [hpow] at h
  constructor
  · intro h'
    have : Subsingleton (Along (powerHom V fun _ : Fin k => (0 : Fin 1)) (Fin k → Point)) :=
      inferInstanceAs (Subsingleton (Fin k → Point))
    have e := h.mul_eq h' (fun _ => (-1, 1)) fun _ => (1, -1)
    have hx : c (1, -1) (-1, 1) ^ k ≠ 0 := pow_ne_zero k fun h0 =>
      zero_ne_one (α := ℂ) (by simpa [h0] using hs (1, -1) (-1, 1))
    rw [mul_one, mul_one, hn, neg_pow, mul_eq_right₀ hx] at e
    exact (neg_one_pow_eq_one_iff_even (by norm_num)).1 e
  · rintro ⟨m, rfl⟩
    simpa [← two_mul, pow_mul, pow_two, hs] using h

end KTheory.TwistingPowersSanity

end
