import Canon.Lemmas.Braid.Stabilisation
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Uniqueness of a Markov invariant with a skein relation

A function on braids with any number of strands that is constant on the classes of Markov
equivalence and satisfies a skein relation `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)`, with `z` not a
zero divisor, is determined by its value at the braid on one strand.

The proof is the induction on the number of strands of the theory of Hecke algebras: modulo the
skein relation every braid on `k + 2` strands is a combination of braids `ι a` and `ι a * s * ι b`,
where `ι` adds a last strand and `s` is the last generator.

## Main statements

* `Braid.BraidGroup.induction_left`: induction on braids by multiplication with generators and
  their inverses on the left.
* `Braid.MarkovEquiv.fst_eq_zero_iff`: the braid on no strand is Markov equivalent to no other
  braid.
* `Braid.eq_zero_of_skein_of_inclSucc`: a function on `B_{k+1}` with the skein relation that
  vanishes on the braids `ι a` and `ι a * s * ι b` vanishes.
* `Braid.eq_zero_of_skein_of_markovEquiv`, `Braid.eq_of_skein_of_markovEquiv`: the uniqueness.
-/

namespace Braid

open BraidGroup

namespace BraidGroup

/-- Induction on braids: a property that holds for the trivial braid and is preserved by
multiplication on the left with the Artin generators and with their inverses holds for all
braids. -/
theorem induction_left {n : ℕ} {C : BraidGroup n → Prop} (b : BraidGroup n) (one : C 1)
    (mul : ∀ (i : Fin (n - 1)) (x : BraidGroup n), C x → C (σ i * x))
    (inv_mul : ∀ (i : Fin (n - 1)) (x : BraidGroup n), C x → C ((σ i)⁻¹ * x)) : C b := by
  have hb : b ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → BraidGroup n)) := by
    rw [closure_range_σ]
    trivial
  induction hb using Subgroup.closure_induction_left with
  | one => exact one
  | mul_left x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact mul i y ih
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨i, rfl⟩ := hx
    exact inv_mul i y ih

/-- The last generator of `B_{k+2}` commutes with the braids on the first `k` strands. -/
theorem commute_σ_last_inclSucc_inclSucc (k : ℕ) (c : BraidGroup k) :
    Commute (σ (n := k + 2) (Fin.last k)) (inclSucc (k + 1) (inclSucc k c)) := by
  have hgen : ∀ i : Fin (k - 1),
      Commute (σ (n := k + 2) (Fin.last k)) (inclSucc (k + 1) (inclSucc k (σ i))) := by
    intro i
    rw [inclSucc_σ, inclSucc_σ]
    exact (σ_comm (by simp only [Fin.val_last]; omega)).symm
  induction c using induction_left with
  | one => simp
  | mul i x ih =>
    rw [map_mul, map_mul]
    exact (hgen i).mul_right ih
  | inv_mul i x ih =>
    rw [map_mul, map_mul, map_inv, map_inv]
    exact (hgen i).inv_right.mul_right ih

end BraidGroup

/-- Markov equivalent braids both have no strand, or both have at least one. -/
theorem MarkovEquiv.fst_eq_zero_iff {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y) :
    x.1 = 0 ↔ y.1 = 0 :=
  Iff.of_eq (MarkovEquiv.eq_of_invariant (fun n _ => n = 0) (fun _ _ _ => rfl)
    (fun n _ => by simp) (fun n _ => by simp) h)

variable {R : Type*} [CommRing R]

/-- The hypotheses of `Braid.eq_zero_of_skein_of_inclSucc` on a function `f` on the braids on
`k + 1` strands: the skein relation with the factor `z`, and vanishing on the braids `ι a` and
`ι a * s * ι b`. -/
private structure SkeinVanishing (z : R) (k : ℕ) (f : BraidGroup (k + 1) → R) : Prop where
  skein : ∀ (x y : BraidGroup (k + 1)) (i : Fin k),
    f (x * σ (n := k + 1) i * y) - f (x * (σ (n := k + 1) i)⁻¹ * y) = z * f (x * y)
  incl : ∀ a : BraidGroup k, f (inclSucc k a) = 0
  mid : ∀ j : Fin k, j.val + 1 = k → ∀ a b : BraidGroup k,
    f (inclSucc k a * σ (n := k + 1) j * inclSucc k b) = 0

/-- If the statement holds on `k + 1` strands, then a function as in the hypotheses on `k + 2`
strands vanishes on the braids `s * ι a * s * ι b`. -/
private theorem SkeinVanishing.last_mul {z : R} {k : ℕ}
    (ih : ∀ f : BraidGroup (k + 1) → R, SkeinVanishing z k f → ∀ x, f x = 0)
    {g : BraidGroup (k + 2) → R} (hg : SkeinVanishing z (k + 1) g) (a b : BraidGroup (k + 1)) :
    g (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a * σ (n := k + 2) (Fin.last k) *
      inclSucc (k + 1) b) = 0 := by
  refine ih (fun a => g (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a *
    σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b)) ⟨?_, ?_, ?_⟩ a
  · intro x y i
    have h := hg.skein (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) x)
      (inclSucc (k + 1) y * σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b) i.castSucc
    simp only [map_mul, map_inv, inclSucc_σ_castSucc, mul_assoc] at h ⊢
    exact h
  · intro c
    have hc := (commute_σ_last_inclSucc_inclSucc k c).eq
    have h := hg.skein (inclSucc (k + 1) (inclSucc k c) * σ (n := k + 2) (Fin.last k))
      (inclSucc (k + 1) b) (Fin.last k)
    have h2 : g (inclSucc (k + 1) (inclSucc k c) * σ (n := k + 2) (Fin.last k) *
        (σ (n := k + 2) (Fin.last k))⁻¹ * inclSucc (k + 1) b) = 0 := by
      rw [mul_inv_cancel_right, ← map_mul]
      exact hg.incl _
    have h3 : g (inclSucc (k + 1) (inclSucc k c) * σ (n := k + 2) (Fin.last k) *
        inclSucc (k + 1) b) = 0 := hg.mid (Fin.last k) rfl _ _
    rw [h2, h3, mul_zero, sub_zero] at h
    show g (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) (inclSucc k c) *
      σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b) = 0
    rw [hc]
    exact h
  · intro j hj c d
    have hc := (commute_σ_last_inclSucc_inclSucc k c).eq
    have hd := (commute_σ_last_inclSucc_inclSucc k d).eq
    have hbr : σ (n := k + 2) (Fin.last k) * σ (n := k + 2) j.castSucc *
        σ (n := k + 2) (Fin.last k) =
        σ (n := k + 2) j.castSucc * σ (n := k + 2) (Fin.last k) * σ (n := k + 2) j.castSucc :=
      (σ_braid (n := k + 2) (i := j.castSucc) (j := Fin.last k) (by simpa using hj)).symm
    have h := hg.mid (Fin.last k) rfl (inclSucc k c * σ (n := k + 1) j)
      (σ (n := k + 1) j * inclSucc k d * b)
    show g (σ (n := k + 2) (Fin.last k) *
      inclSucc (k + 1) (inclSucc k c * σ (n := k + 1) j * inclSucc k d) *
      σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b) = 0
    rw [← h]
    congr 1
    simp only [map_mul, inclSucc_σ_castSucc]
    calc σ (n := k + 2) (Fin.last k) * (inclSucc (k + 1) (inclSucc k c) *
          σ (n := k + 2) j.castSucc * inclSucc (k + 1) (inclSucc k d)) *
          σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b
        = σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) (inclSucc k c) *
          σ (n := k + 2) j.castSucc * (inclSucc (k + 1) (inclSucc k d) *
          σ (n := k + 2) (Fin.last k)) * inclSucc (k + 1) b := by simp only [mul_assoc]
      _ = inclSucc (k + 1) (inclSucc k c) * σ (n := k + 2) (Fin.last k) *
          σ (n := k + 2) j.castSucc * (σ (n := k + 2) (Fin.last k) *
          inclSucc (k + 1) (inclSucc k d)) * inclSucc (k + 1) b := by rw [hc, ← hd]
      _ = inclSucc (k + 1) (inclSucc k c) * (σ (n := k + 2) (Fin.last k) *
          σ (n := k + 2) j.castSucc * σ (n := k + 2) (Fin.last k)) *
          inclSucc (k + 1) (inclSucc k d) * inclSucc (k + 1) b := by simp only [mul_assoc]
      _ = inclSucc (k + 1) (inclSucc k c) * σ (n := k + 2) j.castSucc *
          σ (n := k + 2) (Fin.last k) * (σ (n := k + 2) j.castSucc *
          inclSucc (k + 1) (inclSucc k d) * inclSucc (k + 1) b) := by
        rw [hbr]
        simp only [mul_assoc]

/-- The hypotheses are inherited by the left translates of a function by the generators and by
their inverses, once the function is known to vanish on the braids `s * ι a * s * ι b`. -/
private theorem SkeinVanishing.translate {z : R} {k : ℕ} {g : BraidGroup (k + 2) → R}
    (hg : SkeinVanishing z (k + 1) g)
    (hlast : ∀ a b : BraidGroup (k + 1), g (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a *
      σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b) = 0) (i : Fin (k + 1)) :
    SkeinVanishing z (k + 1) (fun y => g (σ (n := k + 2) i * y)) ∧
      SkeinVanishing z (k + 1) (fun y => g ((σ (n := k + 2) i)⁻¹ * y)) := by
  have hs : ∀ a : BraidGroup (k + 1),
      g (σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) a) = 0 := by
    intro a
    have h := hg.mid (Fin.last k) rfl 1 a
    rwa [map_one, one_mul] at h
  have hss : ∀ a b : BraidGroup (k + 1), g (σ (n := k + 2) (Fin.last k) *
      (inclSucc (k + 1) a * σ (n := k + 2) (Fin.last k) * inclSucc (k + 1) b)) = 0 := by
    intro a b
    have h := hlast a b
    simpa only [mul_assoc] using h
  have hj : ∀ j : Fin (k + 1), j.val + 1 = k + 1 → j = Fin.last k := fun j hj =>
    Fin.ext (by simpa using hj)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x y i'
    have h := hg.skein (σ (n := k + 2) i * x) y i'
    simpa only [mul_assoc] using h
  · intro a
    show g (σ (n := k + 2) i * inclSucc (k + 1) a) = 0
    rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · rw [← inclSucc_σ_castSucc, ← map_mul]
      exact hg.incl _
    · exact hs a
  · intro j hj' a b
    obtain rfl := hj j hj'
    show g (σ (n := k + 2) i * (inclSucc (k + 1) a * σ (n := k + 2) (Fin.last k) *
      inclSucc (k + 1) b)) = 0
    rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · have h := hg.mid (Fin.last k) rfl (σ (n := k + 1) i' * a) b
      rw [map_mul, inclSucc_σ_castSucc] at h
      simpa only [mul_assoc] using h
    · exact hss a b
  · intro x y i'
    have h := hg.skein ((σ (n := k + 2) i)⁻¹ * x) y i'
    simpa only [mul_assoc] using h
  · intro a
    show g ((σ (n := k + 2) i)⁻¹ * inclSucc (k + 1) a) = 0
    rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · rw [← inclSucc_σ_castSucc, ← map_inv, ← map_mul]
      exact hg.incl _
    · have h := hg.skein 1 (inclSucc (k + 1) a) (Fin.last k)
      rw [one_mul, one_mul, one_mul, hs, hg.incl, mul_zero, zero_sub, neg_eq_zero] at h
      exact h
  · intro j hj' a b
    obtain rfl := hj j hj'
    show g ((σ (n := k + 2) i)⁻¹ * (inclSucc (k + 1) a * σ (n := k + 2) (Fin.last k) *
      inclSucc (k + 1) b)) = 0
    rcases i.eq_castSucc_or_eq_last with ⟨i', rfl⟩ | rfl
    · have h := hg.mid (Fin.last k) rfl ((σ (n := k + 1) i')⁻¹ * a) b
      rw [map_mul, map_inv, inclSucc_σ_castSucc] at h
      simpa only [mul_assoc] using h
    · have h := hg.skein 1 (inclSucc (k + 1) a * σ (n := k + 2) (Fin.last k) *
        inclSucc (k + 1) b) (Fin.last k)
      rw [one_mul, one_mul, one_mul, hss, hg.mid (Fin.last k) rfl, mul_zero, zero_sub,
        neg_eq_zero] at h
      exact h

/-- A function with the hypotheses vanishes everywhere. -/
private theorem SkeinVanishing.eq_zero {z : R} :
    ∀ (k : ℕ) (f : BraidGroup (k + 1) → R), SkeinVanishing z k f → ∀ x, f x = 0
  | 0, f, hf, x => by
    have := subsingleton_of_le_one (n := 1) le_rfl
    rw [Subsingleton.elim x (inclSucc 0 1)]
    exact hf.incl 1
  | k + 1, f, hf, x => by
    have key : ∀ (x : BraidGroup (k + 2)) (g : BraidGroup (k + 2) → R),
        SkeinVanishing z (k + 1) g → g x = 0 := by
      intro x
      induction x using induction_left with
      | one =>
        intro g hg
        have h := hg.incl 1
        rwa [map_one] at h
      | mul i x ihx =>
        intro g hg
        exact ihx _ (hg.translate (hg.last_mul (SkeinVanishing.eq_zero k)) i).1
      | inv_mul i x ihx =>
        intro g hg
        exact ihx _ (hg.translate (hg.last_mul (SkeinVanishing.eq_zero k)) i).2
    exact key x f hf

/-- A function `f` on the braids on `k + 1` strands that satisfies the skein relation
`f(x σᵢ y) - f(x σᵢ⁻¹ y) = z f(x y)` and vanishes on the braids `ι a` and `ι a * s * ι b`, where
`ι` is the inclusion of the braids on `k` strands and `s` is the last generator, vanishes
everywhere: modulo the skein relation, these braids span. -/
theorem eq_zero_of_skein_of_inclSucc {z : R} (k : ℕ) (f : BraidGroup (k + 1) → R)
    (hS : ∀ (x y : BraidGroup (k + 1)) (i : Fin k),
      f (x * σ (n := k + 1) i * y) - f (x * (σ (n := k + 1) i)⁻¹ * y) = z * f (x * y))
    (hV : ∀ a : BraidGroup k, f (inclSucc k a) = 0)
    (hW : ∀ j : Fin k, j.val + 1 = k → ∀ a b : BraidGroup k,
      f (inclSucc k a * σ (n := k + 1) j * inclSucc k b) = 0)
    (x : BraidGroup (k + 1)) : f x = 0 :=
  SkeinVanishing.eq_zero k f ⟨hS, hV, hW⟩ x

/-- A function on braids with any number of strands that is constant on the classes of Markov
equivalence, satisfies the skein relation `D(α σᵢ γ) - D(α σᵢ⁻¹ γ) = z D(α γ)` with `z` not a
zero divisor, and vanishes at the braid on one strand, vanishes at every braid on at least one
strand. -/
theorem eq_zero_of_skein_of_markovEquiv [NoZeroDivisors R] {z : R} (hz : z ≠ 0)
    {D : (Σ n, BraidGroup n) → R} (hM : ∀ x y, MarkovEquiv x y → D x = D y)
    (hS : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      D ⟨n, α * σ i * γ⟩ - D ⟨n, α * (σ i)⁻¹ * γ⟩ = z * D ⟨n, α * γ⟩)
    (h1 : D ⟨1, 1⟩ = 0) (n : ℕ) (β : BraidGroup (n + 1)) : D ⟨n + 1, β⟩ = 0 := by
  induction n with
  | zero =>
    have := subsingleton_of_le_one (n := 1) le_rfl
    rw [Subsingleton.elim β 1]
    exact h1
  | succ n ih =>
    refine eq_zero_of_skein_of_inclSucc (z := z) (n + 1) (fun x => D ⟨n + 2, x⟩)
      (fun x y i => hS (n + 2) x y i) ?_ ?_ β
    · intro a
      have h := hS (n + 2) (inclSucc (n + 1) a) 1 (Fin.last n)
      rw [mul_one, mul_one, mul_one, ← hM _ _ (MarkovEquiv.stab a),
        ← hM _ _ (MarkovEquiv.stab_inv a), sub_self] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hz
    · intro j hj a b
      obtain rfl : j = Fin.last n := Fin.ext (by simpa using hj)
      have h2 : D ⟨n + 2, inclSucc (n + 1) a * σ (n := n + 2) (Fin.last n) * inclSucc (n + 1) b⟩ =
          D ⟨n + 2, inclSucc (n + 1) (b * a) * σ (n := n + 2) (Fin.last n)⟩ := by
        rw [map_mul, mul_assoc (inclSucc (n + 1) b)]
        exact hM _ _ (MarkovEquiv.of_move (MarkovMove.mul_comm _ _))
      show D ⟨n + 2, inclSucc (n + 1) a * σ (n := n + 2) (Fin.last n) * inclSucc (n + 1) b⟩ = 0
      rw [h2, ← hM _ _ (MarkovEquiv.stab (b * a))]
      exact ih (b * a)

/-- **Uniqueness of a Markov invariant with a skein relation.**  Two functions on braids with
any number of strands that are constant on the classes of Markov equivalence, satisfy the skein
relation `F(α σᵢ γ) - F(α σᵢ⁻¹ γ) = z F(α γ)` with the same `z`, not a zero divisor, and agree at
the braid on one strand, agree at every braid on at least one strand. -/
theorem eq_of_skein_of_markovEquiv [NoZeroDivisors R] {z : R} (hz : z ≠ 0)
    {F G : (Σ n, BraidGroup n) → R} (hFM : ∀ x y, MarkovEquiv x y → F x = F y)
    (hGM : ∀ x y, MarkovEquiv x y → G x = G y)
    (hFS : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      F ⟨n, α * σ i * γ⟩ - F ⟨n, α * (σ i)⁻¹ * γ⟩ = z * F ⟨n, α * γ⟩)
    (hGS : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
      G ⟨n, α * σ i * γ⟩ - G ⟨n, α * (σ i)⁻¹ * γ⟩ = z * G ⟨n, α * γ⟩)
    (h1 : F ⟨1, 1⟩ = G ⟨1, 1⟩) (n : ℕ) (β : BraidGroup (n + 1)) :
    F ⟨n + 1, β⟩ = G ⟨n + 1, β⟩ := by
  have h := eq_zero_of_skein_of_markovEquiv hz (D := fun x => F x - G x)
    (fun x y hxy => by rw [hFM x y hxy, hGM x y hxy])
    (fun n α γ i => by rw [mul_sub, ← hFS n α γ i, ← hGS n α γ i, sub_sub_sub_comm])
    (sub_eq_zero.mpr h1) n β
  exact sub_eq_zero.mp h

end Braid
