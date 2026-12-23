/-
Lemmas only: signed broken pairs of orbits and products of signed counts of classes.
-/
import Canon.HeegaardFloer.Holomorphic.Orientation
import Canon.Lemmas.FloerAnalysis.MINUS.SquareZero
import Mathlib.Algebra.BigOperators.Finprod

/-!
# From pairs of orbits to pairs of classes

Where the broken pairs of orbits over a class are finite in number and their signed products
cancel, so do the products of the signed counts of the pairs of classes over it.

## Main results

* `FarFloer.Signs.finsum_classPairs_eq_zero`: the cancellation for classes.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FarFloer.Signs

/-- Products of sums vanish in total when the products of their terms do. -/
theorem finsum_mul_finsum_eq_zero {ι : Type*} {F G : ι → Type*} [Finite (Σ t, F t × G t)]
    (f : ∀ t, F t → ℤ) (g : ∀ t, G t → ℤ)
    (h : ∑ᶠ p : Σ t, F t × G t, f p.1 p.2.1 * g p.1 p.2.2 = 0) :
    ∑ᶠ t, (∑ᶠ a, f t a) * ∑ᶠ b, g t b = 0 := by
  classical
  have := Fintype.ofFinite (Σ t, F t × G t)
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise_of_maps_to
    (t := Finset.univ.image fun p : Σ t, F t × G t => p.1)
    fun p hp => Finset.mem_image_of_mem _ hp] at h
  rw [finsum_eq_sum_of_support_subset _
    (s := Finset.univ.image fun p : Σ t, F t × G t => p.1) fun t ht => ?_]
  · rw [← h]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨⟨t, a₀, b₀⟩, -, rfl⟩ := Finset.mem_image.1 ht
    have : Finite (F t × G t) :=
      Finite.of_injective _ (sigma_mk_injective (β := fun t => F t × G t))
    have : Finite (F t) := Finite.of_injective (fun a => (a, b₀)) fun _ _ e => congrArg Prod.fst e
    have : Finite (G t) := Finite.of_injective (fun b => (a₀, b)) fun _ _ e => congrArg Prod.snd e
    have := Fintype.ofFinite (F t)
    have := Fintype.ofFinite (G t)
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun p _ => (⟨t, p⟩ : Σ t, F t × G t))
      (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
      (fun p _ p' _ hp => eq_of_heq (Sigma.mk.inj_iff.1 hp).2) (fun b hb => ?_) fun p _ => rfl
    obtain ⟨t', p⟩ := b
    obtain rfl : t' = t := (Finset.mem_filter.1 hb).2
    exact ⟨p, Finset.mem_univ _, rfl⟩
  · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 (Function.mem_support.1 ht)
    obtain ⟨a⟩ : Nonempty (F t) := by
      by_contra hne
      exact h₁ (have := not_nonempty_iff.1 hne; finsum_of_isEmpty _)
    obtain ⟨b⟩ : Nonempty (G t) := by
      by_contra hne
      exact h₂ (have := not_nonempty_iff.1 hne; finsum_of_isEmpty _)
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨t, a, b⟩, Finset.mem_univ _, rfl⟩)

variable {D : PointedDiagram}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}

/-- **Cancelling pairs of orbits give cancelling pairs of classes.** -/
theorem finsum_classPairs_eq_zero
    (o : CoherentOrientation 𝒥 (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x z : D.Generator}
    {χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1}
    (hfin : Finite (MinusDifferential.BrokenPair D J χ))
    (h : ∑ᶠ b : MinusDifferential.BrokenPair D J χ,
      o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0) :
    ∑ᶠ t : {t : Σ y : D.Generator,
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
          WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1 //
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) t.2.1 1 ∧
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) t.2.2 1 ∧
          juxtapose t.2.1 t.2.2 = χ},
      (∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 t.1.1.1 t.1.2.1,
          o.diskSign (x := x) (y := t.1.1) J t.1.2.1 O) *
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) t.1.1.1 z.1 t.1.2.2,
          o.diskSign (x := t.1.1) (y := z) J t.1.2.2 O = 0 := by
  simp only [← finsum_set_coe_eq_finsum_mem]
  let e : (Σ t : {t : Σ y : D.Generator,
      WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ×
        WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1 //
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) t.2.1 1 ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) t.2.2 1 ∧ juxtapose t.2.1 t.2.2 = χ},
      ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 t.1.1.1 t.1.2.1) ×
        ↥(unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) t.1.1.1 z.1 t.1.2.2)) ≃ MinusDifferential.BrokenPair D J χ :=
    { toFun := fun p => ⟨p.1.1.1, ⟨p.1.1.2.1, p.1.2.1⟩, ⟨p.1.1.2.2, p.1.2.2⟩, p.2⟩
      invFun := fun b => ⟨⟨⟨b.1, b.2.1.1, b.2.2.1.1⟩, b.2.1.2, b.2.2.1.2⟩, b.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have := Finite.of_equiv _ e.symm
  rw [← finsum_comp_equiv e] at h
  exact finsum_mul_finsum_eq_zero _ _ h

end FarFloer.Signs

end
