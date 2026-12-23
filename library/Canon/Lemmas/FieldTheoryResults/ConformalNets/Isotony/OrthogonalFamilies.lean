/-
Irreducible finite nets by orthogonal central families.
-/
import Canon.Lemmas.ConformalNet.FiniteSummands
import Canon.Lemmas.VonNeumann.FactorTypes

/-!
# Irreducible finite nets by orthogonal central families

## Main results

* `ConformalNet.Net.IsFinite.isIrreducible_of_orthogonal`: a finite net is irreducible if of any two
  orthogonal central families one is zero.
-/

open VonNeumannAlgebra

namespace ConformalNet.Net

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {A : Net}

/-- **A finite net is irreducible if of any two orthogonal central families one is zero.** -/
theorem IsFinite.isIrreducible_of_orthogonal (hf : A.IsFinite)
    (h : ∀ p q : CentralFamily A, (∀ I, p.proj I * q.proj I = 0) →
      (∀ I, p.proj I = 0) ∨ ∀ I, q.proj I = 0) : A.IsIrreducible := by
  obtain ⟨n, p, hp, ho, hone⟩ := hf.exists_centralFamily
  by_cases h₀ : ∃ i, ¬ ∀ I, (p i).proj I = 0
  · obtain ⟨i, hi⟩ := h₀
    have h₁ : ∀ I, (p i).proj I = 1 := fun I => (Finset.sum_eq_single i (fun j _ hj =>
      (h (p i) (p j) (ho i j hj.symm)).resolve_left hi I) fun hj =>
        (hj (Finset.mem_univ i)).elim).symm.trans (hone I)
    refine isIrreducible_of_bijective (fun I => (p i).projection I)
      (fun I => ⟨fun x y hxy => ?_, (p i).projection_surjective I⟩) (hp i).2
    have h₂ := ((p i).extend_projection x).symm.trans
      ((congrArg ((p i).extend I) hxy).trans ((p i).extend_projection y))
    rwa [h₁, mul_one, mul_one] at h₂
  · push Not at h₀
    refine fun I => isFactor_iff_isFactorB.2 fun z hz _ => ⟨0, congrArg Subtype.val
      (show (⟨z, hz⟩ : (A.alg I).Elements) = (0 : ℂ) • 1 from ?_)⟩
    rw [zero_smul, ← mul_one (⟨z, hz⟩ : (A.alg I).Elements), ← hone I,
      Finset.sum_eq_zero fun i _ => h₀ i I, mul_zero]

end ConformalNet.Net
