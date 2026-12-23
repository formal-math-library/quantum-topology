/-
Tests for the multidegree of the dual graded state space.
-/
import Canon.CategoryTheory.Monoidal.Graded.StateSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# The multidegree of the dual graded state space

In the source a class `φ` of degree zero with values in `ℂ/2ℤ` twists the cylinder over a surface,
and the twisted cylinder over the sphere of index `m` is a multiple of the identity. This fixes the
last entry of a multidegree on a surface that ends in that sphere, and so the degree in which the
vectors of a given multidegree lie.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.DualMultidegree

open TQFT

/-- The pairing of a cohomology class with a multidegree can be computed from any complex
representatives of the values of the class. -/
theorem multidegreePairing_coe {n : ℕ} (r : ℕ) [hr : r.AtLeastTwo] (a : Fin n → ℂ) (k : Fin n → ℤ) :
    multidegreePairing r (fun i => (a i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) k =
      Complex.exp (-2 * ((if Even r then r / 2 else r : ℕ) : ℂ) * (∑ i, a i * k i) *
        Real.pi * Complex.I / r) := by
  have hr0 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := hr.prop; omega)
  have h (i : Fin n) : ∃ j : ℤ,
      ((a i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)).out : ℂ) = a i + j * 2 := by
    have h' : (((a i : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)).out : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = a i := Quotient.out_eq' _
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h'.symm)
    exact ⟨j, by rw [zsmul_eq_mul] at hj; rw [hj]; ring⟩
  choose j hj using h
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * ((if Even r then r / 2 else r : ℕ) : ℂ) = t * r := by
    by_cases he : Even r
    · obtain ⟨s, rfl⟩ := he
      refine ⟨1, ?_⟩
      rw [if_pos ⟨s, rfl⟩, show (s + s) / 2 = s by omega]
      push_cast
      ring
    · exact ⟨2, by rw [if_neg he]; push_cast; ring⟩
  rw [multidegreePairing, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-(t * ∑ i, j i * k i), ?_⟩
  generalize ((if Even r then r / 2 else r : ℕ) : ℂ) = R at ht ⊢
  have hs : ∑ i, (j i : ℂ) * 2 * k i = 2 * ∑ i, (j i : ℂ) * k i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hj, add_mul, Finset.sum_add_distrib, hs]
  push_cast
  field_simp
  linear_combination (-∑ i, (j i : ℂ) * k i) * ht

/-- At the class that is imaginary in the place `i` and zero elsewhere the pairing is a real
exponential in the entry `i` of the multidegree. -/
theorem exists_multidegreePairing_eq_exp {n : ℕ} (r : ℕ) [hr : r.AtLeastTwo] (i : Fin n) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ k : Fin n → ℤ, multidegreePairing r (fun j =>
      ((Pi.single i Complex.I : Fin n → ℂ) j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) k =
        (Real.exp (c * k i) : ℝ) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by have := hr.prop; omega)
  have hR : 0 < (if Even r then r / 2 else r : ℕ) := by
    have := hr.prop
    split_ifs <;> omega
  refine ⟨2 * (if Even r then r / 2 else r : ℕ) * Real.pi / r, by positivity, fun k => ?_⟩
  rw [multidegreePairing_coe, Finset.sum_eq_single i
    (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul])
    (fun hi => absurd (Finset.mem_univ i) hi), Pi.single_eq_same, Complex.ofReal_exp]
  congr 1
  generalize (if Even r then r / 2 else r : ℕ) = R
  push_cast
  linear_combination (-2 * (R : ℂ) * k i * Real.pi / r) * Complex.I_mul_I

/-- Different multidegrees have different eigenvalues for some class. -/
theorem multidegreePairing_injective {n : ℕ} (r : ℕ) [r.AtLeastTwo] {k l : Fin n → ℤ}
    (h : ∀ φ, multidegreePairing r φ k = multidegreePairing r φ l) : k = l := by
  funext i
  obtain ⟨c, hc, he⟩ := exists_multidegreePairing_eq_exp r i
  have h1 := h fun j => ((Pi.single i Complex.I : Fin n → ℂ) j : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
  rw [he, he, Complex.ofReal_inj, Real.exp_eq_exp] at h1
  exact Int.cast_injective (mul_left_cancel₀ hc h1)

universe u w v

/-- **The last entry of a multidegree.** Suppose that the classes supported on the last component
act as on the sphere of index `m`, where the cylinder twisted by `β` is the multiple of the
identity that belongs to `m`. Then the multidegree for `V'` of a non-zero vector ends in `-m`. -/
theorem last_eq_neg_of_mem_dualCylinderEigenspace {W : Type v} [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (r : ℕ) [r.AtLeastTwo]
    (ρ : (Fin (n + 1) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) → Module.End ℂ W) (m : ℤ)
    (hρ : ∀ β : ℂ, ρ (fun j => ((Pi.single (Fin.last n) β : Fin (n + 1) → ℂ) j :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
      multidegreePairing r (fun j => ((Pi.single (Fin.last n) β : Fin (n + 1) → ℂ) j :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ => m) • LinearMap.id)
    (k : Fin (n + 1) → ℤ) {x : W} (hx : x ∈ dualCylinderEigenspace r ρ k) (h0 : x ≠ 0) :
    k (Fin.last n) = -m := by
  obtain ⟨c, hc, he⟩ := exists_multidegreePairing_eq_exp r (Fin.last n)
  have h1 := Module.End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hx
    fun j => ((Pi.single (Fin.last n) Complex.I : Fin (n + 1) → ℂ) j :
      ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)))
  rw [hρ, he, he, LinearMap.smul_apply, LinearMap.id_apply, ← Complex.ofReal_inv, ← Real.exp_neg]
    at h1
  have h2 := smul_left_injective ℂ h0 h1
  rw [Complex.ofReal_inj, Real.exp_eq_exp, ← mul_neg] at h2
  have h3 : m = -k (Fin.last n) := by exact_mod_cast mul_left_cancel₀ hc h2
  rw [h3, neg_neg]

variable {C : Type u} [Category.{w} C] [MonoidalCategory C] (S : ℤ → C)
  (V' : Cᵒᵖ ⥤ ModuleCat.{v} ℂ) (r : ℕ) [r.AtLeastTwo] (X : C)

/-- **The degree of a multidegree.** When the last component acts as a sphere does in every degree,
the degree `-|k|`, which the source prints for the multidegree `k`, has no non-zero vector of
multidegree `(k, -|k|)` unless `|k| = 0`. -/
theorem dualCylinderEigenspace_neg_eq_bot {n : ℕ}
    (ρ : ∀ m : ℤ, (Fin (n + 1) → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) →
      Module.End ℂ ((dualGradedStateSpace S V').obj (Opposite.op X) m))
    (hρ : ∀ (m : ℤ) (β : ℂ), ρ m (fun j => ((Pi.single (Fin.last n) β : Fin (n + 1) → ℂ) j :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) =
      multidegreePairing r (fun j => ((Pi.single (Fin.last n) β : Fin (n + 1) → ℂ) j :
        ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))) (fun _ => m) • LinearMap.id)
    (k : Fin n → ℤ) (hk : ∑ i, k i ≠ 0) :
    dualCylinderEigenspace r (ρ (-∑ i, k i)) (Fin.snoc (α := fun _ => ℤ) k (-∑ i, k i)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => by_contra fun h0 => hk ?_
  have h := last_eq_neg_of_mem_dualCylinderEigenspace r _ _ (hρ _) _ hx h0
  rw [Fin.snoc_last] at h
  omega

/-- **A connected surface.** The space of a connected surface together with the sphere of index `m`
has multidegree `(m, -m)` for `V'`: a twisted cylinder acts on it by one eigenvalue. So all of the
degree `m` has multidegree `m`. -/
theorem dualMultidegreePiece_connected (k : Fin 1 → ℤ) :
    dualMultidegreePiece S V' r X
      (fun m φ => (multidegreePairing r φ ![m, -m])⁻¹ • LinearMap.id) k = ⊤ := by
  refine eq_top_iff.2 fun x _ => (Submodule.mem_iInf _).2 fun φ => ?_
  have hk : (Fin.snoc (α := fun _ => ℤ) k (-∑ i, k i)) = ![∑ i, k i, -∑ i, k i] := by
    funext i
    fin_cases i <;> simp [Fin.snoc]
  rw [hk]
  exact Module.End.mem_eigenspace_iff.2 rfl

end ComplementaryLemmas.DualMultidegree
