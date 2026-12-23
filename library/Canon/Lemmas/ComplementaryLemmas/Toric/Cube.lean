import Canon.Lemmas.ComplementaryLemmas.Toric.Chart
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic

/-!
# The toric variety of the cross-polytope

The cones over the faces of the cross-polytope are the orthants, so its toric variety is a product
of projective lines.

## Main results

* `forall_mem_crossPolytope_iff`: the lattice points `(m, n)` which are at least `-n` on the
  cross-polytope are those with all coordinates of `m` between `-n` and `n`, the points of the cone
  over the cube.
* `exists_away_ringEquiv_cube`: the chart of a vertex of the cube is an affine space.
-/

open AddMonoidAlgebra HomogeneousLocalization

namespace ComplementaryLemmas.Toric

variable {d : ℕ}

/-- **The cone over the polar of the cross-polytope** is the cone over the cube. -/
theorem forall_mem_crossPolytope_iff (m : Fin d → ℤ) (n : ℕ) :
    (∀ v ∈ convexHull ℝ (Set.range (fun i => Pi.single i (1 : ℝ)) ∪
        Set.range fun i => -Pi.single i (1 : ℝ) : Set (Fin d → ℝ)),
      -(n : ℝ) ≤ ∑ i, (m i : ℝ) * v i) ↔ ∀ i, |m i| ≤ n := by
  have hlin : IsLinearMap ℝ fun v : Fin d → ℝ => ∑ i, (m i : ℝ) * v i :=
    { map_add v w := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul c v := by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm] }
  have hhull := (convex_halfSpace_ge hlin (-(n : ℝ))).convexHull_subset_iff
    (s := (Set.range (fun i => Pi.single i (1 : ℝ)) ∪ Set.range fun i => -Pi.single i (1 : ℝ)))
  refine hhull.trans ?_
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.mem_ofPred_eq, Pi.neg_apply, mul_neg,
    Finset.sum_neg_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, neg_le_neg_iff, ← forall_and, abs_le]
  exact forall_congr' fun i => and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)

/-- The exponents `n - ε i * m i` of the monomial of `(m, n)` on the chart of the vertex `ε`. -/
theorem exists_exponent {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hS : ∀ s, s ∈ S ↔ ∀ i, |s.1 i| ≤ s.2) {ε : Fin d → ℤ} (hε : ∀ i, ε i * ε i = 1) :
    ∃ σ : S →+ (Fin d →₀ ℕ), ∀ s i, (σ s i : ℤ) = s.1.2 - ε i * s.1.1 i := by
  have h : ∀ (s : S) i, 0 ≤ (s.1.2 : ℤ) - ε i * s.1.1 i := fun s i => by
    have h := abs_le.1 ((hS _).1 s.2 i)
    rcases mul_self_eq_one_iff.1 (hε i) with h3 | h3 <;> rw [h3] <;> omega
  refine ⟨{ toFun s := Finsupp.equivFunOnFinite.symm fun i => ((s.1.2 : ℤ) - ε i * s.1.1 i).toNat
            map_zero' := by ext; simp
            map_add' s t := Finsupp.ext fun i => ?_ }, fun s i => Int.toNat_of_nonneg (h s i)⟩
  have h1 := h s i
  have h2 := h t i
  simp only [Finsupp.coe_equivFunOnFinite_symm, Finsupp.add_apply, AddSubmonoid.coe_add,
    Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Nat.cast_add]
  omega

/-- **The chart of a vertex of the cube is an affine space**: for `S` the cone over the cube and a
vertex `ε`, the degree zero part of the semigroup algebra localised at the monomial of `(ε, 1)` is
a polynomial ring in `d` variables. -/
theorem exists_away_ringEquiv_cube {k : Type*} [CommRing k] {S : AddSubmonoid ((Fin d → ℤ) × ℕ)}
    (hS : ∀ s, s ∈ S ↔ ∀ i, |s.1 i| ≤ s.2) {ε : Fin d → ℤ} (hε : ∀ i, ε i * ε i = 1)
    {σ : S →+ (Fin d →₀ ℕ)} (hσ : ∀ s i, (σ s i : ℤ) = s.1.2 - ε i * s.1.1 i) {e : S}
    (he : e.1 = (ε, 1))
    (hmem : single e (1 : k) ∈ gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype) 1) :
    ∃ φ : Away (gradeBy k ((AddMonoidHom.snd (Fin d → ℤ) ℕ).comp S.subtype)) (single e (1 : k)) ≃+*
        MvPolynomial (Fin d) k, ∀ n a ha, φ (Away.mk _ hmem n a ha) = mapDomainRingHom k σ a := by
  refine exists_away_ringEquiv_of_addMonoidHom _ σ hmem (Finsupp.ext fun i => ?_)
    (fun s t h h' => Subtype.ext (Prod.ext (funext fun i => ?_) h)) fun u => ?_
  · have h := hσ e i
    rw [he, hε] at h
    exact Nat.cast_eq_zero.1 (h.trans (sub_self 1))
  · have h1 := hσ s i
    rw [h', hσ] at h1
    have h2 : s.1.2 = t.1.2 := h
    rw [h2, sub_right_inj] at h1
    have h3 := congrArg (ε i * ·) h1
    simpa only [← mul_assoc, hε, one_mul] using h3.symm
  · refine ⟨⟨(fun i => ε i * (∑ j, u j - u i), ∑ j, u j), (hS _).2 fun i => ?_⟩,
      Finsupp.ext fun i => Nat.cast_injective (R := ℤ) ?_⟩
    · have h : u i ≤ ∑ j, u j := Finset.single_le_sum (f := fun j => u j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
      rw [abs_le]
      rcases mul_self_eq_one_iff.1 (hε i) with h3 | h3 <;> simp only [h3] <;> omega
    · rw [hσ]
      simp only [← mul_assoc, hε, one_mul, sub_sub_cancel]

end ComplementaryLemmas.Toric
