/-
The differential operators on the normal cone of a point of the affine line.
-/
import Canon.Lemmas.ComplementaryLemmas.NormalCone.Polynomial
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The normal cone of a coordinate subspace in other coordinates

The operators on the normal cone of a coordinate subspace are sums of symbols for every algebra that
is isomorphic to a polynomial ring, in particular for the polynomials in one variable.

## Main results

* `ComplementaryLemmas.exists_eq_sum_symbol_of_algEquiv`: the operators on the normal cone for coordinates
  given by an isomorphism with a polynomial ring.
* `ComplementaryLemmas.mem_closure_symbol_line`: the operators on the normal cone of the origin of the
  affine line.
-/

noncomputable section

open MvPolynomial Algebra Ideal.AssociatedGradedRing

namespace ComplementaryLemmas

variable {k σ B : Type*} [CommRing k] [CommRing B] [Algebra k B] (S : Set σ)

section Coordinates

variable (e : MvPolynomial σ k ≃ₐ[k] B) {I : Ideal (MvPolynomial σ k)}
  (hI : I = Ideal.span (X '' S)) {J : Ideal B} (h : ∀ (n : ℕ), ∀ a ∈ I ^ n, e a ∈ J ^ n)
  (h' : ∀ (n : ℕ), ∀ b ∈ J ^ n, e.symm b ∈ I ^ n)

include hI h'

/-- The classes in the degrees of the associated graded ring are represented by homogeneous
polynomials. -/
theorem exists_homogeneous_lift_of_algEquiv :
    ∃ π : J.AssociatedGradedRing →ₗ[k] MvPolynomial σ k, ∀ (i : ℕ) (b : ↥(J ^ i)), π (mk J i b) =
      weightedHomogeneousComponent (S.indicator 1) (i : ℤ) (e.symm b) := by
  have : DirectSum.Decomposition fun i => LinearMap.range (mk J i) :=
    inferInstanceAs (DirectSum.Decomposition (gradedPiece J))
  refine exists_linearMap_of_pieces (k := k) (N := MvPolynomial σ k) (mk J)
    (fun i => weightedHomogeneousComponent (S.indicator 1) (i : ℤ) ∘ₗ e.symm.toLinearMap ∘ₗ
      (J ^ i).subtype.restrictScalars k) fun i b hb => ?_
  have hb := (mem_pow_span_X_iff S (i + 1) (e.symm b.1)).1
    (hI ▸ h' (i + 1) _ ((class_eq_zero_iff i b).1 hb))
  refine weightedHomogeneousComponent_eq_zero' _ _ fun d hd hdi => ?_
  have := hb d hd
  have : normalWeight S d = i := hdi
  omega

include h

/-- **Every differential operator on the normal cone of a coordinate subspace is a sum of symbols**,
for coordinates given by an isomorphism with a polynomial ring. -/
theorem exists_eq_sum_symbol_of_algEquiv [Finite σ] (Q : diffOp k J.AssociatedGradedRing) :
    ∃ (s : Finset ℤ) (P : ℤ → diffOp k B)
      (hP : ∀ (j : ℤ) (i : ℕ), ∀ b ∈ J ^ i, (P j).1 b ∈ J ^ ((i : ℤ) + j).toNat),
      Q = ∑ j ∈ s, symbol j (P j) (hP j) := by
  obtain ⟨π, hπ⟩ := exists_homogeneous_lift_of_algEquiv S e hI h'
  obtain ⟨n, hn⟩ := mem_diffOp_iff.1 Q.2
  have key := exists_sum_of_classes (k := k) (G := J.AssociatedGradedRing) S hI
    (fun i a => mk J i ⟨e a, h i a a.2⟩)
    (fun i a b => (congrArg (mk J i) (Subtype.ext (map_add e a.1 b.1))).trans
      ((mk J i).map_add ⟨e a, h i a a.2⟩ ⟨e b, h i b b.2⟩))
    (fun i r a => (congrArg (mk J i) (Subtype.ext (map_smul e r a.1))).trans
      ((mk J i).map_smul_of_tower r ⟨e a, h i a a.2⟩))
    (fun p h0 hmk hadd x => class_induction x h0 (fun i b => by
      convert hmk i ⟨e.symm b, h' i b b.2⟩
      exact (e.apply_symm_apply _).symm) hadd)
    (fun i a ha => (class_eq_zero_iff i _).2 (h (i + 1) _ ha))
    (fun m n a b ab hab => (class_mul_class m n _ _).trans
      (class_congr rfl ((map_mul e _ _).symm.trans (congrArg e hab))))
  obtain ⟨s, P, hP, hPn, hT⟩ := key { toFun := π, map_add' := π.map_add, map_smul' := π.map_smul }
    (fun i a => (hπ i _).trans (congrArg _ (e.symm_apply_apply _))) hn
  have hP' (j : ℤ) : e.toLinearMap ∘ₗ P j ∘ₗ e.symm.toLinearMap ∈ diffOpOrderLT (AlgHom.id k B) n :=
    comp_mem_diffOpOrderLT e.symm.toLinearMap e.toLinearMap (map_mul e.symm)
      (fun a x => (map_mul e _ _).trans (congrArg (· * e x) (e.apply_symm_apply a))) (hPn j)
  have hPJ (j : ℤ) (i : ℕ) (b : B) (hb : b ∈ J ^ i) :
      e (P j (e.symm b)) ∈ J ^ ((i : ℤ) + j).toNat := h _ _ (hP j i _ (h' i b hb))
  refine ⟨s, fun j => ⟨_, mem_diffOp_iff.2 ⟨n, hP' j⟩⟩, hPJ, Subtype.ext ?_⟩
  rw [AddSubmonoidClass.coe_finsetSum]
  refine hT _ fun j i a =>
    (symbol_mk (P := ⟨_, mem_diffOp_iff.2 ⟨n, hP' j⟩⟩) (hPJ j) i ⟨e a, h i a a.2⟩).trans ?_
  refine if_congr Iff.rfl (congrArg _ (Subtype.ext ?_)) rfl
  exact congrArg (fun f => e (P j f)) (e.symm_apply_apply a.1)

end Coordinates

/-- **The line**: every differential operator on the associated graded ring of the origin of the
affine line is a sum of symbols. -/
theorem mem_closure_symbol_line {I : Ideal (Polynomial k)} (hI : I = Ideal.span {Polynomial.X})
    (Q : diffOp k I.AssociatedGradedRing) :
    Q ∈ AddSubgroup.closure {Q | ∃ (i : ℤ) (P : diffOp k (Polynomial k))
      (hP : ∀ n : ℕ, ∀ a ∈ I ^ n, P.1 a ∈ I ^ ((n : ℤ) + i).toNat), Q = symbol i P hP} := by
  let e := uniqueAlgEquiv k Unit
  have he : (Ideal.span (X '' Set.univ) : Ideal (MvPolynomial Unit k)).map e = I := by
    rw [Ideal.map_span, hI, Set.image_univ, Set.range_unique, Set.image_singleton]
    exact congrArg (fun f => Ideal.span {f}) (eval₂_X _ _ _)
  obtain ⟨s, P, hP, rfl⟩ := exists_eq_sum_symbol_of_algEquiv Set.univ e rfl (J := I)
    (fun n a ha => by
      rw [← he, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e ha)
    (fun n b hb => by
      rw [← he, ← Ideal.map_pow] at hb
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_of_equiv e b).1 hb
      rwa [e.symm_apply_apply]) Q
  exact sum_mem fun j _ => AddSubgroup.subset_closure ⟨j, P j, hP j, rfl⟩

end ComplementaryLemmas
