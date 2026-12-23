/-
Graphs of births and saddles with one upper circle to root every component.
-/
import Canon.Lemmas.Combinatorics.SaddleGraphPullback
import Mathlib.Algebra.Field.ZMod

/-!
# The product of all dots along a spanning graph

If every component of a graph of births and saddles holds the vertex of an upper circle and the
saddles and upper circles together are as many as the vertices, the product of all upper variables
pulls back to a non-zero multiple of the product of all lower ones and monomials with a square.
Modulo two the forms of the saddles and of the upper circles span all variables, and linear forms
square to a combination of squares, so their product is no combination of squares.

## Main results

* `FarFloer.HaydenSundberg.coeff_prod_ne_zero_of_span`.
* `FarFloer.HaydenSundberg.coeff_pullback_prod_ne_zero`,
  `FarFloer.HaydenSundberg.isHomogeneous_pullback_prod`.
-/

open MvPolynomial

noncomputable section

namespace FarFloer.HaydenSundberg

variable {V K : Type*}

/-- A combination of the squares of the variables has no squarefree monomial. -/
theorem coeff_eq_zero_of_mem_span_squares [Fintype V] {p : MvPolynomial V (ZMod 2)}
    (hp : p ∈ Ideal.span (Set.range fun v => (X v : MvPolynomial V (ZMod 2)) * X v)) :
    coeff (Finsupp.equivFunOnFinite.symm 1) p = 0 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
    (show p ∈ Submodule.span (MvPolynomial V (ZMod 2)) _ from hp)
  rw [← hc, coeff_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [smul_eq_mul, ← mul_assoc, coeff_mul_X', if_pos (by simp), coeff_mul_X', if_neg (by simp)]

/-- **A product of spanning linear forms.**  As many linear forms as variables that span all
variables modulo two have an odd coefficient at the product of all variables. -/
theorem coeff_prod_ne_zero_of_span [Fintype V] [Fintype K] (hcard : Fintype.card V = Fintype.card K)
    (l : K → MvPolynomial V (ZMod 2))
    (hl : ∀ k, l k ∈ Submodule.span (ZMod 2) (Set.range X))
    (hspan : ∀ v, X v ∈ Submodule.span (ZMod 2) (Set.range l)) :
    coeff (Finsupp.equivFunOnFinite.symm 1) (∏ k, l k) ≠ 0 := by
  classical
  set I := Ideal.span (Set.range fun v => (X v : MvPolynomial V (ZMod 2)) * X v) with hI
  -- linear forms square into the squares
  have hsq : ∀ q ∈ Submodule.span (ZMod 2) (Set.range (X : V → MvPolynomial V (ZMod 2))),
      q * q ∈ I := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨v, rfl⟩ := hq
      exact Ideal.subset_span ⟨v, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [show (a + b) * (a + b) = a * a + b * b + (2 : ℕ) • (a * b) by ring, CharTwo.two_nsmul,
        add_zero]
      exact I.add_mem ha hb
    | smul r a _ ha =>
      rw [smul_eq_C_mul, mul_mul_mul_comm]
      exact I.mul_mem_left _ ha
  choose c hc using fun v => (Submodule.mem_span_range_iff_exists_fun _).1 (hspan v)
  -- the product of all variables is a multiple of that of the forms
  have hterm : ∀ f : V → K, ¬ Function.Injective f → ∏ v, l (f v) ∈ I := by
    intro f hf
    obtain ⟨u, w, he, hne⟩ := Function.not_injective_iff.1 hf
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ w⟩),
      ← mul_assoc, ← he]
    exact I.mul_mem_right _ (hsq _ (hl _))
  intro h0
  have hzero : coeff (Finsupp.equivFunOnFinite.symm 1)
      (∏ v, (X v : MvPolynomial V (ZMod 2))) = 0 := by
    simp only [← hc]
    rw [Fintype.prod_sum, coeff_sum]
    refine Finset.sum_eq_zero fun f _ => ?_
    simp only [smul_eq_C_mul, Finset.prod_mul_distrib, ← map_prod, coeff_C_mul]
    by_cases hf : Function.Injective f
    · rw [(Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩ |>.prod_comp l, h0, mul_zero]
    · rw [coeff_eq_zero_of_mem_span_squares (hterm f hf), mul_zero]
  rw [show (∏ v, (X v : MvPolynomial V (ZMod 2))) = monomial (Finsupp.equivFunOnFinite.symm 1) 1 by
      rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _]
      simp,
    coeff_monomial, if_pos rfl] at hzero
  exact one_ne_zero hzero

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (g : SaddleGraph ι κ)

/-- The product of all upper variables pulls back to a form of the degree of all lower ones. -/
theorem isHomogeneous_pullback_prod
    (hcard : Fintype.card κ + Multiset.card g.edges = Fintype.card ι + Fintype.card g.born) :
    (g.pullback (∏ j, X j)).IsHomogeneous (Fintype.card ι) := by
  refine SaddleGraph.isHomogeneous_bornCoeff ?_
  have hpoly : ∀ E : Multiset ((ι ⊕ g.born) × (ι ⊕ g.born)),
      (E.map fun e => (X e.1 + X e.2 : MvPolynomial (ι ⊕ g.born) ℤ)).prod.IsHomogeneous
        (Multiset.card E) := by
    intro E
    induction E using Multiset.induction_on with
    | empty => simpa using isHomogeneous_one _ _
    | cons e E ih =>
      simpa [add_comm] using ((isHomogeneous_X ℤ e.1).add (isHomogeneous_X ℤ e.2)).mul ih
  rw [← hcard, map_prod, add_comm]
  refine (hpoly g.edges).mul ?_
  simpa using IsHomogeneous.prod Finset.univ (fun j => rename g.root (X j)) (fun _ => 1)
    fun j _ => by simpa using isHomogeneous_X ℤ (g.root j)

/-- **The product of all upper variables pulls back to the product of all lower ones** with an
odd coefficient, if every component has the vertex of an upper circle. -/
theorem coeff_pullback_prod_ne_zero
    (hcard : Fintype.card κ + Multiset.card g.edges = Fintype.card ι + Fintype.card g.born)
    (hroot : ∀ v, ∃ j, g.component (g.root j) = g.component v) :
    coeff (Finsupp.equivFunOnFinite.symm 1) (g.pullback (∏ j, X j)) ≠ 0 := by
  classical
  let l : κ ⊕ Fin g.edges.toList.length → MvPolynomial (ι ⊕ g.born) (ZMod 2) :=
    Sum.elim (fun j => X (g.root j)) fun i => X g.edges.toList[i].1 + X g.edges.toList[i].2
  set W := Submodule.span (ZMod 2) (Set.range l) with hW
  have hedge : ∀ u v, (u, v) ∈ g.edges → (X u + X v : MvPolynomial _ (ZMod 2)) ∈ W := by
    intro u v h
    obtain ⟨i, hi⟩ := List.get_of_mem (Multiset.mem_toList.2 h)
    exact Submodule.subset_span ⟨.inr i, by simp [l, ← List.get_eq_getElem, hi]⟩
  -- membership is constant on components
  have hclosed : ∀ u v, g.component u = g.component v →
      ((X u : MvPolynomial _ (ZMod 2)) ∈ W ↔ X v ∈ W) := by
    intro u v h
    replace h := Quot.eqvGen_exact h
    induction h with
    | rel a b hab =>
      have e := hedge a b hab
      exact ⟨fun ha => by simpa using W.sub_mem e ha, fun hb => by simpa using W.sub_mem e hb⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hspan : ∀ v, (X v : MvPolynomial _ (ZMod 2)) ∈ W := fun v => by
    obtain ⟨j, hj⟩ := hroot v
    exact (hclosed _ _ hj).1 (Submodule.subset_span ⟨.inl j, rfl⟩)
  have hl : ∀ k, l k ∈ Submodule.span (ZMod 2) (Set.range X) := by
    rintro (j | e)
    · exact Submodule.subset_span ⟨_, rfl⟩
    · exact add_mem (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  have key := coeff_prod_ne_zero_of_span (by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Multiset.length_toList, hcard])
    l hl hspan
  intro h0
  rw [SaddleGraph.pullback, SaddleGraph.coeff_bornCoeff] at h0
  have hones : (Finsupp.mapDomain Sum.inl (Finsupp.equivFunOnFinite.symm 1) +
      Finsupp.mapDomain Sum.inr (Finsupp.equivFunOnFinite.symm 1) : ι ⊕ g.born →₀ ℕ) =
        Finsupp.equivFunOnFinite.symm 1 := by
    ext (i | b) <;> simp [Finsupp.mapDomain_apply Sum.inl_injective,
      Finsupp.mapDomain_apply Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
  rw [hones] at h0
  refine key ?_
  have hred : ∏ k, l k =
      MvPolynomial.map (Int.castRingHom (ZMod 2)) (g.poly * rename g.root (∏ j, X j)) := by
    rw [Fintype.prod_sum_type, mul_comm, map_mul, map_prod, map_prod, SaddleGraph.poly,
      map_multiset_prod, Multiset.map_map]
    congr 1
    · conv_rhs => rw [← Multiset.coe_toList g.edges]
      rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_fun_getElem]
      simp [l]
    · simp [l]
  rw [hred, coeff_map, h0, map_zero]

end FarFloer.HaydenSundberg

end
