import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# The Kronecker pairing and the cup product of linear cochains

A singular cochain with values in an `R`-module `A` is the same thing as an `R`-linear map from
the singular chains `S_n(X; R)` to `A`. This file writes the Kronecker pairing and the cup product
for cochains in that form.

## Main results

* `Checks.LinearCochains.kronecker_mk`: the Kronecker pairing of the class of a linear map `L`
  with `L ∘ ∂ = 0` and the class of a cycle `z` is `L z`.
* `Checks.LinearCochains.kronecker_unique`: it is the only linear map with these values.
* `Checks.LinearCochains.cupProduct_mk`: the cup product of the classes of `L` and `L'` is the
  class of the linear map that takes a simplex to `m (L (front face)) (L' (back face))`.
-/

open CategoryTheory AlgebraicTopology Simplicial Opposite

universe u v v' v'' w

namespace Checks.LinearCochains

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A] {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The values on simplices of a linear map on chains. -/
noncomputable def restrict {n : ℕ} (L : (singularChainComplexB R X).X n →ₗ[R] A) :
    singularCochain X A n :=
  fun σ => L (singularSimplexChain R σ)

/-- A linear map on chains is recovered from its values on simplices. -/
theorem singularChainEval_restrict {n : ℕ} (L : (singularChainComplexB R X).X n →ₗ[R] A) :
    singularChainEval R n (restrict R L) = L :=
  singularChain_linearMap_ext R fun σ => singularChainEval_singularSimplexChain R _ σ

/-- A linear map on chains restricts to a cocycle exactly when it vanishes on boundaries. -/
theorem restrict_mem_iff {n : ℕ} (L : (singularChainComplexB R X).X n →ₗ[R] A) :
    restrict R L ∈ singularCocyclesB R X A n ↔
      L ∘ₗ ((singularChainComplexB R X).d (n + 1) n).hom = 0 := by
  rw [mem_singularCocycles_iff]
  have h := lcomp_d_singularChainEval R n (restrict R L)
  rw [singularChainEval_restrict] at h
  constructor
  · intro h0
    rw [h0, map_zero] at h
    exact h
  · intro h0
    refine (singularChainEval_bijective R (n + 1)).1 ?_
    rw [← h, map_zero]
    exact h0

/-- The cohomology class of a linear map on chains that vanishes on boundaries. -/
noncomputable def mk {n : ℕ} (L : (singularChainComplexB R X).X n →ₗ[R] A)
    (hL : L ∘ₗ ((singularChainComplexB R X).d (n + 1) n).hom = 0) : singularCohomologyB R X A n :=
  Submodule.Quotient.mk ⟨restrict R L, (restrict_mem_iff R L).2 hL⟩

/-- Every cohomology class is the class of a linear map on chains. -/
theorem exists_mk_eq {n : ℕ} (a : singularCohomologyB R X A n) : ∃ L hL, mk R L hL = a := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  have h : restrict R (singularChainEval R n (φ : singularCochain X A n)) = φ :=
    funext fun σ => singularChainEval_singularSimplexChain R _ σ
  exact ⟨singularChainEval R n (φ : singularCochain X A n),
    (restrict_mem_iff R _).1 (h.symm ▸ φ.2), congrArg Submodule.Quotient.mk (Subtype.ext h)⟩

/-- The Kronecker pairing of the class of a linear map on chains with the class of a cycle is the
value of the map on the cycle. -/
theorem kronecker_mk {n : ℕ} (L : (singularChainComplexB R X).X n →ₗ[R] A)
    (hL : L ∘ₗ ((singularChainComplexB R X).d (n + 1) n).hom = 0)
    (z : (singularChainComplexB R X).X n) (hz : IsCycle R _ n z) :
    singularCohomologyB.kronecker R X A n (mk R L hL)
      (cycleClass R (singularChainComplexB R X) n z) = L z := by
  rw [cycleClass_of_isCycle R n z hz, mk]
  refine (singularCohomologyB.kronecker_mk_homologyπ R _ _).trans ?_
  rw [iCycles_moduleCatCyclesIso_inv]
  exact congrArg (fun f => f z) (singularChainEval_restrict R L)

/-- The Kronecker pairing is determined by its values on classes of cocycles and cycles. -/
theorem kronecker_unique {n : ℕ}
    (f : singularCohomologyB R X A n → (singularChainComplexB R X).homology n → A)
    (hf : ∀ (L : (singularChainComplexB R X).X n →ₗ[R] A)
      (hL : L ∘ₗ ((singularChainComplexB R X).d (n + 1) n).hom = 0)
      (z : (singularChainComplexB R X).X n), IsCycle R _ n z →
        f (mk R L hL) (cycleClass R (singularChainComplexB R X) n z) = L z)
    (a : singularCohomologyB R X A n) (b : (singularChainComplexB R X).homology n) :
    f a b = singularCohomologyB.kronecker R X A n a b := by
  obtain ⟨L, hL, rfl⟩ := exists_mk_eq R a
  obtain ⟨z, hz, rfl⟩ := exists_cycleClass R n b
  rw [hf L hL z hz]
  exact (kronecker_mk R L hL z hz).symm

/-- The inclusion of the simplex on the first `p + 1` vertices of the `(p + q)`-simplex:
`(t₀, …, t_p) ↦ (t₀, …, t_p, 0, …, 0)`. -/
noncomputable def front (p q : ℕ) : C(stdSimplex ℝ (Fin (p + 1)), stdSimplex ℝ (Fin (p + q + 1))) :=
  ⟨stdSimplex.map fun i => ⟨i, by omega⟩, stdSimplex.continuous_map _⟩

/-- The inclusion of the simplex on the last `q + 1` vertices of the `(p + q)`-simplex:
`(t₀, …, t_q) ↦ (0, …, 0, t₀, …, t_q)`. -/
noncomputable def back (p q : ℕ) : C(stdSimplex ℝ (Fin (q + 1)), stdSimplex ℝ (Fin (p + q + 1))) :=
  ⟨stdSimplex.map fun i => ⟨p + i, by omega⟩, stdSimplex.continuous_map _⟩

/-- The front face of a singular simplex is its composition with the inclusion of the simplex on the
first vertices. -/
theorem map_frontFace (p q : ℕ) (s : C(stdSimplex ℝ (Fin (p + q + 1)), X)) :
    (TopCat.toSSet.obj (TopCat.of X)).map (frontFace p (p + q)).op (SingularSimplex.ofMap s) =
      SingularSimplex.ofMap (s.comp (front p q)) := by
  have h : (fun i : Fin (p + 1) => (⟨i, by omega⟩ : Fin (p + q + 1))) =
      (frontFace p (p + q)).toOrderHom := by
    funext i
    exact Fin.ext (min_eq_left (by omega)).symm
  rw [front]
  simp only [h]
  rfl

/-- The back face of a singular simplex is its composition with the inclusion of the simplex on the
last vertices. -/
theorem map_backFace (p q : ℕ) (s : C(stdSimplex ℝ (Fin (p + q + 1)), X)) :
    (TopCat.toSSet.obj (TopCat.of X)).map (backFace q (p + q)).op (SingularSimplex.ofMap s) =
      SingularSimplex.ofMap (s.comp (back p q)) := by
  have h : (fun i : Fin (q + 1) => (⟨p + i, by omega⟩ : Fin (p + q + 1))) =
      (backFace q (p + q)).toOrderHom := by
    funext i
    exact Fin.ext (show p + i.val = p + q - (q - i.val) by omega)
  rw [back]
  simp only [h]
  rfl

/-- The cup product of the classes of two linear maps `L` and `L'` on chains is the class of the
linear map that takes a singular simplex to the product of the value of `L` on its front face and
the value of `L'` on its back face. -/
theorem cupProduct_mk (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    (L : (singularChainComplexB R X).X p →ₗ[R] A)
    (hL : L ∘ₗ ((singularChainComplexB R X).d (p + 1) p).hom = 0)
    (L' : (singularChainComplexB R X).X q →ₗ[R] B)
    (hL' : L' ∘ₗ ((singularChainComplexB R X).d (q + 1) q).hom = 0)
    (N : (singularChainComplexB R X).X (p + q) →ₗ[R] C)
    (hN : ∀ s : C(stdSimplex ℝ (Fin (p + q + 1)), X),
      N (singularChainComplexB.ofSimplex R _ s) =
        m (L (singularChainComplexB.ofSimplex R _ (s.comp (front p q))))
          (L' (singularChainComplexB.ofSimplex R _ (s.comp (back p q))))) :
    ∃ hN', cupProductB m (mk R L hL) (mk R L' hL') = mk R N hN' := by
  have h : restrict R N = cochainCup m p q (restrict R L) (restrict R L') := by
    funext σ
    obtain ⟨s, rfl⟩ : ∃ s, SingularSimplex.ofMap s = σ := ⟨_, SingularSimplex.ofMap_toMap σ⟩
    refine (hN s).trans ?_
    change _ = m (restrict R L ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace p (p + q)).op
        (SingularSimplex.ofMap s)))
      (restrict R L' ((TopCat.toSSet.obj (TopCat.of X)).map (backFace q (p + q)).op
        (SingularSimplex.ofMap s)))
    rw [map_frontFace, map_backFace]
    rfl
  refine ⟨(restrict_mem_iff R N).1 (h ▸ cochainCup_mem_singularCocycles _
    ((restrict_mem_iff R L).2 hL) ((restrict_mem_iff R L').2 hL')), ?_⟩
  exact congrArg Submodule.Quotient.mk (Subtype.ext h.symm)

end Checks.LinearCochains
