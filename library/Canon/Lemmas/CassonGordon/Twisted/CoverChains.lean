/-
Twisted cycles from the integral cycles of a cover.
-/
import Canon.Lemmas.CassonGordon.Twisted.Complex
import Canon.Lemmas.CassonGordon.Twisted.Lifts
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.Knot.TwistedPairing
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Twisted cycles from the integral cycles of a cover

Let `p : E → X` with `b` be a cover of a cocycle `a` with values in `ℤ/m × ℤ`.  Sending a simplex
of `E` to its image, weighted by the monomial of `b` at the vertex `0`, maps integral chains onto
twisted chains.  Averaging the lifts over `ℤ/m` with the inverse characters gives a section on
complex chains, so the twisted cycles are spanned by the images of the integral cycles of `E`.

## Main results

* `Knot.CassonGordon.twistedBoundary_comp_twistedBoundary`: the square of the boundary is zero.
* `Knot.CassonGordon.mem_span_image_cycles`: twisted cycles come from the cover.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (monomial monomial_add)

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {m : ℕ}
  {a : singularCochain X (ZMod m × ℤ) 1} {p : C(E, X)} {b : E → ZMod m × ℤ}

/-- The multipliers on edges of a cocycle with values in `ℤ/m × ℤ`. -/
abbrev multiplier (a : singularCochain X (ZMod m × ℤ) 1) : singularCochain X ℂ[T;T⁻¹] 1 :=
  fun e => monomial (a e)

/-- The map from the integral chains of a cover to the twisted chains. -/
abbrev coverMap (p : C(E, X)) (b : E → ZMod m × ℤ) (n : ℕ) :
    singularChain E n →ₗ[ℤ] ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :=
  pushTwisted p (fun y => monomial (b y)) n

/-- The images of the integral chains of a cover commute with the boundaries. -/
theorem twistedBoundary_coverMap (hp : IsCocycleCover a p b) (n : ℕ) (c : singularChain E n) :
    twistedBoundary (multiplier a) n (coverMap p b n c) =
      coverMap p b (n - 1) (singularChainBoundary E n c) :=
  twistedBoundary_pushTwisted (fun e => by
    rw [multiplier, ← monomial_add, hp.edge e]) n c

/-- The twisted boundary squares to zero. -/
theorem twistedBoundary_comp_twistedBoundary (hp : IsCocycleCover a p b) (n : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌ →₀ ℂ[T;T⁻¹]) :
    twistedBoundary (multiplier a) n (twistedBoundary (multiplier a) (n + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | single σ r =>
    obtain ⟨τ, ⟨hτ, hτb⟩, -⟩ := hp.lift (n + 1) σ 0
    have h1 : coverMap p b (n + 1) (Finsupp.single τ 1) = Finsupp.single σ 1 := by
      rw [coverMap, pushTwisted_single, one_smul, hτ, hτb,
        IsTwistedIntersectionMatrix.monomial_zero]
    rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, ← h1, map_smul, map_smul,
      twistedBoundary_coverMap hp]
    refine smul_eq_zero_of_right r ?_
    cases n with
    | zero => rfl
    | succ k =>
      change twistedBoundary (multiplier a) (k + 1) (coverMap p b (k + 1) _) = 0
      rw [twistedBoundary_coverMap hp]
      exact (congrArg _ (singularChainBoundary_singularChainBoundary_succ (k + 1) _)).trans
        (map_zero _)

section Section

variable [NeZero m]

/-- The monomial of an element is a character value times a power of the variable. -/
theorem monomial_eq (x : ZMod m × ℤ) :
    monomial x = (ZMod.stdAddChar x.1 : ℂ) • (LaurentPolynomial.T x.2 : ℂ[T;T⁻¹]) := by
  rw [LaurentPolynomial.smul_eq_C_mul, monomial]
  congr 2
  have h := ZMod.stdAddChar_coe (N := m) (x.1.val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_natCast] at h
  exact h.symm

/-- Complex chains from integral ones. -/
def complexChain {n : ℕ} : singularChain E n →ₗ[ℤ]
    ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ →₀ ℂ) :=
  Finsupp.mapRange.linearMap (Int.castAddHom ℂ).toIntLinearMap

/-- The complex chain of a multiple of a simplex. -/
theorem complexChain_single {n : ℕ} (τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) (j : ℤ) :
    complexChain (Finsupp.single τ j) = Finsupp.single τ (j : ℂ) := by
  simp [complexChain]

/-- The boundary of complex chains. -/
def complexBoundary (n : ℕ) : ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ →₀ ℂ) →ₗ[ℂ]
    ((TopCat.toSSet.obj (TopCat.of E)) _⦋n - 1⦌ →₀ ℂ) :=
  Finsupp.linearCombination ℂ fun τ =>
    complexChain (singularChainBoundary E n (Finsupp.single τ 1))

/-- The boundary of the complex chain of an integral chain. -/
theorem complexBoundary_complexChain {n : ℕ} (z : singularChain E n) :
    complexBoundary n (complexChain z) = complexChain (singularChainBoundary E n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | single τ j =>
    rw [complexChain_single, complexBoundary, Finsupp.linearCombination_single,
      Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The map from the complex chains of a cover to the twisted chains. -/
def complexCoverMap (p : C(E, X)) (b : E → ZMod m × ℤ) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ →₀ ℂ) →ₗ[ℂ]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :=
  Finsupp.linearCombination ℂ fun τ => coverMap p b n (Finsupp.single τ 1)

omit [NeZero m] in
/-- On integral chains the complex map is the map of the cover. -/
theorem complexCoverMap_complexChain {n : ℕ} (z : singularChain E n) :
    complexCoverMap p b n (complexChain z) = coverMap p b n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add]
  | single τ j =>
    rw [complexChain_single, complexCoverMap, Finsupp.linearCombination_single,
      Int.cast_smul_eq_zsmul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The basis of twisted chains by the multiples of simplices by powers of the variable. -/
def powerBasis (n : ℕ) : Module.Basis (Σ _ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌, ℤ) ℂ
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :=
  Finsupp.basis fun _ => AddMonoidAlgebra.basis ℤ ℂ

/-- The members of the basis. -/
theorem powerBasis_apply {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (k : ℤ) :
    powerBasis n ⟨σ, k⟩ = Finsupp.single σ (LaurentPolynomial.T k) := by
  rw [powerBasis, Finsupp.coe_basis]
  exact congrArg (Finsupp.single σ) (AddMonoidAlgebra.basis_apply (R := ℤ) (k := ℂ) k)

/-- The section of the map to twisted chains: the average of the lifts. -/
def IsCocycleCover.averageLift (hp : IsCocycleCover a p b) (n : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) →ₗ[ℂ]
      ((TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌ →₀ ℂ) :=
  (powerBasis n).constr ℂ fun x => ∑ j : ZMod m,
    ((m : ℂ)⁻¹ * ZMod.stdAddChar (-j)) • Finsupp.single (hp.liftSimplex x.1 (j, x.2)) 1

/-- The average of the lifts of a power times a simplex. -/
theorem IsCocycleCover.averageLift_single (hp : IsCocycleCover a p b) {n : ℕ}
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (k : ℤ) :
    hp.averageLift n (Finsupp.single σ (LaurentPolynomial.T k)) = ∑ j : ZMod m,
      ((m : ℂ)⁻¹ * ZMod.stdAddChar (-j)) • Finsupp.single (hp.liftSimplex σ (j, k)) 1 := by
  rw [← powerBasis_apply, averageLift, Module.Basis.constr_basis]

/-- The average of the lifts is a section. -/
theorem IsCocycleCover.complexCoverMap_averageLift (hp : IsCocycleCover a p b) {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :
    complexCoverMap p b n (hp.averageLift n c) = c := by
  refine LinearMap.congr_fun ((powerBasis n).ext (f₁ := complexCoverMap p b n ∘ₗ hp.averageLift n)
    (f₂ := LinearMap.id) fun ⟨σ, k⟩ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.id_apply, powerBasis_apply, hp.averageLift_single, map_sum]
  have key : ∀ j : ZMod m, complexCoverMap p b n (((m : ℂ)⁻¹ * ZMod.stdAddChar (-j)) •
      Finsupp.single (hp.liftSimplex σ (j, k)) 1) =
      (m : ℂ)⁻¹ • Finsupp.single σ (LaurentPolynomial.T k) := fun j => by
    obtain ⟨h1, h2⟩ := hp.liftSimplex_spec σ (j, k)
    rw [map_smul, complexCoverMap, Finsupp.linearCombination_single, one_smul, coverMap,
      pushTwisted_single, one_smul]
    rw [h1, h2, monomial_eq, ← Finsupp.smul_single, smul_smul, mul_assoc,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_const, Finset.card_univ, ZMod.card,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne m)),
    one_smul]

/-- The average of the lifts commutes with the boundaries. -/
theorem IsCocycleCover.complexBoundary_averageLift (hp : IsCocycleCover a p b) {n : ℕ}
    (c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]) :
    complexBoundary n (hp.averageLift n c) =
      hp.averageLift (n - 1) (twistedBoundary (multiplier a) n c) := by
  cases n with
  | zero =>
    have h : (complexBoundary 0 : ((TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌ →₀ ℂ) →ₗ[ℂ] _) = 0 :=
      Finsupp.lhom_ext' fun τ => LinearMap.ext_ring (by
        simp [complexBoundary, singularChainBoundary])
    rw [h]
    simp [twistedBoundary]
  | succ n =>
    refine LinearMap.congr_fun ((powerBasis (n + 1)).ext
      (f₁ := complexBoundary (n + 1) ∘ₗ hp.averageLift (n + 1))
      (f₂ := hp.averageLift n ∘ₗ (twistedBoundary (multiplier a) (n + 1)).restrictScalars ℂ)
      fun ⟨σ, k⟩ => ?_) c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, powerBasis_apply, hp.averageLift_single,
      LinearMap.restrictScalars_apply]
    simp only [twistedBoundary, Finsupp.linearCombination_single, map_sum, map_smul,
      complexBoundary, one_smul, singularChainBoundary_single_succ,
      complexChain_single, Int.cast_one, smul_add, Finset.smul_sum, map_add]
    simp only [Fin.sum_univ_succ (n := n + 1), Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [Finsupp.smul_single, smul_eq_mul, multiplier, monomial_eq, mul_smul_comm,
        ← LaurentPolynomial.T_add, ← Finsupp.smul_single, map_smul, hp.averageLift_single,
        Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (a (firstEdge σ)).1) _ _ fun j => ?_
      rw [(hp.δ_liftSimplex σ _).1, smul_smul, show (j, k) + a (firstEdge σ) = (j + (a (firstEdge σ)).1, k + (a (firstEdge σ)).2) from rfl, Equiv.coe_addRight, ← mul_assoc,
        mul_comm (ZMod.stdAddChar (a (firstEdge σ)).1 : ℂ), mul_assoc, ← AddChar.map_add_eq_mul]
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, Finsupp.smul_single, smul_eq_mul, mul_one, map_zsmul, hp.averageLift_single,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [(hp.δ_liftSimplex σ _).2 i, smul_comm]

/-- **Twisted cycles are spanned by the images of the integral cycles of the cover.** -/
theorem mem_span_image_cycles (hp : IsCocycleCover a p b) {n : ℕ}
    {c : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ →₀ ℂ[T;T⁻¹]}
    (hc : twistedBoundary (multiplier a) n c = 0) :
    c ∈ Submodule.span ℂ[T;T⁻¹]
      (coverMap p b n '' {z | singularChainBoundary E n z = 0}) := by
  classical
  set d := hp.averageLift n c
  have hd : complexBoundary n d = 0 := by
    rw [hp.complexBoundary_averageLift, hc, map_zero]
  let A : Submodule ℤ ℂ := Submodule.span ℤ (d '' d.support)
  have : Module.Finite ℤ A := Module.Finite.span_of_finite ℤ (d.support.finite_toSet.image d)
  let β := Module.Free.chooseBasis ℤ A
  have hA : ∀ τ, d τ ∈ A := fun τ => by
    by_cases hτ : τ ∈ d.support
    · exact Submodule.subset_span ⟨τ, hτ, rfl⟩
    · rw [Finsupp.notMem_support_iff.1 hτ]
      exact zero_mem A
  let z : Module.Free.ChooseBasisIndex ℤ A → singularChain E n := fun l =>
    Finsupp.onFinset d.support (fun τ => β.repr ⟨d τ, hA τ⟩ l) fun τ hτ => by
      refine Finsupp.mem_support_iff.2 fun h0 => hτ ?_
      rw [show (⟨d τ, hA τ⟩ : A) = 0 from Subtype.ext h0, map_zero, Finsupp.zero_apply]
  have hdec : d = ∑ l, ((β l : A) : ℂ) • complexChain (z l) := by
    ext τ
    have h := congrArg Subtype.val (β.sum_repr ⟨d τ, hA τ⟩)
    rw [Finsupp.finsetSum_apply]
    refine (h.symm.trans ?_)
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [z, complexChain, mul_comm]
  have hz : ∀ l, singularChainBoundary E n (z l) = 0 := fun l => by
    ext ρ
    have h := DFunLike.congr_fun hd ρ
    rw [hdec, map_sum] at h
    simp only [map_smul, complexBoundary_complexChain] at h
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, complexChain, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply,
      AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom, smul_eq_mul, Finsupp.coe_zero,
      Pi.zero_apply] at h
    have h' : ∑ i, singularChainBoundary E n (z i) ρ • β i = (0 : A) := Subtype.ext (by
      rw [Submodule.coe_sum, Submodule.coe_zero, ← h]
      exact Finset.sum_congr rfl fun i _ => by
        rw [SetLike.val_smul, zsmul_eq_mul, mul_comm])
    exact Fintype.linearIndependent_iff.1 β.linearIndependent _ h' l
  rw [← hp.complexCoverMap_averageLift c, show hp.averageLift n c = d from rfl, hdec, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, complexCoverMap_complexChain, ← algebraMap_smul ℂ[T;T⁻¹] ((β l : A) : ℂ)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z l, hz l, rfl⟩)

end Section

end Knot.CassonGordon
