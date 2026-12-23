/-
The category of a sequence of weights is a finite sum, and its crossings are invertible.
-/
import Canon.FoamCategories.Webster.Proofs.RedCut.HalfTwistEquivalence
import Canon.Lemmas.FloerLinks.Webster.Proofs.StandardVectorCriteria
import Canon.Lemmas.KhovanovStudies.WebsterBlocks.Support
import Canon.Lemmas.KhovanovStudies.WebsterCrossingAdjoint.Equivalences
import Canon.Lemmas.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.StandardVectorWeight
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Webster's categories in finite type

The category of a sequence of weights is a product over the collections of black strands. In
finite type only finitely many factors are nonzero, as the tensor product of the representations
has finitely many weights, so the product is a sum. The functor of a positive crossing is an
equivalence, so its right adjoint, the functor of the negative crossing, is its left adjoint too.

## Main results

* `Checks.WebsterCategory.finite_setOf_nontrivial`: finitely many blocks are nonzero.
* `Checks.WebsterCategory.exists_isEquivalence_restrict`: the category is a finite product.
* `Checks.WebsterCategory.finite_setOf_not_isZero`: objects have finitely many components.
* `Checks.WebsterCategory.nonempty_adjunctions`: the two adjoints of a positive crossing.
-/

noncomputable section

universe u v

open CategoryTheory Limits

open scoped TensorProduct

namespace Checks.WebsterCategory

open FoamCat.Webster KLR KLR.CupCap QuantumGroup QuantumGroup.IntegrableModule
open QuantumGroup.IntegrableModule.RootForm

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {l : ℕ}
  {lam : Fin l → I → ℕ}

/-- The exponent of `q` by which `K_i ⊗ ⋯ ⊗ K_i` multiplies the standard vectors with black
strands `ν`. -/
def exponent (C : CartanDatum I) (lam : Fin l → I → ℕ) (ν : Multiset I) (i : I) : ℤ :=
  (C.d i : ℤ) * (∑ m, (lam m i : ℤ) - C.toWeight (fun j => (ν.count j : ℤ)) i)

/-- Standard vectors are eigenvectors of `K_i ⊗ ⋯ ⊗ K_i`. -/
theorem map_opK_standardVector {ν : Multiset I} (s : StendhalTriple lam ν) (i : I) :
    PiTensorProduct.map (fun m => opK C (lam m) i) (Carrier.standardVector C lam s) =
      (RatFunc.X : RatFunc ℚ) ^ exponent C lam ν i • Carrier.standardVector C lam s := by
  refine (map_opK_orientedFold C lam i (Multiset.card ν) s.seq (fun m => (s.kappa m).val)
    fun _ => false).trans ?_
  rw [standardVector_eq_orientedFold]
  congr 2
  have h : ∑ a, C.cartan i (s.seq.1 a) = C.toWeight (fun j => (ν.count j : ℤ)) i := by
    have h1 := congrArg (fun μ : Multiset I => (μ.map (C.cartan i)).sum) s.seq.2
    simp only [Multiset.map_map] at h1
    refine h1.trans ?_
    rw [CartanDatum.toWeight_apply, Finset.sum_multiset_map_count]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).trans
      (Finset.sum_congr rfl fun j _ => by rw [nsmul_eq_mul])
    rw [Multiset.count_eq_zero.2 fun h => hj (Multiset.mem_toFinset.2 h), zero_smul]
  rw [exponent, ← h, mul_sub]
  simp only [CartanDatum.pairing, Bool.false_eq_true, if_false, neg_one_mul,
    Finset.sum_neg_distrib, Nat.cast_mul, Nat.cast_sum, sub_eq_add_neg]
  rw [← Finset.mul_sum]

/-- In finite type the exponents determine the black strands. -/
theorem exponent_injective (hC : C.IsFiniteType) (lam : Fin l → I → ℕ) :
    Function.Injective (exponent C lam) := fun ν ν' h => by
  refine Multiset.ext.2 fun i => Nat.cast_injective (R := ℤ) (congrFun (hC.toWeight_injective
    (a₁ := fun j => (ν.count j : ℤ)) (a₂ := fun j => (ν'.count j : ℤ)) (funext fun i => ?_)) i)
  have hi := mul_left_cancel₀ (Int.natCast_ne_zero.2 (C.d_pos i).ne') (congrFun h i)
  omega

variable {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)]

include C in
/-- **In finite type only finitely many blocks are nonzero.** -/
theorem finite_setOf_nontrivial (hC : C.IsFiniteType) (lam : Fin l → I → ℕ) :
    {ν : Multiset I | Nontrivial (TensorProductAlgebra Q lam ν)}.Finite := by
  have hfin : ∀ m, FiniteDimensional (RatFunc ℚ) (Carrier C (lam m)) := fun m =>
    IntegrableModule.finiteDimensional C (lam m) hC
  let K (i : I) : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m, Carrier C (lam m)) :=
    PiTensorProduct.map fun m => opK C (lam m) i
  have hK : ∀ i, {e : ℤ | (K i).HasEigenvalue ((RatFunc.X : RatFunc ℚ) ^ e)}.Finite := fun i =>
    (Module.End.finite_hasEigenvalue (K i)).preimage ratFunc_X_zpow_injective.injOn
  refine ((Set.Finite.pi' hK).preimage (exponent_injective hC lam).injOn).subset fun ν hν i => ?_
  have : Nontrivial (TensorProductAlgebra Q lam ν) := hν
  obtain ⟨s, hs⟩ : ∃ s : StendhalTriple lam ν, TensorProductAlgebra.idem Q lam s ≠ 0 := by
    by_contra! h
    exact one_ne_zero ((TensorProductAlgebra.sum_idem Q lam (ν := ν)).symm.trans
      (Finset.sum_eq_zero fun s _ => h s))
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.2 (map_opK_standardVector s i), fun h =>
      hs (FloerLinks.Webster.idem_eq_zero_of_standardVector_eq_zero C Q s h)⟩

variable {Q} {D : ℕ}

/-- **In finite type the category of a sequence of weights is a finite product**: keeping the
components of finitely many blocks is an equivalence. -/
theorem exists_isEquivalence_restrict (hC : C.IsFiniteType) (lam : Fin l → I → ℕ) :
    ∃ s : Set (Multiset I), s.Finite ∧
      (KhovanovStudies.WebsterBlocks.restrict C Q D lam s).IsEquivalence :=
  ⟨_, finite_setOf_nontrivial Q hC lam, KhovanovStudies.WebsterBlocks.isEquivalence_restrict
    fun _ hν => not_nontrivial_iff_subsingleton.1 hν⟩

/-- In finite type every object has finitely many nonzero components. -/
theorem finite_setOf_not_isZero (hC : C.IsFiniteType) (X : Cat C Q D lam) :
    {ν | ¬IsZero (X ν)}.Finite :=
  (finite_setOf_nontrivial Q hC lam).subset fun ν hν => not_subsingleton_iff_nontrivial.1 fun _ =>
    hν (KhovanovStudies.WebsterBlocks.isZero_of_subsingleton_algebra C Q D lam (X ν))

variable [NeZero D] {i : Fin (l - 1)}
  {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
  {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}

/-- **The functor of a negative crossing is both adjoints of that of the positive crossing**, as
in finite type both are equivalences. -/
theorem nonempty_adjunctions (hC : C.IsFiniteType) (hΦ : IsPositiveCrossing C D Q lam i Φ)
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) :
    Φ.IsEquivalence ∧ Ψ.IsEquivalence ∧ Nonempty (Φ ⊣ Ψ) ∧ Nonempty (Ψ ⊣ Φ) := by
  have h : Φ.IsEquivalence :=
    FloerLinks.Webster.hasCrossingEquivalences (w := []) hC (fun p => (lam p, true)) i Φ hΦ
  have h' := KhovanovStudies.WebsterCrossingAdjoint.nonempty_adjunction_symm hΦ hΨ
  exact ⟨h, h'.1, KhovanovStudies.WebsterCrossingAdjoint.nonempty_adjunction hΦ hΨ, h'.2⟩

end Checks.WebsterCategory

end
