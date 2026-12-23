import Canon.ClassicalLanglands.AffineDModule.Sanity
import Canon.ClassicalLanglands.ExponentialDModule
import Canon.Lemmas.ClassicalLanglands.Exponential.Line
import Canon.Lemmas.FurtherNotions.LanglandsTests.ExponentialShift
import Canon.Lemmas.FurtherNotions.LanglandsTests.ExternalUniversal
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Tests for the exponential D-module
-/

noncomputable section

open CategoryTheory

universe u

namespace AffineDModule

open MvPolynomial (pderiv)

variable {k : Type u}

/-- A polynomial as a section of the exponential D-module. -/
def toExponential [CommRing k] (p : MvPolynomial (Fin 1) k) : exponential k := p

theorem exponential_D_smul [CommRing k] (p : MvPolynomial (Fin 1) k) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • toExponential p =
      toExponential (pderiv 0 p + p) :=
  toDModule_D (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) _ 0 p

/-- The functions act on the exponential module by multiplication. -/
theorem exponential_ofPolynomial_smul [CommRing k] (q p : MvPolynomial (Fin 1) k) :
    WeylAlgebra.ofPolynomial q • toExponential p = toExponential (q * p) :=
  toDModule_ofPolynomial (N := ModuleCat.of (MvPolynomial (Fin 1) k) (MvPolynomial (Fin 1) k)) _ q p

/-- `∂ 1 = 1` and `∂ x = x + 1`. -/
theorem exponential_D_values [CommRing k] :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • toExponential (1 : MvPolynomial (Fin 1) k) =
        toExponential (1 : MvPolynomial (Fin 1) k) ∧
      (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • toExponential (MvPolynomial.X 0) =
        toExponential (MvPolynomial.X 0 + 1 : MvPolynomial (Fin 1) k) :=
  ⟨(exponential_D_smul _).trans (congrArg toExponential (by simp)),
    (exponential_D_smul _).trans (congrArg toExponential (by simp [add_comm]))⟩

/-- The section `p` stands for the function `p · exp x`: the derivation of the module is the
derivative of that power series. -/
theorem exponential_D_exp [CommRing k] [Algebra ℚ k] (p : MvPolynomial (Fin 1) k) :
    let F : exponential k → PowerSeries k := fun p =>
      (MvPolynomial.uniqueAlgEquiv k (Fin 1) p : Polynomial k).toPowerSeries * PowerSeries.exp k
    PowerSeries.derivative k (F (toExponential p)) =
      F ((WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • toExponential p) := by
  intro F
  rw [exponential_D_smul]
  show PowerSeries.derivative k
      ((MvPolynomial.uniqueAlgEquiv k (Fin 1) p : Polynomial k).toPowerSeries *
        PowerSeries.exp k) =
    (MvPolynomial.uniqueAlgEquiv k (Fin 1) (pderiv 0 p + p) : Polynomial k).toPowerSeries *
      PowerSeries.exp k
  have h : MvPolynomial.uniqueAlgEquiv k (Fin 1) (pderiv 0 p) =
      Polynomial.derivative (MvPolynomial.uniqueAlgEquiv k (Fin 1) p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
    | mul_X p i hp =>
      obtain rfl := Subsingleton.elim i 0
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hp, map_mul,
        Polynomial.derivative_mul, MvPolynomial.pderiv_X_self, map_one]
      simp
  rw [Derivation.leibniz, PowerSeries.derivative_exp, PowerSeries.derivative_coe, smul_eq_mul,
    smul_eq_mul, map_add, Polynomial.coe_add, h]
  ring

/-- In characteristic zero the exponential module has no horizontal section other than zero, whereas
`1` is one of the structure sheaf. -/
theorem exponential_no_horizontal_section [Field k] [CharZero k]
    {p : MvPolynomial (Fin 1) k}
    (h : (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • toExponential p = toExponential 0) :
    p = 0 := by
  have h' : pderiv 0 p + p = 0 := (exponential_D_smul p).symm.trans h
  by_contra hp
  obtain ⟨d, hd, hmax⟩ : ∃ d ∈ p.support, ∀ e ∈ p.support, e 0 ≤ d 0 :=
    p.support.exists_max_image (fun d => d 0) (MvPolynomial.support_nonempty.2 hp)
  have hc := congrArg (MvPolynomial.coeff d) h'
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero, MvPolynomial.coeff_pderiv] at hc
  have hz : MvPolynomial.coeff (d + Finsupp.single 0 1) p = 0 := by
    refine MvPolynomial.notMem_support_iff.1 fun hm => ?_
    have := hmax _ hm
    simp at this
  rw [hz] at hc
  simp only [zero_mul, zero_add] at hc
  exact MvPolynomial.mem_support_iff.1 hd hc

/-- The derivative of the generator is the generator. -/
theorem exponential_D_one {k : Type u} [CommRing k] (m : exponential k)
    (hm : m = (1 : MvPolynomial (Fin 1) k)) :
    (WeylAlgebra.D 0 : WeylAlgebra k (Fin 1)) • m = m := by
  subst hm
  exact exponential_D_values.1

/-- The exponential module is `D / D (∂ - 1)`, with `1` as generator. -/
theorem exponential_presentation [CommRing k] :
    (Function.Surjective fun a : WeylAlgebra k (Fin 1) =>
        a • toExponential (1 : MvPolynomial _ k)) ∧
      ∀ a : WeylAlgebra k (Fin 1), a • toExponential (1 : MvPolynomial _ k) = 0 ↔
        a ∈ Ideal.span {(WeylAlgebra.D 0 - 1 : WeylAlgebra k (Fin 1))} := by
  let I := Ideal.span {(WeylAlgebra.D 0 - 1 : WeylAlgebra k (Fin 1))}
  have h1 (p : MvPolynomial (Fin 1) k) :
      WeylAlgebra.ofPolynomial p • toExponential (1 : MvPolynomial _ k) = toExponential p := by
    rw [exponential_ofPolynomial_smul, mul_one]
  have key (a : WeylAlgebra k (Fin 1)) : ∀ p : MvPolynomial (Fin 1) k,
      a * WeylAlgebra.ofPolynomial p - WeylAlgebra.ofPolynomial (a • toExponential p) ∈ I := by
    induction a using FurtherNotions.LanglandsTests.operator_induction with
    | const c =>
      intro p
      rw [← AlgHom.commutes (WeylAlgebra.ofPolynomial (R := k) (σ := Fin 1)),
        exponential_ofPolynomial_smul, ← map_mul]
      exact (sub_self (WeylAlgebra.ofPolynomial (R := k) (algebraMap k _ c * p))).symm ▸ I.zero_mem
    | X i =>
      intro p
      rw [← WeylAlgebra.ofPolynomial_X, exponential_ofPolynomial_smul, ← map_mul]
      exact (sub_self (WeylAlgebra.ofPolynomial (R := k) (MvPolynomial.X i * p))).symm ▸ I.zero_mem
    | D i =>
      intro p
      obtain rfl := Subsingleton.elim i 0
      rw [exponential_D_smul, WeylAlgebra.D_mul_ofPolynomial]
      have := I.mul_mem_left (WeylAlgebra.ofPolynomial p) (Ideal.subset_span rfl)
      convert this using 1
      show _ - WeylAlgebra.ofPolynomial (pderiv 0 p + p) = _
      rw [map_add, mul_sub, mul_one]
      abel
    | mul a b ha hb =>
      intro p
      have h := I.add_mem (I.mul_mem_left a (hb p)) (ha (b • toExponential p))
      rw [mul_sub, sub_add_sub_cancel, ← mul_assoc] at h
      rwa [mul_smul]
    | add a b ha hb =>
      intro p
      have h := I.add_mem (ha p) (hb p)
      rw [add_mul, add_smul]
      convert h using 1
      show _ - WeylAlgebra.ofPolynomial ((show MvPolynomial (Fin 1) k from a • toExponential p) +
        (show MvPolynomial (Fin 1) k from b • toExponential p)) = _
      rw [map_add]
      exact (add_sub_add_comm _ _ _ _)
  refine ⟨fun p => ⟨WeylAlgebra.ofPolynomial p, h1 p⟩, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 := key a 1
    rw [h, map_one, mul_one] at h0
    exact ((congrArg (a - ·) (map_zero WeylAlgebra.ofPolynomial)).trans (sub_zero a)) ▸ h0
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain rfl := hx
      rw [sub_smul, one_smul, exponential_D_values.1, sub_self]
    | zero => rw [zero_smul]
    | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
    | smul r x _ hx => rw [smul_eq_mul, mul_smul, hx, smul_zero]

/-- In characteristic zero the exponential module is simple, and not the structure sheaf. -/
theorem exponential_simple [Field k] [CharZero k] :
    IsSimpleModule (WeylAlgebra k (Fin 1)) (exponential k) ∧
      IsEmpty (exponential k ≅ structureSheaf k (Fin 1)) :=
  ⟨isSimpleModule_exponential k, isEmpty_exponential_iso_structureSheaf k⟩

/-- Addition `𝔸¹ × 𝔸¹ → 𝔸¹`. -/
abbrev addition (k : Type u) [CommRing k] : Fin 1 → MvPolynomial (Fin 1 ⊕ Fin 1) k :=
  fun _ => MvPolynomial.X (.inl 0) + MvPolynomial.X (.inr 0)

/-- The exponential module is multiplicative: its pullback along addition is its external square,
and the inverse image of `1` is `1 ⊠ 1`. -/
theorem exponential_addition [CommRing k] :
    ∃ e : pullback (addition k) (exponential k) ≅ externalProduct (exponential k) (exponential k),
      e.hom.hom (pullbackSection (addition k) (exponential k) (toExponential 1)) =
        externalProductSection (exponential k) (exponential k) (toExponential 1)
          (toExponential 1) :=
  FurtherNotions.LanglandsTests.exists_exponential_iso k

/-- The normalisation among complexes. Addition is smooth of relative dimension one, so the inverse
image `add^*` of complexes of D-modules is the pullback of modules shifted by `-1`. The exponential
module placed in degree `n` satisfies `add^* E ≅ E ⊠ E` exactly for `n = 1`. -/
theorem exponential_degree [CommRing k] [Nontrivial k] (n : ℤ) :
    Nonempty (((CochainComplex.singleFunctor _ n).obj
        (pullback (addition k) (exponential k)))⟦(-1 : ℤ)⟧ ≅
      (CochainComplex.singleFunctor _ (n + n)).obj
        (externalProduct (exponential k) (exponential k))) ↔ n = 1 := by
  refine ⟨fun ⟨e⟩ => by_contra fun hn => ?_, ?_⟩
  · have h : Limits.IsZero (((CochainComplex.singleFunctor _ n).obj
        (pullback (addition k) (exponential k))).X (n + 1 + -1)) :=
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) (n + n) _ (n + 1) (by omega)).of_iso
        ((HomologicalComplex.eval _ _ (n + 1)).mapIso e)
    rw [add_neg_cancel_right] at h
    have h' := ModuleCat.subsingleton_of_isZero
      (h.of_iso (HomologicalComplex.singleObjXSelf (.up ℤ) n _).symm)
    have := (ExponentialPullback.bijective_generate (k := k) (addition k)).1.subsingleton
    exact not_subsingleton (MvPolynomial (Fin 1 ⊕ Fin 1) k) this
  · rintro rfl
    exact FurtherNotions.LanglandsTests.nonempty_exponential_shift_iso k

end AffineDModule

end
