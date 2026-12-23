import Canon.Lemmas.DerivedGeometry.SmoothCrystals.PrincipalParts
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Principal parts of a smooth algebra

The principal parts of a polynomial algebra are a truncated polynomial algebra in the differences
of the variables, so they are free of finite rank. Hence those of a smooth algebra are finitely
presented and projective: locally the algebra is étale over a polynomial algebra.

## Main results

* `PrincipalParts.polynomialEquiv`: the truncated polynomial algebra.
* `PrincipalParts.projective`, `PrincipalParts.finitePresentation`: the case of a smooth algebra.
-/

noncomputable section

open TensorProduct MvPolynomial

namespace DerivedGeometry.SmoothCrystals

universe u v w

/-- The polynomials of degree at most `n` represent the quotient by the `n + 1`-st power of the
ideal of the variables. -/
theorem isCompl_pow_idealOfVars (σ : Type w) (A : Type v) [CommRing A] (n : ℕ) :
    IsCompl ((idealOfVars σ A ^ (n + 1)).restrictScalars A)
      (restrictSupport A {d : σ →₀ ℕ | d.degree ≤ n}) := by
  classical
  constructor
  · rw [Submodule.disjoint_def]
    intro p hp hp'
    rw [Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff] at hp
    rw [mem_restrictSupport_iff] at hp'
    refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun d hd => ?_)
    have h₁ := hp d hd
    have h₂ : d.degree ≤ n := hp' hd
    omega
  · rw [codisjoint_iff, eq_top_iff]
    intro p _
    induction p using MvPolynomial.induction_on' with
    | monomial d a =>
      by_cases hd : d.degree ≤ n
      · exact Submodule.mem_sup_right ((monomial_mem_restrictSupport A).2 (Or.inl hd))
      · refine Submodule.mem_sup_left ?_
        rw [Submodule.restrictScalars_mem, mem_pow_idealOfVars_iff]
        intro e he
        obtain rfl := Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)
        omega
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)

/-- The polynomial algebra truncated above degree `n`. -/
def Truncated (σ : Type w) (A : Type v) [CommRing A] (n : ℕ) : Type max w v :=
  MvPolynomial σ A ⧸ idealOfVars σ A ^ (n + 1)

namespace Truncated

variable (σ : Type w) (A : Type v) [CommRing A] (n : ℕ)

instance : CommRing (Truncated σ A n) :=
  inferInstanceAs (CommRing (MvPolynomial σ A ⧸ idealOfVars σ A ^ (n + 1)))

variable {A₀ A₁ : Type*} [CommRing A₀] [CommRing A₁] [Algebra A₀ A] [Algebra A₁ A]

instance : Algebra A₀ (Truncated σ A n) :=
  inferInstanceAs (Algebra A₀ (MvPolynomial σ A ⧸ idealOfVars σ A ^ (n + 1)))

instance [Algebra A₀ A₁] [IsScalarTower A₀ A₁ A] : IsScalarTower A₀ A₁ (Truncated σ A n) :=
  inferInstanceAs (IsScalarTower A₀ A₁ (MvPolynomial σ A ⧸ idealOfVars σ A ^ (n + 1)))

/-- The quotient map to truncated polynomials. -/
def mk : MvPolynomial σ A →ₐ[A] Truncated σ A n :=
  Ideal.Quotient.mkₐ A (idealOfVars σ A ^ (n + 1))

/-- The quotient map to truncated polynomials is surjective. -/
theorem mk_surjective : Function.Surjective (mk σ A n) :=
  Ideal.Quotient.mk_surjective

/-- The image of the ideal of the variables has vanishing `n + 1`-st power. -/
theorem map_idealOfVars_pow : (idealOfVars σ A).map (mk σ A n) ^ (n + 1) = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
  exact Ideal.mk_ker.ge

variable {σ A n} {B : Type*} [CommRing B] [Algebra A B]

/-- The map out of truncated polynomials given by values of the variables. -/
def lift (x : σ → B) (h : Ideal.span (Set.range x) ^ (n + 1) = ⊥) : Truncated σ A n →ₐ[A] B :=
  Ideal.Quotient.liftₐ _ (aeval x) fun y hy => by
    have hy' := Ideal.mem_map_of_mem (aeval x : MvPolynomial σ A →ₐ[A] B) hy
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at hy'
    have he : (⇑(aeval x : MvPolynomial σ A →ₐ[A] B) ∘ MvPolynomial.X) = x := by
      funext i
      simp
    rwa [he, h, Ideal.mem_bot] at hy'

/-- `Truncated.lift` on the classes of polynomials. -/
@[simp]
theorem lift_mk (x : σ → B) (h : Ideal.span (Set.range x) ^ (n + 1) = ⊥)
    (p : MvPolynomial σ A) : lift x h (mk σ A n p) = aeval x p := rfl

/-- Maps out of truncated polynomials agree when they agree on the variables. -/
theorem algHom_ext {u v : Truncated σ A n →ₐ[A] B}
    (h : ∀ i, u (mk σ A n (MvPolynomial.X i)) = v (mk σ A n (MvPolynomial.X i))) : u = v := by
  refine AlgHom.ext fun y => ?_
  obtain ⟨p, rfl⟩ := mk_surjective σ A n y
  exact DFunLike.congr_fun (MvPolynomial.algHom_ext (f := u.comp (mk σ A n))
    (g := v.comp (mk σ A n)) h) p

/-- A truncated polynomial algebra in finitely many variables is finite free. -/
theorem finite_free [Finite σ] :
    Module.Finite A (Truncated σ A n) ∧ Module.Free A (Truncated σ A n) := by
  have : Finite {d : σ →₀ ℕ | d.degree ≤ n} := (Finsupp.finite_of_degree_le n).to_subtype
  let e : restrictSupport A {d : σ →₀ ℕ | d.degree ≤ n} ≃ₗ[A] Truncated σ A n :=
    (Submodule.quotientEquivOfIsCompl _ _ (isCompl_pow_idealOfVars σ A n)).symm ≪≫ₗ
      Submodule.Quotient.restrictScalarsEquiv A _
  let b := (basisRestrictSupport A {d : σ →₀ ℕ | d.degree ≤ n}).map e
  exact ⟨Module.Finite.of_basis b, Module.Free.of_basis b⟩

end Truncated

namespace PrincipalParts

section Polynomial

variable (k : Type u) [CommRing k] (σ : Type w) (n : ℕ)

/-- The translation `X i ↦ X i + e i` into the truncated polynomial algebra. -/
def translate : MvPolynomial σ k →ₐ[k] Truncated σ (MvPolynomial σ k) n :=
  aeval fun i => algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i) +
    Truncated.mk σ (MvPolynomial σ k) n (MvPolynomial.X i)

/-- The translation moves every element by an element of the ideal of the variables. -/
theorem translate_sub_mem (p : MvPolynomial σ k) :
    translate k σ n p - algebraMap (MvPolynomial σ k) (Truncated σ (MvPolynomial σ k) n) p ∈
      (idealOfVars σ (MvPolynomial σ k)).map (Truncated.mk σ (MvPolynomial σ k) n) := by
  let I := (idealOfVars σ (MvPolynomial σ k)).map (Truncated.mk σ (MvPolynomial σ k) n)
  rw [← Ideal.Quotient.eq]
  have h : (Ideal.Quotient.mkₐ k I).comp (translate k σ n) =
      (Ideal.Quotient.mkₐ k I).comp
        (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Truncated σ (MvPolynomial σ k) n)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, translate, aeval_X, Ideal.Quotient.mkₐ_eq_mk, map_add,
      IsScalarTower.coe_toAlgHom']
    rw [add_eq_left, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩)
  exact DFunLike.congr_fun h p

/-- The translation is close to the structure map. -/
theorem span_translate_sub_pow :
    Ideal.span (Set.range fun p => translate k σ n p -
      algebraMap (MvPolynomial σ k) (Truncated σ (MvPolynomial σ k) n) p) ^ (n + 1) = ⊥ := by
  refine le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.span_le.2 ?_) _).trans
    (Truncated.map_idealOfVars_pow σ (MvPolynomial σ k) n).le)
  rintro _ ⟨p, rfl⟩
  exact translate_sub_mem k σ n p

/-- The map from the principal parts of a polynomial algebra to truncated polynomials. -/
def toTruncated :
    PrincipalParts k (MvPolynomial σ k) n →ₐ[MvPolynomial σ k]
      Truncated σ (MvPolynomial σ k) n :=
  liftAlgebra (translate k σ n) (span_translate_sub_pow k σ n)

/-- The map from truncated polynomials to the principal parts, sending a variable to the
difference of its two images. -/
def ofTruncated :
    Truncated σ (MvPolynomial σ k) n →ₐ[MvPolynomial σ k]
      PrincipalParts k (MvPolynomial σ k) n :=
  Truncated.lift (fun i => incl k _ n (MvPolynomial.X i) -
    algebraMap (MvPolynomial σ k) _ (MvPolynomial.X i))
    (le_bot_iff.1 ((Ideal.pow_right_mono (Ideal.span_mono (by
      rintro _ ⟨i, rfl⟩
      exact ⟨MvPolynomial.X i, rfl⟩)) (n + 1)).trans
      (span_incl_sub_pow (k := k) (R := MvPolynomial σ k) (n := n)).le))

/-- The principal parts of a polynomial algebra are truncated polynomials. -/
def polynomialEquiv :
    PrincipalParts k (MvPolynomial σ k) n ≃ₐ[MvPolynomial σ k]
      Truncated σ (MvPolynomial σ k) n :=
  AlgEquiv.ofAlgHom (toTruncated k σ n) (ofTruncated k σ n)
    (by
      refine Truncated.algHom_ext fun i => ?_
      simp [ofTruncated, toTruncated, translate])
    (by
      refine AlgHom.coe_ringHom_injective (ringHom_ext (fun r => ?_) fun r => ?_)
      · simp
      have h : ((ofTruncated k σ n).restrictScalars k).comp (translate k σ n) =
          incl k (MvPolynomial σ k) n := by
        refine MvPolynomial.algHom_ext fun i => ?_
        simp [ofTruncated, translate]
      have h' : toTruncated k σ n (incl k (MvPolynomial σ k) n r) = translate k σ n r :=
        liftAlgebra_incl _ _ r
      simp only [AlgHom.coe_toRingHom, AlgHom.comp_apply, AlgHom.id_apply, h']
      exact DFunLike.congr_fun h r)

end Polynomial

section Smooth

variable (k : Type u) [CommRing k] (R : Type v) [CommRing R] [Algebra k R] (n : ℕ)

/-- The principal parts of an algebra which is étale over a polynomial algebra in finitely many
variables are finite free. -/
theorem finite_free_of_etale_polynomial (σ : Type w) [Finite σ] [Algebra (MvPolynomial σ k) R]
    [IsScalarTower k (MvPolynomial σ k) R] [Algebra.FormallyEtale (MvPolynomial σ k) R] :
    Module.Finite R (PrincipalParts k R n) ∧ Module.Free R (PrincipalParts k R n) := by
  obtain ⟨_, _⟩ := Truncated.finite_free (σ := σ) (A := MvPolynomial σ k) (n := n)
  have := Module.Finite.equiv (polynomialEquiv k σ n).symm.toLinearEquiv
  have := Module.Free.of_equiv (polynomialEquiv k σ n).symm.toLinearEquiv
  exact ⟨Module.Finite.equiv (baseChangeEquiv k (MvPolynomial σ k) R n).toLinearEquiv,
    Module.Free.of_equiv (baseChangeEquiv k (MvPolynomial σ k) R n).toLinearEquiv⟩

variable [Algebra.Smooth k R]

/-- Near every point the base change of the principal parts of a smooth algebra is finite free. -/
theorem exists_span_eq_top_finite_free :
    ∃ s : Set R, Ideal.span s = ⊤ ∧ ∀ x ∈ s,
      Module.Finite (Localization.Away x) (Localization.Away x ⊗[R] PrincipalParts k R n) ∧
        Module.Free (Localization.Away x) (Localization.Away x ⊗[R] PrincipalParts k R n) := by
  obtain ⟨s, hs, hsmooth⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k R
  refine ⟨s, hs, fun x hx => ?_⟩
  have := hsmooth x hx
  obtain ⟨d, g, hg, hge⟩ := RingHom.IsStandardSmooth.exists_etale_mvPolynomial
    (f := algebraMap k (Localization.Away x))
    (RingHom.isStandardSmooth_algebraMap.2 (hsmooth x hx))
  let := g.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) (Localization.Away x) :=
    IsScalarTower.of_algebraMap_eq' hg.symm
  have : Algebra.Etale (MvPolynomial (Fin d) k) (Localization.Away x) :=
    RingHom.etale_algebraMap.1 hge
  obtain ⟨_, _⟩ := finite_free_of_etale_polynomial k (Localization.Away x) n (Fin d)
  have : Algebra.FormallyEtale R (Localization.Away x) :=
    Algebra.FormallyEtale.of_isLocalization (Submonoid.powers x)
  exact ⟨Module.Finite.equiv (baseChangeEquiv k R (Localization.Away x) n).symm.toLinearEquiv,
    Module.Free.of_equiv (baseChangeEquiv k R (Localization.Away x) n).symm.toLinearEquiv⟩

/-- The principal parts of a smooth algebra are finitely presented. -/
instance finitePresentation : Module.FinitePresentation R (PrincipalParts k R n) := by
  obtain ⟨s, hs, h⟩ := exists_span_eq_top_finite_free k R n
  refine Module.FinitePresentation.of_localizationSpan' s hs
    (Rₚ := fun g : s => Localization.Away g.1)
    (Mₚ := fun g : s => Localization.Away g.1 ⊗[R] PrincipalParts k R n)
    (fun g => TensorProduct.mk R (Localization.Away g.1) (PrincipalParts k R n) 1) fun g => ?_
  have := (h g.1 g.2).1
  have := (h g.1 g.2).2
  exact Module.finitePresentation_of_projective _ _

/-- The principal parts of a smooth algebra are flat. -/
instance flat : Module.Flat R (PrincipalParts k R n) := by
  obtain ⟨s, hs, h⟩ := exists_span_eq_top_finite_free k R n
  refine Module.flat_of_isLocalized_span R (PrincipalParts k R n) s hs
    (fun g : s => Localization.Away g.1 ⊗[R] PrincipalParts k R n)
    (fun g => TensorProduct.mk R (Localization.Away g.1) (PrincipalParts k R n) 1) fun g => ?_
  have := (h g.1 g.2).2
  exact Module.Flat.trans R (Localization.Away g.1) _

/-- The principal parts of a smooth algebra are projective. -/
instance projective : Module.Projective R (PrincipalParts k R n) :=
  Module.Flat.projective_of_finitePresentation

end Smooth

end PrincipalParts

end DerivedGeometry.SmoothCrystals
