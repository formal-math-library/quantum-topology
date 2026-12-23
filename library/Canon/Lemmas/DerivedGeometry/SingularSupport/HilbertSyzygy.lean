import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Hilbert's syzygy theorem

Every module over a polynomial ring in `n` variables over a field has projective dimension at most
`n`. One variable is added by the characteristic sequence of a module `M` over `R[X]`,
`0 → M[X] → M[X] → M → 0`.

* `Polynomial.hasProjectiveDimensionLE_succ`: one more variable costs one.
* `MvPolynomial.hasProjectiveDimensionLE`: the theorem.
-/

open CategoryTheory Polynomial

universe u v

namespace PolynomialModule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R[X] M]
  [IsScalarTower R R[X] M]

/-- The operator `X ⊗ 1 - 1 ⊗ x` of the characteristic sequence. -/
noncomputable def charMap : PolynomialModule R M →ₗ[R[X]] PolynomialModule R M where
  toFun q := (X : R[X]) • q - map R ((LinearMap.lsmul R[X] M X).restrictScalars R) q
  map_add' p q := by simp only [smul_add, map_add]; abel
  map_smul' f q := by
    rw [RingHom.id_apply, smul_sub, smul_comm X f, map_smul]
    simp

theorem charMap_coeff (q : PolynomialModule R M) (n : ℕ) :
    (charMap q).coeff n = (if 1 ≤ n then q.coeff (n - 1) else 0) - (X : R[X]) • q.coeff n := by
  have hsub : ∀ a b : PolynomialModule R M, (a - b).coeff = a.coeff - b.coeff := fun a b =>
    map_sub coeffAddEquiv a b
  change (((X : R[X]) • q) - map R ((LinearMap.lsmul R[X] M X).restrictScalars R) q).coeff n = _
  rw [hsub, Finsupp.sub_apply, ← monomial_one_one_eq_X, monomial_smul_apply, one_smul]
  simp [map]

theorem charMap_single (i : ℕ) (m : M) :
    charMap (single R i m) = single R (i + 1) m - single R i ((X : R[X]) • m) := by
  simp [charMap, ← monomial_one_one_eq_X, add_comm 1 i]

/-- Evaluation of `M[X]` at the operator `X`. -/
noncomputable def evalX : PolynomialModule R M →ₗ[R] M :=
  Finsupp.lsum R (fun i => (LinearMap.lsmul R[X] M (X ^ i)).restrictScalars R) ∘ₗ
    (coeffLinearEquiv R R).toLinearMap

@[simp]
theorem evalX_single (i : ℕ) (m : M) : evalX (single R i m) = (X ^ i : R[X]) • m := by
  simp [evalX]

theorem evalX_smul (f : R[X]) (q : PolynomialModule R M) : evalX (f • q) = f • evalX q := by
  induction q using induction_linear with
  | zero => simp
  | add p q hp hq => simp [smul_add, hp, hq]
  | single i m =>
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp [add_smul, hp, hq]
    | monomial j r =>
      rw [monomial_smul_single, evalX_single, evalX_single, smul_smul, ← C_mul_X_pow_eq_monomial,
        mul_assoc, ← pow_add, ← smul_smul, ← algebraMap_smul R[X] r m, smul_comm]
      rfl

/-- Evaluation, as a map of `R[X]`-modules. -/
noncomputable def charEval : PolynomialModule R M →ₗ[R[X]] M where
  toFun := evalX
  map_add' := map_add evalX
  map_smul' := evalX_smul

theorem charEval_surjective : Function.Surjective (charEval : PolynomialModule R M →ₗ[R[X]] M) :=
  fun m => ⟨single R 0 m, by simp [charEval]⟩

theorem charMap_injective :
    Function.Injective (charMap : PolynomialModule R M →ₗ[R[X]] PolynomialModule R M) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  ext n
  rw [coeff_zero, Finsupp.zero_apply]
  by_contra hn
  obtain ⟨b, hb⟩ := q.coeff.support.bddAbove
  have step : ∀ n, q.coeff n = (X : R[X]) • q.coeff (n + 1) := fun n => by
    have h := charMap_coeff q (n + 1)
    rw [hq] at h
    simpa [sub_eq_zero] using h.symm
  have hzero : ∀ j n, b < n + j → q.coeff n = 0 := by
    intro j
    induction j with
    | zero =>
      intro n h
      by_contra h'
      exact absurd (hb (Finsupp.mem_support_iff.2 h')) (by simpa using h)
    | succ j ih => intro n h; rw [step n, ih (n + 1) (by omega), smul_zero]
  exact hn (hzero (b + 1) n (by omega))

theorem charMap_exact :
    Function.Exact (charMap : PolynomialModule R M →ₗ[R[X]] PolynomialModule R M)
      (charEval : PolynomialModule R M →ₗ[R[X]] M) := by
  have hcomp : ∀ q, evalX (charMap (R := R) (M := M) q) = 0 := fun q => by
    induction q using induction_linear with
    | zero => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | single i m => simp [charMap_single, map_sub, pow_succ, smul_smul]
  have hred : ∀ q : PolynomialModule R M, ∃ p, q = single R 0 (evalX q) + charMap p := by
    intro q
    induction q using induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by conv_lhs => rw [ha, hb]
                       simp only [map_add, single_add]; abel⟩
    | single i m =>
      induction i generalizing m with
      | zero => exact ⟨0, by simp⟩
      | succ i ih =>
        obtain ⟨p, hp⟩ := ih ((X : R[X]) • m)
        refine ⟨p + single R i m, ?_⟩
        rw [map_add, charMap_single, evalX_single, ← add_assoc]
        rw [evalX_single, smul_smul, ← pow_succ] at hp
        rw [← hp]; abel
  refine fun q => ⟨fun hq => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := hred q
    exact ⟨p, by rw [hp, show evalX q = 0 from hq, single_zero, zero_add]⟩
  · rintro ⟨p, rfl⟩
    exact hcomp p

end PolynomialModule

namespace Polynomial

variable {R : Type u} [CommRing R]

/-- Adjoining a variable does not raise the projective dimension of an extended module. -/
theorem hasProjectiveDimensionLE_polynomialModule (d : ℕ) (N : ModuleCat.{max u v} R)
    [h : HasProjectiveDimensionLE N d] :
    HasProjectiveDimensionLE (ModuleCat.of R[X] (PolynomialModule R N)) d := by
  induction d generalizing N with
  | zero =>
    have := (IsProjective.iff_projective N).2 ((projective_iff_hasProjectiveDimensionLE_zero N).2 h)
    have : Module.Projective R[X] (PolynomialModule R N) :=
      Module.Projective.of_equiv (PolynomialModule.polynomialTensorProductLEquivPolynomialModule R N)
    exact (projective_iff_hasProjectiveDimensionLE_zero _).1
      ((IsProjective.iff_projective (PolynomialModule R N)).1 this)
  | succ d ih =>
    let S := N.projectiveShortComplex
    have hS : S.ShortExact := N.shortExact_projectiveShortComplex
    have hS₁ : HasProjectiveDimensionLE S.X₁ d :=
      (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).1 h
    have hlin : ∀ {A B : Type max u v} [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B]
        (g : A →ₗ[R] B) (f : R[X]) (q : PolynomialModule R A),
        PolynomialModule.map R g (f • q) = f • PolynomialModule.map R g q := by
      intros; rw [PolynomialModule.map_smul]; simp
    let F : PolynomialModule R S.X₁ →ₗ[R[X]] PolynomialModule R S.X₂ :=
      { toFun := PolynomialModule.map R S.f.hom
        map_add' := map_add _
        map_smul' := hlin _ }
    let G : PolynomialModule R S.X₂ →ₗ[R[X]] PolynomialModule R N :=
      { toFun := PolynomialModule.map R S.g.hom
        map_add' := map_add _
        map_smul' := hlin _ }
    have hf : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective _).1 hS.mono_f
    have hg : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective _).1 hS.epi_g
    have hFinj : Function.Injective F := fun a b hab =>
      PolynomialModule.coeff_injective
        (Finsupp.mapRange_injective _ (map_zero _) hf (congrArg PolynomialModule.coeff hab))
    have hGsurj : Function.Surjective G := fun q => by
      obtain ⟨p, hp⟩ := Finsupp.mapRange_surjective _ (map_zero _) hg q.coeff
      exact ⟨.ofCoeff R p, PolynomialModule.ext hp⟩
    have hFG : Function.Exact F G := by
      have hexact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact
      intro q
      constructor
      · intro hq
        have hc : ∀ n, ∃ a, S.f.hom a = q.coeff n := fun n => (hexact _).1
          (DFunLike.congr_fun (congrArg PolynomialModule.coeff hq) n)
        choose c hc using hc
        classical
        refine ⟨.ofCoeff R (Finsupp.onFinset q.coeff.support
          (fun n => if q.coeff n = 0 then 0 else c n) fun n hn => ?_), ?_⟩
        · by_contra h
          simp [Finsupp.notMem_support_iff.1 h] at hn
        · refine PolynomialModule.ext (Finsupp.ext fun n => ?_)
          by_cases h : q.coeff n = 0
          · simp [F, PolynomialModule.map, h]
          · simpa [F, PolynomialModule.map, h] using hc n
      · rintro ⟨p, rfl⟩
        refine PolynomialModule.ext (Finsupp.ext fun n => ?_)
        simp [F, G, PolynomialModule.map, hexact.apply_apply_eq_zero]
    have : Module.Projective R[X] (PolynomialModule R S.X₂) :=
      Module.Projective.of_equiv
        (PolynomialModule.polynomialTensorProductLEquivPolynomialModule R S.X₂)
    exact (ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero F G hFG.linearMap_comp_eq_zero) hFG hFinj hGsurj
      ).hasProjectiveDimensionLT_X₃ _ (ih S.X₁)
        (have := projective_iff_hasProjectiveDimensionLT_one.1
          ((IsProjective.iff_projective (PolynomialModule R S.X₂)).1 this)
         hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega))

/-- If all `R`-modules have projective dimension at most `d`, all `R[X]`-modules have projective
dimension at most `d + 1`. -/
theorem hasProjectiveDimensionLE_succ {d : ℕ}
    (hR : ∀ N : ModuleCat.{max u v} R, HasProjectiveDimensionLE N d)
    (M : ModuleCat.{max u v} R[X]) : HasProjectiveDimensionLE M (d + 1) := by
  let : Module R M := Module.compHom M (Polynomial.C : R →+* R[X])
  have : IsScalarTower R R[X] M :=
    ⟨fun r p m => show ((r • p) • m : M) = C r • p • m by rw [Polynomial.smul_eq_C_mul, mul_smul]⟩
  have := hR (ModuleCat.of R M)
  have hd := hasProjectiveDimensionLE_polynomialModule.{u, v} d (ModuleCat.of R M)
  exact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero PolynomialModule.charMap PolynomialModule.charEval
      PolynomialModule.charMap_exact.linearMap_comp_eq_zero)
    PolynomialModule.charMap_exact PolynomialModule.charMap_injective
    PolynomialModule.charEval_surjective).hasProjectiveDimensionLT_X₃ _ hd
      (hasProjectiveDimensionLT_of_ge _ (d + 1) (d + 2) (by omega))

end Polynomial

namespace MvPolynomial

/-- A ring isomorphism transports a bound on all projective dimensions. -/
theorem _root_.ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv {R R' : Type u} [CommRing R]
    [CommRing R'] (e : R ≃+* R') {d : ℕ}
    (h : ∀ N : ModuleCat.{max u v} R, HasProjectiveDimensionLE N d)
    (M : ModuleCat.{max u v} R') : HasProjectiveDimensionLE M d := by
  let : Module R M := Module.compHom M (e : R →+* R')
  let : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    RingHomInvPair.of_ringEquiv e
  let : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    RingHomInvPair.of_ringEquiv e.symm
  have := h (ModuleCat.of R M)
  let e' : (ModuleCat.of R M) ≃ₛₗ[RingHomClass.toRingHom e] M :=
    { AddEquiv.refl M with map_smul' := fun _ _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e e' d

/-- **Hilbert's syzygy theorem**: over a polynomial ring in `n` variables over a field every module
has projective dimension at most `n`. -/
theorem hasProjectiveDimensionLE (k : Type u) [Field k] (n : ℕ)
    (M : ModuleCat.{max u v} (MvPolynomial (Fin n) k)) : HasProjectiveDimensionLE M n := by
  induction n with
  | zero =>
    refine ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{u, v}
      (isEmptyAlgEquiv k (Fin 0)).symm.toRingEquiv (fun N => ?_) M
    exact (projective_iff_hasProjectiveDimensionLE_zero N).1
      ((IsProjective.iff_projective N).1
        (Module.Projective.of_basis (Module.Basis.ofVectorSpace k N)))
  | succ n ih =>
    exact ModuleCat.forall_hasProjectiveDimensionLE_of_ringEquiv.{u, v}
      (finSuccEquiv k n).symm.toRingEquiv (Polynomial.hasProjectiveDimensionLE_succ.{u, v} ih) M

end MvPolynomial
