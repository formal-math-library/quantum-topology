import Canon.AlgebraicGeometry.EtaleCohomology.Divisor
import Canon.AlgebraicGeometry.Curve.Correspondence.Jacobian
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Smooth

universe u

open CategoryTheory Order Polynomial
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

namespace Scheme

/-- The cycle of a Weil divisor is supported on points of codimension one. -/
theorem WeilDivisor.toCycle_mem_divisors {X : Scheme.{u}} (D : X.WeilDivisor) :
    D.toCycle ∈ X.divisors := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => simpa only [map_zero] using X.divisors.zero_mem
  | add f g hf hg => simpa only [map_add] using X.divisors.add_mem hf hg
  | single Z n =>
    rw [WeilDivisor.toCycle, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
    refine X.divisors.zsmul_mem ?_ n
    intro x hx
    rw [Function.locallyFinsuppWithin.single_apply] at hx
    split_ifs at hx with h
    · exact h ▸ Z.2
    · exact absurd rfl hx

/-- The cycle of the Weil divisor `n Z` takes the value `n` at the generic point of `Z`. -/
theorem WeilDivisor.toCycle_single_apply {X : Scheme.{u}} (Z : X.PrimeDivisor) (n : ℤ) :
    WeilDivisor.toCycle (Finsupp.single Z n) Z.1 = n := by
  classical
  rw [WeilDivisor.toCycle, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
    Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
    Function.locallyFinsuppWithin.single_apply, if_pos rfl, smul_eq_mul, mul_one]

/-- The point `Spec k` has no prime divisors: its only point has coheight `0`. -/
theorem isEmpty_primeDivisor_spec : IsEmpty (Spec (.of k)).PrimeDivisor := by
  have hs : Subsingleton (Spec (.of k)) :=
    ⟨fun x y ↦ PrimeSpectrum.ext <| by
      have hx : x.asIdeal = ⊥ := by have := x.isPrime; exact Ideal.eq_bot_of_prime _
      have hy : y.asIdeal = ⊥ := by have := y.isPrime; exact Ideal.eq_bot_of_prime _
      rw [hx, hy]⟩
  refine ⟨fun z ↦ ?_⟩
  have h0 : coheight z.1 = 0 := coheight_eq_zero.mpr fun y _ ↦ (Subsingleton.elim y z.1).le
  have h1 := z.2
  rw [h0] at h1
  exact zero_ne_one h1

/-- The point `Spec k` has trivial group of Weil divisors. -/
theorem subsingleton_weilDivisor_spec : Subsingleton (Spec (.of k)).WeilDivisor :=
  have := isEmpty_primeDivisor_spec (k := k)
  ⟨fun _ _ ↦ Finsupp.ext fun Z ↦ isEmptyElim Z⟩

/-- A Weil divisor whose cycle is `div f`, `f ≠ 0`, has trivial divisor class. -/
theorem DivisorClassGroup.mk_eq_zero_of_toCycle_eq_ord {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] (D : X.WeilDivisor) (f : X.functionField) (hf : f ≠ 0)
    (hD : ∀ x, D.toCycle x = ord f x) : (QuotientAddGroup.mk D : X.DivisorClassGroup) = 0 :=
  (QuotientAddGroup.eq_zero_iff D).mpr (AddSubgroup.subset_closure ⟨f, hf, hD⟩)

/-- The degree of `n Z` is `n [κ(Z) : k]`. -/
theorem WeilDivisor.degree_single {X : Scheme.{u}} [X.Over (Spec (.of k))] (Z : X.PrimeDivisor)
    (n : ℤ) : WeilDivisor.degree k (Finsupp.single Z n) =
      n * ((X ↘ Spec (.of k)).residueDegree Z.1 : ℤ) := by
  rw [WeilDivisor.degree, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, smul_eq_mul]

/-- The order of vanishing of `1` is `0`. -/
theorem divisorSanity_ord_one_eq_zero {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) : ord (1 : X.functionField) x = 0 := by
  have h := ord_mul (x := x) (one_ne_zero' X.functionField) one_ne_zero
  rw [mul_one] at h
  omega

/-- The order of vanishing of `f⁻¹` is `-ord f`. -/
theorem divisorSanity_ord_inv_eq_neg {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) {f : X.functionField} (hf : f ≠ 0) : ord f⁻¹ x = -ord f x := by
  have h := ord_mul (x := x) hf (inv_ne_zero hf)
  rw [mul_inv_cancel₀ hf, divisorSanity_ord_one_eq_zero] at h
  omega

/-- The principal Weil divisors are exactly the Weil divisors whose cycle is `div f` for some
`f ≠ 0` (the image of `K^× → Div X` in the source). -/
theorem mem_principalWeilDivisors_iff {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (D : X.WeilDivisor) : D ∈ X.principalWeilDivisors ↔
      ∃ f : X.functionField, f ≠ 0 ∧ ∀ x, D.toCycle x = ord f x := by
  rw [principalWeilDivisors, AddSubgroup.mem_comap, principalDivisors]
  refine ⟨fun h ↦ ?_, fun h ↦ AddSubgroup.subset_closure h⟩
  refine AddSubgroup.closure_induction
    (p := fun c _ ↦ ∃ f : X.functionField, f ≠ 0 ∧ ∀ x, c x = ord f x)
    (fun c hc ↦ hc) ⟨1, one_ne_zero, fun x ↦ ?_⟩ ?_ ?_ h
  · rw [divisorSanity_ord_one_eq_zero, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply]
  · rintro c d - - ⟨f, hf, hcf⟩ ⟨g, hg, hdg⟩
    exact ⟨f * g, mul_ne_zero hf hg, fun x ↦ by
      rw [Function.locallyFinsuppWithin.coe_add, Pi.add_apply, hcf, hdg, ord_mul hf hg]⟩
  · rintro c - ⟨f, hf, hcf⟩
    exact ⟨f⁻¹, inv_ne_zero hf, fun x ↦ by
      rw [Function.locallyFinsuppWithin.coe_neg, Pi.neg_apply, hcf,
        divisorSanity_ord_inv_eq_neg x hf]⟩

/-- The divisor class group of the point `Spec k` is trivial. -/
theorem subsingleton_divisorClassGroup_spec : Subsingleton (Spec (.of k)).DivisorClassGroup := by
  have := subsingleton_weilDivisor_spec (k := k)
  refine ⟨fun a b ↦ ?_⟩
  induction a using QuotientAddGroup.induction_on
  induction b using QuotientAddGroup.induction_on
  exact congrArg _ (Subsingleton.elim _ _)

/-- On a quasi-compact `k`-scheme the degree of a Weil divisor is the degree of its cycle,
`Scheme.degree k X` of `Canon.AlgebraicGeometry.Curve.Correspondence`. -/
theorem WeilDivisor.degree_eq_degree_toCycle {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [CompactSpace X] (D : X.WeilDivisor) :
    WeilDivisor.degree k D = Scheme.degree k X D.toCycle := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single Z n =>
    rw [WeilDivisor.degree_single, Scheme.degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      finsum_eq_single _ Z.1, WeilDivisor.toCycle_single_apply]
    intro x hx
    rw [WeilDivisor.toCycle, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply,
      Function.locallyFinsuppWithin.coe_zsmul, Pi.smul_apply,
      Function.locallyFinsuppWithin.single_apply, if_neg hx, smul_zero, zero_mul]

end Scheme

/-- The rational function field `k(T)` is a function field in one variable over `k`. -/
theorem isFunctionFieldInOneVariable_fractionRing_polynomial :
    Algebra.IsFunctionFieldInOneVariable k (FractionRing k[X]) := by
  refine ⟨?_, ?_⟩
  · have : Algebra.EssFiniteType k[X] (FractionRing k[X]) :=
      .of_isLocalization _ (nonZeroDivisors k[X])
    exact .comp k k[X] (FractionRing k[X])
  · have : Algebra.IsAlgebraic k[X] (FractionRing k[X]) :=
      IsLocalization.isAlgebraic (FractionRing k[X]) (nonZeroDivisors k[X])
    rw [Nat.cast_one, ← trdeg_add_eq (R := k) (S := k[X]) (A := FractionRing k[X]),
      Polynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero]

/-- A function field in one variable is exactly the library's function field of transcendence
degree one (`Canon.FieldTheory.Transcendence.Basic`). -/
theorem isFunctionFieldInOneVariable_iff_isFunctionFieldOfTrdeg_one {K : Type*} [Field K]
    [Algebra k K] :
    Algebra.IsFunctionFieldInOneVariable k K ↔ Algebra.IsFunctionFieldOfTrdeg k K 1 :=
  Iff.rfl

/-- `K` is a function field in one variable over `k` if and only if `K` is finitely generated
over `k` and has transcendence degree one, with finite generation in the source's formulation
`(⊤ : IntermediateField k K).FG`. -/
theorem isFunctionFieldInOneVariable_iff_fg {K : Type*} [Field K] [Algebra k K] :
    Algebra.IsFunctionFieldInOneVariable k K ↔
      (⊤ : IntermediateField k K).FG ∧ Algebra.trdeg k K = 1 := by
  unfold Algebra.IsFunctionFieldInOneVariable Algebra.IsFunctionFieldOfTrdeg
  rw [IntermediateField.fg_top_iff, Nat.cast_one]

/-- `k` is not a function field in one variable over itself (transcendence degree `0`). -/
theorem not_isFunctionFieldInOneVariable_self : ¬ Algebra.IsFunctionFieldInOneVariable k k := by
  rintro ⟨-, h⟩
  rw [trdeg_eq_zero, Nat.cast_one] at h
  exact zero_ne_one h

/-- `k(T₁, T₂)` is not a function field in one variable over `k` (transcendence degree `2`). -/
theorem not_isFunctionFieldInOneVariable_fractionRing_mvPolynomial_two :
    ¬ Algebra.IsFunctionFieldInOneVariable k (FractionRing (MvPolynomial (Fin 2) k)) := by
  rintro ⟨-, h⟩
  have : Algebra.IsAlgebraic (MvPolynomial (Fin 2) k) (FractionRing (MvPolynomial (Fin 2) k)) :=
    IsLocalization.isAlgebraic _ (nonZeroDivisors _)
  rw [← trdeg_add_eq (R := k) (S := MvPolynomial (Fin 2) k)
      (A := FractionRing (MvPolynomial (Fin 2) k)),
    MvPolynomial.trdeg_of_isDomain, trdeg_eq_zero, add_zero, Cardinal.mk_fin,
    Cardinal.lift_natCast, Nat.cast_inj] at h
  exact absurd h (by decide)

namespace IsRegularCurve

noncomputable section

variable (k)

/-- The coordinate ring `k[T]` of the affine line, as a commutative ring. -/
noncomputable def coordRing : CommRingCat.{u} := .of k[X]

instance : IsDomain (coordRing k) := inferInstanceAs (IsDomain k[X])

/-- The inclusion of constants `k → k[T]`. -/
noncomputable def toCoordRing : CommRingCat.of k ⟶ coordRing k :=
  CommRingCat.ofHom (algebraMap k k[X])

/-- The structure morphism `𝔸¹_k = Spec k[T] → Spec k` of the affine line. -/
noncomputable def affineLineHom : Spec (coordRing k) ⟶ Spec (.of k) :=
  Spec.map (toCoordRing k)

instance : GeometricallyReduced (affineLineHom k) := by
  unfold affineLineHom toCoordRing coordRing
  rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  let e : k[X] ⊗[k] K ≃ₐ[k] K[X] :=
    (Algebra.TensorProduct.comm k _ _).trans ((polyEquivTensor k K).symm.restrictScalars k)
  have : _root_.IsReduced (k[X] ⊗[k] K) := isReduced_of_injective e e.injective
  exact ObjectProperty.prop_of_iso _ (pullbackSpecIso k _ K).symm inferInstance

instance : LocallyOfFiniteType (affineLineHom k) := by
  unfold affineLineHom toCoordRing coordRing
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

instance : QuasiCompact (affineLineHom k) := by unfold affineLineHom; infer_instance

instance : IsSeparated (affineLineHom k) := by unfold affineLineHom; infer_instance

instance : Smooth (affineLineHom k) := by
  unfold affineLineHom toCoordRing coordRing
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr ⟨inferInstance, inferInstance⟩

theorem toFunctionField_eq :
    letI : Nonempty (⊤ : (Spec (coordRing k)).Opens) := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (affineLineHom k).appTop ≫
      (Spec (coordRing k)).germToFunctionField ⊤).hom =
      (algebraMap (coordRing k) (Spec (coordRing k)).functionField).comp
        (algebraMap k k[X]) := by
  rw [affineLineHom, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

theorem dimension_affineLineHom : Scheme.dimension (affineLineHom k) = 1 := by
  let K := (Spec (coordRing k)).functionField
  let _ : Algebra k[X] K := inferInstanceAs (Algebra (coordRing k) K)
  let _ : Algebra k K := ((algebraMap k[X] K).comp (algebraMap k k[X])).toAlgebra
  have : IsScalarTower k k[X] K := .of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing k[X] K := inferInstanceAs (IsFractionRing (coordRing k) K)
  have : Algebra.IsAlgebraic k[X] K := IsLocalization.isAlgebraic _ (nonZeroDivisors k[X])
  have h : Algebra.trdeg k K = 1 := by
    rw [← trdeg_add_eq (R := k) (S := k[X]) (A := K), Polynomial.trdeg_of_isDomain,
      trdeg_eq_zero, add_zero]
  unfold Scheme.dimension
  convert h using 2
  exact Algebra.algebra_ext _ _ fun a ↦ congrArg (· a) (toFunctionField_eq k)

theorem isDiscreteValuationRing_stalk_affineLineHom (x : Spec (coordRing k))
    (hx : IsClosed ({x} : Set _)) :
    ∃ _ : IsDomain ((Spec (coordRing k)).presheaf.stalk x),
      IsDiscreteValuationRing ((Spec (coordRing k)).presheaf.stalk x) := by
  let p : Ideal k[X] := x.asIdeal
  have hmax : p.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mp hx
  have hne : p ≠ ⊥ := fun h ↦ Polynomial.not_isField k
    (Ring.isField_iff_maximal_bot.mpr (h ▸ hmax))
  have : p.IsPrime := hmax.isPrime
  let e : (Spec (coordRing k)).presheaf.stalk x ≃+* Localization.AtPrime p :=
    (Spec.stalkIso (coordRing k) x).commRingCatIsoToRingEquiv
  have : IsDomain (Localization.AtPrime p) :=
    IsLocalization.isDomain_localization p.primeCompl_le_nonZeroDivisors
  have : IsDiscreteValuationRing (Localization.AtPrime p) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] hne _
  have hdom : IsDomain ((Spec (coordRing k)).presheaf.stalk x) :=
    Function.Injective.isDomain e.toRingHom e.injective
  exact ⟨hdom, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm⟩

end

end IsRegularCurve

variable (k) in

open MonoidalCategory MonObj in
/-- Agreement of `Scheme.JacobianModel` with the source's Jacobian variety: a Jacobian model is an
abelian variety `J` over `k` (a proper smooth integral group scheme) together with a group
isomorphism `J(k) ≅ Pic⁰(X)`. (The model carries more, the Abel–Jacobi map and its Albanese
property, which pins `J` down; the dimension `g` clause is a theorem outside this import closure.)
Catalogue: nt-con-jacobian-variety. -/
theorem jacobianModel_isProper_smooth_isIntegral_points {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [CompactSpace X] [IsIntegral X] [IsLocallyNoetherian X]
    (M : Scheme.JacobianModel k X) :
    IsProper M.J.hom ∧ Smooth M.J.hom ∧ IsIntegral M.J.left ∧
      ∃ e : (𝟙_ (Over (Spec (.of k))) ⟶ M.J) ≃ Scheme.PicZero k X,
        ∀ x y, e (x * y) = e x + e y :=
  ⟨M.isProper, M.smooth, M.isIntegral, M.pointsEquiv, M.map_mul⟩

/-- Agreement of Mathlib's `Scheme.ord` with the source's `ord_Z`: at the generic point `z` of a
prime divisor `Z` whose local ring `𝒪_{X,z}` is a discrete valuation ring (as on a normal `X`),
`ord_Z(f) = n` exactly when `f ∈ k(X)^×` has valuation `exp (-n)` for the normalised discrete
valuation of `k(X)` attached to the maximal ideal of `𝒪_{X,z}`.
Catalogue: nt-con-order-of-vanishing-along-a-divisor. -/
theorem ord_eq_iff_valuation_stalk_eq_exp_neg {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] {z : X} (hz : coheight z = 1)
    [IsDiscreteValuationRing (X.presheaf.stalk z)] {f : X.functionField} (hf : f ≠ 0) (n : ℤ) :
    Scheme.ord f z = n ↔
      (IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk z)).valuation X.functionField f =
        WithZero.exp (-n) := by
  rw [Scheme.ord_eq_iff hz hf]
  change Ring.ordFrac (X.presheaf.stalk z) f = _ ↔ _
  rw [Ring.ordFrac_eq_valuation_inv, inv_eq_iff_eq_inv, WithZero.exp_neg]
  rfl

end AlgebraicGeometry
