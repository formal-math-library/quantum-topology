import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.Topology.Instances.Nat

/-!
# Geometrically reduced schemes over a field: a criterion, locality, and examples

For a field `k`:

* `Spec A ⟶ Spec k` is geometrically reduced exactly when `K ⊗[k] A` is reduced for every field
  extension `K` of `k`; being geometrically reduced passes to open subschemes and can be checked
  on an open cover of the source;
* polynomial rings (in any set of variables) and `k × k` stay reduced after every extension of
  the base field; the polynomial ring in countably many variables is not of finite type;
* a finitely generated `k`-algebra `A` such that `kᵃˡ ⊗[k] A` is reduced stays reduced after
  every extension of the base field (over an algebraically closed field, the characters of a
  finitely generated reduced algebra separate its elements);
* in characteristic `p`, the rings `k[T]/(Tᵖ - a)` and `k[X, Y]/(Xᵖ + Yᵖ + a)` acquire a nonzero
  nilpotent over an algebraically closed extension of `k`; over the field `F(t)` of rational
  functions the polynomial `T² - t` is irreducible;
* the disjoint union of countably many copies of the point `Spec k` is locally of finite type
  and geometrically reduced over `Spec k`, and is not quasi-compact.
-/

universe u v w

open CategoryTheory Limits TensorProduct

namespace AlgebraicGeometry.FieldExamples

variable {k : Type u} [Field k]

/-! ### The affine criterion and locality on the source -/

/-- `Spec A ⟶ Spec k` is geometrically reduced exactly when `K ⊗[k] A` is a reduced ring for
every field extension `K` of `k`. -/
theorem geometricallyReduced_Spec_map_iff (A : Type u) [CommRing A] [Algebra k A] :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      ∀ (K : Type u) [Field K] [Algebra k K], _root_.IsReduced (K ⊗[k] A) := by
  rw [GeometricallyReduced.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [← affine_isReduced_iff (CommRingCat.of (K ⊗[k] A))]
  have e : pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) ≅ Spec (CommRingCat.of (K ⊗[k] A)) :=
    pullbackSpecIso k A K ≪≫ Scheme.Spec.mapIso
      (RingEquiv.toCommRingCatIso (Algebra.TensorProduct.comm k K A).toRingEquiv).op
  exact ⟨fun h => isReduced_of_isOpenImmersion e.inv, fun h => isReduced_of_isOpenImmersion e.hom⟩

/-- An open subscheme of a geometrically reduced scheme is geometrically reduced. -/
theorem geometricallyReduced_comp_of_isOpenImmersion {U X S : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] (f : X ⟶ S) [GeometricallyReduced f] : GeometricallyReduced (j ≫ f) := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have hp := IsPullback.of_hasPullback f y
  let l : Z ⟶ pullback f y := pullback.lift (fst ≫ j) snd (by rw [Category.assoc, h.w])
  have h1 : l ≫ pullback.fst f y = fst ≫ j := pullback.lift_fst _ _ _
  have h2 : l ≫ pullback.snd f y = snd := pullback.lift_snd _ _ _
  have hl : IsPullback fst l j (pullback.fst f y) := IsPullback.of_bot (h2 ▸ h) h1.symm hp
  have : IsOpenImmersion l := MorphismProperty.of_isPullback hl inferInstance
  have : IsReduced (pullback f y) :=
    GeometricallyReduced.geometrically_isReduced (f := f) y _ _ hp
  exact isReduced_of_isOpenImmersion l

/-- A morphism is geometrically reduced as soon as its restrictions to the members of an open
cover of the source are. -/
theorem geometricallyReduced_of_openCover {X S : Scheme.{u}} (f : X ⟶ S) (𝒰 : X.OpenCover)
    (h𝒰 : ∀ i, GeometricallyReduced (𝒰.f i ≫ f)) : GeometricallyReduced f := by
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  refine @IsReduced.of_openCover Z (𝒰.pullback₁ fst) fun i => ?_
  have h1 := IsPullback.of_hasPullback fst (𝒰.f i)
  exact (h𝒰 i).geometrically_isReduced y (pullback.snd fst (𝒰.f i))
    (pullback.fst fst (𝒰.f i) ≫ snd) (h1.flip.paste_vert h)

set_option backward.isDefEq.respectTransparency.types false in
/-- Over an affine base, a morphism is quasi-compact exactly when its source is a quasi-compact
space. -/
theorem quasiCompact_iff_compactSpace {X Y : Scheme.{u}} [IsAffine Y] (f : X ⟶ Y) :
    QuasiCompact f ↔ CompactSpace X :=
  HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)

/-- `Spec A ⟶ Spec k` is locally of finite type exactly when `A` is a finitely generated
`k`-algebra. -/
theorem locallyOfFiniteType_Spec_map_iff (A : Type u) [CommRing A] [Algebra k A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      Algebra.FiniteType k A := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType.{u})]
  exact RingHom.finiteType_algebraMap

/-! ### Rings that stay reduced -/

/-- A polynomial ring over `k` stays reduced after every extension of the base field. -/
theorem isReduced_tensorProduct_mvPolynomial (σ : Type*) (K : Type v) [Field K] [Algebra k K] :
    _root_.IsReduced (K ⊗[k] MvPolynomial σ k) :=
  isReduced_of_injective (MvPolynomial.algebraTensorAlgEquiv k K (σ := σ)).toRingHom
    (MvPolynomial.algebraTensorAlgEquiv k K).injective

/-- `Spec` of a polynomial ring over `k` is geometrically reduced over `Spec k`. -/
theorem geometricallyReduced_Spec_mvPolynomial (σ : Type) :
    GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k)))) :=
  (geometricallyReduced_Spec_map_iff _).mpr fun K _ _ => isReduced_tensorProduct_mvPolynomial σ K

/-- The ring `k × k` stays reduced after every extension of the base field. -/
theorem isReduced_tensorProduct_prod (K : Type v) [Field K] [Algebra k K] :
    _root_.IsReduced (K ⊗[k] (k × k)) := by
  let e : K ⊗[k] (k × k) ≃ₐ[k] K × K :=
    (Algebra.TensorProduct.prodRight k k K k k).trans
      (AlgEquiv.prodCongr (Algebra.TensorProduct.rid k k K) (Algebra.TensorProduct.rid k k K))
  exact isReduced_of_injective e.toRingHom e.injective

variable (k) in
/-- The two-point scheme `Spec (k × k)` is not geometrically integral over `Spec k`: it is not
even integral. -/
theorem not_geometricallyIntegral_Spec_prod :
    ¬ GeometricallyIntegral (Spec.map (CommRingCat.ofHom (algebraMap k (k × k)))) := by
  intro h
  have h1 : IsIntegral (Spec (CommRingCat.of (k × k))) :=
    self_of_isIntegral_of_geometrically h.geometrically_isIntegral
  have h2 : IsDomain (k × k) := (affine_isIntegral_iff (CommRingCat.of (k × k))).mp h1
  have h3 := mul_eq_zero (M₀ := k × k) (a := (1, 0)) (b := (0, 1))
  simp at h3

variable (k) in
/-- The polynomial ring in countably many variables is not a finitely generated algebra. -/
theorem not_finiteType_mvPolynomial_nat : ¬ Algebra.FiniteType k (MvPolynomial ℕ k) := by
  rintro ⟨s, hs⟩
  classical
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (s.biUnion MvPolynomial.vars)
  let φ : MvPolynomial ℕ k →ₐ[k] k := MvPolynomial.aeval fun _ => 0
  let ψ : MvPolynomial ℕ k →ₐ[k] k := MvPolynomial.aeval fun i => if i = N then 1 else 0
  have h : φ = ψ := by
    refine AlgHom.ext_of_adjoin_eq_top hs fun q hq => ?_
    refine MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    have : i ≠ N := fun hiN => hN (Finset.mem_biUnion.mpr ⟨q, hq, hiN ▸ hi⟩)
    simp [this]
  have h1 := congrArg (fun θ : MvPolynomial ℕ k →ₐ[k] k => θ (MvPolynomial.X N)) h
  simp [φ, ψ] at h1

/-! ### From the algebraic closure to every extension -/

/-- A maximal ideal of a finitely generated algebra over an algebraically closed field is the
kernel of a character. -/
theorem exists_algHom_ker_eq {F : Type u} [Field F] [IsAlgClosed F] {B : Type v} [CommRing B]
    [Algebra F B] [Algebra.FiniteType F B] (m : Ideal B) [m.IsMaximal] :
    ∃ χ : B →ₐ[F] F, ∀ x, χ x = 0 ↔ x ∈ m := by
  let _ := Ideal.Quotient.field m
  have : Module.Finite F (B ⧸ m) := finite_of_finite_type_of_isJacobsonRing F (B ⧸ m)
  have hbij : Function.Bijective (algebraMap F (B ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : F ≃ₐ[F] B ⧸ m := AlgEquiv.ofBijective (Algebra.ofId F (B ⧸ m)) hbij
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ F m), fun x => ?_⟩
  simp [Ideal.Quotient.eq_zero_iff_mem]

/-- Over an algebraically closed field `F`, a finitely generated reduced algebra stays reduced
after every extension of the base field. -/
theorem isReduced_tensorProduct_of_isAlgClosed {F : Type u} [Field F] [IsAlgClosed F]
    (B : Type v) [CommRing B] [Algebra F B] [Algebra.FiniteType F B] [_root_.IsReduced B]
    (Ω : Type w) [Field Ω] [Algebra F Ω] : _root_.IsReduced (Ω ⊗[F] B) := by
  classical
  let b := Module.Basis.ofVectorSpace F Ω
  let e : Ω ⊗[F] B ≃ₗ[F] (_ →₀ B) :=
    (TensorProduct.congr b.repr (LinearEquiv.refl F B)).trans
      (TensorProduct.finsuppScalarLeft F B _)
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := F)
  refine ⟨fun z hz => ?_⟩
  suffices h : e z = 0 by simpa using h
  ext i
  have hjac : (⊥ : Ideal B).jacobson = ⊥ := IsJacobsonRing.out ‹_› Ideal.isRadical_bot
  rw [Finsupp.zero_apply, ← Ideal.mem_bot, ← hjac, Ideal.jacobson, Ideal.mem_sInf]
  rintro m ⟨-, hm⟩
  obtain ⟨χ, hχ⟩ := exists_algHom_ker_eq (F := F) m
  rw [← hχ]
  let ρ : Ω ⊗[F] B →ₐ[F] Ω :=
    Algebra.TensorProduct.productMap (AlgHom.id F Ω) ((Algebra.ofId F Ω).comp χ)
  let L : (_ →₀ B) →ₗ[F] Ω :=
    (Finsupp.linearCombination F b) ∘ₗ Finsupp.mapRange.linearMap χ.toLinearMap
  have hρ : ρ.toLinearMap = L ∘ₗ e.toLinearMap := by
    refine TensorProduct.ext' fun ω x => ?_
    have h3 : Finsupp.mapRange.linearMap χ.toLinearMap (e (ω ⊗ₜ[F] x)) = χ x • b.repr ω := by
      ext i
      simp [e, TensorProduct.finsuppScalarLeft_apply_tmul_apply, mul_comm]
    simp only [AlgHom.toLinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, L]
    rw [h3, map_smul, b.linearCombination_repr]
    simp [ρ, Algebra.smul_def, mul_comm]
  have h0 : ρ z = 0 := (hz.map ρ).eq_zero
  have h1 : L (e z) = 0 := by
    have := congrArg (fun l : Ω ⊗[F] B →ₗ[F] Ω => l z) hρ
    simpa [h0] using this.symm
  have h2 : Finsupp.mapRange.linearMap χ.toLinearMap (e z) = 0 :=
    b.linearIndependent (by simpa [L] using h1)
  simpa using DFunLike.congr_fun h2 i

/-- A finitely generated algebra `A` over a field `k` such that `kᵃˡ ⊗[k] A` is reduced stays
reduced after every extension of the base field. -/
theorem isReduced_tensorProduct_of_isGeometricallyReduced {k : Type u} [Field k] (A : Type v)
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Algebra.IsGeometricallyReduced k A]
    (K : Type w) [Field K] [Algebra k K] : _root_.IsReduced (K ⊗[k] A) := by
  let φ : AlgebraicClosure k →ₐ[k] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure k) (AlgebraicClosure K) := φ.toRingHom.toAlgebra
  have : IsScalarTower k (AlgebraicClosure k) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have h1 : _root_.IsReduced (AlgebraicClosure k ⊗[k] A) :=
    (Algebra.isGeometricallyReduced_field_iff k A).mp ‹_›
  have h2 : _root_.IsReduced (AlgebraicClosure K ⊗[AlgebraicClosure k] (AlgebraicClosure k ⊗[k] A)) :=
    isReduced_tensorProduct_of_isAlgClosed _ _
  have h3 : _root_.IsReduced (AlgebraicClosure K ⊗[k] A) :=
    isReduced_of_injective
      (Algebra.TensorProduct.cancelBaseChange k (AlgebraicClosure k) (AlgebraicClosure K)
        (AlgebraicClosure K) A).symm.toRingHom (AlgEquiv.injective _)
  exact isReduced_of_injective
    (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k K (AlgebraicClosure K)) 1)
    (Module.Flat.rTensor_preserves_injective_linearMap _ (RingHom.injective _))

/-! ### Rings that do not stay reduced -/

/-- In characteristic `p`, adding the square-zero element `ε` does not change a `p`-th power. -/
theorem dualNumber_add_eps_pow (p : ℕ) [Fact p.Prime] [CharP k p] (K : Type v) [Field K]
    [Algebra k K] (γ : K) :
    (algebraMap K (DualNumber K) γ + DualNumber.eps) ^ p =
      algebraMap K (DualNumber K) (γ ^ p) := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (DualNumber K) p :=
    charP_of_injective_algebraMap (algebraMap K (DualNumber K)).injective p
  have he : (DualNumber.eps : DualNumber K) ^ p = 0 :=
    pow_eq_zero_of_le (Fact.out : p.Prime).two_le DualNumber.eps_pow_two
  rw [add_pow_char, he, add_zero, map_pow]

/-- In characteristic `p`, let `t` be an element of a `k`-algebra `A` with `tᵖ = c` in `k`, and
let `γ` be a `p`-th root of `c` in an extension field `K`. If some `k`-algebra map from `A` to the
dual numbers `K[ε]` sends `t` to `γ + ε`, then `1 ⊗ t - γ ⊗ 1` is a nonzero nilpotent of
`K ⊗[k] A`, which is therefore not reduced. -/
theorem not_isReduced_tensorProduct_of_pow_eq (p : ℕ) [Fact p.Prime] [CharP k p]
    (K : Type v) [Field K] [Algebra k K] {A : Type*} [CommRing A] [Algebra k A]
    {t : A} {c : k} (ht : t ^ p = algebraMap k A c) {γ : K} (hγ : γ ^ p = algebraMap k K c)
    (g : A →ₐ[k] DualNumber K) (hg : g t = algebraMap K (DualNumber K) γ + DualNumber.eps) :
    ¬ _root_.IsReduced (K ⊗[k] A) := by
  intro hred
  let ψ : K ⊗[k] A →ₐ[k] DualNumber K :=
    Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k K (DualNumber K)) g
  have : Nontrivial (K ⊗[k] A) := ψ.toRingHom.domain_nontrivial
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : CharP (K ⊗[k] A) p :=
    charP_of_injective_algebraMap (algebraMap K (K ⊗[k] A)).injective p
  have hz : ((1 : K) ⊗ₜ[k] t - γ ⊗ₜ[k] (1 : A)) ^ p = 0 := by
    rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow,
      one_pow, ht, hγ, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul, sub_self]
  have h0 := hred.eq_zero _ ⟨p, hz⟩
  have h1 : ψ ((1 : K) ⊗ₜ[k] t - γ ⊗ₜ[k] (1 : A)) = DualNumber.eps := by
    simp [ψ, hg]
  rw [h0, map_zero] at h1
  have h2 := congrArg TrivSqZeroExt.snd h1
  simp at h2

open Polynomial in
/-- In characteristic `p`, the ring `k[T]/(Tᵖ - a)` is not reduced after extension of the base
field to an algebraically closed field. -/
theorem not_isReduced_tensorProduct_adjoinRoot (p : ℕ) [Fact p.Prime] [CharP k p] (a : k)
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K] :
    ¬ _root_.IsReduced (K ⊗[k] AdjoinRoot (X ^ p - C a : k[X])) := by
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K a) (Fact.out : p.Prime).pos
  have ht : AdjoinRoot.root (X ^ p - C a : k[X]) ^ p = algebraMap k _ a := by
    have h := AdjoinRoot.eval₂_root (X ^ p - C a : k[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h
  refine not_isReduced_tensorProduct_of_pow_eq p K ht hγ
    (AdjoinRoot.liftAlgHom _ (Algebra.ofId k (DualNumber K))
      (algebraMap K (DualNumber K) γ + DualNumber.eps) ?_) ?_
  · rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, dualNumber_add_eps_pow (k := k), hγ, sub_eq_zero]
    rfl
  · exact AdjoinRoot.liftAlgHom_root ..

open MvPolynomial in
/-- In characteristic `p`, the ring `k[X, Y]/(Xᵖ + Yᵖ + a)` is not reduced after extension of the
base field to an algebraically closed field. -/
theorem not_isReduced_tensorProduct_quotient (p : ℕ) [Fact p.Prime] [CharP k p] (a : k)
    (K : Type v) [Field K] [Algebra k K] [IsAlgClosed K] :
    ¬ _root_.IsReduced (K ⊗[k] (MvPolynomial (Fin 2) k ⧸
      Ideal.span {(X 0 ^ p + X 1 ^ p + C a : MvPolynomial (Fin 2) k)})) := by
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K (-a)) (Fact.out : p.Prime).pos
  set q : MvPolynomial (Fin 2) k := X 0 ^ p + X 1 ^ p + C a with hq
  have ht : (Ideal.Quotient.mk (Ideal.span {q}) (X 0 + X 1)) ^ p =
      algebraMap k (MvPolynomial (Fin 2) k ⧸ Ideal.span {q}) (-a) := by
    have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) k) ^ p = q + C (-a) := by
      rw [add_pow_char, hq, map_neg]; ring
    rw [← map_pow, h1, map_add,
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self q), zero_add]
    rfl
  let g₀ : MvPolynomial (Fin 2) k →ₐ[k] DualNumber K :=
    aeval ![algebraMap K (DualNumber K) γ + DualNumber.eps, 0]
  have hg₀ : g₀ q = 0 := by
    simp only [g₀, hq, map_add, map_pow, aeval_X, aeval_C, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [dualNumber_add_eps_pow (k := k), hγ, zero_pow (Fact.out : p.Prime).ne_zero, add_zero,
      ← IsScalarTower.algebraMap_apply, ← map_add, neg_add_cancel, map_zero]
  refine not_isReduced_tensorProduct_of_pow_eq p K ht hγ
    (Ideal.Quotient.liftₐ _ g₀ fun x hx => ?_) ?_
  · obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul, hg₀, mul_zero]
  · change g₀ (X 0 + X 1) = _
    simp [g₀]

/-- The variable `t` is not a square in the field `F(t)` of rational functions. -/
theorem ratFunc_sq_ne_X (F : Type*) [Field F] (b : RatFunc F) : b ^ 2 ≠ RatFunc.X := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact RatFunc.X_ne_zero h.symm
  have h1 := congrArg RatFunc.intDegree h
  rw [pow_two, RatFunc.intDegree_mul hb hb, RatFunc.intDegree_X] at h1
  omega

open Polynomial in
/-- The polynomial `T² - t` is irreducible over the field `F(t)` of rational functions. -/
theorem irreducible_X_sq_sub_C_X (F : Type*) [Field F] :
    Irreducible (X ^ 2 - C RatFunc.X : (RatFunc F)[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two (ratFunc_sq_ne_X F)

/-! ### Countably many points -/

variable (k)

/-- The identity of `Spec k` is geometrically reduced. -/
theorem geometricallyReduced_id_Spec : GeometricallyReduced (𝟙 (Spec (CommRingCat.of k))) := by
  have h : 𝟙 (Spec (CommRingCat.of k)) = Spec.map (CommRingCat.ofHom (algebraMap k k)) := by
    rw [Algebra.algebraMap_self]; exact (Spec.map_id _).symm
  rw [h, geometricallyReduced_Spec_map_iff]
  intro K _ _
  exact isReduced_of_injective (Algebra.TensorProduct.rid k k K).toRingHom
    (Algebra.TensorProduct.rid k k K).injective

/-- The disjoint union of countably many copies of the point `Spec k` is not quasi-compact. -/
theorem not_compactSpace_sigma_Spec :
    ¬ CompactSpace ↥(∐ fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k)) := by
  intro h
  have e := sigmaMk (fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k))
  have h1 : CompactSpace (Σ _ : ULift.{u} ℕ, Spec (CommRingCat.of k)) := e.symm.compactSpace
  have hc : Continuous (fun x : (Σ _ : ULift.{u} ℕ, Spec (CommRingCat.of k)) => x.1.down) :=
    continuous_sigma fun i => (continuous_const : Continuous fun _ => i.down)
  have hs : Function.Surjective
      (fun x : (Σ _ : ULift.{u} ℕ, Spec (CommRingCat.of k)) => x.1.down) :=
    fun n => (inferInstance : Nonempty (PrimeSpectrum k)).elim fun x => ⟨⟨⟨n⟩, x⟩, rfl⟩
  have : CompactSpace ℕ := hs.compactSpace hc
  exact not_compactSpace_iff.mpr inferInstance this

/-- The disjoint union of countably many copies of the point `Spec k` is locally of finite type
over `Spec k`. -/
theorem locallyOfFiniteType_sigma_desc :
    LocallyOfFiniteType (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k))) := by
  refine (@IsZariskiLocalAtSource.iff_of_openCover @LocallyOfFiniteType.{u}
    HasRingHomProperty.instIsZariskiLocalAtSource _ _ _
    (sigmaOpenCover fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k))).mpr fun i => ?_
  have h1 : LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of k))) := inferInstance
  have h2 : (sigmaOpenCover fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k)).f i ≫
      (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k))) =
        𝟙 (Spec (CommRingCat.of k)) := Sigma.ι_desc _ _
  rw [h2]
  exact h1

/-- The disjoint union of countably many copies of the point `Spec k` is geometrically reduced
over `Spec k`. -/
theorem geometricallyReduced_sigma_desc :
    GeometricallyReduced (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k))) := by
  refine geometricallyReduced_of_openCover _
    (sigmaOpenCover fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k)) fun i => ?_
  have h2 : (sigmaOpenCover fun _ : ULift.{u} ℕ => Spec (CommRingCat.of k)).f i ≫
      (Sigma.desc fun _ : ULift.{u} ℕ => 𝟙 (Spec (CommRingCat.of k))) =
        𝟙 (Spec (CommRingCat.of k)) := Sigma.ι_desc _ _
  rw [h2]
  exact geometricallyReduced_id_Spec k

end AlgebraicGeometry.FieldExamples
