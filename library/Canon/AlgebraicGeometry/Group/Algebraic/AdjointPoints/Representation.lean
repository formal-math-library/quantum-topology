import Canon.AlgebraicGeometry.Group.Algebraic.AdjointPoints.Linear
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Contraction

/-!
# The adjoint representation of an algebraic group

For an algebraic group `G` over a field `K` the `R`-valued tangent vectors at the unit are
`R ⊗ Lie G`, and conjugation by the points of `G(R)` acts on them `R`-linearly, naturally in `R`.

## Main definitions

* `AlgebraicGroup.adjointRep`: the adjoint representation `G ⟶ GL(Lie G)`.

## Main results

* `AlgebraicGroup.adjointRep_app_one_tmul`: on `K`-points it is the differential of conjugation.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct
open AlgebraicGeometry.AffineGroupScheme.LieBracket

noncomputable section

namespace AlgebraicGroup

variable {K : Type u} [Field K]

/-- The `ε`-part of a product in `K[ε] ⊗ R`: with `z = 1 ⊗ a + ε ⊗ b` and `w = 1 ⊗ c + ε ⊗ d`,
the `ε`-part of `z w` is `a d + c b`. -/
theorem epsPart_mul (R : CommAlgCat.{u} K) (z w : DualNumber K ⊗[K] R) :
    epsPart R (z * w) =
      ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom z * epsPart R w +
        ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom w *
          epsPart R z := by
  set a := ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom z
  set c := ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom w
  set b := epsPart R z
  set d := epsPart R w
  have hz : z = (1 : DualNumber K) ⊗ₜ[K] a + (DualNumber.eps : DualNumber K) ⊗ₜ[K] b :=
    eq_one_tmul_add_eps_tmul R z
  have hw : w = (1 : DualNumber K) ⊗ₜ[K] c + (DualNumber.eps : DualNumber K) ⊗ₜ[K] d :=
    eq_one_tmul_add_eps_tmul R w
  rw [hz, hw]
  erw [Distrib.left_distrib (R := DualNumber K ⊗[K] R),
    Distrib.right_distrib (R := DualNumber K ⊗[K] R),
    Distrib.right_distrib (R := DualNumber K ⊗[K] R)]
  rw [Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, DualNumber.eps_mul_eps, TensorProduct.zero_tmul,
    add_zero, map_add, map_add, epsPart_tmul, epsPart_tmul, epsPart_tmul]
  simp only [mul_one, one_mul, TrivSqZeroExt.snd_one, zero_smul, zero_add,
    DualNumber.snd_eps, one_smul]
  ring

/-- The constant part of `1 ⊗ a + ε ⊗ b ∈ K[ε] ⊗ R` is `a`. -/
theorem constPart_one_tmul_add (R : CommAlgCat.{u} K) (a b : R) :
    ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom
        ((1 : DualNumber K) ⊗ₜ[K] a + (DualNumber.eps : DualNumber K) ⊗ₜ[K] b) = a := by
  rw [map_add, constPart_tmul, constPart_tmul]
  simp

/-- The `ε`-part of `1 ⊗ a + ε ⊗ b ∈ K[ε] ⊗ R` is `b`. -/
theorem epsPart_one_tmul_add (R : CommAlgCat.{u} K) (a b : R) :
    epsPart R ((1 : DualNumber K) ⊗ₜ[K] a + (DualNumber.eps : DualNumber K) ⊗ₜ[K] b) = b := by
  rw [map_add, epsPart_tmul, epsPart_tmul]
  simp

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
  (R : CommAlgCat.{u} K)

/-- The unit of `G(R)` read as a `K`-algebra map `u : O(G) → R`: the point at which the
derivations of `𝔤(R)` are taken. -/
def unitAt : (G ⋙ forget GrpCat).coreprX →ₐ[K] R :=
  ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj R)).hom

/-- The point derivations of `O(G)` at the unit with values in `R`: the `K`-linear
`D : O(G) → R` with `D(fg) = u(f) D(g) + u(g) D(f)`, `u` the unit of `G(R)`; an `R`-submodule of
`Hom_K(O(G), R)`. -/
def pointDerAt : Submodule R ((G ⋙ forget GrpCat).coreprX →ₗ[K] R) where
  carrier := {D | ∀ f g, D (f * g) = unitAt G R f * D g + unitAt G R g * D f}
  add_mem' := by
    intro D E hD hE f g
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at hD hE ⊢
    rw [hD, hE]
    ring
  zero_mem' := by
    intro f g
    simp
  smul_mem' := by
    intro r D hD f g
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply, smul_eq_mul] at hD ⊢
    rw [hD]
    ring

/-- Membership in `pointDerAt` is the Leibniz rule at the unit. -/
theorem mem_pointDerAt_iff (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) :
    D ∈ pointDerAt G R ↔ ∀ f g, D (f * g) = unitAt G R f * D g + unitAt G R g * D f :=
  Iff.rfl

/-- A point derivation kills `1`. -/
theorem pointDerAt_map_one {D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R} (hD : D ∈ pointDerAt G R) :
    D 1 = 0 := by
  have h : D (1 * 1) = unitAt G R 1 * D 1 + unitAt G R 1 * D 1 := hD 1 1
  rw [mul_one, show unitAt G R 1 = 1 from map_one _, one_mul] at h
  have h2 : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

/-- For `x ∈ 𝔤(R)`, the tangent map `d_x` is a point derivation at the unit. -/
theorem tangentDerivAt_mem (x : lieAlgebraPoints G R) :
    tangentDerivAt G R x ∈ pointDerAt G R := by
  intro f g
  rw [tangentDerivAt_apply, tangentDerivAt_apply, tangentDerivAt_apply, map_mul, epsPart_mul,
    constPart_homEquiv_symm, constPart_homEquiv_symm]
  rfl

/-- The `K`-algebra map `O(G) → K[ε] ⊗ R`, `f ↦ 1 ⊗ u(f) + ε ⊗ D(f)`, of a point derivation `D`. -/
def derAlgHom (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) (hD : D ∈ pointDerAt G R) :
    (G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of K (DualNumber K) ⊗ R :=
  CommAlgCat.ofHom <| AlgHom.ofLinearMap
    ((TensorProduct.mk K (DualNumber K) R 1) ∘ₗ (unitAt G R).toLinearMap +
      (TensorProduct.mk K (DualNumber K) R DualNumber.eps) ∘ₗ D)
    (by
      change (1 : DualNumber K) ⊗ₜ[K] unitAt G R 1 +
        (DualNumber.eps : DualNumber K) ⊗ₜ[K] D 1 = 1
      rw [map_one, pointDerAt_map_one G R hD, TensorProduct.tmul_zero, add_zero,
        Algebra.TensorProduct.one_def])
    (by
      intro f g
      change (1 : DualNumber K) ⊗ₜ[K] unitAt G R (f * g) +
          (DualNumber.eps : DualNumber K) ⊗ₜ[K] D (f * g) =
        ((1 : DualNumber K) ⊗ₜ[K] unitAt G R f + (DualNumber.eps : DualNumber K) ⊗ₜ[K] D f) *
          ((1 : DualNumber K) ⊗ₜ[K] unitAt G R g + (DualNumber.eps : DualNumber K) ⊗ₜ[K] D g)
      refine eq_of_parts_eq R ?_ ?_
      · simp only [map_mul, constPart_one_tmul_add]
        exact map_mul (unitAt G R) f g
      · simp only [epsPart_mul, constPart_one_tmul_add, epsPart_one_tmul_add]
        exact hD f g)

/-- `derAlgHom D f = 1 ⊗ u(f) + ε ⊗ D(f)`. -/
theorem derAlgHom_apply (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) (hD : D ∈ pointDerAt G R)
    (f : (G ⋙ forget GrpCat).coreprX) :
    (derAlgHom G R D hD).hom f =
      (1 : DualNumber K) ⊗ₜ[K] unitAt G R f + (DualNumber.eps : DualNumber K) ⊗ₜ[K] D f :=
  rfl

/-- The point of `𝔤(R)` of a point derivation `D`: the point of `G(K[ε] ⊗ R)` whose map is
`f ↦ 1 ⊗ u(f) + ε ⊗ D(f)`; it lies over the unit of `G(R)`. -/
def pointOfDer (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) (hD : D ∈ pointDerAt G R) :
    lieAlgebraPoints G R :=
  ⟨(G ⋙ forget GrpCat).corepresentableBy.homEquiv (derAlgHom G R D hD), by
    refine MonoidHom.mem_ker.mpr ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective ?_)
    refine CommAlgCat.hom_ext (AlgHom.ext fun f => ?_)
    rw [homEquiv_symm_map]
    erw [Equiv.symm_apply_apply]
    change ((CommAlgCat.ofHom (TrivSqZeroExt.fstHom K K K) ▷ R) ≫ (λ_ R).hom).hom
      ((derAlgHom G R D hD).hom f) = unitAt G R f
    rw [derAlgHom_apply, constPart_one_tmul_add]⟩

/-- The tangent map of `pointOfDer D` is `D`. -/
theorem tangentDerivAt_pointOfDer (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R)
    (hD : D ∈ pointDerAt G R) : tangentDerivAt G R (pointOfDer G R D hD) = D := by
  refine LinearMap.ext fun f => ?_
  change epsPart R (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (derAlgHom G R D hD))).hom f) = D f
  erw [Equiv.symm_apply_apply]
  exact epsPart_one_tmul_add R _ _

/-- A `K`-linear `D : O(G) → R` is the tangent map of a point of `𝔤(R)` if and only if it is a
point derivation at the unit. -/
theorem mem_pointDerAt_iff_exists (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) :
    D ∈ pointDerAt G R ↔ ∃ v : LieVecAt G R, LieVecAt.tangentAddHom G R v = D :=
  ⟨fun hD => ⟨Additive.ofMul (pointOfDer G R D hD), tangentDerivAt_pointOfDer G R D hD⟩,
    fun ⟨v, hv⟩ => hv ▸ tangentDerivAt_mem G R (Additive.toMul v)⟩

/-- The tangent map `v ↦ d_v` on the `R`-module `LieVecAt G R`, an `R`-linear map into
`Hom_K(O(G), R)`. -/
def tangentLinearAt : LieVecAt G R →ₗ[R] ((G ⋙ forget GrpCat).coreprX →ₗ[K] R) where
  toFun v := tangentDerivAt G R (Additive.toMul v)
  map_add' a b := tangentDerivAt_mul G R (Additive.toMul a) (Additive.toMul b)
  map_smul' r v := tangentDerivAt_lieSMulAt G R r (Additive.toMul v)

/-- `𝔤(R)` is, as an `R`-module, the module of point derivations of `O(G)` at the unit with values
in `R`: `v ↦ d_v`, with inverse `D ↦ (f ↦ 1 ⊗ u(f) + ε ⊗ D(f))`. -/
def lieVecAtEquivPointDer : LieVecAt G R ≃ₗ[R] pointDerAt G R :=
  LinearEquiv.ofBijective
    ((tangentLinearAt G R).codRestrict (pointDerAt G R)
      fun v => tangentDerivAt_mem G R (Additive.toMul v))
    ⟨fun _ _ h => (tangentDerivAt_injective G R).comp Additive.toMul.injective
        (congrArg Subtype.val h),
      fun D => ⟨Additive.ofMul (pointOfDer G R D.1 D.2),
        Subtype.ext (tangentDerivAt_pointOfDer G R D.1 D.2)⟩⟩

/-- `lieVecAtEquivPointDer v` is the tangent map `d_v`. -/
theorem lieVecAtEquivPointDer_apply (v : LieVecAt G R) :
    (lieVecAtEquivPointDer G R v : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) =
      tangentDerivAt G R (Additive.toMul v) :=
  rfl

variable {R} in
/-- The `ε`-part commutes with `K[ε] ⊗ f`, for `f : R → S`. -/
theorem epsPart_whiskerLeft {S : CommAlgCat.{u} K} (f : R ⟶ S) (z : DualNumber K ⊗[K] R) :
    epsPart S ((CommAlgCat.of K (DualNumber K) ◁ f).hom z) = f.hom (epsPart R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c r =>
    change epsPart S (Algebra.TensorProduct.map (AlgHom.id K (DualNumber K)) f.hom
      (c ⊗ₜ[K] r)) = _
    rw [Algebra.TensorProduct.map_tmul, epsPart_tmul, epsPart_tmul, AlgHom.id_apply,
      map_smul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

variable {R} in
/-- The tangent map is natural in `R`: `d_{f_* x} = f ∘ d_x` for `f : R → S`, `f_*` the map of
the functor `R ↦ 𝔤(R)`. -/
theorem tangentDerivAt_map {S : CommAlgCat.{u} K} (f : R ⟶ S) (x : lieAlgebraPoints G R) :
    tangentDerivAt G S (((lieAlgebraFunctor G).map f).hom x) =
      f.hom.toLinearMap ∘ₗ tangentDerivAt G R x := by
  refine LinearMap.ext fun g => ?_
  change epsPart S (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
    ((G.map (CommAlgCat.of K (DualNumber K) ◁ f)).hom x.1)).hom g) =
      f.hom (epsPart R (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm x.1).hom g))
  rw [homEquiv_symm_map, epsPart_whiskerLeft]

section Cotangent

variable {A : Type u} [CommRing A] [Algebra K A] (e : A →ₐ[K] K)
  (M : Type v) [AddCommGroup M] [Module K M]

/-- The point derivations of a `K`-algebra `A` at a `K`-point `e : A → K` with values in a
`K`-module `M`: the `K`-linear `D : A → M` with `D(fg) = e(f) D(g) + e(g) D(f)`. -/
def pointDer : Submodule K (A →ₗ[K] M) where
  carrier := {D | ∀ f g, D (f * g) = e f • D g + e g • D f}
  add_mem' := by
    intro D E hD hE f g
    simp only [Set.mem_ofPred_eq, LinearMap.add_apply] at hD hE ⊢
    rw [hD, hE, smul_add, smul_add]
    abel
  zero_mem' := by
    intro f g
    simp
  smul_mem' := by
    intro c D hD f g
    simp only [Set.mem_ofPred_eq, LinearMap.smul_apply] at hD ⊢
    rw [hD, smul_add, smul_comm c (e f), smul_comm c (e g)]

variable {e M}

/-- A point derivation kills `1`. -/
theorem pointDer_map_one {D : A →ₗ[K] M} (hD : D ∈ pointDer e M) : D 1 = 0 := by
  have h : D (1 * 1) = e 1 • D 1 + e 1 • D 1 := hD 1 1
  rw [mul_one, show e 1 = 1 from map_one e, one_smul] at h
  have h2 : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
  exact add_left_cancel h2

/-- A point derivation kills the scalars `K ⊆ A`. -/
theorem pointDer_map_algebraMap {D : A →ₗ[K] M} (hD : D ∈ pointDer e M) (c : K) :
    D (algebraMap K A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, pointDer_map_one hD, smul_zero]

variable (e)

/-- The `K`-linear projection `f ↦ f - e(f)` of `A` onto the ideal `m = ker e`. -/
def toKer : A →ₗ[K] RingHom.ker e.toRingHom where
  toFun f := ⟨f - algebraMap K A (e f), by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, AlgHom.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]⟩
  map_add' f g := by
    refine Subtype.ext ?_
    simp only [map_add, Submodule.coe_add]
    abel
  map_smul' c f := by
    refine Subtype.ext ?_
    change c • f - algebraMap K A (e (c • f)) = c • (f - algebraMap K A (e f))
    rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, Algebra.smul_def, mul_sub]

/-- `toKer e f = f - e(f)`. -/
theorem toKer_val (f : A) : (toKer e f : A) = f - algebraMap K A (e f) := rfl

/-- `toKer e` is the identity on `m`. -/
theorem toKer_mem (x : RingHom.ker e.toRingHom) : toKer e x = x := by
  refine Subtype.ext ?_
  rw [toKer_val]
  have hx : e x = 0 := x.2
  rw [hx, map_zero, sub_zero]

/-- In `m/m²`: `[fg - e(fg)] = e(f) [g - e(g)] + e(g) [f - e(f)]`. -/
theorem toCotangent_toKer_mul (f g : A) :
    (RingHom.ker e.toRingHom).toCotangent (toKer e (f * g)) =
      e f • (RingHom.ker e.toRingHom).toCotangent (toKer e g) +
        e g • (RingHom.ker e.toRingHom).toCotangent (toKer e f) := by
  have hr : (RingHom.ker e.toRingHom).toCotangent (e f • toKer e g + e g • toKer e f) =
      e f • (RingHom.ker e.toRingHom).toCotangent (toKer e g) +
        e g • (RingHom.ker e.toRingHom).toCotangent (toKer e f) := by
    rw [map_add, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
  rw [← hr, Ideal.toCotangent_eq, pow_two]
  convert Ideal.mul_mem_mul (toKer e f).2 (toKer e g).2 using 1
  simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, toKer_val, Algebra.smul_def,
    map_mul]
  ring

variable (M)

/-- The point derivations at `e` with values in `M` are the `K`-linear maps `m/m² → M`,
`m = ker e`: `D ↦ D|_m` (it kills `m²`), with inverse `φ ↦ (f ↦ φ[f - e(f)])`. -/
def pointDerEquivCotangentDual :
    pointDer e M ≃ₗ[K] ((RingHom.ker e.toRingHom).Cotangent →ₗ[K] M) where
  toFun D := Ideal.Cotangent.lift (D.1 ∘ₗ ((RingHom.ker e.toRingHom).subtype.restrictScalars K))
    (by
      intro x y
      have hx : e x = 0 := x.2
      have hy : e y = 0 := y.2
      change D.1 ((x : A) * y) = 0
      rw [D.2, hx, hy, zero_smul, zero_smul, add_zero])
  invFun φ := ⟨φ ∘ₗ ((RingHom.ker e.toRingHom).toCotangent.restrictScalars K) ∘ₗ toKer e, by
    intro f g
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars]
    rw [toCotangent_toKer_mul, map_add, map_smul, map_smul]⟩
  map_add' D E := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    rfl
  map_smul' c D := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    rfl
  left_inv D := by
    refine Subtype.ext (LinearMap.ext fun f => ?_)
    change D.1 (f - algebraMap K A (e f)) = D.1 f
    rw [map_sub, pointDer_map_algebraMap D.2, sub_zero]
  right_inv φ := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ x
    change φ ((RingHom.ker e.toRingHom).toCotangent (toKer e x)) = _
    rw [toKer_mem]

/-- For `A` of finite type over `K`, the cotangent space `m/m²` at a `K`-point is
finite-dimensional. -/
theorem finite_cotangent [Algebra.FiniteType K A] :
    Module.Finite K (RingHom.ker e.toRingHom).Cotangent := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have hI : Module.Finite A (RingHom.ker e.toRingHom) := Module.IsNoetherian.finite A _
  have hfin : Module.Finite A (RingHom.ker e.toRingHom).Cotangent :=
    Module.Finite.of_surjective _ (Ideal.toCotangent_surjective _)
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, ?_⟩⟩
  let N : Submodule A (RingHom.ker e.toRingHom).Cotangent :=
    { carrier := Submodule.span K (s : Set (RingHom.ker e.toRingHom).Cotangent)
      add_mem' := fun ha hb => Submodule.add_mem _ ha hb
      zero_mem' := Submodule.zero_mem _
      smul_mem' := fun a x hx => by
        have h : a • x = e a • x := by
          have h0 : (a - algebraMap K A (e a)) • x = 0 :=
            Ideal.Cotangent.smul_eq_zero_of_mem (toKer e a).2 x
          rw [sub_smul, sub_eq_zero, algebraMap_smul] at h0
          exact h0
        rw [h]
        exact Submodule.smul_mem _ _ hx }
  have hN : Submodule.span A (s : Set (RingHom.ker e.toRingHom).Cotangent) ≤ N :=
    Submodule.span_le.mpr Submodule.subset_span
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x ∈ Submodule.span A (s : Set (RingHom.ker e.toRingHom).Cotangent) := by
    rw [hs]; exact Submodule.mem_top
  exact hN hx

end Cotangent

section BaseChangeDual

variable (W : Type v) [AddCommGroup W] [Module K W] (R : Type v) [CommRing R] [Algebra K R]

/-- The `R`-linear map `R ⊗_K Hom_K(W, K) → Hom_K(W, R)`, `r ⊗ φ ↦ (w ↦ r φ(w))`. -/
def baseChangeDual : R ⊗[K] (W →ₗ[K] K) →ₗ[R] (W →ₗ[K] R) :=
  LinearMap.liftBaseChange R (LinearMap.llcomp K W K R (Algebra.linearMap K R))

/-- `baseChangeDual (r ⊗ φ) w = r φ(w)`. -/
theorem baseChangeDual_tmul (r : R) (φ : W →ₗ[K] K) (w : W) :
    baseChangeDual W R (r ⊗ₜ[K] φ) w = r * algebraMap K R (φ w) := by
  simp [baseChangeDual]

/-- For `W` finite-dimensional, `R ⊗_K Hom_K(W, K) → Hom_K(W, R)` is bijective. -/
theorem baseChangeDual_bijective [Module.Finite K W] :
    Function.Bijective (baseChangeDual (K := K) W R) := by
  let E := (lTensorHomEquivHomLTensor K W R K).trans
    (LinearEquiv.congrRight (TensorProduct.rid K R))
  have h : ⇑(baseChangeDual W R) = ⇑E := by
    funext x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul r φ =>
      refine LinearMap.ext fun w => ?_
      rw [baseChangeDual_tmul]
      change r * algebraMap K R (φ w) = TensorProduct.rid K R
        (lTensorHomEquivHomLTensor K W R K (r ⊗ₜ[K] φ) w)
      rw [lTensorHomEquivHomLTensor_apply, lTensorHomToHomLTensor_apply,
        TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [h]
  exact E.bijective

end BaseChangeDual

section Comparison

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]
  (R : CommAlgCat.{u} K)

/-- The counit `ε : O(G) → K`, the unit of `G(K)` read as a `K`-algebra map. -/
def counit : (G ⋙ forget GrpCat).coreprX →ₐ[K] K :=
  ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm (1 : G.obj (.of K K))).hom

/-- The unit of `G(R)` is the counit followed by `K → R`: `u_R(f) = ε(f)`. -/
theorem unitAt_apply (f : (G ⋙ forget GrpCat).coreprX) :
    unitAt G R f = algebraMap K R (counit G f) := by
  have h : (1 : G.obj R) =
      (G.map (CommAlgCat.ofHom (Algebra.ofId K R) : CommAlgCat.of K K ⟶ R)).hom
        (1 : G.obj (.of K K)) := (map_one _).symm
  unfold unitAt
  rw [h, homEquiv_symm_map]
  rfl

/-- The point derivations at the unit with values in `R` are those at the counit `ε`. -/
theorem mem_pointDerAt_iff_mem_pointDer (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R) :
    D ∈ pointDerAt G R ↔ D ∈ pointDer (counit G) R := by
  change (∀ f g, D (f * g) = unitAt G R f * D g + unitAt G R g * D f) ↔
    (∀ f g, D (f * g) = counit G f • D g + counit G g • D f)
  simp only [unitAt_apply G R, Algebra.smul_def]

/-- The `R`-linear map `R ⊗_K Der_ε(O(G), K) → Hom_K(O(G), R)`, `r ⊗ D ↦ r D`. -/
def pointDerBaseChange :
    R ⊗[K] pointDer (counit G) K →ₗ[R] ((G ⋙ forget GrpCat).coreprX →ₗ[K] R) :=
  LinearMap.liftBaseChange R
    (LinearMap.llcomp K _ K R (Algebra.linearMap K R) ∘ₗ (pointDer (counit G) K).subtype)

/-- `pointDerBaseChange (r ⊗ D) f = r D(f)`. -/
theorem pointDerBaseChange_tmul (r : R) (D : pointDer (counit G) K)
    (f : (G ⋙ forget GrpCat).coreprX) :
    pointDerBaseChange G R (r ⊗ₜ[K] D) f = r * algebraMap K R (D.1 f) := by
  simp [pointDerBaseChange]

/-- `pointDerBaseChange` read through `m/m²`: it is the composite of `R ⊗ Der ≃ R ⊗ (m/m²)^*`,
`R ⊗ (m/m²)^* → Hom(m/m², R)` and `Hom(m/m², R) ≃ Der_ε(O(G), R)`. -/
theorem pointDerBaseChange_eq (x : R ⊗[K] pointDer (counit G) K) :
    pointDerBaseChange G R x =
      ((pointDerEquivCotangentDual (counit G) R).symm
        (baseChangeDual _ R (LinearEquiv.lTensor R
          (pointDerEquivCotangentDual (counit G) K) x))).1 := by
  induction x using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    rfl
  | tmul r D =>
    refine LinearMap.ext fun f => ?_
    rw [pointDerBaseChange_tmul]
    change r * algebraMap K R (D.1 f) = baseChangeDual _ R
      (r ⊗ₜ[K] pointDerEquivCotangentDual (counit G) K D)
        ((RingHom.ker (counit G).toRingHom).toCotangent (toKer (counit G) f))
    rw [baseChangeDual_tmul]
    change r * algebraMap K R (D.1 f) =
      r * algebraMap K R (D.1 (f - algebraMap K _ (counit G f)))
    rw [map_sub, pointDer_map_algebraMap D.2, sub_zero]
  | add a b ha hb => rw [map_add, ha, hb, map_add, map_add, map_add, Submodule.coe_add]

/-- `pointDerBaseChange` lands in the point derivations at the unit. -/
theorem pointDerBaseChange_mem (x : R ⊗[K] pointDer (counit G) K) :
    pointDerBaseChange G R x ∈ pointDerAt G R := by
  rw [mem_pointDerAt_iff_mem_pointDer, pointDerBaseChange_eq]
  exact Subtype.prop _

variable {G} (hG : AlgebraicGeometry.AffineGroupScheme.IsAlgebraicGroup G)
include hG

/-- For an algebraic group, `pointDerBaseChange` is injective. -/
theorem pointDerBaseChange_injective : Function.Injective (pointDerBaseChange G R) := by
  have : Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX := hG
  have : Module.Finite K (RingHom.ker (counit G).toRingHom).Cotangent := finite_cotangent _
  intro x y hxy
  rw [pointDerBaseChange_eq, pointDerBaseChange_eq] at hxy
  exact (LinearEquiv.lTensor R (pointDerEquivCotangentDual (counit G) K)).injective
    ((baseChangeDual_bijective _ R).1
      ((pointDerEquivCotangentDual (counit G) R).symm.injective (Subtype.ext hxy)))

/-- For an algebraic group, every point derivation at the unit with values in `R` is in the
image of `pointDerBaseChange`. -/
theorem exists_pointDerBaseChange_eq (D : (G ⋙ forget GrpCat).coreprX →ₗ[K] R)
    (hD : D ∈ pointDerAt G R) : ∃ x, pointDerBaseChange G R x = D := by
  have : Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX := hG
  have : Module.Finite K (RingHom.ker (counit G).toRingHom).Cotangent := finite_cotangent _
  obtain ⟨y, hy⟩ := (baseChangeDual_bijective _ R).2
    (pointDerEquivCotangentDual (counit G) R ⟨D, (mem_pointDerAt_iff_mem_pointDer G R D).mp hD⟩)
  refine ⟨(LinearEquiv.lTensor R (pointDerEquivCotangentDual (counit G) K)).symm y, ?_⟩
  rw [pointDerBaseChange_eq, LinearEquiv.apply_symm_apply, hy, LinearEquiv.symm_apply_apply]

/-- For an algebraic group `G` over `K` and a `K`-algebra `R`: `𝔤(R) ≃ R ⊗_K Der_ε(O(G), K)`,
`R`-linearly; the inverse sends `r ⊗ D` to the point `f ↦ 1 ⊗ ε(f) + ε ⊗ r D(f)`. With
`Der_ε(O(G), K) ≃ Lie(G)` this is the comparison `𝔤(R) ≃ R ⊗_K 𝔤`. -/
def lieVecAtEquivBaseChange : LieVecAt G R ≃ₗ[R] R ⊗[K] pointDer (counit G) K :=
  (lieVecAtEquivPointDer G R).trans
    (LinearEquiv.ofBijective
      ((pointDerBaseChange G R).codRestrict (pointDerAt G R) (pointDerBaseChange_mem G R))
      ⟨fun _ _ h => pointDerBaseChange_injective R hG (congrArg Subtype.val h),
        fun D => (exists_pointDerBaseChange_eq R hG D.1 D.2).imp fun _ hx => Subtype.ext hx⟩).symm

/-- The tangent map of the point `lieVecAtEquivBaseChange.symm x` is `pointDerBaseChange x`. -/
theorem tangentDerivAt_lieVecAtEquivBaseChange_symm (x : R ⊗[K] pointDer (counit G) K) :
    tangentDerivAt G R (Additive.toMul ((lieVecAtEquivBaseChange R hG).symm x)) =
      pointDerBaseChange G R x := by
  have h := congrArg Subtype.val ((lieVecAtEquivPointDer G R).apply_symm_apply
    (LinearEquiv.ofBijective
      ((pointDerBaseChange G R).codRestrict (pointDerAt G R) (pointDerBaseChange_mem G R))
      ⟨fun _ _ h => pointDerBaseChange_injective R hG (congrArg Subtype.val h),
        fun D => (exists_pointDerBaseChange_eq R hG D.1 D.2).imp
          fun _ hx => Subtype.ext hx⟩ x))
  exact h

end Comparison

section LieVec

variable (G : CommAlgCat.{u} K ⥤ GrpCat.{u}) [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The tangent vector `d_v` of `v ∈ Lie(G)` is a point derivation at the counit. -/
theorem tangentLinear_mem (v : LieVec G) : tangentLinear G v ∈ pointDer (counit G) K := by
  intro f g
  exact tangentDeriv_mul_apply G (ofVec v) f g

/-- The `K`-algebra map `O(G) → K[ε]`, `f ↦ ε(f) + D(f) ε`, of a point derivation `D` at the
counit. -/
def derDualHom (D : pointDer (counit G) K) :
    (G ⋙ forget GrpCat).coreprX ⟶ CommAlgCat.of K (DualNumber K) :=
  CommAlgCat.ofHom <| AlgHom.ofLinearMap
    { toFun := fun f => TrivSqZeroExt.inl (counit G f) + TrivSqZeroExt.inr (D.1 f)
      map_add' := fun f g => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
          exact map_add (counit G) f g
        · simp
          exact map_add D.1 f g
      map_smul' := fun c f => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
          exact map_smul (counit G) c f
        · simp
          exact map_smul D.1 c f }
    (by
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
        exact map_one (counit G)
      · simp
        exact pointDer_map_one D.2)
    (by
      intro f g
      refine TrivSqZeroExt.ext ?_ ?_
      · simp
        exact map_mul (counit G) f g
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, TrivSqZeroExt.snd_add,
          TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add, TrivSqZeroExt.snd_mul,
          TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero,
          smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
        have h : D.1 (f * g) = counit G f • D.1 g + counit G g • D.1 f := D.2 f g
        rw [smul_eq_mul, smul_eq_mul] at h
        exact h.trans (by ring))

/-- The point of `Lie(G) ⊆ G(K[ε])` of a point derivation `D` at the counit. -/
def lieOfDer (D : pointDer (counit G) K) : AlgebraicGeometry.AffineGroupScheme.lieAlgebra G :=
  ⟨(G ⋙ forget GrpCat).corepresentableBy.homEquiv (derDualHom G D), by
    refine MonoidHom.mem_ker.mpr ((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm.injective ?_)
    refine CommAlgCat.hom_ext (AlgHom.ext fun f => ?_)
    rw [homEquiv_symm_map]
    erw [Equiv.symm_apply_apply]
    change TrivSqZeroExt.fst (TrivSqZeroExt.inl (counit G f) + TrivSqZeroExt.inr (D.1 f) :
      DualNumber K) = counit G f
    simp⟩

/-- The tangent vector of `lieOfDer D` is `D`. -/
theorem tangentDeriv_lieOfDer (D : pointDer (counit G) K) :
    AlgebraicGeometry.AffineGroupScheme.tangentDeriv G (lieOfDer G D) = D.1 := by
  refine LinearMap.ext fun f => ?_
  change TrivSqZeroExt.snd (((G ⋙ forget GrpCat).corepresentableBy.homEquiv.symm
    ((G ⋙ forget GrpCat).corepresentableBy.homEquiv (derDualHom G D))).hom f) = D.1 f
  erw [Equiv.symm_apply_apply]
  change TrivSqZeroExt.snd (TrivSqZeroExt.inl (counit G f) + TrivSqZeroExt.inr (D.1 f) :
    DualNumber K) = D.1 f
  simp

/-- `Lie(G) ≃ Der_ε(O(G), K)`, `v ↦ d_v`, `K`-linearly. -/
def lieVecEquivPointDer : LieVec G ≃ₗ[K] pointDer (counit G) K :=
  LinearEquiv.ofBijective
    ((tangentLinear G).codRestrict (pointDer (counit G) K) (tangentLinear_mem G))
    ⟨fun _ _ h => (tangentDeriv_injective G).comp Additive.toMul.injective
        (congrArg Subtype.val h),
      fun D => ⟨toVec (lieOfDer G D), Subtype.ext (tangentDeriv_lieOfDer G D)⟩⟩

variable {G} (R : CommAlgCat.{u} K) (hG : AlgebraicGeometry.AffineGroupScheme.IsAlgebraicGroup G)

/-- The comparison `𝔤(R) ≃ R ⊗_K Lie(G)`, `R`-linear, for an algebraic group `G` over `K` and a
`K`-algebra `R`: `𝔤(R)` is the base change of the Lie algebra `g`. The inverse sends `r ⊗ v` to
the point of `G(K[ε] ⊗ R)` with map `f ↦ 1 ⊗ ε(f) + ε ⊗ r d_v(f)`. -/
def lieVecAtEquiv : LieVecAt G R ≃ₗ[R] R ⊗[K] LieVec G :=
  (lieVecAtEquivBaseChange R hG).trans
    (LinearEquiv.baseChange K R _ _ (lieVecEquivPointDer G).symm)

/-- The point of `𝔤(R)` of `r ⊗ v` has tangent map `f ↦ r d_v(f)`. -/
theorem tangentDerivAt_lieVecAtEquiv_symm_tmul (r : R) (v : LieVec G)
    (f : (G ⋙ forget GrpCat).coreprX) :
    tangentDerivAt G R (Additive.toMul ((lieVecAtEquiv R hG).symm (r ⊗ₜ[K] v))) f =
      r * algebraMap K R (AlgebraicGeometry.AffineGroupScheme.tangentDeriv G (ofVec v) f) := by
  change tangentDerivAt G R (Additive.toMul ((lieVecAtEquivBaseChange R hG).symm
    ((LinearEquiv.baseChange K R _ _ (lieVecEquivPointDer G).symm).symm (r ⊗ₜ[K] v)))) f = _
  rw [tangentDerivAt_lieVecAtEquivBaseChange_symm, LinearEquiv.baseChange_symm_tmul,
    pointDerBaseChange_tmul]
  rfl

variable {R} in
/-- The comparison is natural in `R`: for `φ : R → S`, `e_S(φ_* x) = (φ ⊗ id)(e_R x)`. -/
theorem lieVecAtEquiv_map {S : CommAlgCat.{u} K} (φ : R ⟶ S) (x : lieAlgebraPoints G R) :
    lieVecAtEquiv S hG (Additive.ofMul (((lieAlgebraFunctor G).map φ).hom x)) =
      LinearMap.rTensor (LieVec G) φ.hom.toLinearMap (lieVecAtEquiv R hG (Additive.ofMul x)) := by
  have key : ∀ y : R ⊗[K] LieVec G,
      tangentDerivAt G S (Additive.toMul ((lieVecAtEquiv S hG).symm
        (LinearMap.rTensor (LieVec G) φ.hom.toLinearMap y))) =
        φ.hom.toLinearMap ∘ₗ tangentDerivAt G R (Additive.toMul ((lieVecAtEquiv R hG).symm y)) := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero]
      change tangentDerivAt G S 1 = φ.hom.toLinearMap ∘ₗ tangentDerivAt G R 1
      rw [tangentDerivAt_one, tangentDerivAt_one, LinearMap.comp_zero]
    | tmul r v =>
      refine LinearMap.ext fun f => ?_
      rw [LinearMap.rTensor_tmul, LinearMap.comp_apply, tangentDerivAt_lieVecAtEquiv_symm_tmul,
        tangentDerivAt_lieVecAtEquiv_symm_tmul]
      change φ.hom r * _ = φ.hom (r * _)
      rw [map_mul, AlgHom.commutes]
    | add a b ha hb =>
      rw [map_add, map_add, map_add]
      change tangentDerivAt G S (Additive.toMul _ * Additive.toMul _) =
        φ.hom.toLinearMap ∘ₗ tangentDerivAt G R (Additive.toMul _ * Additive.toMul _)
      rw [tangentDerivAt_mul, tangentDerivAt_mul, ha, hb, LinearMap.comp_add]
  refine (LinearEquiv.eq_symm_apply _).mp ?_
  have h := key (lieVecAtEquiv R hG (Additive.ofMul x))
  have hs : (lieVecAtEquiv R hG).symm ((lieVecAtEquiv R hG) (Additive.ofMul x)) =
      Additive.ofMul x := (lieVecAtEquiv R hG).symm_apply_apply _
  have h' := h.trans
    (congrArg (fun z => φ.hom.toLinearMap ∘ₗ tangentDerivAt G R (Additive.toMul z)) hs)
  have h3 := tangentDerivAt_injective G S ((tangentDerivAt_map G φ x).trans h'.symm)
  exact congrArg Additive.ofMul h3

variable {R} in
/-- The base change of the point `e_R⁻¹(1 ⊗ v)` along `φ : R → S` is `e_S⁻¹(1 ⊗ v)`. -/
theorem map_lieVecAtEquiv_symm_one_tmul {S : CommAlgCat.{u} K} (φ : R ⟶ S) (v : LieVec G) :
    ((lieAlgebraFunctor G).map φ).hom
        (Additive.toMul ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v))) =
      Additive.toMul ((lieVecAtEquiv S hG).symm ((1 : S) ⊗ₜ[K] v)) := by
  have h := lieVecAtEquiv_map hG φ
    (Additive.toMul ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v)))
  have h1 : (lieVecAtEquiv R hG)
      (Additive.ofMul (Additive.toMul ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v)))) =
      (1 : R) ⊗ₜ[K] v := (lieVecAtEquiv R hG).apply_symm_apply _
  rw [h1, LinearMap.rTensor_tmul] at h
  have h2 : φ.hom.toLinearMap (1 : R) = (1 : S) := map_one φ.hom
  rw [h2] at h
  have h4 : (show LieVecAt G S from Additive.ofMul (((lieAlgebraFunctor G).map φ).hom
      (Additive.toMul ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v))))) =
      (lieVecAtEquiv S hG).symm ((1 : S) ⊗ₜ[K] v) :=
    (LinearEquiv.eq_symm_apply (lieVecAtEquiv S hG)).mpr h
  exact congrArg Additive.toMul h4

end LieVec

section Adjoint

variable {G : CommAlgCat.{u} K ⥤ GrpCat.{u}} [(G ⋙ forget GrpCat).IsCorepresentable]
  (hG : AlgebraicGeometry.AffineGroupScheme.IsAlgebraicGroup G)

/-- `Ad` on `R`-points as an element of `GL_{Lie G}(R) = Aut_R(R ⊗_K Lie G)`: `Ad_R(g)` carried
along the comparison `𝔤(R) ≃ R ⊗_K Lie G`. -/
def adjointGLAt (R : CommAlgCat.{u} K) :
    G.obj R →* LinearMap.GeneralLinearGroup R (R ⊗[K] LieVec G) where
  toFun g := LinearMap.GeneralLinearGroup.ofLinearEquiv
    (((lieVecAtEquiv R hG).symm.trans (adjointLinearAt G R g)).trans (lieVecAtEquiv R hG))
  map_one' := Units.ext (LinearMap.ext fun y => by
    change (lieVecAtEquiv R hG) (adjointLinearAt G R 1 ((lieVecAtEquiv R hG).symm y)) = y
    rw [map_one]
    exact (lieVecAtEquiv R hG).apply_symm_apply y)
  map_mul' g h := Units.ext (LinearMap.ext fun y => by
    change (lieVecAtEquiv R hG) (adjointLinearAt G R (g * h) ((lieVecAtEquiv R hG).symm y)) =
      (lieVecAtEquiv R hG) (adjointLinearAt G R g ((lieVecAtEquiv R hG).symm
        ((lieVecAtEquiv R hG) (adjointLinearAt G R h ((lieVecAtEquiv R hG).symm y)))))
    rw [map_mul, LinearEquiv.symm_apply_apply]
    rfl)

/-- `adjointGLAt R g (e_R v) = e_R (Ad_R(g) v)`. -/
theorem adjointGLAt_apply (R : CommAlgCat.{u} K) (g : G.obj R) (v : LieVecAt G R) :
    (adjointGLAt hG R g : Module.End R (R ⊗[K] LieVec G)) (lieVecAtEquiv R hG v) =
      lieVecAtEquiv R hG (adjointLinearAt G R g v) := by
  change (lieVecAtEquiv R hG) (adjointLinearAt G R g
    ((lieVecAtEquiv R hG).symm (lieVecAtEquiv R hG v))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- `Ad` commutes with base change on `1 ⊗ v`: `(φ ⊗ id)(Ad_R(g)(1 ⊗ v)) = Ad_S(φ g)(1 ⊗ v)`. -/
theorem adjointGLAt_naturality_one_tmul {R S : CommAlgCat.{u} K} (φ : R ⟶ S) (g : G.obj R)
    (v : LieVec G) :
    φ.hom.toLinearMap.rTensor (LieVec G)
        ((adjointGLAt hG R g : Module.End R (R ⊗[K] LieVec G)) ((1 : R) ⊗ₜ[K] v)) =
      (adjointGLAt hG S ((G.map φ).hom g) : Module.End S (S ⊗[K] LieVec G))
        ((1 : S) ⊗ₜ[K] v) := by
  have hz : (1 : R) ⊗ₜ[K] v = lieVecAtEquiv R hG ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v)) :=
    ((lieVecAtEquiv R hG).apply_symm_apply _).symm
  have hz' : (1 : S) ⊗ₜ[K] v = lieVecAtEquiv S hG ((lieVecAtEquiv S hG).symm ((1 : S) ⊗ₜ[K] v)) :=
    ((lieVecAtEquiv S hG).apply_symm_apply _).symm
  rw [hz, adjointGLAt_apply]
  conv_rhs => rw [hz', adjointGLAt_apply]
  refine (lieVecAtEquiv_map hG φ (Additive.toMul (adjointLinearAt G R g
    ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v))))).symm.trans ?_
  congr 1
  change Additive.ofMul (((lieAlgebraFunctor G).map φ).hom (adjointAt G R g
      (Additive.toMul ((lieVecAtEquiv R hG).symm ((1 : R) ⊗ₜ[K] v))))) =
    Additive.ofMul (adjointAt G S ((G.map φ).hom g)
      (Additive.toMul ((lieVecAtEquiv S hG).symm ((1 : S) ⊗ₜ[K] v))))
  rw [adjointAt_naturality]
  exact congrArg (fun w => Additive.ofMul (adjointAt G S ((G.map φ).hom g) w))
    (map_lieVecAtEquiv_symm_one_tmul hG φ v)

/-- The adjoint representation of an algebraic group `G` over a field `K`: the morphism of group
functors `Ad : G ⟶ GL(g)`, `g = Lie G`. On `R`-points, `Ad_R g` is conjugation by `g` on the
`R`-valued tangent vectors at the unit, read on `R ⊗_K g`. At `R = K` it is the differential of
`Int g` (`adjointRep_app_one_tmul`).

See more: clay-harmonic-analysis-trace-formula p.394
See more: getz-hahn p.12; getz-hahn p.12 -/
def adjointRep : G ⟶ Module.generalLinearGroupFunctor K (LieVec G) where
  app R := GrpCat.ofHom (adjointGLAt hG R)
  naturality R S φ := by
    refine GrpCat.hom_ext (MonoidHom.ext fun g => Units.ext (LinearMap.ext fun y => ?_))
    change (adjointGLAt hG S ((G.map φ).hom g) : Module.End S (S ⊗[K] LieVec G)) y =
      (Module.End.baseChangeAlgHom φ.hom
        (adjointGLAt hG R g : Module.End R (R ⊗[K] LieVec G))) y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul s v =>
      have e1 : (s ⊗ₜ[K] v : S ⊗[K] LieVec G) = s • ((1 : S) ⊗ₜ[K] v) := by
        rw [smul_tmul', smul_eq_mul, mul_one]
      rw [e1, LinearMap.map_smul, LinearMap.map_smul]
      congr 1
      change _ = LinearMap.liftBaseChange S (φ.hom.toLinearMap.rTensor (LieVec G) ∘ₗ
        (adjointGLAt hG R g : Module.End R (R ⊗[K] LieVec G)).restrictScalars K ∘ₗ
          TensorProduct.mk K R (LieVec G) 1) ((1 : S) ⊗ₜ[K] v)
      rw [LinearMap.liftBaseChange_tmul, one_smul]
      exact (adjointGLAt_naturality_one_tmul hG φ g v).symm
    | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- `Ad_R(g)(e_R x) = e_R(g x g⁻¹)` for `x ∈ 𝔤(R)`. -/
theorem adjointRep_app_apply (R : CommAlgCat.{u} K) (g : G.obj R) (v : LieVecAt G R) :
    (show LinearMap.GeneralLinearGroup R (R ⊗[K] LieVec G) from
      ((adjointRep hG).app R).hom g).val (lieVecAtEquiv R hG v) =
      lieVecAtEquiv R hG (adjointLinearAt G R g v) :=
  adjointGLAt_apply hG R g v

/-- Through `K[ε] ⊗ K ≅ K[ε]`, the `ε`-part of `z ∈ K[ε] ⊗ K` is the `ε`-coefficient of its image. -/
theorem snd_rightUnitor (z : DualNumber K ⊗[K] K) :
    TrivSqZeroExt.snd ((ρ_ (CommAlgCat.of K (DualNumber K))).hom.hom z) =
      epsPart (CommAlgCat.of K K) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    change TrivSqZeroExt.snd (Algebra.TensorProduct.rid K K (DualNumber K) (c ⊗ₜ[K] a)) = _
    rw [Algebra.TensorProduct.rid_tmul, epsPart_tmul, TrivSqZeroExt.snd_smul, smul_eq_mul,
      smul_eq_mul, mul_comm]
  | add a b ha hb => rw [map_add, TrivSqZeroExt.snd_add, ha, hb, map_add]

/-- The tangent vector of the image of `w ∈ 𝔤(K)` in `Lie(G)` is the tangent map of `w`. -/
theorem tangentDeriv_map_rightUnitor (w : lieAlgebraPoints G (CommAlgCat.of K K)) :
    AlgebraicGeometry.AffineGroupScheme.tangentDeriv G ⟨_, map_rightUnitor_mem G w⟩ =
      tangentDerivAt G (CommAlgCat.of K K) w := by
  refine LinearMap.ext fun f => ?_
  rw [AlgebraicGeometry.AffineGroupScheme.LieBracket.tangentDeriv_apply, homEquiv_symm_map,
    tangentDerivAt_apply]
  exact snd_rightUnitor _

/-- The point `e_K⁻¹(1 ⊗ v)` of `𝔤(K)` has the tangent map of `v`. -/
theorem tangentDerivAt_lieVecAtEquiv_symm_one_tmul (v : LieVec G) :
    tangentDerivAt G (CommAlgCat.of K K) (Additive.toMul
      ((lieVecAtEquiv (CommAlgCat.of K K) hG).symm ((1 : K) ⊗ₜ[K] v))) =
      AlgebraicGeometry.AffineGroupScheme.tangentDeriv G (ofVec v) := by
  refine LinearMap.ext fun f => ?_
  rw [tangentDerivAt_lieVecAtEquiv_symm_tmul]
  change 1 * (AlgebraicGeometry.AffineGroupScheme.tangentDeriv G (ofVec v) f) = _
  rw [one_mul]

/-- At `R = K`, `Ad` is `AffineGroupScheme.adjoint`: `Ad(g)(1 ⊗ x) = 1 ⊗ Ad(g)x` for `g ∈ G(K)` and
`x ∈ Lie(G)`; so `adjointRep` is a morphism `G ⟶ GL_{Lie G}` whose component at `K` is `adjoint`. -/
theorem adjointRep_app_one_tmul (g : G.obj (.of K K))
    (x : AlgebraicGeometry.AffineGroupScheme.lieAlgebra G) :
    (show LinearMap.GeneralLinearGroup K (K ⊗[K] LieVec G) from
      ((adjointRep hG).app (.of K K)).hom g).val ((1 : K) ⊗ₜ[K] toVec x) =
      (1 : K) ⊗ₜ[K] toVec (AlgebraicGeometry.AffineGroupScheme.adjoint G g x) := by
  set w := Additive.toMul ((lieVecAtEquiv (CommAlgCat.of K K) hG).symm ((1 : K) ⊗ₜ[K] toVec x))
  set w₂ := Additive.toMul ((lieVecAtEquiv (CommAlgCat.of K K) hG).symm
    ((1 : K) ⊗ₜ[K] toVec (AlgebraicGeometry.AffineGroupScheme.adjoint G g x)))
  have h1 : (⟨_, map_rightUnitor_mem G w⟩ : AlgebraicGeometry.AffineGroupScheme.lieAlgebra G) =
      x := by
    refine AlgebraicGeometry.AffineGroupScheme.LieBracket.tangentDeriv_injective G ?_
    rw [tangentDeriv_map_rightUnitor, tangentDerivAt_lieVecAtEquiv_symm_one_tmul]
    rfl
  have h2 : adjointAt G (CommAlgCat.of K K) g w = w₂ := by
    refine tangentDerivAt_injective G (CommAlgCat.of K K) ?_
    rw [tangentDerivAt_lieVecAtEquiv_symm_one_tmul, ← tangentDeriv_map_rightUnitor]
    change _ = AlgebraicGeometry.AffineGroupScheme.tangentDeriv G
      (AlgebraicGeometry.AffineGroupScheme.adjoint G g x)
    congr 1
    refine Subtype.ext ?_
    exact (adjointAt_unit G g w).trans
      (congrArg (fun y => (AlgebraicGeometry.AffineGroupScheme.adjoint G g y).1) h1)
  have hx : ((1 : K) ⊗ₜ[K] toVec x : K ⊗[K] LieVec G) =
      lieVecAtEquiv (CommAlgCat.of K K) hG (Additive.ofMul w) :=
    ((lieVecAtEquiv (CommAlgCat.of K K) hG).apply_symm_apply _).symm
  rw [hx]
  refine (adjointRep_app_apply hG (CommAlgCat.of K K) g (Additive.ofMul w)).trans ?_
  change lieVecAtEquiv (CommAlgCat.of K K) hG
    (Additive.ofMul (adjointAt G (CommAlgCat.of K K) g w)) = _
  rw [h2]
  exact (lieVecAtEquiv (CommAlgCat.of K K) hG).apply_symm_apply _

end Adjoint

variable (K) in
/-- The statement `AdjointMorphismStatement` holds: for an algebraic group `G` over `K`,
`Ad` is a morphism of group functors `G ⟶ GL_{Lie G}` (`adjointRep`) whose component at `K` is
`AffineGroupScheme.adjoint`, with `Lie G` itself as the vector-space model. -/
theorem adjointMorphismStatement : AdjointMorphismStatement.{u} (K := K) := by
  intro G _ hG
  refine ⟨LieVec G, inferInstance, inferInstance,
    { toFun := fun x => toVec (Additive.toMul x)
      invFun := fun v => Additive.ofMul (ofVec v)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun a b => toVec_mul G (Additive.toMul a) (Additive.toMul b) },
    fun c x => toVec_smul G c x, adjointRep hG, fun g x => adjointRep_app_one_tmul hG g x⟩

end AlgebraicGroup
