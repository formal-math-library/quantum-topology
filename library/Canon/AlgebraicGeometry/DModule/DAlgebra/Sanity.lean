import Canon.AlgebraicGeometry.DModule.DAlgebra
import Mathlib.Algebra.Polynomial.Derivation

noncomputable section

open CategoryTheory Polynomial

universe u

namespace Algebra

/-- Degenerate instance: `L = B` with the constant filtration `L_i = B` (operators of order zero
only) is an affine algebra of differential operators on `X = Spec B`.
Catalogue: rt-def-affine-algebra-underlying-sheaf-rings-differential-operators. -/
theorem exists_affineDiffOpAlgebra_self (R B : Type*) [CommRing R] [CommRing B] [Algebra R B] :
    ∃ L : AffineDiffOpAlgebra R B B, ∀ i, L.F i = ⊤ :=
  ⟨{ ι := AlgHom.id R B
     F := fun _ => ⊤
     mono := fun _ _ _ => le_rfl
     mul_le := fun _ _ => le_top
     exhaustive := fun _ => ⟨0, Submodule.mem_top⟩
     zero_eq := by rw [AlgHom.toLinearMap_id, LinearMap.range_id]
     commutator_mem := fun _ a x _ => by rw [mul_comm, sub_self]; exact zero_mem _
     fg_gr := fun _ => ⟨∅, by simp, le_sup_of_le_right le_rfl⟩
     gen := fun _ => le_sup_of_le_right le_rfl }, fun _ => rfl⟩

/-- Non-instance (2.3.2): on `X = Spec ℚ`, `L = ℚ[X]` with the constant filtration `L_i = L` is not
an affine algebra of differential operators, since `L_0 = ℚ[X]` is not the image of `ℚ`.
Catalogue: rt-def-affine-algebra-underlying-sheaf-rings-differential-operators. -/
theorem not_exists_affineDiffOpAlgebra_top :
    ¬ ∃ L : AffineDiffOpAlgebra ℚ ℚ ℚ[X], ∀ i, L.F i = ⊤ := by
  rintro ⟨L, hL⟩
  have h := L.zero_eq
  rw [hL 0] at h
  have hX : (X : ℚ[X]) ∈ LinearMap.range L.ι.toLinearMap := by rw [← h]; exact Submodule.mem_top
  obtain ⟨q, hq⟩ := hX
  have hC : L.ι q = C q := by simpa [Polynomial.algebraMap_eq] using L.ι.commutes q
  rw [AlgHom.toLinearMap_apply, hC] at hq
  simpa using congrArg natDegree hq

/-- Instance: `O_X` is a `D_X`-algebra with `∇_ξ = ξ`.
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.exists_self (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] :
    ∃ D : DAlgebra k A A, ∀ ξ a, D.conn ξ a = ξ a :=
  ⟨{ conn :=
      { toFun := fun ξ => (ξ : Module.End k A)
        map_add' := fun _ _ => LinearMap.ext fun _ => rfl
        map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
     conn_algebraMap := fun _ _ => rfl
     conn_mul := fun ξ x y => by
       show ξ (x * y) = ξ x * y + x * ξ y
       rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
     conn_lie := fun _ _ => Derivation.commutator_coe_linear_map }, fun _ _ => rfl⟩

/-- Non-instance: on `X = 𝔸¹_ℚ`, the zero connection on `O_X` is not a `D_X`-algebra structure
(`∇_{∂}(x) = 1`).
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.not_exists_conn_eq_zero :
    ¬ ∃ D : DAlgebra ℚ ℚ[X] ℚ[X], ∀ ξ, D.conn ξ = 0 := by
  rintro ⟨D, hD⟩
  have h := D.conn_algebraMap (derivative' (R := ℚ)) X
  rw [hD] at h
  simp at h

/-- Characterisation: the connection satisfies the `O_X`-Leibniz rule
`∇_ξ(a x) = ξ(a) x + a ∇_ξ x`.
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.conn_smul_apply {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B]
    [Algebra A B] [Algebra k B] [IsScalarTower k A B] (D : DAlgebra k A B)
    (ξ : Derivation k A A) (a : A) (x : B) : D.conn ξ (a • x) = ξ a • x + a • D.conn ξ x := by
  rw [Algebra.smul_def, D.conn_mul, D.conn_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def]

/-- Characterisation: the unit of a `D_X`-algebra is horizontal, `∇_ξ 1 = 0`.
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.conn_one {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B]
    [Algebra A B] [Algebra k B] [IsScalarTower k A B] (D : DAlgebra k A B)
    (ξ : Derivation k A A) : D.conn ξ 1 = 0 := by
  rw [← map_one (algebraMap A B), D.conn_algebraMap, ξ.map_one_eq_zero, map_zero]

/-- Characterisation: horizontal sections `{x : ∇_ξ x = 0 for all ξ}` are closed under products
(with `conn_one`, they form a `k`-subalgebra of `B`).
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.conn_mul_eq_zero {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A] [Ring B]
    [Algebra A B] [Algebra k B] [IsScalarTower k A B] (D : DAlgebra k A B) {x y : B}
    (hx : ∀ ξ, D.conn ξ x = 0) (hy : ∀ ξ, D.conn ξ y = 0) (ξ : Derivation k A A) :
    D.conn ξ (x * y) = 0 := by
  rw [D.conn_mul, hx, hy, zero_mul, mul_zero, add_zero]

/-- Edge of the domain, `X = Spec k` a point (`Θ_X = Der_k(k) = 0`): every `D_X`-algebra
structure is the zero connection.
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.conn_eq_zero_of_point {k B : Type*} [CommRing k] [Ring B] [Algebra k B]
    (D : DAlgebra k k B) (ξ : Derivation k k k) : D.conn ξ = 0 := by
  have hξ : ξ = 0 := Derivation.ext fun c => by
    rw [Derivation.zero_apply, ← mul_one c, ← smul_eq_mul, ξ.map_smul, ξ.map_one_eq_zero,
      smul_zero]
  rw [hξ, map_zero]

/-- Edge of the domain, `X = Spec k` a point: every `k`-algebra `B`, commutative or not, is a
`D_X`-algebra (with the zero connection).
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.exists_of_point (k B : Type*) [CommRing k] [Ring B] [Algebra k B] :
    ∃ D : DAlgebra k k B, ∀ ξ, D.conn ξ = 0 :=
  ⟨{ conn := 0
     conn_algebraMap := fun ξ a => by
       rw [LinearMap.zero_apply, LinearMap.zero_apply, ← mul_one a, ← smul_eq_mul, ξ.map_smul,
         ξ.map_one_eq_zero, smul_zero, map_zero]
     conn_mul := fun _ _ _ => by
       simp only [LinearMap.zero_apply, zero_mul, mul_zero, add_zero]
     conn_lie := fun _ _ => by
       simp only [LinearMap.zero_apply, Ring.lie_def, sub_self] }, fun _ => rfl⟩

/-- Instance: on `Y = X` (any `D_X`-structure on `O_X`), `O_X` in every degree with `d = 0`, `Ω¹`
acting by `0` and `∇_ξ = ξ` is a `D_XΩ/X`-complex.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
theorem DAlgebra.OmegaComplex.exists_unit {k : Type*} {A : Type u} [CommRing k] [CommRing A]
    [Algebra k A] (D : DAlgebra k A A) :
    ∃ C : D.OmegaComplex, ∀ n, ∃ e : C.obj n ≅ ModuleCat.of A A,
      ∀ ξ m, e.toLinearEquiv (C.conn n ξ m) = ξ (e.toLinearEquiv m) := by
  have hD : ∀ ξ b, D.conn ξ b = ξ b := fun ξ b => D.conn_algebraMap ξ b
  refine ⟨{ obj := fun _ => ModuleCat.of A A
            d := fun _ => 0
            d_d := fun _ _ => rfl
            act := fun _ => 0
            act_act := fun _ _ _ => rfl
            d_smul := fun _ b m => by simp
            d_act := fun _ _ _ => by simp
            conn := fun _ ξ => ξ.toLinearMap.toAddMonoidHom
            conn_add := fun _ _ _ _ => rfl
            conn_smul := fun _ _ _ _ => rfl
            conn_leibniz := fun _ ξ b m => by
              show ξ (b * m) = D.conn ξ b * m + b * ξ m
              rw [hD, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
            conn_d := fun _ _ _ => by simp
            conn_act := fun _ _ _ _ => by simp
            conn_lie := fun _ _ _ m => Derivation.commutator_apply m },
    fun _ => ⟨Iso.refl _, fun _ _ => rfl⟩⟩

/-- Non-instance: on `Y = X = 𝔸¹_ℚ`, a `D_XΩ/X`-complex whose degree-zero term is `O_X` cannot
carry the zero connection (`∇_∂(x · 1) = 1`).
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
theorem DAlgebra.OmegaComplex.not_exists_conn_eq_zero :
    ¬ ∃ (D : DAlgebra ℚ ℚ[X] ℚ[X]) (C : D.OmegaComplex) (e : C.obj 0 ≅ ModuleCat.of ℚ[X] ℚ[X]),
      ∀ ξ m, C.conn 0 ξ m = 0 := by
  rintro ⟨D, C, e, hC⟩
  have hX : D.conn (derivative' (R := ℚ)) X = 1 := by
    simpa using D.conn_algebraMap (derivative' (R := ℚ)) X
  have h := C.conn_leibniz 0 (derivative' (R := ℚ)) X (e.toLinearEquiv.symm 1)
  rw [hC, hC, hX, one_smul, smul_zero, add_zero] at h
  simpa using congrArg e.toLinearEquiv h

/-- Characterisation: the graded Leibniz rule for the 1-form `b dc`:
`d(b dc · m) = db · dc · m - b dc · dm`.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
theorem DAlgebra.OmegaComplex.d_act_smul {k A B : Type*} [CommRing k] [CommRing A] [Algebra k A]
    [CommRing B] [Algebra A B] [Algebra k B] [IsScalarTower k A B] {D : DAlgebra k A B}
    (C : D.OmegaComplex) (n : ℤ) (b c : B) (m : C.obj n) :
    C.d (n + 1) (C.act n (b • KaehlerDifferential.D A B c) m) =
      C.act (n + 1) (KaehlerDifferential.D A B b) (C.act n (KaehlerDifferential.D A B c) m) -
        C.act (n + 1) (b • KaehlerDifferential.D A B c) (C.d n m) := by
  simp only [map_smul, LinearMap.smul_apply, C.d_smul, C.d_act, smul_neg, sub_eq_add_neg]

/-- Edge of the domain, `Y = X` (`Ω_{X/X} = 0`): the forms act by zero.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
theorem DAlgebra.OmegaComplex.act_eq_zero_self {k A : Type*} [CommRing k] [CommRing A]
    [Algebra k A] {D : DAlgebra k A A} (C : D.OmegaComplex) (n : ℤ) (ω : Ω[A⁄A]) (m : C.obj n) :
    C.act n ω m = 0 := by
  have : Subsingleton Ω[A⁄A] :=
    KaehlerDifferential.subsingleton_of_surjective A A fun a => ⟨a, rfl⟩
  rw [Subsingleton.elim ω 0, map_zero, LinearMap.zero_apply]

/-- Edge of the domain, `Y = X`: the differential is `O_X`-linear, `d(b m) = b dm`, so a
`D_XΩ/X`-complex on `X` is a complex of `O_X`-modules with flat connections commuting with `d`.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
theorem DAlgebra.OmegaComplex.d_smul_self {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {D : DAlgebra k A A} (C : D.OmegaComplex) (n : ℤ) (b : A) (m : C.obj n) :
    C.d n (b • m) = b • C.d n m := by
  rw [C.d_smul, C.act_eq_zero_self, zero_add]

end Algebra

namespace AlgebraicGeometry.ChiralEnvelope

/-- Commutativity: on a commutative chiral module the actions of any two elements of the fibre
algebra commute (it is `Sym(M_x)`, not the tensor algebra).
Catalogue: rt-def-commutative-chiral-algebra-module. -/
theorem smul_smul_comm {k Mx : Type*} [CommRing k] [AddCommGroup Mx] [Module k Mx]
    (V : CommModuleCat.{u} k Mx) (a b : fibreAlgebra k Mx) (v : V) : a • b • v = b • a • v := by
  rw [smul_smul, mul_comm, ← smul_smul]

/-- Degenerate case `M = 0` (`A` the unit chiral algebra): `Sym(0) = k`, so commutative chiral
modules are `k`-modules.
Catalogue: rt-def-commutative-chiral-algebra-module. -/
theorem bijective_algebraMap_punit (k : Type*) [CommRing k] :
    Function.Bijective (algebraMap k (fibreAlgebra k PUnit)) := by
  refine ⟨(SymmetricAlgebra.algebraMap_leftInverse (R := k) PUnit).injective, fun a => ?_⟩
  induction a using SymmetricAlgebra.induction with
  | algebraMap r => exact ⟨r, rfl⟩
  | ι x => exact ⟨0, by rw [map_zero, Subsingleton.elim x 0, map_zero]⟩
  | mul a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r * s, map_mul _ r s⟩
  | add a b ha hb =>
    obtain ⟨r, rfl⟩ := ha
    obtain ⟨s, rfl⟩ := hb
    exact ⟨r + s, map_add _ r s⟩

/-- For `M_x = ℚ` the fibre algebra is a polynomial ring: its generator is not nilpotent (it is
`Sym`, not the exterior algebra).
Catalogue: rt-def-commutative-chiral-algebra-module. -/
theorem ι_one_pow_ne_zero (n : ℕ) :
    (SymmetricAlgebra.ι ℚ ℚ 1 : fibreAlgebra ℚ ℚ) ^ n ≠ 0 := by
  intro h
  have h' := congrArg (SymmetricAlgebra.lift (LinearMap.toSpanSingleton ℚ ℚ[X] X)) h
  rw [map_pow, SymmetricAlgebra.lift_ι_apply, LinearMap.toSpanSingleton_apply_one, map_zero] at h'
  exact pow_ne_zero n X_ne_zero h'

/-- The fibre algebra is read off the given `M_x` alone: isomorphic `k`-modules give isomorphic
fibre algebras, compatibly with the generators.
Catalogue: rt-def-commutative-chiral-algebra-module. -/
theorem fibreAlgebra_congr {k Mx Nx : Type*} [CommRing k] [AddCommGroup Mx] [Module k Mx]
    [AddCommGroup Nx] [Module k Nx] (e : Mx ≃ₗ[k] Nx) :
    ∃ f : fibreAlgebra k Mx ≃ₐ[k] fibreAlgebra k Nx,
      ∀ m, f (SymmetricAlgebra.ι k Mx m) = SymmetricAlgebra.ι k Nx (e m) := by
  refine ⟨AlgEquiv.ofAlgHom
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι k Nx ∘ₗ e.toLinearMap))
    (SymmetricAlgebra.lift (SymmetricAlgebra.ι k Mx ∘ₗ e.symm.toLinearMap)) ?_ ?_, fun m => ?_⟩
  · refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun n => ?_)
    exact (congrArg (SymmetricAlgebra.lift (SymmetricAlgebra.ι k Nx ∘ₗ e.toLinearMap))
      (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k Mx ∘ₗ e.symm.toLinearMap) n)).trans
      ((SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k Nx ∘ₗ e.toLinearMap) (e.symm n)).trans
        (congrArg (SymmetricAlgebra.ι k Nx) (e.apply_symm_apply n)))
  · refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun n => ?_)
    exact (congrArg (SymmetricAlgebra.lift (SymmetricAlgebra.ι k Mx ∘ₗ e.symm.toLinearMap))
      (SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k Nx ∘ₗ e.toLinearMap) n)).trans
      ((SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ι k Mx ∘ₗ e.symm.toLinearMap) (e n)).trans
        (congrArg (SymmetricAlgebra.ι k Mx) (e.symm_apply_apply n)))
  · simp only [AlgEquiv.ofAlgHom_apply, SymmetricAlgebra.lift_ι_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearEquiv.coe_coe]

/-- At the given module `M_x = ℚ` (outside the source's domain: a fibre of an admissible `M` is zero
or infinite-dimensional): a commutative chiral module (the fibre algebra acting on
itself) on which the generator of `Sym(M_x)` acts by a nonzero operator.
Catalogue: rt-def-commutative-chiral-algebra-module. -/
theorem exists_ι_smul_ne_zero :
    ∃ (V : CommModuleCat.{0} ℚ ℚ) (v : V), (SymmetricAlgebra.ι ℚ ℚ 1 : fibreAlgebra ℚ ℚ) • v ≠ 0 :=
  ⟨ModuleCat.of _ (fibreAlgebra ℚ ℚ), (1 : fibreAlgebra ℚ ℚ), by
    show (SymmetricAlgebra.ι ℚ ℚ 1 : fibreAlgebra ℚ ℚ) * 1 ≠ 0
    rw [mul_one, ← pow_one (SymmetricAlgebra.ι ℚ ℚ 1 : fibreAlgebra ℚ ℚ)]
    exact ι_one_pow_ne_zero 1⟩

end AlgebraicGeometry.ChiralEnvelope

namespace Algebra.ConstantLinePrep

section General

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Apply a map coefficientwise to a polynomial. -/
def coeffwiseFun (f : A →ₗ[k] A) (p : A[X]) : A[X] :=
  ∑ n ∈ p.support, monomial n (f (p.coeff n))

theorem coeff_coeffwiseFun (f : A →ₗ[k] A) (p : A[X]) (m : ℕ) :
    (coeffwiseFun f p).coeff m = f (p.coeff m) := by
  rw [coeffwiseFun, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- The coefficientwise extension of a `k`-linear map of `A` to `A[Y]`. -/
def coeffwise (f : A →ₗ[k] A) : Module.End k A[X] where
  toFun := coeffwiseFun f
  map_add' p q := by ext m; simp [coeff_coeffwiseFun]
  map_smul' c p := by
    ext m
    simp only [coeff_coeffwiseFun, coeff_smul, RingHom.id_apply, LinearMap.map_smul_of_tower]

@[simp]
theorem coeff_coeffwise (f : A →ₗ[k] A) (p : A[X]) (m : ℕ) :
    (coeffwise f p).coeff m = f (p.coeff m) :=
  coeff_coeffwiseFun f p m

/-- The product connection on `A[Y]`: `∇_ξ` acts on coefficients. -/
def productConn : Derivation k A A →ₗ[A] Module.End k A[X] where
  toFun ξ := coeffwise (ξ : A →ₗ[k] A)
  map_add' ξ η := by
    refine LinearMap.ext fun p => Polynomial.ext fun m => ?_
    simp [coeff_coeffwise]
  map_smul' a ξ := by
    refine LinearMap.ext fun p => Polynomial.ext fun m => ?_
    simp [coeff_smul, coeff_coeffwise]

@[simp]
theorem coeff_productConn (ξ : Derivation k A A) (p : A[X]) (m : ℕ) :
    (productConn ξ p).coeff m = ξ (p.coeff m) :=
  coeff_coeffwise _ p m

/-- `∇_ξ` commutes with `∂_Y`. -/
theorem derivative_productConn (ξ : Derivation k A A) (p : A[X]) :
    derivative (productConn ξ p) = productConn ξ (derivative p) := by
  ext m
  simp only [coeff_derivative, coeff_productConn, Derivation.leibniz, smul_eq_mul, map_add,
    Derivation.map_natCast, Derivation.map_one_eq_zero, add_zero, mul_zero, zero_add]
  ring

/-- `⟨∂_Y, ·⟩ : Ω_{Y/X} → O_Y`, which identifies `Ω_{Y/X} = B dY` with `B`. -/
def contractY : Ω[A[X]⁄A] →ₗ[A[X]] A[X] :=
  (derivative' (R := A)).liftKaehlerDifferential

@[simp]
theorem contractY_D (c : A[X]) : contractY (KaehlerDifferential.D A A[X] c) = derivative c :=
  Derivation.liftKaehlerDifferential_comp_D _ c

/-- The degree-one action `ω · (f, g) = (0, ⟨∂_Y, ω⟩ f)`. -/
def omegaAct : Ω[A[X]⁄A] →ₗ[A[X]] A[X] × A[X] →ₗ[A[X]] A[X] × A[X] :=
  LinearMap.mk₂ A[X] (fun ω p => (0, contractY ω * p.1))
    (fun ω₁ ω₂ p => by simp [add_mul])
    (fun c ω p => by simp [mul_assoc])
    (fun ω p q => by simp [mul_add])
    (fun c ω p => by simp [mul_left_comm])

@[simp]
theorem omegaAct_apply (ω : Ω[A[X]⁄A]) (p : A[X] × A[X]) :
    omegaAct ω p = (0, contractY ω * p.1) :=
  rfl

/-- The de Rham differential `d(f, g) = (0, ∂_Y f)`. -/
def omegaD : A[X] × A[X] →+ A[X] × A[X] :=
  AddMonoidHom.mk' (fun p => (0, derivative p.1)) fun p q => by simp

@[simp]
theorem omegaD_apply (p : A[X] × A[X]) : omegaD p = (0, derivative p.1) :=
  rfl

/-- The componentwise connection on `Ω^0 ⊕ Ω^1`. -/
def omegaConn (ξ : Derivation k A A) : A[X] × A[X] →+ A[X] × A[X] :=
  (productConn ξ).toAddMonoidHom.prodMap (productConn ξ).toAddMonoidHom

@[simp]
theorem omegaConn_apply (ξ : Derivation k A A) (p : A[X] × A[X]) :
    omegaConn ξ p = (productConn ξ p.1, productConn ξ p.2) :=
  rfl

/-- The constant `D_X`-scheme `X × 𝔸¹`: `B = A[Y]` with the product connection.
Catalogue: rt-def-d-module-algebra. -/
def constantDAlgebra : Algebra.DAlgebra k A A[X] where
  conn := productConn
  conn_algebraMap ξ a := by
    ext m
    simp only [coeff_productConn, Polynomial.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_C]
    split_ifs <;> simp
  conn_mul ξ p q := by
    ext m
    simp only [coeff_productConn, coeff_mul, coeff_add, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    all_goals exact Finset.sum_congr rfl fun x _ => by ring
  conn_lie ξ η := by
    refine LinearMap.ext fun p => Polynomial.ext fun m => ?_
    simp [Ring.lie_def, Derivation.commutator_apply, coeff_productConn]

@[simp]
theorem constantDAlgebra_conn (ξ : Derivation k A A) (p : A[X]) :
    (constantDAlgebra (k := k)).conn ξ p = productConn ξ p :=
  rfl

/-- The `D_XΩ/X`-complex `⊕_j Ω_{Y/X}[j]` on the constant `D_X`-scheme `Y = X × 𝔸¹`.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
def shiftedDeRham : (constantDAlgebra (k := k) (A := A)).OmegaComplex where
  obj _ := ModuleCat.of A[X] (A[X] × A[X])
  d _ := omegaD
  d_d _ m := by simp [omegaD_apply]
  act _ := omegaAct
  act_act _ ω m := by simp [omegaAct_apply]
  d_smul _ b m := by
    change omegaD (b • (m : A[X] × A[X])) = omegaAct _ m + b • omegaD (m : A[X] × A[X])
    simp [derivative_mul, omegaD_apply, omegaAct_apply, contractY_D]
  d_act _ c m := by simp [omegaD_apply, omegaAct_apply, contractY_D]
  conn _ ξ := omegaConn ξ
  conn_add _ ξ η m := by simp [omegaConn_apply]
  conn_smul _ a ξ m := by
    change (productConn (a • ξ) m.1, productConn (a • ξ) m.2) =
      (C a * productConn ξ m.1, C a * productConn ξ m.2)
    rw [map_smul]
    ext <;> simp [coeff_smul, coeff_C_mul]
  conn_leibniz _ ξ b m := by
    change (productConn ξ (b * m.1), productConn ξ (b * m.2)) =
      (productConn ξ b * m.1 + b * productConn ξ m.1,
        productConn ξ b * m.2 + b * productConn ξ m.2)
    have h := (constantDAlgebra (k := k) (A := A)).conn_mul ξ
    simp only [constantDAlgebra_conn] at h
    rw [h, h]
  conn_d _ ξ m := by simp [derivative_productConn, omegaConn_apply, omegaD_apply]
  conn_act _ ξ c m := by
    have h := (constantDAlgebra (k := k) (A := A)).conn_mul ξ
    simp only [constantDAlgebra_conn] at h
    change omegaConn ξ (omegaAct _ (m : A[X] × A[X])) =
      omegaAct _ (m : A[X] × A[X]) + omegaAct _ (omegaConn ξ (m : A[X] × A[X]))
    simp [h, derivative_productConn, omegaConn_apply, omegaAct_apply, contractY_D]
  conn_lie _ ξ η m := by
    have h := (constantDAlgebra (k := k) (A := A)).conn_lie ξ η
    simp only [constantDAlgebra] at h
    simp [h, Ring.lie_def, omegaConn_apply]

end General

end Algebra.ConstantLinePrep

namespace Algebra

/-- Example: the `D_X`-algebra `O_{X × 𝔸¹} = ℚ[X][Y]` on the affine line `X = 𝔸¹_ℚ`, the constant
`D_X`-scheme `X × 𝔸¹` (Beilinson–Drinfeld §2.6.1), `∇_ξ` acting on the coefficients in `ℚ[X]`;
`∇_∂(X · Y) = Y ≠ 0`, and `B ≠ O_X`.
Catalogue: rt-def-d-module-algebra. -/
def affineLineConstant_prepWitness : DAlgebra ℚ ℚ[X] ℚ[X][X] :=
  ConstantLinePrep.constantDAlgebra

/-- Example: the `D_XΩ/X`-complex `⊕_j Ω_{Y/X}[j]` (the relative de Rham complex of
`Y = X × 𝔸¹` over `X = 𝔸¹_ℚ` and its shifts) on `affineLineConstant_prepWitness`
(Beilinson–Drinfeld §7.9.3): every `M^n = B ⊕ B` is nonzero, `d(Y, 0) = (0, 1) ≠ 0`, and `dY`
acts non-trivially.
Catalogue: rt-def-d-x-x-complex-d-x-scheme. -/
def affineLineDeRham_prepWitness : DAlgebra.OmegaComplex affineLineConstant_prepWitness :=
  ConstantLinePrep.shiftedDeRham

/-- Inside the printed domain (`X = 𝔸¹_ℚ` smooth connected, the constant `D_X`-algebra
`C_X = C ⊗ O_X` for `C = ℚ[Y]`, Beilinson–Drinfeld §2.6.1): there is a `D_X`-algebra structure on
`ℚ[X][Y]` with `∇_∂(X Y) = Y` and `∇_∂ Y = 0`.
Catalogue: rt-def-d-module-algebra. -/
theorem DAlgebra.exists_conn_C_mul_X :
    ∃ D : DAlgebra ℚ ℚ[X] ℚ[X][X],
      D.conn (derivative' (R := ℚ)) (C (X : ℚ[X]) * X) = X ∧
        D.conn (derivative' (R := ℚ)) (X : ℚ[X][X]) = 0 := by
  refine ⟨ConstantLinePrep.constantDAlgebra, ?_, ?_⟩
  · refine Polynomial.ext fun m => ?_
    rw [ConstantLinePrep.constantDAlgebra_conn, ConstantLinePrep.coeff_productConn, coeff_C_mul,
      coeff_X]
    split_ifs <;> simp only [mul_one, mul_zero, derivative'_apply, derivative_X, map_zero]
  · refine Polynomial.ext fun m => ?_
    rw [ConstantLinePrep.constantDAlgebra_conn, ConstantLinePrep.coeff_productConn, coeff_X,
      coeff_zero]
    split_ifs <;> simp only [derivative'_apply, derivative_one, map_zero]

end Algebra
