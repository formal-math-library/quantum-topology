import Canon.AlgebraicGeometry.DModule.IntegrableConnection
import Canon.Models.LaurentLogConnection
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory TensorProduct

universe u

noncomputable section

namespace IntegrableConnectionSanity

section Trivial

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- The trivial connection `∇ = d` on `O_X`, `a ↦ da ⊗ 1`. -/
def trivialConnection : Connection R A A where
  toLinearMap := ((TensorProduct.mk A Ω[A⁄R] A).flip 1).restrictScalars R ∘ₗ
    (KaehlerDifferential.D R A).toLinearMap
  leibniz a m := by
    change KaehlerDifferential.D R A (a * m) ⊗ₜ[A] (1 : A) =
      a • (KaehlerDifferential.D R A m ⊗ₜ[A] (1 : A)) + KaehlerDifferential.D R A a ⊗ₜ[A] m
    rw [Derivation.leibniz, add_tmul, smul_tmul', smul_tmul m (KaehlerDifferential.D R A a) (1 : A),
      smul_eq_mul, mul_one]

/-- The covariant derivative of `(O_X, d)` along `ξ` is `ξ` itself.
Catches: a connection form not recovering ∇_ξ = ξ on `O_X`.
Catalogue: rt-def-d-module-vector-bundle-integrable-connection-relative-versio. -/
theorem trivialConnection_covariantDerivative (ξ : Derivation R A A) :
    (trivialConnection R A).covariantDerivative ξ = (ξ : Module.End R A) := by
  refine LinearMap.ext fun m => ?_
  change TensorProduct.lid A A (LinearMap.rTensor A
    ((KaehlerDifferential.linearMapEquivDerivation R A).symm ξ)
      (KaehlerDifferential.D R A m ⊗ₜ[A] (1 : A))) = ξ m
  rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    KaehlerDifferential.linearMapEquivDerivation_symm_apply,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_one]

/-- Test (relative version): `(O_X, d_{X/S})` is integrable, `∇² = 0`.
Catches: an integrability condition that `d` fails (wrong curvature sign or bracket).
Catalogue: rt-def-d-module-vector-bundle-integrable-connection-relative-versio,
rt-def-vector-bundle-integrable-connection. -/
theorem trivialConnection_isIntegrable : (trivialConnection R A).IsIntegrable := fun ξ η => by
  simp only [Connection.curvature, trivialConnection_covariantDerivative,
    Derivation.commutator_coe_linear_map, sub_self]

/-- The trivial bundle `O_X` with `∇ = d` is a vector bundle with integrable connection
(absolute case `X/ℂ`).
Catches: extra conditions on `IntegrableConnection` excluding `(O_X, d)`.
Catalogue: rt-def-vector-bundle-integrable-connection. -/
theorem nonempty_integrableConnection_trivial (B : Type*) [CommRing B] [Algebra ℂ B] :
    Nonempty (IntegrableConnection ℂ B B) :=
  ⟨{ trivialConnection ℂ B with isIntegrable := trivialConnection_isIntegrable ℂ B }⟩

/-- The connection `∇ = d + ω` on `O_X`, `a ↦ da ⊗ 1 + a ω ⊗ 1`. -/
def twistedConnection (ω : Ω[A⁄R]) : Connection R A A where
  toLinearMap := (trivialConnection R A).toLinearMap +
    (((TensorProduct.mk A Ω[A⁄R] A).flip 1) ∘ₗ
      LinearMap.toSpanSingleton A Ω[A⁄R] ω).restrictScalars R
  leibniz a m := by
    rw [LinearMap.add_apply, LinearMap.add_apply, (trivialConnection R A).leibniz,
      LinearMap.restrictScalars_apply, LinearMap.restrictScalars_apply, map_smul, smul_add]
    abel

/-- Contracting `ω ⊗ 1` with a vector field `ξ` gives `ω(ξ)`. -/
theorem contractKaehler_tmul_one (ξ : Derivation R A A) (ω : Ω[A⁄R]) :
    ξ.contractKaehler A (ω ⊗ₜ[A] (1 : A)) = ξ.liftKaehlerDifferential ω := by
  simp [Derivation.contractKaehler]

/-- The covariant derivative of `d + ω` along `ξ` is `m ↦ ξ m + ω(ξ) m`. -/
theorem twistedConnection_covariantDerivative (ω : Ω[A⁄R]) (ξ : Derivation R A A) (m : A) :
    (twistedConnection R A ω).covariantDerivative ξ m = ξ m + ξ.liftKaehlerDifferential ω * m := by
  have h : (twistedConnection R A ω).toLinearMap m =
      (KaehlerDifferential.D R A m + m • ω) ⊗ₜ[A] (1 : A) := by
    rw [add_tmul]
    rfl
  rw [Connection.covariantDerivative, LinearMap.comp_apply, h, LinearMap.restrictScalars_apply,
    contractKaehler_tmul_one, map_add, Derivation.liftKaehlerDifferential_comp_D, map_smul,
    smul_eq_mul, mul_comm]

/-- The trivial flat connection in Koszul form, `∇_ξ = ξ`. -/
def trivialFlatKoszul : FlatKoszulConnection R A A where
  toLinearMap :=
    { toFun := fun ξ => (ξ : Module.End R A)
      map_add' := fun ξ η => Derivation.coe_add_linearMap ξ η
      map_smul' := fun a ξ => Derivation.coe_smul_linearMap a ξ }
  leibniz ξ a m := by
    change ξ (a * m) = a * ξ m + ξ a * m
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm m]
  isFlat ξ η := (Derivation.commutator_coe_linear_map ..).symm

/-- The flat connection `∇_ξ m = ξ m + ξ(x) m` (`∇ = d + dx`) on `O_X`, in Koszul form;
its horizontal sections are the multiples of `e^{-x}`. -/
def expFlatKoszul (x : A) : FlatKoszulConnection R A A where
  toLinearMap :=
    { toFun := fun ξ => (ξ : Module.End R A) + LinearMap.mulLeft R (ξ x)
      map_add' := fun ξ η => by
        ext m
        simp only [LinearMap.add_apply, Derivation.coeFn_coe, Derivation.coe_add, Pi.add_apply,
          LinearMap.mulLeft_apply]
        ring
      map_smul' := fun a ξ => by
        ext m
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
          Derivation.smul_apply, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul]
        ring }
  leibniz ξ a m := by
    change ξ (a * m) + ξ x * (a * m) = a * (ξ m + ξ x * m) + ξ a * m
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  isFlat ξ η := by
    ext m
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Ring.lie_def, LinearMap.sub_apply,
      Module.End.mul_apply, LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply,
      map_add, Derivation.leibniz, smul_eq_mul, Derivation.commutator_apply]
    ring

variable [Algebra A R] [IsScalarTower R A R]

/-- The trivial bundle with `D = d`, framed at the point by `R ⊗[A] A ≅ R`, is a framed flat
bundle (it corresponds to the trivial one-dimensional representation).
Catches: a frame of the sections rather than of the fibre at `x`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem nonempty_framedFlatKoszulBundle_trivial : Nonempty (FramedFlatKoszulBundle R A A R) :=
  ⟨{ trivialFlatKoszul R A with frame := TensorProduct.AlgebraTensorModule.rid A R R }⟩

/-- The frame identifies `V_x` with the fibre: a framing of the trivial line bundle is by a space
isomorphic to `R`.
Catches: a frame that does not see the fibre `R ⊗[A] E`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem FramedFlatKoszulBundle.nonempty_equiv_of_trivial (W : Type*) [AddCommGroup W] [Module R W]
    (b : FramedFlatKoszulBundle R A A W) : Nonempty (W ≃ₗ[R] R) :=
  ⟨b.frame.symm.trans (TensorProduct.AlgebraTensorModule.rid A R R)⟩

end Trivial

/-- The `1`-form `X dY` on the plane `Spec ℚ[X, Y]`. -/
def planeForm : Ω[MvPolynomial (Fin 2) ℚ⁄ℚ] :=
  (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) •
    KaehlerDifferential.D ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial.X 1)

open MvPolynomial in
/-- Non-instance: on the plane `Spec ℚ[X, Y]`, the connection `∇ = d + X dY` on `O` is not
integrable: `∇_{∂X} ∇_{∂Y} 1 - ∇_{∂Y} ∇_{∂X} 1 = ∂X(X) = 1 ≠ 0` (its curvature is `dX ∧ dY`).
Catches: an integrability condition that every connection satisfies (`∇² = 0` dropped).
Catalogue: rt-def-vector-bundle-integrable-connection,
rt-def-d-module-vector-bundle-integrable-connection-relative-versio. -/
theorem not_isIntegrable_twistedConnection :
    ¬ (twistedConnection ℚ (MvPolynomial (Fin 2) ℚ) planeForm).IsIntegrable := by
  intro h
  have h1 := LinearMap.congr_fun (h (pderiv 0) (pderiv 1)) 1
  simp only [Connection.curvature, LinearMap.sub_apply, Ring.lie_def, Module.End.mul_apply,
    twistedConnection_covariantDerivative, planeForm, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.commutator_apply, pderiv_X_self,
    pderiv_X_of_ne (show (0 : Fin 2) ≠ 1 by decide), Derivation.map_one_eq_zero, smul_eq_mul,
    mul_one, mul_zero, zero_add, add_zero, LinearMap.zero_apply, Derivation.leibniz] at h1
  simp at h1

section DModule

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- Characterisation: `a ∈ O_X` acts on `O_X` by left multiplication, `b ↦ a b` (catches a map
`O_X → D_X` that is not the order-`0` multiplication operators).
Catalogue: rt-def-algebraic-vector-bundle-flat-connection. -/
theorem multiplicationDiffOp_apply (a b : A) :
    (Algebra.multiplicationDiffOp k A a : Module.End k A) b = a * b :=
  rfl

/-- `O_X` with its canonical `D_X`-module structure is a connection (generated by `1`).
Catches: finiteness over `k` instead of over `O_X`.
Catalogue: rt-def-algebraic-vector-bundle-flat-connection. -/
theorem isConnectionDModule_self : Algebra.IsConnectionDModule k A A := by
  let _ := Module.compHom A (Algebra.multiplicationDiffOp k A).toRingHom
  have h : ∀ a : A, a • (1 : A) = a := fun a => mul_one a
  exact ⟨⟨{1}, Submodule.eq_top_iff'.2 fun a =>
    h a ▸ Submodule.smul_mem _ a (Submodule.subset_span (by simp))⟩⟩

/-- Degenerate case: the zero `D_X`-module is a connection (of rank `0`).
Catches: a rank or nontriviality condition excluding the zero module.
Catalogue: rt-def-algebraic-vector-bundle-flat-connection. -/
theorem isConnectionDModule_punit : Algebra.IsConnectionDModule k A PUnit := by
  let _ := Module.compHom PUnit (Algebra.multiplicationDiffOp k A).toRingHom
  exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩

end DModule

/-- Non-instance: an infinite-dimensional `D`-module over `A = k = ℚ` (`ℕ →₀ ℚ`, `D_X = ℚ`) is not
a connection: it is not finitely generated over `O_X`.
Catches: a connection without the finiteness condition over `O_X`.
Catalogue: rt-def-algebraic-vector-bundle-flat-connection. -/
theorem not_isConnectionDModule_finsupp : ¬ Algebra.IsConnectionDModule ℚ ℚ (ℕ →₀ ℚ) := by
  intro h
  have hfin : @Module.Finite ℚ (ℕ →₀ ℚ) _ _
      (Module.compHom (ℕ →₀ ℚ) (Algebra.multiplicationDiffOp ℚ ℚ).toRingHom) := h
  have heq : Module.compHom (ℕ →₀ ℚ) (Algebra.multiplicationDiffOp ℚ ℚ).toRingHom =
      Finsupp.module ℕ ℚ := by
    ext a f i
    change (Algebra.multiplicationDiffOp ℚ ℚ a : Module.End ℚ ℚ) (f i) = a * f i
    rfl
  rw [heq] at hfin
  have := Module.rank_lt_aleph0 ℚ (ℕ →₀ ℚ)
  simp at this

section Stratification

open AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- `φ_αα` is the identity (from the cocycle condition `φ_αα φ_αα = φ_αα`).
Catches: a stratification without the cocycle law.
Catalogue: rt-def-stratification-4. -/
theorem Stratification.equiv_self {X Z : CommAlgCat.{u} k ⥤ Type u} {p : Z ⟶ X}
    (σ : Stratification p) {R : CommAlgCat.{u} k} (α : X.obj R) (h : InfinitelyClose X α α)
    (z : {z : Z.obj R // p.app R z = α}) : σ.equiv α α h z = z :=
  (σ.equiv α α h).injective (σ.cocycle α α α h h h z)

/-- The affine line `R ↦ R`. -/
abbrev affineLine : CommAlgCat.{u} k ⥤ Type u := forget (CommAlgCat.{u} k)

/-- The reduced origin `Spec k → 𝔸¹`. -/
def origin : (Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1} ⟶ affineLine where
  app R := TypeCat.ofHom fun _ => (0 : R)
  naturality R R' f := by
    ext x
    exact (map_zero f.hom).symm

/-- The formal neighbourhood of the origin, `R ↦ {r ∈ R | r nilpotent}`. -/
def formalOrigin : CommAlgCat.{u} k ⥤ Type u where
  obj R := {r : R // IsNilpotent r}
  map f := TypeCat.ofHom fun r => ⟨f.hom r.1, r.2.map f.hom⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the formal neighbourhood of the origin into `𝔸¹`. -/
def formalOriginIncl : formalOrigin (k := k) ⟶ affineLine where
  app _ := TypeCat.ofHom fun r => r.1
  naturality _ _ _ := rfl

/-- On `𝔸¹`, a point infinitely close to a nilpotent point is nilpotent.
Catches: infinitely close as an arbitrary relation.
Catalogue: rt-def-stratification-4. -/
theorem isNilpotent_of_infinitelyClose {R : CommAlgCat.{u} k} {α β : R} (hα : IsNilpotent α)
    (h : InfinitelyClose (affineLine (k := k)) α β) : IsNilpotent β := by
  change Ideal.Quotient.mkₐ k (nilradical R) α = Ideal.Quotient.mkₐ k (nilradical R) β at h
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at h
  rw [show β = α - (α - β) by ring, ← mem_nilradical]
  exact (nilradical R).sub_mem (mem_nilradical.2 hα) h

/-- On `𝔸¹` over `k[ε]`, the points `0` and `ε` are infinitely close.
Catches: infinitely close as equality of points.
Catalogue: rt-def-stratification-4. -/
theorem infinitelyClose_zero_eps :
    InfinitelyClose (affineLine (k := k)) (R := CommAlgCat.of k (DualNumber k))
      (0 : DualNumber k) (DualNumber.eps : DualNumber k) := by
  change Ideal.Quotient.mkₐ k (nilradical (DualNumber k)) 0 =
    Ideal.Quotient.mkₐ k (nilradical (DualNumber k)) DualNumber.eps
  rw [map_zero, eq_comm, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
  exact ⟨2, by rw [pow_two, DualNumber.eps_mul_eps]⟩

/-- The formal neighbourhood of the origin in `𝔸¹` carries a stratification (it is a crystal).
Catches: a definition admitting no crystal at all.
Catalogue: rt-def-stratification-4. -/
theorem nonempty_stratification_formalOrigin :
    Nonempty (Stratification (formalOriginIncl (k := k))) := by
  have hz : ∀ {R : CommAlgCat.{u} k} {α : affineLine.obj R},
      {z : formalOrigin.obj R // formalOriginIncl.app R z = α} → IsNilpotent α := by
    rintro R α ⟨⟨r, hr⟩, rfl⟩
    exact hr
  exact ⟨{ equiv := fun α β h =>
            { toFun := fun z => ⟨⟨β, isNilpotent_of_infinitelyClose (hz z) h⟩, rfl⟩
              invFun := fun z => ⟨⟨α, isNilpotent_of_infinitelyClose (hz z) (Eq.symm h)⟩, rfl⟩
              left_inv := fun z => Subtype.ext (Subtype.ext z.2.symm)
              right_inv := fun z => Subtype.ext (Subtype.ext z.2.symm) }
           natural := fun _ _ _ _ _ _ => rfl
           cocycle := fun _ _ _ _ _ _ _ => rfl }⟩

/-- The formal disc at the origin of `𝔸¹_ℚ` carries a stratification.
Catalogue: rt-def-stratification-4. -/
theorem nonempty_stratification_formalOrigin_rat :
    Nonempty (Stratification (formalOriginIncl (k := ℚ))) :=
  nonempty_stratification_formalOrigin

/-- Non-instance: the reduced origin `Spec k → 𝔸¹` has no stratification (over `k[ε]` the fibre
over `0` is a point and the fibre over `ε` is empty).
Catches: infinitely close as equality (then the reduced point is a crystal).
Catalogue: rt-def-stratification-4. -/
theorem isEmpty_stratification_origin [Nontrivial k] :
    IsEmpty (Stratification (origin (k := k))) := by
  refine ⟨fun σ => ?_⟩
  obtain ⟨z, hz⟩ := σ.equiv _ _ (infinitelyClose_zero_eps (k := k)) ⟨PUnit.unit, rfl⟩
  have h := congrArg TrivSqZeroExt.snd hz
  change TrivSqZeroExt.snd (0 : DualNumber k) = TrivSqZeroExt.snd DualNumber.eps at h
  rw [TrivSqZeroExt.snd_zero, DualNumber.snd_eps] at h
  exact zero_ne_one h

end Stratification

section Monodromy

variable {X : TopCat.{u}} {k : Type u} [CommRing k] {F : X.Sheaf (ModuleCat.{u} k)}
  (T : F.Transport)

/-- Degenerate case: the monodromy along the constant loop is the identity.
Catches: a monodromy not trivial on the constant loop.
Catalogue: rt-def-monodromy. -/
theorem monodromyAlong_refl (x₀ : X) :
    T.monodromyAlong (Path.refl x₀) = LinearEquiv.refl k _ := by
  ext v
  change T.map (Path.Homotopic.Quotient.mk (Path.refl x₀)) v = v
  rw [Path.Homotopic.Quotient.mk_refl, T.map_refl]
  rfl

/-- The monodromy along `γ` followed by `δ` is that along `γ`, then that along `δ`.
Catches: transport along the reversed loop (the wrong composition order).
Catalogue: rt-def-monodromy. -/
theorem monodromyAlong_trans {x₀ : X} (γ δ : Path x₀ x₀) :
    T.monodromyAlong (γ.trans δ) = (T.monodromyAlong γ).trans (T.monodromyAlong δ) := by
  ext v
  change T.map (Path.Homotopic.Quotient.mk (γ.trans δ)) v =
    T.map (Path.Homotopic.Quotient.mk δ) (T.map (Path.Homotopic.Quotient.mk γ) v)
  rw [Path.Homotopic.Quotient.mk_trans, T.map_trans]
  rfl

/-- Agreement: the monodromy along `γ` is the monodromy representation at the class of `γ`.
Catches: disagreement with the upstream monodromy representation.
Catalogue: rt-def-monodromy. -/
theorem monodromyAlong_eq_monodromy {x₀ : X} (γ : Path x₀ x₀) :
    (T.monodromyAlong γ : F.presheaf.stalk x₀ →ₗ[k] F.presheaf.stalk x₀) =
      T.monodromy x₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
  rfl

end Monodromy

section Line

open Polynomial

/-- The origin of the affine line, `ℂ[X] → ℂ`, `f ↦ f(0)`. -/
abbrev evalZeroAlgebra : Algebra ℂ[X] ℂ := (Polynomial.evalRingHom (0 : ℂ)).toAlgebra

attribute [local instance] evalZeroAlgebra

/-- `ℂ → ℂ[X] → ℂ` is the identity. -/
theorem isScalarTower_evalZero : IsScalarTower ℂ ℂ[X] ℂ :=
  IsScalarTower.of_algebraMap_eq fun r => by simp [RingHom.algebraMap_toAlgebra]

attribute [local instance] isScalarTower_evalZero

/-- The trivial bundle on `𝔸¹` with `D = d`, framed at `0` by `ℂ ⊗[ℂ[X]] ℂ[X] ≅ ℂ` (the
trivial representation).
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
def framedFlatKoszulBundleLine : FramedFlatKoszulBundle ℂ ℂ[X] ℂ[X] ℂ :=
  { trivialFlatKoszul ℂ ℂ[X] with frame := TensorProduct.AlgebraTensorModule.rid ℂ[X] ℂ ℂ }

/-- The exponential flat bundle on `𝔸¹_ℂ`: `O` with `∇_ξ m = ξ m + ξ(X) m` (`∇ = d + dX`, horizontal
section `e^{-X}`, irregular at `∞`, not isomorphic to `(O, d)`), framed at `0` by
`ℂ ⊗[ℂ[X]] ℂ[X] ≅ ℂ`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
def framedFlatKoszulBundleExp : FramedFlatKoszulBundle ℂ ℂ[X] ℂ[X] ℂ :=
  { expFlatKoszul ℂ ℂ[X] X with frame := TensorProduct.AlgebraTensorModule.rid ℂ[X] ℂ ℂ }

/-- The exponential flat bundle has no nonzero algebraic horizontal section: `∇_{d/dX} f = 0`,
i.e. `f' + f = 0`, forces `f = 0` (whereas `1` is horizontal for `(O, d)`).
Catches: a framed flat bundle carrying only the trivial connection `D = d`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleExp_eq_zero_of_horizontal {f : ℂ[X]}
    (hf : framedFlatKoszulBundleExp.toLinearMap (derivative' (R := ℂ)) f = 0) : f = 0 := by
  change derivative f + derivative X * f = 0 at hf
  rw [derivative_X, one_mul] at hf
  by_contra h0
  have hf' : f = -derivative f := eq_neg_of_add_eq_zero_right hf
  by_cases hd : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero hd, derivative_C, neg_zero] at hf'
    exact h0 (by rw [eq_C_of_natDegree_eq_zero hd]; exact hf')
  · have hlt := natDegree_derivative_lt hd
    have h2 : (derivative f).natDegree = f.natDegree := by rw [← natDegree_neg, ← hf']
    omega

end Line

section LogLine

open LaurentPolynomial

attribute [local instance] LaurentLogConnection.evalOneAlgebra
  LaurentLogConnection.isScalarTower_evalOne

/-- The unipotent logarithmic flat bundle of rank two: on the punctured line
`𝔾_m = Spec ℂ[T, T⁻¹]`, the trivial bundle `O²` with `∇ = d + N dT/T`, `N = [[0, 1], [0, 0]]`,
i.e. `∇_ξ (f, g) = (ξ f + T⁻¹ ξ(T) g, ξ g)`, framed at the base point `T = 1` onto `ℂ²` by
`1 ⊗ s ↦ s(1)`. Its analytic monodromy around the puncture is unipotent and not the identity;
this is not proved here. Proved: no section flat along `T d/dT` has value outside `ℂ × 0`
at `T = 1`.
See more: Simpson, Higgs bundles and local systems, §1, prose, pp. 11–12 (pdf pp. 8–9), for the
definition only: Simpson gives no example and not this bundle; his `X` is compact Kähler and his
bundle C^∞. For this kind of example see §1.2.2 (pdf p. 27); the matrix `N` is not printed there.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
def framedFlatKoszulBundleLogGm :
    FramedFlatKoszulBundle ℂ ℂ[T;T⁻¹] (Fin 2 → ℂ[T;T⁻¹]) (Fin 2 → ℂ) :=
  { LaurentLogConnection.logFlatKoszul with frame := LaurentLogConnection.frameOne }

/-- Identification of the connection: `∇_ξ (f, g) = (ξ f + T⁻¹ ξ(T) g, ξ g)`.
Catches: a term whose connection is not `d + N dT/T`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleLogGm_apply (ξ : Derivation ℂ ℂ[T;T⁻¹] ℂ[T;T⁻¹])
    (m : Fin 2 → ℂ[T;T⁻¹]) :
    framedFlatKoszulBundleLogGm.toLinearMap ξ m =
      ![ξ (m 0) + T (-1) * ξ (T 1) * m 1, ξ (m 1)] :=
  rfl

/-- Identification of the frame: the fibre at `x` is `V_x`, `1 ⊗ s ↦ s(1)` (the value of the
section at the base point `T = 1`).
The frame is evaluation at `T = 1`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleLogGm_frame_tmul (m : Fin 2 → ℂ[T;T⁻¹]) :
    framedFlatKoszulBundleLogGm.frame (1 ⊗ₜ m) = fun i => eval₂ (RingHom.id ℂ) 1 (m i) :=
  LaurentLogConnection.frameOne_tmul m

/-- The global algebraic flat sections (those with `D(s) = 0`) at the term; the source speaks of
the sheaf of C^∞ flat sections and its monodromy, not stated here:
the constant section `(1, 0)` is flat and its value at `x` is the first frame vector of `V_x`,
while every section flat along `θ = T d/dT` has value in the line `ℂ × 0` of `V_x`; the second
frame vector of `V_x` extends to no algebraic flat section (that the monodromy is not the
identity is not proved here).
See more: Simpson, Higgs bundles and local systems, §1, p. 12 (pdf p. 9), prose on flat sections.
Catches: a framed flat bundle whose algebraic flat sections fill `V_x`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleLogGm_flat_sections :
    (∀ ξ, framedFlatKoszulBundleLogGm.toLinearMap ξ ![1, 0] = 0) ∧
    framedFlatKoszulBundleLogGm.frame (1 ⊗ₜ ![1, 0]) = ![1, 0] ∧
    ∀ m, framedFlatKoszulBundleLogGm.toLinearMap LaurentLogConnection.theta m = 0 →
      framedFlatKoszulBundleLogGm.frame (1 ⊗ₜ m) 1 = 0 := by
  refine ⟨LaurentLogConnection.nabla_e0, ?_, fun m h => ?_⟩
  · rw [framedFlatKoszulBundleLogGm_frame_tmul]
    funext i
    fin_cases i <;> simp
  · rw [framedFlatKoszulBundleLogGm_frame_tmul]
    change eval₂ (RingHom.id ℂ) 1 (m 1) = 0
    rw [LaurentLogConnection.snd_eq_zero_of_horizontal m h, map_zero]

/-- `∇_θ e₁ = e₀`: `∇_θ` acts on the constant sections by `N ≠ 0`, so, by `_apply`, the bundle is
a self-extension of `(O, d)`; it does not split (not proved here), since by the theorem above
no flat section has second value `1`.
Catches: `(O, d) ⊕ (O, d + dT)`, where `∇_θ e₁ = T e₁`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleLogGm_theta_e1 :
    framedFlatKoszulBundleLogGm.toLinearMap LaurentLogConnection.theta ![0, 1] = ![1, 0] :=
  LaurentLogConnection.nabla_theta_e1

/-- The degenerate competitor: `(O², d)` on `𝔾_m` with the same frame at `T = 1` (the trivial
representation on `ℂ²`).
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
def framedFlatKoszulBundleTrivialGm :
    FramedFlatKoszulBundle ℂ ℂ[T;T⁻¹] (Fin 2 → ℂ[T;T⁻¹]) (Fin 2 → ℂ) :=
  { LaurentLogConnection.trivialPairFlatKoszul with frame := LaurentLogConnection.frameOne }

/-- Separation from the trivial framed bundle: for `(O², d)` the second frame vector of `V_x` is
the value of a flat section, for `d + N dT/T` it is the value of none; so the two differ.
Catches: `(O², d)` passed off as `d + N dT/T`; not `(O, d) ⊕ (O, d + dT)`, whose monodromy is
trivial.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleLogGm_ne_trivial :
    (∃ m, (∀ ξ, framedFlatKoszulBundleTrivialGm.toLinearMap ξ m = 0) ∧
      framedFlatKoszulBundleTrivialGm.frame (1 ⊗ₜ m) = ![0, 1]) ∧
    (¬ ∃ m, framedFlatKoszulBundleLogGm.toLinearMap LaurentLogConnection.theta m = 0 ∧
      framedFlatKoszulBundleLogGm.frame (1 ⊗ₜ m) = ![0, 1]) ∧
    framedFlatKoszulBundleLogGm.toLinearMap LaurentLogConnection.theta ≠
      framedFlatKoszulBundleTrivialGm.toLinearMap LaurentLogConnection.theta := by
  refine ⟨⟨![0, 1], LaurentLogConnection.trivialPair_e1, ?_⟩, ?_, fun h => ?_⟩
  · rw [show framedFlatKoszulBundleTrivialGm.frame = LaurentLogConnection.frameOne from rfl,
      LaurentLogConnection.frameOne_tmul]
    funext i
    fin_cases i <;> simp
  · rintro ⟨m, hm, hf⟩
    have h1 := (framedFlatKoszulBundleLogGm_flat_sections.2.2 m hm)
    rw [hf] at h1
    simp at h1
  · have h1 : LaurentLogConnection.logFlatKoszul.toLinearMap LaurentLogConnection.theta ![0, 1] =
        LaurentLogConnection.trivialPairFlatKoszul.toLinearMap LaurentLogConnection.theta
          ![0, 1] := LinearMap.congr_fun h ![0, 1]
    rw [LaurentLogConnection.nabla_theta_e1] at h1
    have h2 := congrFun (h1.trans (LaurentLogConnection.trivialPair_e1 _)) 0
    simp at h2

/-- The same connection `d + N dT/T` on `O²` over `𝔾_m`, framed at `T = 1` by `1 ⊗ s ↦ s(1)`
followed by the swap of the two coordinates of `ℂ²`.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
def framedFlatKoszulBundleLogGmSwap :
    FramedFlatKoszulBundle ℂ ℂ[T;T⁻¹] (Fin 2 → ℂ[T;T⁻¹]) (Fin 2 → ℂ) :=
  { LaurentLogConnection.logFlatKoszul with
    frame := LaurentLogConnection.frameOne.trans
      (LinearEquiv.funCongrLeft ℂ ℂ (Equiv.swap (0 : Fin 2) 1)) }

/-- Under the swapped frame, every section flat along `θ = T d/dT` has value in the line
`0 × ℂ` of `V_x`, where under the frame of `framedFlatKoszulBundleLogGm` it lies in `ℂ × 0`.
Catches: a frame that is not read by the flat sections.
Catalogue: rt-def-local-system-flat-connection-correspondence. -/
theorem framedFlatKoszulBundleLogGmSwap_flat_sections (m : Fin 2 → ℂ[T;T⁻¹])
    (h : framedFlatKoszulBundleLogGmSwap.toLinearMap LaurentLogConnection.theta m = 0) :
    framedFlatKoszulBundleLogGmSwap.frame (1 ⊗ₜ m) 0 = 0 := by
  change LaurentLogConnection.frameOne (1 ⊗ₜ m) (Equiv.swap (0 : Fin 2) 1 0) = 0
  rw [Equiv.swap_apply_left, LaurentLogConnection.frameOne_tmul]
  change eval₂ (RingHom.id ℂ) 1 (m 1) = 0
  rw [LaurentLogConnection.snd_eq_zero_of_horizontal m h, map_zero]

end LogLine

section Moduli

open AlgebraicGeometry

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}
  {X : CommAlgCat.{u} k ⥤ Type u}

/-- A classifying map to `Y` followed by a morphism `Y → Y'` over `Spec k`. -/
def classifierComp {Y Y' : Scheme.{u}} {s : Y ⟶ Spec (.of k)} {s' : Y' ⟶ Spec (.of k)}
    (c : DeRhamLocalSystem.Classifier G X Y s) (f : Y ⟶ Y') (hf : f ≫ s' = s) :
    DeRhamLocalSystem.Classifier G X Y' s' where
  map R L := c.map R L ≫ f
  map_comp R L := by rw [Category.assoc, hf, c.map_comp]
  map_eq_of_iso R L L' h := by rw [c.map_eq_of_iso R L L' h]
  map_baseChange v L := by rw [c.map_baseChange, Category.assoc]

/-- Morphisms out of `M_DR` over `Spec k` are determined by their values on classified families.
Catches: universality without uniqueness of the factorisation.
Catalogue: rt-def-de-rham-moduli-space. -/
theorem DeRhamModuliSpace.hom_ext (M : DeRhamModuliSpace G X) {Y : Scheme.{u}}
    {s : Y ⟶ Spec (.of k)} {f f' : M.space ⟶ Y} (hf : f ≫ s = M.toBase)
    (hf' : f' ≫ s = M.toBase)
    (h : ∀ R L, M.classifier.map R L ≫ f = M.classifier.map R L ≫ f') : f = f' :=
  (M.universal Y s (classifierComp M.classifier f hf)).unique ⟨hf, fun _ _ => rfl⟩
    ⟨hf', fun R L => (h R L).symm⟩

/-- `M_DR` is unique up to isomorphism.
Catches: universality without uniqueness of the factorisation.
Catalogue: rt-def-de-rham-moduli-space. -/
theorem DeRhamModuliSpace.nonempty_iso (M M' : DeRhamModuliSpace G X) :
    Nonempty (M.space ≅ M'.space) := by
  obtain ⟨f, ⟨hf₁, hf₂⟩, -⟩ := M.universal M'.space M'.toBase M'.classifier
  obtain ⟨g, ⟨hg₁, hg₂⟩, -⟩ := M'.universal M.space M.toBase M.classifier
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · exact DeRhamModuliSpace.hom_ext M (s := M.toBase) (by rw [Category.assoc, hg₁, hf₁])
      (Category.id_comp _) fun R L => by rw [← Category.assoc, hf₂, hg₂, Category.comp_id]
  · exact DeRhamModuliSpace.hom_ext M' (s := M'.toBase) (by rw [Category.assoc, hf₁, hg₁])
      (Category.id_comp _) fun R L => by rw [← Category.assoc, hg₂, hf₂, Category.comp_id]

end Moduli

section EmptyModuli

open AlgebraicGeometry

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}}

/-- The empty prestack `X = ∅`. -/
abbrev emptyPrestack : CommAlgCat.{u} k ⥤ Type u := (Functor.const _).obj PEmpty.{u + 1}

/-- `(∅ × Spec R)_dR/R` has no points. -/
instance (R S : CommAlgCat.{u} k) :
    IsEmpty ((relativePrestack reductionFunctor (emptyPrestack (k := k)) R).obj S) :=
  ⟨fun y => PEmpty.elim y.1⟩

/-- The (empty) `G`-torsor over `(∅ × Spec R)_dR/R`. -/
def emptyLocalSystem (R : CommAlgCat.{u} k) : DeRhamLocalSystem G emptyPrestack R where
  total := (Functor.const _).obj PEmpty.{u + 1}
  proj := { app := fun _ => TypeCat.ofHom fun p => PEmpty.elim p }
  act _ _ p := p
  act_one _ _ := rfl
  act_mul _ _ _ _ := rfl
  map_act _ _ p := PEmpty.elim p
  proj_act _ _ p := PEmpty.elim p
  existsUnique_act _ p := PEmpty.elim p
  locallyTrivial _ y := isEmptyElim y
  descent _ _ y := isEmptyElim y
  descent_zero _ _ y := isEmptyElim y
  descent_prod _ _ y := isEmptyElim y

/-- Over `X = ∅` every family has empty total space. -/
instance {R : CommAlgCat.{u} k} (L : DeRhamLocalSystem G emptyPrestack R) (S : CommAlgCat.{u} k) :
    IsEmpty (L.total.obj S) :=
  ⟨fun p => isEmptyElim (L.proj.app S p)⟩

/-- Over `X = ∅` any two families over `R` are isomorphic. -/
def emptyIso {R : CommAlgCat.{u} k} (L L' : DeRhamLocalSystem G emptyPrestack R) : L ≅ L' where
  hom := { app := { app := fun _ => TypeCat.ofHom fun p => isEmptyElim p
                    naturality := fun _ _ _ => by ext p; exact isEmptyElim p }
           app_proj := by ext _ p; exact isEmptyElim p
           app_act _ _ p := isEmptyElim p }
  inv := { app := { app := fun _ => TypeCat.ofHom fun p => isEmptyElim p
                    naturality := fun _ _ _ => by ext p; exact isEmptyElim p }
           app_proj := by ext _ p; exact isEmptyElim p
           app_act _ _ p := isEmptyElim p }
  hom_inv_id := PrestackTorsor.Hom.ext (by ext _ p; exact isEmptyElim p)
  inv_hom_id := PrestackTorsor.Hom.ext (by ext _ p; exact isEmptyElim p)

/-- `k` as a `k`-algebra. -/
abbrev baseAlg : CommAlgCat.{u} k := CommAlgCat.of k k

/-- `Spec k → Spec k` induced by the identity is the identity. -/
theorem spec_algebraMap_self : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 _ := by
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]

/-- Over `X = ∅`, the structure morphism of `M_DR` is an isomorphism, `M_DR(∅) = Spec k`: every
classifying map sends a family over `R` to `Spec R → Spec k` followed by one point, and
universality (with uniqueness) makes `M_DR → Spec k → M_DR` the identity.
Catches: universality without uniqueness; a classifier not constant on isomorphism classes or
not natural in `R`.
Catalogue: rt-def-de-rham-moduli-space. -/
theorem DeRhamModuliSpace.isIso_toBase_empty (M : DeRhamModuliSpace G (emptyPrestack (k := k))) :
    IsIso M.toBase := by
  let p := M.classifier.map baseAlg (emptyLocalSystem baseAlg)
  have hp : p ≫ M.toBase = 𝟙 _ := (M.classifier.map_comp _ _).trans spec_algebraMap_self
  have hm : ∀ R L, M.classifier.map R L =
      Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫ p := fun R L => by
    rw [M.classifier.map_eq_of_iso R L ((DeRhamLocalSystem.baseChange
      (CommAlgCat.ofHom (Algebra.ofId k R))).obj (emptyLocalSystem baseAlg)) ⟨emptyIso _ _⟩,
      M.classifier.map_baseChange]
    rfl
  obtain ⟨f, -, hf⟩ := M.universal M.space M.toBase M.classifier
  have h1 : 𝟙 M.space = M.toBase ≫ p := by
    refine (hf (𝟙 _) ⟨Category.id_comp _, fun _ _ => Category.comp_id _⟩).trans
      (hf _ ⟨by rw [Category.assoc, hp, Category.comp_id], fun R L => ?_⟩).symm
    rw [← Category.assoc, M.classifier.map_comp, hm R L]
  exact ⟨p, h1.symm, hp⟩

open Polynomial in
/-- Non-instance: over `X = ∅`, no de Rham moduli space is the affine line `𝔸¹_k` over `k` (the
identity and the map through the classified point would both factor its own classifier).
Catches: universality without uniqueness of the factorisation.
Catalogue: rt-def-de-rham-moduli-space. -/
theorem DeRhamModuliSpace.not_affineLine_empty [Nontrivial k]
    (M : DeRhamModuliSpace G (emptyPrestack (k := k))) (e : M.space ≅ Spec (.of k[X]))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X])) = M.toBase) : False := by
  have := DeRhamModuliSpace.isIso_toBase_empty M
  have h : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := by
    have : IsIso (e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := he ▸ inferInstance
    exact IsIso.of_isIso_comp_left e.hom _
  rw [isIso_SpecMap_iff] at h
  obtain ⟨c, hc⟩ := h.2 X
  have := congrArg natDegree hc
  simp at this

/-- Over `X = ∅` every classifying map sends a family over `R` to `Spec R → Spec k`
followed by the point classifying the empty family over `k`. -/
theorem Classifier.map_eq_empty {Y : Scheme.{u}} {s : Y ⟶ Spec (.of k)}
    (c : DeRhamLocalSystem.Classifier G (emptyPrestack (k := k)) Y s) (R : CommAlgCat.{u} k)
    (L : DeRhamLocalSystem G emptyPrestack R) :
    c.map R L = Spec.map (CommRingCat.ofHom (algebraMap k R)) ≫
      c.map baseAlg (emptyLocalSystem baseAlg) := by
  rw [c.map_eq_of_iso R L ((DeRhamLocalSystem.baseChange
    (CommAlgCat.ofHom (Algebra.ofId k R))).obj (emptyLocalSystem baseAlg)) ⟨emptyIso _ _⟩,
    c.map_baseChange]
  rfl

/-- Over `X = ∅`, the classifier to `Spec k` sending a family over `R` to the structure
map `Spec R → Spec k`. -/
def emptyClassifierOver : DeRhamLocalSystem.Classifier G (emptyPrestack (k := k))
    (Spec (.of k)) (𝟙 _) where
  map R _ := Spec.map (CommRingCat.ofHom (algebraMap k R))
  map_comp _ _ := Category.comp_id _
  map_eq_of_iso _ _ _ _ := rfl
  map_baseChange {R R'} v _ := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun a => (v.hom.commutes a).symm

/-- Over `X = ∅`, `M_DR = Spec k` with the structure-map classifier. -/
def emptyDeRhamModuliSpaceOver : DeRhamModuliSpace G (emptyPrestack (k := k)) where
  space := Spec (.of k)
  toBase := 𝟙 _
  classifier := emptyClassifierOver
  universal Y s c := by
    refine ⟨c.map baseAlg (emptyLocalSystem baseAlg),
      ⟨(c.map_comp _ _).trans spec_algebraMap_self,
        fun R L => (Classifier.map_eq_empty c R L).symm⟩,
      fun g ⟨_, hg⟩ => ?_⟩
    have := hg baseAlg (emptyLocalSystem baseAlg)
    simp only [emptyClassifierOver, spec_algebraMap_self, Category.id_comp] at this
    exact this

/-- The trivial group functor on `ℚ`-algebras. -/
abbrev trivialGroupFunctor : CommAlgCat.{0} ℚ ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of PUnit)

/-- Degenerate witness: over `X = ∅` (and `G` trivial, `k = ℚ`), the classifier to `Spec ℚ`
sending every family over `R` to `Spec R → Spec ℚ`.
Catalogue: rt-def-de-rham-moduli-space. -/
def emptyClassifier : DeRhamLocalSystem.Classifier trivialGroupFunctor
    (emptyPrestack (k := ℚ)) (Spec (.of ℚ)) (𝟙 _) :=
  emptyClassifierOver

/-- Degenerate witness: over `X = ∅` (and `G` trivial, `k = ℚ`), `M_DR = Spec ℚ`.
Catalogue: rt-def-de-rham-moduli-space. -/
def emptyDeRhamModuliSpace : DeRhamModuliSpace trivialGroupFunctor (emptyPrestack (k := ℚ)) :=
  emptyDeRhamModuliSpaceOver

end EmptyModuli

end IntegrableConnectionSanity
