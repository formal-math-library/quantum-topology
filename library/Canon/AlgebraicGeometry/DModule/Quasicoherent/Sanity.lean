import Canon.AlgebraicGeometry.DModule.Quasicoherent
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

noncomputable section

open CategoryTheory Limits TensorProduct

universe u

namespace Derivation

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

/-- The exact `1`-form `df` on vector fields, `η ↦ η f`. -/
def evalForm (f : A) : Derivation k A A [⋀^Fin 1]→ₗ[A] A :=
  AlternatingMap.ofSubsingleton A (Derivation k A A) A 0
    { toFun := fun D => D f, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem evalForm_apply (f : A) (η : Fin 1 → Derivation k A A) : evalForm f η = η 0 f := rfl

/-- `λ(ξ)(df) = -d(ξ f)`: the Lie derivative of an exact `1`-form is `L_ξ df = d(ξ f)`. -/
theorem negLieDerivative_exact (ξ : Derivation k A A) (f : A) :
    (ξ.negLieDerivative 1).1 (evalForm f) = -evalForm (ξ f) := by
  ext η
  show -(ξ.lieDerivative (evalForm f) η) = -(η 0 (ξ f))
  simp only [lieDerivative, evalForm_apply, Fin.sum_univ_one, Function.update_self,
    commutator_apply, sub_sub_cancel]

/-- For the Euler field `x ∂_x` (`ξ f = 1`): `λ(f ξ)(df) = -df`. -/
theorem negLieDerivative_euler (ξ : Derivation k A A) (f : A) (h : ξ f = 1) :
    ((f • ξ).negLieDerivative 1).1 (evalForm f) = -evalForm f := by
  rw [negLieDerivative_exact, smul_apply, h, smul_eq_mul, mul_one]

/-- `λ` is an anti-homomorphism in degree `0`: `λ([ξ, η]) = [λ(η), λ(ξ)]`. -/
theorem negLieDerivative_lie (ξ η : Derivation k A A) :
    (⁅ξ, η⁆.negLieDerivative 0).1 = (η.negLieDerivative 0).1 * (ξ.negLieDerivative 0).1 -
      (ξ.negLieDerivative 0).1 * (η.negLieDerivative 0).1 := by
  ext ω e
  show -(⁅ξ, η⁆.lieDerivative ω e) =
    -(η.lieDerivative ((ξ.negLieDerivative 0).1 ω) e) -
      -(ξ.lieDerivative ((η.negLieDerivative 0).1 ω) e)
  simp [negLieDerivative, lieDerivative, commutator_apply]

/-- `λ` is additive in `ξ`. -/
theorem negLieDerivative_add (ξ ξ' : Derivation k A A) (n : ℕ) :
    (ξ + ξ').negLieDerivative n = ξ.negLieDerivative n + ξ'.negLieDerivative n := by
  ext ω η
  show -((ξ + ξ').lieDerivative ω η) = -(ξ.lieDerivative ω η) + -(ξ'.lieDerivative ω η)
  simp only [lieDerivative, add_apply, add_lie, AlternatingMap.map_update_add,
    Finset.sum_add_distrib]
  abel

/-- `λ(0) = 0`. -/
theorem negLieDerivative_zero (n : ℕ) : (0 : Derivation k A A).negLieDerivative n = 0 := by
  ext ω η
  show -((0 : Derivation k A A).lieDerivative ω η) = 0
  simp only [lieDerivative, zero_apply, zero_lie, AlternatingMap.map_update_zero,
    Finset.sum_const_zero, sub_zero, neg_zero]

/-- On top forms `λ` is right `O`-linear, `λ(f ξ) ω = λ(ξ)(f ω)`: here `T_X = A·D₀` is free of
rank `1` and `ω` is a `1`-form (the case `dim X = 1`, e.g. the affine line). -/
theorem negLieDerivative_smul_of_cyclic {D₀ : Derivation k A A}
    (hD : ∀ ξ : Derivation k A A, ∃ a : A, ξ = a • D₀) (f : A) (ξ : Derivation k A A)
    (ω : Derivation k A A [⋀^Fin 1]→ₗ[A] A) :
    ((f • ξ).negLieDerivative 1).1 ω =
      (ξ.negLieDerivative 1).1 (f • ω) := by
  ext η
  obtain ⟨a, rfl⟩ := hD ξ
  obtain ⟨b, hb⟩ := hD (η 0)
  have hη : η = fun _ => b • D₀ := funext fun i => by rw [Subsingleton.elim i 0, hb]
  subst hη
  have hω (c : A) : ω (Function.const _ (c • D₀)) = c * ω (Function.const _ D₀) := by
    have := ω.toMultilinearMap.map_smul_univ (fun _ => c) (fun _ => D₀)
    rwa [Fin.prod_univ_one, smul_eq_mul] at this
  have hlie (x y : A) : ⁅x • D₀, y • D₀⁆ = (x * D₀ y - y * D₀ x) • D₀ := by
    ext z
    simp only [commutator_apply, smul_apply, smul_eq_mul, leibniz, sub_smul, sub_apply]
    ring
  show -((f • a • D₀).lieDerivative ω _) = -((a • D₀).lieDerivative (f • ω) _)
  have hb' : ω (fun _ => b • D₀) = b * ω (Function.const _ D₀) := hω b
  rw [lieDerivative, lieDerivative, Fin.sum_univ_one, Fin.sum_univ_one,
    Function.update_eq_const_of_subsingleton, Function.update_eq_const_of_subsingleton,
    AlternatingMap.smul_apply, AlternatingMap.smul_apply, smul_smul, hlie, hlie, hω, hω, hb',
    smul_apply, smul_apply]
  simp only [smul_eq_mul, leibniz]
  ring

section Line

open Polynomial

variable {k : Type u} [CommRing k]

/-- `λ(ξ)` on the top form `dx` of the affine line: `λ(ξ) dx = -(ξ x)' dx`. -/
theorem negLieDerivative_dX (ξ : Derivation k k[X] k[X]) :
    (ξ.negLieDerivative 1).1 (evalForm X) = -(derivative (ξ X) • evalForm X) := by
  have hder (D : Derivation k k[X] k[X]) (p : k[X]) : D p = derivative p * D X := by
    rw [mul_comm, ← smul_eq_mul, ← derivative'_apply, ← smul_apply]
    refine congrArg (· p) (derivation_ext (D₁ := D) (D₂ := D X • derivative') ?_)
    rw [smul_apply, derivative'_apply, derivative_X, smul_eq_mul, mul_one]
  rw [negLieDerivative_exact]
  refine AlternatingMap.ext fun η => ?_
  show -(η 0 (ξ X)) = -(derivative (ξ X) * η 0 X)
  rw [hder (η 0) (ξ X)]

end Line

example (n : ℕ) : Prop :=
  ∃! Φ : Algebra.diffOp k A →ₐ[k] (Module.diffOp k A (Derivation k A A [⋀^Fin n]→ₗ[A] A))ᵐᵒᵖ,
    (∀ ξ : Derivation k A A, Φ ξ.toDiffOp = MulOpposite.op (ξ.negLieDerivative n)) ∧
      ∀ (a : A) (ω : Derivation k A A [⋀^Fin n]→ₗ[A] A),
        ((Φ (Algebra.diffOpOfFun k A a)).unop : Module.End k _) ω = a • ω

end Derivation

namespace Algebra

section Ideal

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- Every element of `J_X` kills the constant function `1` (the order-`0` part of `J_X` is `0`). -/
theorem tangentIdeal_apply_one {P : diffOp k A} (hP : P ∈ tangentIdeal k A) :
    (P : Module.End k A) 1 = 0 := by
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    exact ξ.map_one_eq_zero
  | zero => rfl
  | add x y _ _ hx hy =>
    rw [Subalgebra.coe_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul, Module.End.mul_apply, hx, map_zero]

/-- `O_X ∩ J_X = 0`: multiplication by `a` lies in `J_X` only for `a = 0`. -/
theorem eq_zero_of_mem_tangentIdeal (a : A)
    (h : (⟨a • 1, (diffOpAlong (AlgHom.id k A)).smul_mem a (diffOp k A).one_mem⟩ : diffOp k A) ∈
      tangentIdeal k A) : a = 0 := by
  simpa using tangentIdeal_apply_one h

/-- `toDiffOp ξ` is the operator `f ↦ ξ f` (not `-ξ`, not a multiple). -/
theorem coe_toDiffOp (ξ : Derivation k A A) (f : A) :
    (ξ.toDiffOp : Module.End k A) f = ξ f := rfl

/-- `T_X ⊆ J_X`. -/
theorem toDiffOp_mem_tangentIdeal (ξ : Derivation k A A) : ξ.toDiffOp ∈ tangentIdeal k A :=
  Submodule.subset_span ⟨ξ, rfl⟩

/-- `T_X → D_X` is injective: a vector field is determined by its operator. -/
theorem toDiffOp_injective :
    Function.Injective (Derivation.toDiffOp : Derivation k A A → diffOp k A) :=
  fun _ _ h => Derivation.ext fun f => congrArg (fun P : diffOp k A => (P : Module.End k A) f) h

/-- `T_X → D_X` sends the bracket of vector fields to the commutator of operators. -/
theorem toDiffOp_lie (ξ η : Derivation k A A) :
    ⁅ξ, η⁆.toDiffOp = ξ.toDiffOp * η.toDiffOp - η.toDiffOp * ξ.toDiffOp :=
  Subtype.ext <| LinearMap.ext fun f => Derivation.commutator_apply f

/-- A vector field has order `≤ 1`. -/
theorem coe_mem_diffOpOrderLT_two (ξ : Derivation k A A) :
    (ξ : A →ₗ[k] A) ∈ diffOpOrderLT (AlgHom.id k A) 2 :=
  (mem_diffOpOrderLT_succ _ _ _).2 fun b => (mem_diffOpOrderLT_succ _ _ _).2 fun c => by
    rw [diffOpOrderLT_zero, Submodule.mem_bot]
    ext x
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe, Derivation.leibniz,
      smul_eq_mul, LinearMap.zero_apply]
    ring

/-- `D_X = O_X + J_X` in order `≤ 1`: an operator `P` of order `≤ 1` is `P(1) + (P - P(1))` with
`P - P(1) ∈ J_X` (it is a vector field). -/
theorem sub_smul_one_mem_tangentIdeal (P : diffOp k A)
    (hP : (P : A →ₗ[k] A) ∈ diffOpOrderLT (AlgHom.id k A) 2) :
    P - (P : Module.End k A) 1 • 1 ∈ tangentIdeal k A := by
  have h2 (a b : A) : (P : Module.End k A) (a * b) = a * (P : Module.End k A) b +
      b * (P : Module.End k A) a - a * b * (P : Module.End k A) 1 := by
    have h := (mem_diffOpOrderLT_succ _ _ _).1 ((mem_diffOpOrderLT_succ _ _ _).1 hP a) b
    rw [diffOpOrderLT_zero, Submodule.mem_bot] at h
    have h1 := LinearMap.congr_fun h 1
    simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.mulLeft_apply, mul_one, LinearMap.zero_apply] at h1
    linear_combination h1
  let D : Derivation k A A := Derivation.mk' ((P : A →ₗ[k] A) - (P : Module.End k A) 1 •
    LinearMap.id) fun a b => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, h2]
      ring
  have hD : P - (P : Module.End k A) 1 • 1 = D.toDiffOp := by
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    show (P : Module.End k A) x -
        ((Algebra.diffOpOfFun k A ((P : Module.End k A) 1) * 1 : diffOp k A) : Module.End k A) x =
      (P : Module.End k A) x - (P : Module.End k A) 1 * x
    rw [mul_one]
    rfl
  rw [hD]
  exact toDiffOp_mem_tangentIdeal D

end Ideal

section Symbol

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}

/-- The symbol of multiplication by `a` (order `0`) is `a`. -/
theorem symbol_mulLeft (c : CoordinateSystem k A n) (a : A) :
    c.symbol 0 (LinearMap.mulLeft k a) = algebraMap A _ a := by
  simp [CoordinateSystem.symbol, Algebra.algebraMap_eq_smul_one]

omit [CharZero k] in
/-- `[D, f](1) = D f` for a vector field `D`. -/
theorem diffOpAd_apply_one (f : A) (D : Derivation k A A) :
    diffOpAd f (D : A →ₗ[k] A) 1 = D f := by
  show diffOpCommutator (AlgHom.id k A) _ f 1 = _
  simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, mul_one, Derivation.coeFn_coe,
    Derivation.map_one_eq_zero, mul_zero, sub_zero]

/-- The symbol of a coordinate vector field `Dᵢ` is `ξᵢ = Dᵢ ∈ Sym¹(T_X)`. -/
theorem symbol_vectorField (c : CoordinateSystem k A n) (i : Fin n) :
    c.symbol 1 (c.vectorField i : A →ₗ[k] A) = SymmetricAlgebra.ι A _ (c.vectorField i) := by
  have key (f : A) := diffOpAd_apply_one f (c.vectorField i)
  simp only [CoordinateSystem.symbol, Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_smul,
    LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_comp, Function.comp_apply,
    List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, LinearMap.coe_mk, AddHom.coe_mk, key]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
    (fun w => c.vectorField i (c.coord (w 0)) • SymmetricAlgebra.ι A _ (c.vectorField (w 0)))
    (fun j => c.vectorField i (c.coord j) • SymmetricAlgebra.ι A _ (c.vectorField j)) fun _ => rfl]
  simp_rw [← map_smul, ← map_sum, ← c.eq_sum]

/-- `Symb` on `Gr_p` is induced by `Symb_p`: the class of `P` goes to `Symb_p(P)`. -/
theorem symbolGr_mk (c : CoordinateSystem k A n) (p : ℕ) (P : A →ₗ[k] A)
    (h : (diffOpOrderLT (AlgHom.id k A) p).mkQ P ∈
      (diffOpOrderLT (AlgHom.id k A) (p + 1)).map (diffOpOrderLT (AlgHom.id k A) p).mkQ) :
    c.symbolGr p ⟨_, h⟩ = c.symbol p P :=
  rfl

/-- `Symb` on `Gr_1`: the class of the coordinate vector field `Dᵢ` goes to `ξᵢ = Dᵢ`. -/
theorem symbolGr_vectorField (c : CoordinateSystem k A n) (i : Fin n) :
    c.symbolGr 1 ⟨(diffOpOrderLT (AlgHom.id k A) 1).mkQ (c.vectorField i : A →ₗ[k] A),
      Submodule.mem_map_of_mem (coe_mem_diffOpOrderLT_two (c.vectorField i))⟩ =
      SymmetricAlgebra.ι A _ (c.vectorField i) :=
  symbol_vectorField c i

/-- `Symb` on `Gr_0 = F_0 D_X`: the class of multiplication by `a` goes to `a`. -/
theorem symbolGr_mulLeft (c : CoordinateSystem k A n) (a : A) :
    c.symbolGr 0 ⟨(diffOpOrderLT (AlgHom.id k A) 0).mkQ (LinearMap.mulLeft k a),
      Submodule.mem_map_of_mem ((mem_diffOpOrderLT_succ _ _ _).2 fun b => by
        rw [diffOpOrderLT_zero, Submodule.mem_bot]
        ext x
        simp only [diffOpCommutator, AlgHom.coe_id, id_eq, LinearMap.sub_apply,
          LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, mul_left_comm,
          sub_self, LinearMap.zero_apply])⟩ =
      algebraMap A _ a :=
  symbol_mulLeft c a

/-- In one variable, `Symb₂(D²) = ξ²`: the `1/p!` normalisation. -/
theorem symbol_vectorField_sq (c : CoordinateSystem k A 1) :
    c.symbol 2 ((c.vectorField 0 : A →ₗ[k] A) ∘ₗ (c.vectorField 0 : A →ₗ[k] A)) =
      SymmetricAlgebra.ι A _ (c.vectorField 0) ^ 2 := by
  have h1 : c.vectorField 0 (c.coord 0) = 1 := by simpa using c.vectorField_coord 0 0
  have h2 : algebraMap k A (2 : k)⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap k A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have key : diffOpAd (c.coord 0) (diffOpAd (c.coord 0)
      ((c.vectorField 0 : A →ₗ[k] A) ∘ₗ (c.vectorField 0 : A →ₗ[k] A))) 1 = 2 := by
    show diffOpCommutator (AlgHom.id k A) (diffOpCommutator (AlgHom.id k A) _ _) _ 1 = _
    simp [diffOpCommutator, h1]
    ring
  have hw : ∀ j : Fin 2, (default : Fin 2 → Fin 1) j = 0 := fun _ => Subsingleton.elim _ _
  simp only [CoordinateSystem.symbol, Fintype.sum_unique, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.coe_comp, Function.comp_apply, List.ofFn_succ,
    List.ofFn_zero, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hw,
    LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply, key, smul_smul, Nat.factorial_two,
    Nat.cast_ofNat, h2, one_smul, pow_two]

end Symbol

end Algebra

namespace AlgebraicGeometry.Scheme

/-- For `D = O_X` on `X = Spec R`, every `M̃` is a quasicoherent `D`-module. -/
theorem isQuasicoherentDModule_tilde (R : CommRingCat.{u}) (M : ModuleCat.{u} R) :
    isQuasicoherentDModule (𝟙 (Spec R).ringCatSheaf) (tilde M) :=
  (inferInstance : (tilde M).IsQuasicoherent)

/-- For `D = O_X`, quasicoherent `D`-modules are the quasicoherent `O_X`-modules. -/
theorem isQuasicoherentDModule_id_iff {X : Scheme.{u}} (V : X.Modules) :
    isQuasicoherentDModule (𝟙 X.ringCatSheaf) V ↔ V.IsQuasicoherent :=
  Iff.rfl

variable {X : Scheme.{u}} {𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

/-- Quasicoherence of a `𝒟`-module depends only on its underlying `O_X`-module (restriction of
scalars along `ι`). -/
theorem isQuasicoherentDModule_of_iso_restrictScalars (ι : X.ringCatSheaf ⟶ 𝒟)
    {V W : SheafOfModules.{u} 𝒟}
    (e : (SheafOfModules.restrictScalars ι).obj V ≅ (SheafOfModules.restrictScalars ι).obj W)
    (hV : isQuasicoherentDModule ι V) : isQuasicoherentDModule ι W :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf) e hV

/-- `M_qc(D_X)` is closed under isomorphisms of `𝒟`-modules, for every `ι`. -/
theorem isQuasicoherentDModule_isClosedUnderIsomorphisms (ι : X.ringCatSheaf ⟶ 𝒟) :
    (isQuasicoherentDModule ι).IsClosedUnderIsomorphisms :=
  ⟨fun e => isQuasicoherentDModule_of_iso_restrictScalars ι
    ((SheafOfModules.restrictScalars ι).mapIso e)⟩

/-- The objects of `M_qc(D_X)`, up to isomorphism, are the `𝒟`-modules whose underlying
`O_X`-module (restriction of scalars along `ι`) is quasicoherent. -/
theorem QCohDMod.exists_iso_iff (ι : X.ringCatSheaf ⟶ 𝒟) (V : SheafOfModules.{u} 𝒟) :
    (∃ W : QCohDMod ι, Nonempty (W.obj ≅ V)) ↔
      ((SheafOfModules.restrictScalars ι).obj V).IsQuasicoherent :=
  ⟨fun ⟨W, ⟨e⟩⟩ => isQuasicoherentDModule_of_iso_restrictScalars ι
    ((SheafOfModules.restrictScalars ι).mapIso e) W.property, fun h => ⟨⟨V, h⟩, ⟨Iso.refl _⟩⟩⟩

/-- The zero `𝒟`-module is quasicoherent, for every `ι`. -/
theorem isQuasicoherentDModule_of_isZero (ι : X.ringCatSheaf ⟶ 𝒟) {V : SheafOfModules.{u} 𝒟}
    (hV : IsZero V) : isQuasicoherentDModule ι V := by
  have h0 : IsZero (SheafOfModules.free (R := X.ringCatSheaf) PEmpty) :=
    (IsZero.iff_id_eq_zero _).2 ((SheafOfModules.freeHomEquiv _).injective (Subsingleton.elim _ _))
  have hmap : (SheafOfModules.restrictScalars ι).map (0 : V ⟶ V) = 0 := by ext; rfl
  have hR : IsZero ((SheafOfModules.restrictScalars ι).obj V) := (IsZero.iff_id_eq_zero _).2
    (((SheafOfModules.restrictScalars ι).map_id V).symm.trans
      (((IsZero.iff_id_eq_zero _).1 hV ▸ hmap :)))
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent X.ringCatSheaf) (h0.iso hR)
    (inferInstance : (SheafOfModules.free (R := X.ringCatSheaf) PEmpty).IsQuasicoherent)

end AlgebraicGeometry.Scheme

namespace Algebra

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

private theorem ι_mem_one (m : Ω[A⁄k]) : ExteriorAlgebra.ι A m ∈ ⋀[A]^1 Ω[A⁄k] := by
  show _ ∈ LinearMap.range _ ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ _

/-- `d(da) = 0`. -/
theorem DeRhamDifferential.d_ι_D (δ : DeRhamDifferential k A) (a : A) :
    δ.d (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a)) = 0 := by
  have h1 : δ.d 1 = 0 := by simpa using δ.d_algebraMap 1
  simpa [h1] using δ.d_ι_mul a 1

/-- `d(a db) = da ∧ db`. -/
theorem DeRhamDifferential.d_algebraMap_mul_ι (δ : DeRhamDifferential k A) (a b : A) :
    δ.d (algebraMap A _ a * ExteriorAlgebra.ι A (KaehlerDifferential.D k A b)) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D k A b) := by
  rw [δ.d_algebraMap_mul, δ.d_ι_D, mul_zero, add_zero]

/-- `d(da ∧ b dc) = db ∧ da ∧ dc` (the graded sign of the Leibniz rule). -/
theorem DeRhamDifferential.d_ι_mul_algebraMap_mul_ι (δ : DeRhamDifferential k A) (a b c : A) :
    δ.d (ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) *
      (algebraMap A _ b * ExteriorAlgebra.ι A (KaehlerDifferential.D k A c))) =
      ExteriorAlgebra.ι A (KaehlerDifferential.D k A b) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) *
          ExteriorAlgebra.ι A (KaehlerDifferential.D k A c) := by
  rw [δ.d_ι_mul, δ.d_algebraMap_mul_ι, ← mul_assoc,
    eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul, neg_neg]

/-- The differential `Ω⁰ → Ω¹` of `DR_X` is `a ↦ da`. -/
theorem DeRhamDifferential.complex_d_zero (δ : DeRhamDifferential k A) (a : A)
    (h0 : algebraMap A _ a ∈ (⋀[A]^0 Ω[A⁄k]).restrictScalars k)
    (h1 : ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) ∈ (⋀[A]^1 Ω[A⁄k]).restrictScalars k) :
    (δ.complex.d 0 1).hom ⟨_, h0⟩ = ⟨_, h1⟩ := by
  exact Subtype.ext (δ.d_algebraMap a)

/-- `O_X` acts on `D_X` by left multiplication, compatibly with `DeRhamDModule.smul_eq`. -/
theorem smul_diffOp_eq (a : A) (P : diffOp k A) :
    a • P = (⟨a • 1, (diffOpAlong (AlgHom.id k A)).smul_mem a (diffOp k A).one_mem⟩ :
      diffOp k A) * P :=
  rfl

/-- `DR_X(D_X)` is defined. -/
example {n : ℕ} (δ : DeRhamDifferential k A) (c : CoordinateSystem k A n) : Type u :=
  DeRhamDModule δ c (diffOp k A)

variable {n : ℕ} {δ : DeRhamDifferential k A} {c : CoordinateSystem k A n} {H : Type u}
  [AddCommGroup H] [Module A H] [Module (diffOp k A) H]

/-- `d(db ⊗ h) = -∑ᵢ db ∧ dfᵢ ⊗ Dᵢ h` (sign `(-1)^1` of the Leibniz rule, `d(db) = 0`). -/
theorem DeRhamDModule.d_ι_tmul (D : DeRhamDModule δ c H) (b : A) (h : H) :
    D.d (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b) ⊗ₜ h) =
      -∑ i, (ExteriorAlgebra.ι A (KaehlerDifferential.D k A b) *
        ExteriorAlgebra.ι A (KaehlerDifferential.D k A (c.coord i))) ⊗ₜ
          ((c.vectorField i).toDiffOp • h) := by
  have := D.d_smul 1 _ (ι_mem_one (KaehlerDifferential.D k A b)) (1 ⊗ₜ h)
  rw [smul_tmul', smul_eq_mul, mul_one, δ.d_ι_D, zero_smul, zero_add, D.d_one_tmul] at this
  rw [this, pow_one, neg_one_zsmul, Finset.smul_sum]
  simp [smul_tmul']

/-- `d(a ⊗ h) = da ⊗ h + ∑ᵢ a dfᵢ ⊗ Dᵢ h` (degree `0` of the Leibniz rule). -/
theorem DeRhamDModule.d_algebraMap_tmul (D : DeRhamDModule δ c H) (a : A) (h : H) :
    D.d (algebraMap A _ a ⊗ₜ h) = ExteriorAlgebra.ι A (KaehlerDifferential.D k A a) ⊗ₜ h +
      ∑ i, (algebraMap A _ a * ExteriorAlgebra.ι A (KaehlerDifferential.D k A (c.coord i))) ⊗ₜ
          ((c.vectorField i).toDiffOp • h) := by
  have := D.d_smul 0 (algebraMap A _ a)
    (by show _ ∈ LinearMap.range _ ^ 0; rw [pow_zero]; exact Submodule.algebraMap_mem a) (1 ⊗ₜ h)
  rw [smul_tmul', smul_eq_mul, mul_one, δ.d_algebraMap, D.d_one_tmul] at this
  rw [this, pow_zero, one_zsmul, Finset.smul_sum]
  simp [smul_tmul', Algebra.smul_def]

/-- The differential `Ω⁰ ⊗ H → Ω¹ ⊗ H` of `DR_X(H)` is `1 ⊗ h ↦ ∑ᵢ dfᵢ ⊗ Dᵢ h`. -/
theorem DeRhamDModule.complex_d_zero (D : DeRhamDModule δ c H) (h : H) (h0) (h1) :
    (D.complex.d 0 1).hom ⟨1 ⊗ₜ h, h0⟩ = ⟨∑ i, ExteriorAlgebra.ι A
      (KaehlerDifferential.D k A (c.coord i)) ⊗ₜ ((c.vectorField i).toDiffOp • h), h1⟩ := by
  exact Subtype.ext (D.d_one_tmul h)

end Algebra

namespace Matrix

variable {R : Type u} [Ring R] {p q : Type*} [DecidableEq q]

/-- `systemModuleEquiv` matches the generators: `eⱼ` goes to the class of `Finsupp.single j 1`
in Mathlib's presented module `(relations d).Quotient`. -/
theorem systemModuleEquiv_systemModuleGen [Finite q] (d : Matrix p q R) (j : q) :
    systemModuleEquiv d (systemModuleGen d j) = (relations d).toQuotient (Finsupp.single j 1) := by
  change Submodule.Quotient.mk ((Finsupp.linearEquivFunOnFinite R R q).symm (Pi.single j 1)) = _
  rw [Finsupp.linearEquivFunOnFinite_symm_single]
  rfl

/-- The generators satisfy the equations: `∑ⱼ dᵢⱼ eⱼ = 0` in `SystemModule d`. -/
theorem sum_smul_systemModuleGen [Fintype q] (d : Matrix p q R) (i : p) :
    ∑ j, d i j • systemModuleGen d j = 0 := by
  have h : ∑ j : q, d i j • (Finsupp.single j 1 : (relations d).G →₀ R) =
      (relations d).relation i := by
    rw [show (relations d).relation i = Finsupp.equivFunOnFinite.symm (d i) from rfl,
      Finsupp.equivFunOnFinite_symm_eq_sum]
    exact Finset.sum_congr rfl fun j _ => Finsupp.smul_single_one j (d i j)
  have h0 := (relations d).toQuotient_relation i
  rw [← h, map_sum] at h0
  rw [← (systemModuleEquiv d).map_eq_zero_iff, map_sum, ← h0]
  simp only [map_smul, systemModuleEquiv_systemModuleGen]

/-- With no equations, `M = D^q` is free: no generator vanishes. -/
theorem systemModuleGen_ne_zero [Nontrivial R] [Finite q] (d : Matrix (Fin 0) q R) (j : q) :
    systemModuleGen d j ≠ 0 := by
  have hs : Submodule.span R (Set.range (relations d).relation) = ⊥ :=
    Submodule.span_eq_bot.2 fun _ ⟨i, _⟩ => (i : Fin 0).elim0
  rw [Ne, ← (systemModuleEquiv d).map_eq_zero_iff, systemModuleEquiv_systemModuleGen,
    ← LinearMap.mem_ker, Module.Relations.ker_toQuotient, hs, Submodule.mem_bot]
  exact Finsupp.single_ne_zero.2 one_ne_zero

end Matrix

namespace ModuleCat

variable {R : Type u} [Ring R] (F : ModuleCat.{u} R) (i : ℕ)

/-- `α · 1 = α`. -/
theorem extRightAction_one (α : Abelian.Ext F (ModuleCat.of R R) i) :
    extRightAction F i 1 α = α := by
  have : ModuleCat.ofHom (LinearMap.toSpanSingleton R R 1) = 𝟙 _ := by ext; simp
  rw [extRightAction, this, Abelian.Ext.comp_mk₀_id]

/-- `α · 0 = 0`. -/
theorem extRightAction_zero (α : Abelian.Ext F (ModuleCat.of R R) i) :
    extRightAction F i 0 α = 0 := by
  have : ModuleCat.ofHom (LinearMap.toSpanSingleton R R 0) = 0 := by ext; simp
  rw [extRightAction, this, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- A right action: `α · (Q' Q) = (α · Q') · Q`. -/
theorem extRightAction_mul (Q' Q : R) (α : Abelian.Ext F (ModuleCat.of R R) i) :
    extRightAction F i (Q' * Q) α = extRightAction F i Q (extRightAction F i Q' α) := by
  simp only [extRightAction]
  rw [Abelian.Ext.comp_assoc _ _ _ (add_zero i) (zero_add 0) (by simp), Abelian.Ext.mk₀_comp_mk₀]
  congr 2
  ext; simp

end ModuleCat

namespace QuasicoherentSanity

open Polynomial

section RankOne

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]

/-- When `Ω_{A/k}` is cyclic, the product of two `1`-forms vanishes. -/
theorem ι_mul_ι_eq_zero {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) (m m' : Ω[A⁄k]) :
    ExteriorAlgebra.ι A m * ExteriorAlgebra.ι A m' = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hω ▸ Submodule.mem_top : m ∈ _)
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 (hω ▸ Submodule.mem_top : m' ∈ _)
  rw [map_smul, map_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    ExteriorAlgebra.ι_sq_zero, smul_zero, smul_zero]

/-- When `Ω_{A/k}` is cyclic, every form is `a + ι m`. -/
theorem exists_eq_algebraMap_add_ι {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤)
    (x : ExteriorAlgebra A Ω[A⁄k]) :
    ∃ m, x = algebraMap A _ (ExteriorAlgebra.algebraMapInv x) + ExteriorAlgebra.ι A m := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => exact ⟨0, by simp [(ExteriorAlgebra.algebraMap_leftInverse _) r]⟩
  | ι m => exact ⟨m, by simp [ExteriorAlgebra.algebraMapInv]⟩
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    rw [map_add, map_add, map_add]
    exact (congrArg₂ (· + ·) hm hn).trans (by abel)
  | mul x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨ExteriorAlgebra.algebraMapInv x • n + ExteriorAlgebra.algebraMapInv y • m, ?_⟩
    rw [map_mul, map_mul, map_add, map_smul, map_smul]
    refine (congrArg₂ (· * ·) hm hn).trans ?_
    rw [add_mul, mul_add, mul_add, ι_mul_ι_eq_zero hω, Algebra.smul_def, Algebra.smul_def,
      Algebra.commutes (ExteriorAlgebra.algebraMapInv y) (ExteriorAlgebra.ι A m)]
    abel

theorem algebraMapInv_ι (m : Ω[A⁄k]) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι A m) = 0 := by
  simp [ExteriorAlgebra.algebraMapInv]

theorem ι_mem_one (m : Ω[A⁄k]) : ExteriorAlgebra.ι A m ∈ ⋀[A]^1 Ω[A⁄k] := by
  show _ ∈ LinearMap.range _ ^ 1
  rw [pow_one]; exact LinearMap.mem_range_self _ _

/-- Forms of positive degree have no degree-`0` part. -/
theorem algebraMapInv_eq_zero {i : ℕ} {x : ExteriorAlgebra A Ω[A⁄k]}
    (hx : x ∈ ⋀[A]^(i + 1) Ω[A⁄k]) : ExteriorAlgebra.algebraMapInv x = 0 := by
  change x ∈ LinearMap.range (ExteriorAlgebra.ι A) ^ (i + 1) at hx
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on hx (fun m hm n _ => ?_) (fun a b ha hb => ?_)
  · obtain ⟨m, rfl⟩ := hm
    rw [map_mul, algebraMapInv_ι, zero_mul]
  · rw [map_add, ha, hb, add_zero]

/-- When `Ω_{A/k}` is cyclic, `ι ω ∧ x = ε(x) ι ω`. -/
theorem ι_mul_eq {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) (ω : Ω[A⁄k])
    (x : ExteriorAlgebra A Ω[A⁄k]) :
    ExteriorAlgebra.ι A ω * x = ExteriorAlgebra.algebraMapInv x • ExteriorAlgebra.ι A ω := by
  obtain ⟨m, hm⟩ := exists_eq_algebraMap_add_ι hω x
  conv_lhs => rw [hm]
  rw [mul_add, ι_mul_ι_eq_zero hω, add_zero, ← Algebra.commutes, ← Algebra.smul_def]

variable (k A) in
/-- `d x = d(ε x)`, `ε` the degree-`0` part: the de Rham differential when `Ω_{A/k}` is cyclic. -/
def rankOneD : ExteriorAlgebra A Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k] :=
  ((ExteriorAlgebra.ι A).restrictScalars k ∘ₗ (KaehlerDifferential.D k A).toLinearMap) ∘ₗ
    (ExteriorAlgebra.algebraMapInv.toLinearMap.restrictScalars k)

theorem rankOneD_apply (x : ExteriorAlgebra A Ω[A⁄k]) :
    rankOneD k A x =
      ExteriorAlgebra.ι A (KaehlerDifferential.D k A (ExteriorAlgebra.algebraMapInv x)) :=
  rfl

/-- The de Rham differential of an algebra with cyclic `Ω_{A/k}` (a curve with a coordinate). -/
def deRhamOfCyclic {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) :
    Algebra.DeRhamDifferential k A where
  d := rankOneD k A
  d_algebraMap a := by
    rw [rankOneD_apply, ExteriorAlgebra.algebraMap_leftInverse]
  d_algebraMap_mul a x := by
    rw [ι_mul_eq hω, rankOneD_apply, rankOneD_apply, map_mul,
      ExteriorAlgebra.algebraMap_leftInverse, Derivation.leibniz, map_add, map_smul, map_smul,
      ← Algebra.smul_def, add_comm]
  d_ι_mul a x := by
    rw [rankOneD_apply, rankOneD_apply, map_mul, algebraMapInv_ι, zero_mul, map_zero, map_zero,
      ι_mul_ι_eq_zero hω, neg_zero]
  mapsTo i x hx := by
    cases i with
    | zero => exact ι_mem_one _
    | succ j => rw [rankOneD_apply, algebraMapInv_eq_zero hx, map_zero, map_zero]; exact zero_mem _
  d_comp_d := LinearMap.ext fun x => by
    rw [LinearMap.comp_apply, rankOneD_apply, rankOneD_apply, algebraMapInv_ι, map_zero, map_zero,
      LinearMap.zero_apply]

/-- The graded Leibniz rule `d(x ∧ y) = dx ∧ y + (-1)^p x ∧ dy` for `x ∈ Ωᵖ`. -/
theorem deRhamOfCyclic_d_mul {ω₀ : Ω[A⁄k]} (hω : Submodule.span A {ω₀} = ⊤) (p : ℕ)
    (x : ExteriorAlgebra A Ω[A⁄k]) (hx : x ∈ ⋀[A]^p Ω[A⁄k]) (y : ExteriorAlgebra A Ω[A⁄k]) :
    (deRhamOfCyclic hω).d (x * y) =
      (deRhamOfCyclic hω).d x * y + (-1 : ℤ) ^ p • (x * (deRhamOfCyclic hω).d y) := by
  cases p with
  | zero =>
    change x ∈ LinearMap.range (ExteriorAlgebra.ι A) ^ 0 at hx
    rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨a, rfl⟩ := hx
    rw [(deRhamOfCyclic hω).d_algebraMap_mul, (deRhamOfCyclic hω).d_algebraMap, pow_zero,
      one_zsmul]
  | succ j =>
    obtain ⟨m, hm⟩ := exists_eq_algebraMap_add_ι hω x
    rw [algebraMapInv_eq_zero hx, map_zero, zero_add] at hm
    subst hm
    change rankOneD k A _ = rankOneD k A _ * y + _ • (_ * rankOneD k A y)
    rw [rankOneD_apply, rankOneD_apply, rankOneD_apply, map_mul, algebraMapInv_ι, zero_mul,
      map_zero, map_zero, zero_mul, ι_mul_ι_eq_zero hω, smul_zero, add_zero]

end RankOne

section Line

variable (k : Type u) [Field k]

/-- `Ω_{k[x]/k} = k[x] dx`. -/
theorem span_D_X : Submodule.span k[X] {KaehlerDifferential.D k k[X] X} = ⊤ := by
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  have h : KaehlerDifferential.D k k[X] p =
      derivative p • KaehlerDifferential.D k k[X] X := by
    rw [← mkDerivation_apply]
    exact DFunLike.congr_fun (derivation_ext (mkDerivation_X k _).symm) p
  rw [SetLike.mem_coe, h]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The coordinate system `(x; d/dx)` on the affine line. -/
def coordLine : Algebra.CoordinateSystem k k[X] 1 where
  coord _ := X
  vectorField _ := derivative'
  vectorField_coord i j := by simp [Subsingleton.elim i j]
  eq_sum D := Polynomial.derivation_ext (by simp)

end Line

/-- The algebraic de Rham complex `DR_{𝔸¹}` of the affine line over `ℚ`:
`Ω⁰ = ℚ[x] → Ω¹ = ℚ[x] dx`, `f ↦ f' dx` (Bernstein, §2.5).
A witness for `DeRhamDifferential`. -/
def deRhamLine : Algebra.DeRhamDifferential ℚ ℚ[X] :=
  deRhamOfCyclic (span_D_X ℚ)

section Structure

variable {k : Type u} [Field k]

local notation "E" => ExteriorAlgebra k[X] Ω[k[X]⁄k]

/-- `Ω^• ⊗_A A ≅ Ω^•` intertwines the action of forms. -/
theorem rid_smul (x : E) (η : E ⊗[k[X]] k[X]) :
    TensorProduct.rid k[X] E (x • η) = x * TensorProduct.rid k[X] E η := by
  induction η using TensorProduct.induction_on with
  | zero => simp
  | tmul y h => rw [smul_tmul', rid_tmul, rid_tmul, smul_eq_mul, mul_smul_comm]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, mul_add]

theorem rid_symm_mul (x y : E) :
    (TensorProduct.rid k[X] E).symm (x * y) = x • (TensorProduct.rid k[X] E).symm y := by
  simp [smul_tmul']

variable (k) in
/-- `d` on `Ω^• ⊗_A A`, transported from `Ω^•` along `Ω^• ⊗_A A ≅ Ω^•`. -/
def ridD : E ⊗[k[X]] k[X] →ₗ[k] E ⊗[k[X]] k[X] :=
  ((TensorProduct.rid k[X] E).symm.toLinearMap.restrictScalars k ∘ₗ
    (deRhamOfCyclic (span_D_X k)).d) ∘ₗ (TensorProduct.rid k[X] E).toLinearMap.restrictScalars k

theorem ridD_apply (η : E ⊗[k[X]] k[X]) :
    ridD k η = (TensorProduct.rid k[X] E).symm
      ((deRhamOfCyclic (span_D_X k)).d (TensorProduct.rid k[X] E η)) :=
  rfl

variable (k) in
/-- `DR(O)` on the line: `d(f ⊗ 1) = f' dx ⊗ 1`, with `O = k[x]` a `D`-module through `d/dx`. -/
def deRhamLineStructureSheafOf :
    Algebra.DeRhamDModule (deRhamOfCyclic (span_D_X k)) (coordLine k) k[X] where
  smul_eq a h := rfl
  d := ridD k
  d_one_tmul h := by
    have hD : KaehlerDifferential.D k k[X] h =
        derivative h • KaehlerDifferential.D k k[X] X := by
      rw [← mkDerivation_apply]
      exact DFunLike.congr_fun (derivation_ext (mkDerivation_X k _).symm) h
    rw [ridD_apply, rid_tmul, Algebra.smul_def, mul_one, (deRhamOfCyclic _).d_algebraMap, hD,
      Fin.sum_univ_one, map_smul, rid_symm_apply, smul_tmul, smul_eq_mul, mul_one]
    rfl
  d_smul p x hx η := by
    rw [ridD_apply, ridD_apply, rid_smul, deRhamOfCyclic_d_mul _ p x hx, map_add, map_zsmul,
      rid_symm_mul, rid_symm_mul, LinearEquiv.symm_apply_apply]
  mapsTo i η hη := by
    obtain ⟨ζ, rfl⟩ := hη
    induction ζ using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | tmul y h =>
      refine ⟨⟨_, (deRhamOfCyclic (span_D_X k)).mapsTo i _ (Submodule.smul_mem _ h y.2)⟩ ⊗ₜ 1, ?_⟩
      rw [map_tmul, ridD_apply, map_tmul, rid_tmul]
      rfl
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
  d_comp_d := LinearMap.ext fun η => by
    rw [LinearMap.comp_apply, ridD_apply, ridD_apply, LinearEquiv.apply_symm_apply,
      ← LinearMap.comp_apply (deRhamOfCyclic _).d, (deRhamOfCyclic _).d_comp_d,
      LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end Structure

/-- The de Rham complex `DR_{𝔸¹}(O_{𝔸¹})` of the structure sheaf of the affine line over `ℚ`:
`ℚ[x] ⊗ 1 → ℚ[x] dx ⊗ 1`, `f ↦ dx ⊗ f'`, `O` a `D`-module through `d/dx` (Bernstein, §2.5).
A witness for `DeRhamDModule`. -/
def deRhamLineStructureSheaf : Algebra.DeRhamDModule deRhamLine (coordLine ℚ) ℚ[X] :=
  deRhamLineStructureSheafOf ℚ

/-- The model is not degenerate: `d x = dx ≠ 0` in `Ω¹_{ℚ[x]/ℚ}`. -/
theorem deRhamLine_d_X_ne_zero : deRhamLine.d (algebraMap ℚ[X] _ X) ≠ 0 := by
  rw [deRhamLine.d_algebraMap]
  intro h
  have h1 := congrArg (derivative' : Derivation ℚ ℚ[X] ℚ[X]).liftKaehlerDifferential
    ((ExteriorAlgebra.ι_eq_zero_iff _).1 h)
  simp at h1

end QuasicoherentSanity
