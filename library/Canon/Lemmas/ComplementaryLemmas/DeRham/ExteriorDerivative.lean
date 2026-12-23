import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

/-!
# The exterior derivative

For every commutative algebra `A` over a commutative ring `k` the differential forms, the exterior
algebra over `A` of the Kähler differentials of `A` over `k`, carry the exterior derivative `d`:
the `k`-linear map of degree one with `d(a db₁ ∧ ⋯ ∧ db_p) = da ∧ db₁ ∧ ⋯ ∧ db_p`.

It is the second part of a homomorphism `x ↦ x + ε dx` from the forms to pairs of forms, where `ε`
has degree one and square zero; the pairs form an algebra over `A` through `a ↦ a + ε da`.

## Main definitions

* `ComplementaryLemmas.DeRham.exteriorDeriv k A`: the exterior derivative.
* `ComplementaryLemmas.DeRham.exteriorDerivPower k A p`: its part on forms of degree `p`.

## Main results

* `ComplementaryLemmas.DeRham.exteriorDeriv_smul_ιMulti`: the formula above.
* `ComplementaryLemmas.DeRham.exteriorDeriv_mul`: the graded Leibniz rule.
* `ComplementaryLemmas.DeRham.exteriorDeriv_exteriorDeriv`: the square of `d` is zero.
-/

open KaehlerDifferential

noncomputable section

namespace ComplementaryLemmas.DeRham

/-- A vector passes an element of the exterior algebra with the sign of the grade involution. -/
theorem ι_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M)
    (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ι R m * x = CliffordAlgebra.involute x * ExteriorAlgebra.ι R m := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
  | ι n =>
    rw [CliffordAlgebra.involute_ι, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m n)
  | mul x y hx hy => rw [← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]

variable (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]

/-- The differential forms of `A` over `k` as a bimodule over themselves, the left action twisted
by the sign of the grade involution. -/
def TwistedForms : Type _ := ExteriorAlgebra A Ω[A⁄k]

namespace TwistedForms

instance : AddCommGroup (TwistedForms k A) :=
  inferInstanceAs (AddCommGroup (ExteriorAlgebra A Ω[A⁄k]))

instance : Module (ExteriorAlgebra A Ω[A⁄k]) (TwistedForms k A) :=
  Module.compHom (ExteriorAlgebra A Ω[A⁄k])
    (CliffordAlgebra.involute (Q := (0 : QuadraticForm A Ω[A⁄k]))).toRingHom

instance : Module (ExteriorAlgebra A Ω[A⁄k])ᵐᵒᵖ (TwistedForms k A) :=
  inferInstanceAs (Module (ExteriorAlgebra A Ω[A⁄k])ᵐᵒᵖ (ExteriorAlgebra A Ω[A⁄k]))

instance : SMulCommClass (ExteriorAlgebra A Ω[A⁄k]) (ExteriorAlgebra A Ω[A⁄k])ᵐᵒᵖ
    (TwistedForms k A) where
  smul_comm x y z := (mul_assoc (CliffordAlgebra.involute x) z y.unop).symm

end TwistedForms

/-- Pairs `x + ε z` of differential forms, where `ε` has degree one and square zero. -/
def DualForms : Type _ := TrivSqZeroExt (ExteriorAlgebra A Ω[A⁄k]) (TwistedForms k A)

namespace DualForms

instance : Ring (DualForms k A) :=
  inferInstanceAs (Ring (TrivSqZeroExt (ExteriorAlgebra A Ω[A⁄k]) (TwistedForms k A)))

variable {k A}

/-- The form `x` of the pair `x + ε z`. -/
def fst (x : DualForms k A) : ExteriorAlgebra A Ω[A⁄k] := TrivSqZeroExt.fst x

/-- The form `z` of the pair `x + ε z`. -/
def snd (x : DualForms k A) : ExteriorAlgebra A Ω[A⁄k] := TrivSqZeroExt.snd x

/-- The pair `x + ε z`. -/
def mk (x z : ExteriorAlgebra A Ω[A⁄k]) : DualForms k A := (x, z)

theorem mk_mul_mk (x z y w : ExteriorAlgebra A Ω[A⁄k]) :
    mk x z * mk y w = mk (x * y) (CliffordAlgebra.involute x * w + z * y) := rfl

theorem snd_mul (x y : DualForms k A) :
    (x * y).snd = CliffordAlgebra.involute x.fst * y.snd + x.snd * y.fst := rfl

theorem mk_add_mk (x z y w : ExteriorAlgebra A Ω[A⁄k]) :
    mk x z + mk y w = mk (x + y) (z + w) := rfl

variable (k) in
/-- The homomorphism `a ↦ a + ε da`. -/
def ofRing : A →+* DualForms k A where
  toFun a := mk (algebraMap A _ a) (ExteriorAlgebra.ι A (D k A a))
  map_one' := by
    rw [map_one, Derivation.map_one_eq_zero, map_zero]
    rfl
  map_mul' a b := by
    rw [mk_mul_mk, map_mul, Derivation.leibniz, map_add, map_smul, map_smul, AlgHom.commutes,
      Algebra.smul_def, Algebra.smul_def, Algebra.commutes b]
  map_zero' := by
    rw [map_zero, map_zero, map_zero]
    rfl
  map_add' a b := by rw [mk_add_mk, map_add, map_add, map_add]

/-- The pairs of forms are an algebra over `A` through `a ↦ a + ε da`. -/
instance : Algebra A (DualForms k A) :=
  (ofRing k).toAlgebra' fun a x => by
    change mk _ _ * mk x.fst x.snd = mk x.fst x.snd * mk _ _
    rw [mk_mul_mk, mk_mul_mk, AlgHom.commutes, Algebra.commutes, Algebra.commutes, ← ι_mul,
      add_comm]

theorem smul_mk (a : A) (x z : ExteriorAlgebra A Ω[A⁄k]) :
    a • mk x z = mk (a • x) (a • z + ExteriorAlgebra.ι A (D k A a) * x) := by
  rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  exact (mk_mul_mk _ _ _ _).trans (by rw [AlgHom.commutes])

instance : Module k (DualForms k A) := Module.compHom _ (algebraMap k A)

instance : IsScalarTower k A (DualForms k A) := .of_algebraMap_smul fun _ _ => rfl

variable (k A) in
/-- The derivation `b ↦ db`, whose values have no `ε`-part. -/
def derivation : Derivation k A (DualForms k A) where
  toFun b := mk (ExteriorAlgebra.ι A (D k A b)) 0
  map_add' a b := by rw [mk_add_mk, map_add, map_add, add_zero]
  map_smul' c b := by
    rw [RingHom.id_apply, ← algebraMap_smul A c (mk _ _), smul_mk, Derivation.map_algebraMap,
      map_zero, zero_mul, smul_zero, add_zero, Derivation.map_smul, ← algebraMap_smul A c (D k A b),
      map_smul]
  map_one_eq_zero' := by
    change mk _ _ = _
    rw [Derivation.map_one_eq_zero, map_zero]
    rfl
  leibniz' a b := by
    change mk _ _ = a • mk _ _ + b • mk _ _
    rw [smul_mk, smul_mk, mk_add_mk, smul_zero, smul_zero, zero_add, zero_add,
      ExteriorAlgebra.ι_add_mul_swap, Derivation.leibniz, map_add, map_smul, map_smul]

/-- The images of two forms of degree one anticommute. -/
theorem lift_derivation_add_swap (ω η : Ω[A⁄k]) :
    (derivation k A).liftKaehlerDifferential ω * (derivation k A).liftKaehlerDifferential η +
      (derivation k A).liftKaehlerDifferential η * (derivation k A).liftKaehlerDifferential ω =
        0 := by
  have key (c : DualForms k A) (h : ∀ a, derivation k A a * c + c * derivation k A a = 0)
      (ω : Ω[A⁄k]) : (derivation k A).liftKaehlerDifferential ω * c +
        c * (derivation k A).liftKaehlerDifferential ω = 0 :=
    LinearMap.congr_fun (Derivation.liftKaehlerDifferential_unique
      ((LinearMap.mulRight A c + LinearMap.mulLeft A c) ∘ₗ (derivation k A).liftKaehlerDifferential)
      0 (Derivation.ext fun a => by simpa using h a)) ω
  refine key _ (fun a => ?_) ω
  rw [add_comm]
  refine key _ (fun b => ?_) η
  change mk _ _ * mk _ _ + mk _ _ * mk _ _ = mk 0 0
  simp only [mk_mul_mk, mk_add_mk, mul_zero, zero_mul, add_zero, ExteriorAlgebra.ι_add_mul_swap]

/-- The image of a form of degree one has square zero. -/
theorem lift_derivation_mul_self (ω : Ω[A⁄k]) :
    (derivation k A).liftKaehlerDifferential ω * (derivation k A).liftKaehlerDifferential ω =
      0 := by
  have hω : ω ∈ Submodule.span A (Set.range (D k A)) :=
    (span_range_derivation k A).symm ▸ Submodule.mem_top
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change mk _ _ * mk _ _ = mk 0 0
    rw [mk_mul_mk, ExteriorAlgebra.ι_sq_zero, mul_zero, zero_mul, add_zero]
  | zero => rw [map_zero, zero_mul]
  | add x y _ _ hx hy =>
    rw [map_add, mul_add, add_mul, add_mul, hx, hy, zero_add, add_zero, lift_derivation_add_swap]
  | smul a x _ hx => rw [map_smul, smul_mul_smul_comm, hx, smul_zero]

variable (k A) in
/-- The homomorphism `x ↦ x + ε dx` of `A`-algebras. -/
def lift : ExteriorAlgebra A Ω[A⁄k] →ₐ[A] DualForms k A :=
  ExteriorAlgebra.lift A ⟨(derivation k A).liftKaehlerDifferential, lift_derivation_mul_self⟩

theorem lift_ι_D (a : A) : lift k A (ExteriorAlgebra.ι A (D k A a)) =
    mk (ExteriorAlgebra.ι A (D k A a)) 0 :=
  (ExteriorAlgebra.lift_ι_apply _ _ _ _).trans (Derivation.liftKaehlerDifferential_comp_D _ _)

variable (k A) in
/-- The projection of a pair to its first form. -/
def fstHom : DualForms k A →ₐ[A] ExteriorAlgebra A Ω[A⁄k] where
  toFun := fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem fst_lift (x : ExteriorAlgebra A Ω[A⁄k]) : (lift k A x).fst = x :=
  AlgHom.congr_fun (show (fstHom k A).comp (lift k A) = AlgHom.id A _ from
    ExteriorAlgebra.hom_ext (Derivation.liftKaehlerDifferential_unique _ _
      (Derivation.ext fun a => congrArg fst (lift_ι_D a)))) x

end DualForms

variable {k A}

/-- The forms of degree `p` are the sums of forms `a db₁ ∧ ⋯ ∧ db_p`. -/
theorem forms_induction {p : ℕ} {P : ⋀[A]^p Ω[A⁄k] → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : A) (b : Fin p → A), P (a • exteriorPower.ιMulti A p fun i => D k A (b i)))
    (x : ⋀[A]^p Ω[A⁄k]) : P x := by
  have hx : x ∈ Submodule.span A
      (exteriorPower.ιMulti A p '' {a | Set.range a ⊆ Set.range (D k A)}) :=
    exteriorPower.ιMulti_span_of_span A p Ω[A⁄k] (span_range_derivation k A) ▸ Submodule.mem_top
  refine Submodule.closure_induction (p := fun x _ => P x) zero (fun x y _ _ => add x y) ?_ hx
  rintro a _ ⟨c, hc, rfl⟩
  choose b hb using fun i => hc ⟨i, rfl⟩
  obtain rfl : (fun i => D k A (b i)) = c := funext hb
  exact smul a b

variable (k A) in
/-- The exterior derivative on the differential forms of `A` over `k`. -/
def exteriorDeriv : ExteriorAlgebra A Ω[A⁄k] →ₗ[k] ExteriorAlgebra A Ω[A⁄k] where
  toFun x := (DualForms.lift k A x).snd
  map_add' x y := congrArg DualForms.snd (map_add (DualForms.lift k A) x y)
  map_smul' c x := by
    have h := DualForms.smul_mk (algebraMap k A c) (DualForms.lift k A x).fst
      (DualForms.lift k A x).snd
    rw [Derivation.map_algebraMap, map_zero, zero_mul, add_zero,
      algebraMap_smul A c (DualForms.lift k A x).snd] at h
    rw [← algebraMap_smul A c x, map_smul]
    exact congrArg DualForms.snd h

theorem exteriorDeriv_algebraMap (a : A) :
    exteriorDeriv k A (algebraMap A _ a) = ExteriorAlgebra.ι A (D k A a) :=
  congrArg DualForms.snd ((DualForms.lift k A).commutes a)

theorem exteriorDeriv_ι_D (a : A) : exteriorDeriv k A (ExteriorAlgebra.ι A (D k A a)) = 0 :=
  congrArg DualForms.snd (DualForms.lift_ι_D a)

/-- The graded Leibniz rule; the grade involution of a form of degree `p` is `(-1)^p` times it. -/
theorem exteriorDeriv_mul (x y : ExteriorAlgebra A Ω[A⁄k]) :
    exteriorDeriv k A (x * y) =
      CliffordAlgebra.involute x * exteriorDeriv k A y + exteriorDeriv k A x * y := by
  have h := congrArg DualForms.snd (map_mul (DualForms.lift k A) x y)
  rw [DualForms.snd_mul, DualForms.fst_lift, DualForms.fst_lift] at h
  exact h

/-- The forms `db₁ ∧ ⋯ ∧ db_p` are closed. -/
theorem exteriorDeriv_ιMulti {p : ℕ} (b : Fin p → A) :
    exteriorDeriv k A (ExteriorAlgebra.ιMulti A p fun i => D k A (b i)) = 0 := by
  induction p with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, ← map_one (algebraMap A _), exteriorDeriv_algebraMap,
      Derivation.map_one_eq_zero, map_zero]
  | succ p ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, exteriorDeriv_mul, exteriorDeriv_ι_D, zero_mul, add_zero]
    exact (congrArg _ (ih fun i => b i.succ)).trans (mul_zero _)

/-- `d(a db₁ ∧ ⋯ ∧ db_p) = da ∧ db₁ ∧ ⋯ ∧ db_p`. -/
theorem exteriorDeriv_smul_ιMulti {p : ℕ} (a : A) (b : Fin p → A) :
    exteriorDeriv k A (a • ExteriorAlgebra.ιMulti A p fun i => D k A (b i)) =
      ExteriorAlgebra.ιMulti A (p + 1) (Fin.cons (D k A a) fun i => D k A (b i)) := by
  rw [Algebra.smul_def, exteriorDeriv_mul, exteriorDeriv_algebraMap, exteriorDeriv_ιMulti,
    mul_zero, zero_add, ExteriorAlgebra.ιMulti_succ_apply]
  rfl

/-- The exterior derivative raises the degree by one. -/
theorem exteriorDeriv_mem {p : ℕ} {x : ExteriorAlgebra A Ω[A⁄k]} (hx : x ∈ ⋀[A]^p Ω[A⁄k]) :
    exteriorDeriv k A x ∈ ⋀[A]^(p + 1) Ω[A⁄k] := by
  refine forms_induction (P := fun x => exteriorDeriv k A x ∈ ⋀[A]^(p + 1) Ω[A⁄k]) ?_
    (fun x y hx hy => ?_) (fun a b => ?_) ⟨x, hx⟩
  · rw [Submodule.coe_zero, map_zero]
    exact zero_mem _
  · rw [Submodule.coe_add, map_add]
    exact add_mem hx hy
  · rw [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, exteriorDeriv_smul_ιMulti]
    exact ExteriorAlgebra.ιMulti_range A (p + 1) ⟨_, rfl⟩

/-- The square of the exterior derivative is zero. -/
theorem exteriorDeriv_exteriorDeriv (x : ExteriorAlgebra A Ω[A⁄k]) :
    exteriorDeriv k A (exteriorDeriv k A x) = 0 := by
  induction x using DirectSum.Decomposition.inductionOn fun i => ⋀[A]^i Ω[A⁄k] with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | homogeneous x =>
    refine forms_induction (P := fun x => exteriorDeriv k A (exteriorDeriv k A x) = 0) ?_
      (fun x y hx hy => ?_) (fun a b => ?_) x
    · rw [Submodule.coe_zero, map_zero, map_zero]
    · rw [Submodule.coe_add, map_add, map_add, hx, hy, add_zero]
    · rw [Submodule.coe_smul, exteriorPower.ιMulti_apply_coe, exteriorDeriv_smul_ιMulti]
      convert exteriorDeriv_ιMulti (k := k) (Fin.cons a b : Fin (_ + 1) → A) using 3
      funext i
      exact Fin.cases rfl (fun _ => rfl) i

variable (k A) in
/-- The exterior derivative on forms of degree `p`. -/
def exteriorDerivPower (p : ℕ) : ⋀[A]^p Ω[A⁄k] →ₗ[k] ⋀[A]^(p + 1) Ω[A⁄k] where
  toFun x := ⟨exteriorDeriv k A x, exteriorDeriv_mem x.2⟩
  map_add' x y := Subtype.ext (map_add (exteriorDeriv k A) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (exteriorDeriv k A) c x.1)

/-- `d(a db₁ ∧ ⋯ ∧ db_p) = da ∧ db₁ ∧ ⋯ ∧ db_p` in the exterior power of degree `p + 1`. -/
theorem exteriorDerivPower_smul_ιMulti {p : ℕ} (a : A) (b : Fin p → A) :
    exteriorDerivPower k A p (a • exteriorPower.ιMulti A p fun i => D k A (b i)) =
      exteriorPower.ιMulti A (p + 1) (Fin.cons (D k A a) fun i => D k A (b i)) :=
  Subtype.ext (exteriorDeriv_smul_ιMulti a b)

end ComplementaryLemmas.DeRham

end
