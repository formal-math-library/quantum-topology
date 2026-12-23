import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.Lemmas.AdditionalLemmas.StrictLoops.IntegerModule
import Canon.Lemmas.AdditionalLemmas.StrictLoops.Strictify
import Canon.Lemmas.HomotopyGroup.TopologicalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# A topological ring with a circle of elements of square zero

The square-zero extension of the discrete ring `ℤ` by the circle group is a commutative topological
ring `A` with `π₀A = ℤ` and `π₁A = ℤ`, and the products of two elements of positive degree in `π_*A`
vanish.

## Main definitions

* `AdditionalLemmas.StrictLoops.circleRing P`: the ring, as an `E∞` ring space.
* `AdditionalLemmas.StrictLoops.circlePi0 P`, `AdditionalLemmas.StrictLoops.circleModule P n`: the ring `π₀A`
  and the modules `πₙ₊₁A`.
-/

noncomputable section

open scoped unitInterval Topology Topology.Homotopy
open Topology Set DeltaGeneratedQuillen GenLoop

namespace AdditionalLemmas.StrictLoops

section AddGroup

variable {N M : Type*} [DecidableEq N] [Nonempty N] [TopologicalSpace M] {x : M}

/-- In a topological group the class of a multiple of a loop is the power of its class. -/
theorem homotopyClass_eq_zpow_of_forall_eq_zsmul [AddGroup M] [IsTopologicalAddGroup M]
    (hx : x = 0) {p r : Ω^ N M x} (n : ℤ) (hr : ∀ v, r v = n • p v) :
    homotopyClass r = homotopyClass p ^ n := by
  subst hx
  exact homotopyClass_eq_zpow_of_forall_eq (M := Multiplicative M) n hr

/-- The homotopy groups of a commutative topological group are commutative. -/
theorem homotopyClass_mul_comm [AddCommGroup M] [IsTopologicalAddGroup M] (hx : x = 0)
    (p q : Ω^ N M x) : homotopyClass p * homotopyClass q = homotopyClass q * homotopyClass p := by
  subst hx
  let r : Ω^ N M 0 := ⟨⟨fun v => p v + q v, p.1.continuous.add q.1.continuous⟩, fun v hv =>
    (congrArg₂ (· + ·) (p.2 v hv) (q.2 v hv)).trans (add_zero 0)⟩
  have h : homotopyClass r = homotopyClass q * homotopyClass p :=
    homotopyClass_eq_mul_of_forall_eq (M := Multiplicative M) fun _ => rfl
  have h' : homotopyClass r = homotopyClass p * homotopyClass q :=
    homotopyClass_eq_mul_of_forall_eq (M := Multiplicative M) fun v => add_comm (p v) (q v)
  exact h'.symm.trans h

end AddGroup

/-- The circle group, written additively. -/
def CircleGroup : Type :=
  Additive Circle

namespace CircleGroup

instance : AddCommGroup CircleGroup := inferInstanceAs (AddCommGroup (Additive Circle))

instance : TopologicalSpace CircleGroup := inferInstanceAs (TopologicalSpace (Additive Circle))

instance : IsTopologicalAddGroup CircleGroup :=
  inferInstanceAs (IsTopologicalAddGroup (Additive Circle))

instance : Module ℤᵐᵒᵖ CircleGroup :=
  Module.compHom CircleGroup ((RingHom.id ℤ).fromOpposite fun a b => mul_comm a b)

instance : IsCentralScalar ℤ CircleGroup :=
  ⟨fun _ _ => rfl⟩

end CircleGroup

/-- The square-zero extension of the integers by the circle group. -/
abbrev CircleExtension : Type :=
  TrivSqZeroExt ℤ CircleGroup

theorem isTopologicalAddGroup_circleExtension : IsTopologicalAddGroup CircleExtension where
  continuous_add := continuous_add
  continuous_neg := continuous_neg

attribute [local instance] isTopologicalAddGroup_circleExtension

section Extension

variable {n : ℕ} {x : CircleExtension} (hx : x = 0)

include hx

theorem circleExtension_mul_comm (p q : Ω^ (Fin (n + 1)) CircleExtension x) :
    homotopyClass p * homotopyClass q = homotopyClass q * homotopyClass p :=
  homotopyClass_mul_comm hx p q

/-- A loop in the extension consists of elements of the circle. -/
theorem fst_eq_zero_of_loop (p : Ω^ (Fin (n + 1)) CircleExtension x) (v : Fin (n + 1) → I) :
    (p v).fst = 0 := by
  have h := (Cube.preconnectedSpace (Fin (n + 1))).constant
    (TrivSqZeroExt.continuous_fst.comp p.1.continuous) (x := v) (y := 0)
  exact h.trans ((congrArg TrivSqZeroExt.fst (p.2 0 ⟨0, Or.inl rfl⟩)).trans
    (congrArg TrivSqZeroExt.fst hx))

/-- The product with an element `a` is the power by the integer of `a`. -/
theorem homotopyClass_eq_zpow_of_forall_eq_mul' (a : CircleExtension)
    {p r : Ω^ (Fin (n + 1)) CircleExtension x} (hr : ∀ v, r v = a * p v) :
    homotopyClass r = homotopyClass p ^ a.fst := by
  refine homotopyClass_eq_zpow_of_forall_eq_zsmul hx a.fst fun v => (hr v).trans ?_
  have h0 := fst_eq_zero_of_loop hx p v
  refine TrivSqZeroExt.ext ?_ ?_
  · rw [TrivSqZeroExt.fst_mul, h0, TrivSqZeroExt.fst_smul, h0, mul_zero, smul_zero]
  · rw [TrivSqZeroExt.snd_mul, h0, TrivSqZeroExt.snd_smul, MulOpposite.op_zero, zero_smul,
      add_zero]

end Extension

variable (P : Operad.EInfinityPair.{0})

/-- The square-zero extension of the integers by the circle group, as an `E∞` ring space. -/
def circleRing : EInfinityRingSpace P :=
  .ofTopologicalRing P CircleExtension

theorem circleRing_zero : (circleRing P).zero = (0 : CircleExtension) :=
  Fin.sum_univ_zero (fun i => (Fin.elim0 i : CircleExtension))

/-- The integer of an element. -/
def circleValue : IntegerValue (circleRing P) where
  val := ⟨TrivSqZeroExt.fst (R := ℤ) (M := CircleGroup), TrivSqZeroExt.continuous_fst⟩
  map_one := congrArg TrivSqZeroExt.fst
    (Fin.prod_univ_zero (fun i => (Fin.elim0 i : CircleExtension)))
  map_zero := congrArg TrivSqZeroExt.fst (circleRing_zero P)
  map_mul _ a b := (congrArg TrivSqZeroExt.fst
    (Fin.prod_univ_two (![a, b] : Fin 2 → CircleExtension))).trans (TrivSqZeroExt.fst_mul _ _)
  map_add _ a b := (congrArg TrivSqZeroExt.fst
    (Fin.sum_univ_two (![a, b] : Fin 2 → CircleExtension))).trans (TrivSqZeroExt.fst_add _ _)

theorem fst_eq_of_path {a b : CircleExtension} (γ : Path a b) : a.fst = b.fst := by
  have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
    (TrivSqZeroExt.continuous_fst.comp γ.continuous) (x := 0) (y := 1)
  simpa using this

/-- The embedding of the circle. -/
def circleIncl : C(Circle, CircleExtension) :=
  ⟨fun z => TrivSqZeroExt.inr (Additive.ofMul z : CircleGroup),
    TrivSqZeroExt.continuous_inr.comp
      (continuous_ofMul : Continuous (Additive.ofMul (α := Circle)))⟩

theorem joined_inl (a : CircleExtension) :
    Joined (TrivSqZeroExt.inl a.fst : CircleExtension) a := by
  let z : Circle := Additive.toMul (show Additive Circle from a.snd)
  have h := (PathConnectedSpace.joined (1 : Circle) z).map
    (f := fun w => TrivSqZeroExt.inl a.fst + circleIncl w)
    (continuous_const.add circleIncl.continuous)
  have h0 : TrivSqZeroExt.inl a.fst + circleIncl 1 = (TrivSqZeroExt.inl a.fst : CircleExtension) :=
    add_zero _
  have h1 : TrivSqZeroExt.inl a.fst + circleIncl z = a := TrivSqZeroExt.inl_fst_add_inr_snd_eq a
  rwa [h0, h1] at h

/-- The ring `π₀A` is the ring of integers. -/
def circlePi0 : (circleRing P).Pi0Ring where
  ring := CommRingCat.of ℤ
  equiv :=
    { toFun := fun n => ZerothHomotopy.mk (TrivSqZeroExt.inl n : CircleExtension)
      invFun := ZerothHomotopy.lift (TrivSqZeroExt.fst : CircleExtension → ℤ)
        fun _ _ => fst_eq_of_path
      left_inv := fun _ => rfl
      right_inv := fun x => by
        induction x using ZerothHomotopy.rec with | mk a
        obtain ⟨γ⟩ := joined_inl a
        exact ZerothHomotopy.sound γ }
  map_add a b := congrArg ZerothHomotopy.mk ((TrivSqZeroExt.inl_add CircleGroup a b).trans
    (Fin.sum_univ_two (![TrivSqZeroExt.inl a, TrivSqZeroExt.inl b] : Fin 2 → CircleExtension)).symm)
  map_mul a b := congrArg ZerothHomotopy.mk ((TrivSqZeroExt.inl_mul CircleGroup a b).trans
    (Fin.prod_univ_two
      (![TrivSqZeroExt.inl a, TrivSqZeroExt.inl b] : Fin 2 → CircleExtension)).symm)

theorem circlePi0_symm_mk (a : CircleExtension) :
    (circlePi0 P).equiv.symm (ZerothHomotopy.mk a) = a.fst :=
  rfl

/-- The groups `πₙ₊₁A` are commutative. -/
@[reducible]
def circlePiGroup (n : ℕ) : CommGroup (π_ (n + 1) (circleRing P).carrier (circleRing P).zero) where
  __ := HomotopyGroup.group (Fin (n + 1))
  mul_comm a b := by
    induction a using Quotient.inductionOn with | _ p
    induction b using Quotient.inductionOn with | _ q
    exact circleExtension_mul_comm (circleRing_zero P) p q

/-- The module `πₙ₊₁A` over `π₀A`. -/
def circleModule (n : ℕ) : (circleRing P).HomotopyModule (circlePi0 P) n where
  mod :=
    letI := circlePiGroup P n
    ModuleCat.of ℤ (Additive (π_ (n + 1) (circleRing P).carrier (circleRing P).zero))
  equiv := Additive.toMul
  map_add _ _ := rfl
  map_smul a _ γ _ h := (homotopyClass_eq_zpow_of_forall_eq_mul' (circleRing_zero P) a
    fun v => (h v).trans (Fin.prod_univ_two (![a, γ v] : Fin 2 → CircleExtension))).symm

end AdditionalLemmas.StrictLoops
