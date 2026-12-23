import Canon.AlgebraicGeometry.DModule.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists

noncomputable section

namespace LieAlgebra.IsKilling.CentralQuotientWidening

open CategoryTheory LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

abbrev ZeroLie (K : Type) [Field K] : Type := Fin 0 → K

variable (K : Type) [Field K] [CharZero K]

instance zeroLie_isKilling : IsKilling K (ZeroLie K) := ⟨Subsingleton.elim _ _⟩

instance zeroLie_isTriangularizable :
    IsTriangularizable K (⊤ : LieSubalgebra K (ZeroLie K)) (ZeroLie K) :=
  ⟨fun _ => Subsingleton.elim _ _⟩

instance zeroLie_isEmpty_root :
    IsEmpty (LieSubalgebra.root (K := K) (L := ZeroLie K) (H := ⊤)) :=
  ⟨fun α => α.1.genWeightSpace_ne_bot' (Subsingleton.elim _ _)⟩

def zeroLieBase : (IsKilling.rootSystem (⊤ : LieSubalgebra K (ZeroLie K))).Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := isEmptyElim i
  coroot_mem_or_neg_mem i := isEmptyElim i

instance zeroLieDerived (l : Dual K (⊤ : LieSubalgebra K (ZeroLie K))) :
    HasDerivedCategory.{1}
      (ModuleCat.{0} (CentralQuotient (⊤ : LieSubalgebra K (ZeroLie K)) (zeroLieBase K) l)) :=
  HasDerivedCategory.standard _

open Limits ZeroObject in
theorem zeroLie_derivedBoundedFG_zero (l : Dual K (⊤ : LieSubalgebra K (ZeroLie K))) :
    CentralQuotient.derivedBoundedFG.{0} (⊤ : LieSubalgebra K (ZeroLie K)) (zeroLieBase K) l 0 := by
  have hz (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{0} (CentralQuotient (⊤ : LieSubalgebra K (ZeroLie K)) (zeroLieBase K) l)) i).obj
        0) :=
    Functor.map_isZero _ (isZero_zero _)
  refine ⟨⟨⟨0, (DerivedCategory.isGE_iff _ _).2 fun i _ => hz i⟩,
    ⟨0, (DerivedCategory.isLE_iff _ _).2 fun i _ => hz i⟩⟩, fun i => ?_⟩
  have := (ModuleCat.isZero_iff_subsingleton).1 (hz i)
  exact Module.Finite.of_finite

open Limits ZeroObject in
theorem rat_instance :
    CentralQuotient.derivedBoundedFG.{0} (⊤ : LieSubalgebra ℚ (ZeroLie ℚ)) (zeroLieBase ℚ) 0 0 :=
  zeroLie_derivedBoundedFG_zero ℚ 0

theorem rat_not_complex : ¬ Nonempty (ℚ ≃+* ℂ) := by
  rintro ⟨e⟩
  have h : (e.symm Complex.I) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  nlinarith [sq_nonneg (e.symm Complex.I)]

open Limits ZeroObject in
theorem printed_case :
    IsEmpty (LieSubalgebra.root (K := ℂ) (L := ZeroLie ℂ) (H := ⊤)) ∧
      CentralQuotient.derivedBoundedFG.{0} (⊤ : LieSubalgebra ℂ (ZeroLie ℂ)) (zeroLieBase ℂ) 0 0 :=
  ⟨inferInstance, zeroLie_derivedBoundedFG_zero ℂ 0⟩

section Sl2

open LieAlgebra.SpecialLinear Matrix

abbrev sl2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

def eSl2 : sl2 := single (0 : Fin 2) 1 (by decide) (1 : ℂ)

def fSl2 : sl2 := single (1 : Fin 2) 0 (by decide) (1 : ℂ)

def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

theorem val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

theorem decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

theorem lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

theorem lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

theorem lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℂ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

theorem lie_h_f : ⁅hSl2, fSl2⁆ = (-2 : ℂ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

theorem lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

theorem mem_of_smul_mem {I : LieIdeal ℂ sl2} {c : ℂ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

theorem eq_top_of_h_mem {I : LieIdeal ℂ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
  have he : eSl2 ∈ I := by
    have := I.lie_mem (x := eSl2) hh
    rw [← lie_skew, lie_h_e, ← neg_smul] at this
    exact mem_of_smul_mem (by norm_num) this
  have hf : fSl2 ∈ I := by
    have := I.lie_mem (x := fSl2) hh
    rw [← lie_skew, lie_h_f, ← neg_smul] at this
    exact mem_of_smul_mem (by norm_num) this
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

theorem eq_top_of_ne_bot (I : LieIdeal ℂ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    refine not_forall_not.mp fun hcon => hI ((LieSubmodule.eq_bot_iff I).mpr fun m hm => ?_)
    by_contra h0
    exact hcon m ⟨hm, h0⟩
  by_cases hc : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · by_cases hb : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    · have hxh : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
        conv_lhs => rw [decomp x]
        rw [hb, hc]
        simp
      have ha : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [hxh, ha, zero_smul]
      have : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 ∈ I := by rwa [← hxh]
      exact eq_top_of_h_mem (mem_of_smul_mem ha this)
    · have := I.lie_mem (x := fSl2) (I.lie_mem (x := fSl2) hxI)
      rw [lie_f_lie_f] at this
      have hf := mem_of_smul_mem (mul_ne_zero (by norm_num) hb) this
      have := I.lie_mem (x := eSl2) hf
      rw [lie_e_f] at this
      exact eq_top_of_h_mem this
  · have := I.lie_mem (x := eSl2) (I.lie_mem (x := eSl2) hxI)
    rw [lie_e_lie_e] at this
    have he := mem_of_smul_mem (mul_ne_zero (by norm_num) hc) this
    have := I.lie_mem (x := fSl2) he
    rw [← lie_skew, lie_e_f] at this
    exact eq_top_of_h_mem (neg_mem_iff.mp this)

instance isSimple_sl2 : IsSimple ℂ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
    simp [eSl2] at this

instance finite_sl2 : Module.Finite ℂ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

instance isKilling_sl2 : IsKilling ℂ sl2 := HasTrivialRadical.instIsKilling ℂ sl2

def cartanSl2 : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by simp [hx1], by simp [hx2]⟩
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩ <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2,
      hy1, hy2]

theorem hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

def coord : cartanSl2 →ₗ[ℂ] ℂ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coord_h₀ : coord h₀ = 1 := by
  change (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp [hSl2]

theorem eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

instance isLieAbelian_cartanSl2 : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

instance isCartanSubalgebra_cartanSl2 : cartanSl2.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    have hx' := (LieSubalgebra.mem_normalizer_iff' cartanSl2 x).mp hx hSl2 hSl2_mem
    obtain ⟨h01, h10⟩ := hx'
    simp [hSl2, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] at h01 h10
    refine ⟨?_, ?_⟩
    · linear_combination h01
    · linear_combination -h10 / 2

theorem lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

def alphaWeight : LieModule.Weight ℂ cartanSl2 sl2 where
  toFun x := 2 * coord x
  genWeightSpace_ne_bot' := by
    rw [← LieSubmodule.nontrivial_iff_ne_bot]
    refine ⟨⟨⟨eSl2, ?_⟩, 0, fun h => ?_⟩⟩
    · rw [LieModule.mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
      simp
    · have h' : eSl2 = 0 := congrArg Subtype.val h
      have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h'
      simp [eSl2] at this

theorem alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  change 2 * coord h₀ = 0 at this
  rw [coord_h₀] at this
  norm_num at this

def sl2Base : (IsKilling.rootSystem cartanSl2).Base :=
  Classical.choice (RootPairing.nonempty_base _)

instance sl2Derived :
    HasDerivedCategory.{1} (ModuleCat.{0} (CentralQuotient cartanSl2 sl2Base 0)) :=
  HasDerivedCategory.standard _

open Limits ZeroObject in
theorem sl2_singular_instance :
    CentralQuotient.derivedBoundedFG.{0} cartanSl2 sl2Base 0 0 := by
  have hz (i : ℤ) : IsZero ((DerivedCategory.homologyFunctor
      (ModuleCat.{0} (CentralQuotient cartanSl2 sl2Base 0)) i).obj 0) :=
    Functor.map_isZero _ (isZero_zero _)
  refine ⟨⟨⟨0, (DerivedCategory.isGE_iff _ _).2 fun i _ => hz i⟩,
    ⟨0, (DerivedCategory.isLE_iff _ _).2 fun i _ => hz i⟩⟩, fun i => ?_⟩
  have := (ModuleCat.isZero_iff_subsingleton).1 (hz i)
  exact Module.Finite.of_finite

theorem sl2_zero_not_regular :
    ∃ α : Weight ℂ cartanSl2 sl2, α.IsNonZero ∧
      (0 : Dual ℂ cartanSl2) (IsKilling.coroot α) = 0 :=
  ⟨alphaWeight, alphaWeight_isNonZero, LinearMap.zero_apply _⟩

end Sl2

end LieAlgebra.IsKilling.CentralQuotientWidening
