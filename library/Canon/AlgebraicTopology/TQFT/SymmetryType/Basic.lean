import Canon.AlgebraicTopology.TQFT.SymmetryType.InternalSymmetry
import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Convex.Cone.Dual
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Grading
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Instances.Matrix


open Matrix MeasureTheory
open scoped Pointwise InnerProductSpace

noncomputable section

instance (n : ℕ) : IsTopologicalGroup (specialOrthogonalGroup (Fin n) ℝ) where
  continuous_mul := continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (continuous_star.comp continuous_subtype_val)

instance (n : ℕ) : CompactSpace (specialOrthogonalGroup (Fin n) ℝ) := by
  refine (isCompact_iff_compactSpace (s := (specialOrthogonalGroup (Fin n) ℝ :
    Set (Matrix (Fin n) (Fin n) ℝ)))).mp ?_
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have : (specialOrthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
        {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp only [SetLike.mem_coe, mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff,
        Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [this]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_star) continuous_const).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
  · intro A hA i _ j _
    have h := entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.mp hA).1 i j
    rw [Real.norm_eq_abs] at h
    exact abs_le.mp h

namespace CliffordAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

instance instFiniteExteriorAlgebra [FiniteDimensional ℝ V] :
    Module.Finite ℝ (ExteriorAlgebra ℝ V) := by
  classical
  rw [Module.finite_def]
  have htop := (DirectSum.Decomposition.isInternal
    (fun i : ℕ => ⋀[ℝ]^i V)).submodule_iSup_eq_top
  have hbot : ∀ i, Module.finrank ℝ V < i → ⋀[ℝ]^i V = ⊥ := fun i hi =>
    Submodule.finrank_eq_zero.mp ((exteriorPower.finrank_eq (R := ℝ) (M := V) (n := i)).trans
      (Nat.choose_eq_zero_of_lt hi))
  have h : (⊤ : Submodule ℝ (ExteriorAlgebra ℝ V)) =
      ⨆ i ∈ Finset.range (Module.finrank ℝ V + 1), ⋀[ℝ]^i V := by
    rw [← htop]
    refine le_antisymm (iSup_le fun i => ?_) (iSup₂_le fun i _ => le_iSup _ i)
    by_cases hi : i < Module.finrank ℝ V + 1
    · exact le_biSup (fun i => ⋀[ℝ]^i V) (Finset.mem_range.mpr hi)
    · rw [hbot i (by omega)]; exact bot_le
  rw [h]
  exact Submodule.fg_biSup _ _ fun i _ => Module.Finite.iff_fg.mp inferInstance

instance instFinite [FiniteDimensional ℝ V] : Module.Finite ℝ (CliffordAlgebra Q) :=
  haveI : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  Module.Finite.equiv (equivExterior Q).symm

instance : TopologicalSpace (CliffordAlgebra Q) := moduleTopology ℝ _

instance : IsModuleTopology ℝ (CliffordAlgebra Q) := ⟨rfl⟩

instance [FiniteDimensional ℝ V] : IsTopologicalRing (CliffordAlgebra Q) :=
  IsModuleTopology.isTopologicalRing ℝ _

instance [FiniteDimensional ℝ V] : T2Space (CliffordAlgebra Q) :=
  let e := (Module.finBasis ℝ (CliffordAlgebra Q)).equivFun
  T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

def pinGroupOfUnitVectors : Subgroup (CliffordAlgebra Q)ˣ :=
  Subgroup.closure {u | u = -1 ∨ ∃ v, (u : CliffordAlgebra Q) = ι Q v ∧ (Q v = 1 ∨ Q v = -1)}

def signedUnits : Subgroup (CliffordAlgebra Q)ˣ where
  carrier := {u | involute (u : CliffordAlgebra Q) = u ∨ involute (u : CliffordAlgebra Q) = -u}
  one_mem' := Or.inl (by simp only [Units.val_one, map_one])
  mul_mem' {a b} ha hb := by
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp only [Set.mem_ofPred_eq, Units.val_mul, map_mul, ha, hb, mul_neg, neg_mul, neg_neg,
        true_or, or_true]
  inv_mem' {a} ha := by
    have key : involute (↑a⁻¹ : CliffordAlgebra Q) * involute (a : CliffordAlgebra Q) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    rcases ha with ha | ha <;> rw [ha] at key
    · exact Or.inl (Units.mul_eq_one_iff_eq_inv.mp key)
    · rw [mul_neg, ← neg_mul] at key
      exact Or.inr (neg_eq_iff_eq_neg.mp (Units.mul_eq_one_iff_eq_inv.mp key))

open scoped Classical in
def signedUnits.twist : signedUnits Q →* MulAut Circle where
  toFun u := if involute ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
    ((u : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) then 1 else MulEquiv.inv Circle
  map_one' := by simp only [OneMemClass.coe_one, Units.val_one, map_one, ↓reduceIte]
  map_mul' a b := by
    have hne : ∀ u : (CliffordAlgebra Q)ˣ, -(u : CliffordAlgebra Q) ≠ u := fun u h =>
      Units.ne_zero u (by
        have h2 : (2 : ℝ) • (u : CliffordAlgebra Q) = 0 := by
          rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
        simp only [isUnit_iff_ne_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          IsUnit.smul_eq_zero, Units.ne_zero] at h2)
    have hinv : MulEquiv.inv Circle * MulEquiv.inv Circle = 1 := by
      ext
      simp only [MulAut.mul_apply, MulEquiv.inv_apply, inv_inv, MulAut.one_apply]
    have hab := hne ((a : (CliffordAlgebra Q)ˣ) * b)
    simp only [Units.val_mul] at hab
    rcases a.2 with ha | ha <;> rcases b.2 with hb | hb <;>
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul, ha, hb, mul_neg, neg_mul, neg_neg,
        hab, ↓reduceIte, hne, hinv, one_mul, mul_one]

def pinTwist : pinGroupOfUnitVectors Q →* MulAut Circle :=
  (signedUnits.twist Q).comp (Subgroup.inclusion ((Subgroup.closure_le _).mpr (by
    rintro u (rfl | ⟨v, hv, -⟩)
    · exact Or.inl (by simp only [Units.val_neg, Units.val_one, map_neg, map_one])
    · exact Or.inr (by rw [hv, involute_ι]))))

instance : TopologicalSpace (Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q) :=
  TopologicalSpace.induced (fun g => (g.left, g.right)) inferInstance

instance [FiniteDimensional ℝ V] :
    IsTopologicalGroup (Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q) := by
  classical
  let E : Set (pinGroupOfUnitVectors Q) :=
    {b | involute ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
      ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)}
  have hval : Continuous fun b : pinGroupOfUnitVectors Q =>
      ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
    Units.continuous_val.comp continuous_subtype_val
  have hinv : Continuous fun b : pinGroupOfUnitVectors Q =>
      involute ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
    (IsModuleTopology.continuous_of_linearMap (involute (Q := Q)).toLinearMap).comp hval
  have hcompl : Eᶜ = {b : pinGroupOfUnitVectors Q |
      involute ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) =
        -((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q)} := by
    ext b
    have hb : (b : (CliffordAlgebra Q)ˣ) ∈ signedUnits Q :=
      (Subgroup.closure_le _).mpr (by
        rintro u (rfl | ⟨v, hv, -⟩)
        · exact Or.inl (by rw [Units.val_neg, Units.val_one, map_neg, map_one])
        · exact Or.inr (by rw [hv, involute_ι])) b.2
    have hne : -((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) ≠
        ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) := fun h =>
      Units.ne_zero (b : (CliffordAlgebra Q)ˣ) (by
        have h2 : (2 : ℝ) • ((b : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) = 0 := by
          rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
        exact (smul_eq_zero.mp h2).resolve_left two_ne_zero)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, E]
    rcases hb with hb | hb <;> rw [hb]
    · exact ⟨fun h => absurd rfl h, fun h => absurd h.symm hne⟩
    · exact ⟨fun _ => rfl, fun _ h => hne h⟩
  have hE : IsClopen E :=
    ⟨isClosed_eq hinv hval, by
      rw [← isClosed_compl_iff, hcompl]; exact isClosed_eq hinv hval.neg⟩
  have htwist : Continuous fun p : pinGroupOfUnitVectors Q × Circle => pinTwist Q p.1 p.2 := by
    have heq : (fun p : pinGroupOfUnitVectors Q × Circle => pinTwist Q p.1 p.2) =
        fun p => if p.1 ∈ E then p.2 else p.2⁻¹ := by
      ext p
      simp only [pinTwist, MonoidHom.coe_comp, Function.comp_apply, signedUnits.twist,
        MonoidHom.coe_mk, OneHom.coe_mk, E, Set.mem_ofPred_eq]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd h1 h2
      · exact absurd h2 h1
      · rfl
    rw [heq]
    refine Continuous.if (fun p hp => ?_) continuous_snd continuous_snd.inv
    have hfr : frontier {x : pinGroupOfUnitVectors Q × Circle | x.1 ∈ E} = ∅ :=
      (hE.preimage continuous_fst).frontier_eq
    rw [hfr] at hp
    exact absurd hp (Set.notMem_empty p)
  have hlr : Continuous fun g : Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q =>
      (g.left, g.right) := continuous_induced_dom
  have hl := continuous_fst.comp hlr
  have hr := continuous_snd.comp hlr
  exact
    { continuous_mul := continuous_induced_rng.2 (by
        exact ((hl.comp continuous_fst).mul (htwist.comp
          ((hr.comp continuous_fst).prodMk (hl.comp continuous_snd)))).prodMk
          ((hr.comp continuous_fst).mul (hr.comp continuous_snd)))
      continuous_inv := continuous_induced_rng.2 (by
        exact (htwist.comp (hr.inv.prodMk hl.inv)).prodMk hr.inv) }

abbrev PinCTilde :=
  (Circle ⋊[pinTwist Q] pinGroupOfUnitVectors Q) ⧸ Subgroup.normalClosure
    {(⟨-1, ⟨-1, Subgroup.subset_closure (Or.inl rfl)⟩⟩ : Circle ⋊[pinTwist Q] _)}

end CliffordAlgebra

abbrev PinCTildePlus (n : ℕ) :=
  CliffordAlgebra.PinCTilde (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (1 : ℝ))

abbrev PinCTildeMinus (n : ℕ) :=
  CliffordAlgebra.PinCTilde (QuadraticMap.weightedSumSquares ℝ fun _ : Fin n => (-1 : ℝ))
