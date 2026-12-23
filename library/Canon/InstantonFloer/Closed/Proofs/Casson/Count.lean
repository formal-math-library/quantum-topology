/-
The Euler characteristic of the instanton complex as a count of critical points.
-/
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Canon.Lemmas.GaugeAnalysis.InstantonClosed.GradedHomology

/-!
# The Euler characteristic as a count

A complex of free abelian groups of finite rank, graded modulo eight, has homology of finite rank,
whose signed ranks add up to the signed number of the generators.  So the Euler characteristic of
instanton homology in Floer's degrees is the number of the irreducible classes, each counted with
the parity of one more than its grading.

## Main results

* `FarTopology.InstantonClosed.sum_neg_one_pow_finrank_degreeHomology`: the algebra.
* `FarTopology.InstantonClosed.sum_neg_one_pow_finrank_gradedHomology`: for instanton homology.
* `FarTopology.InstantonClosed.sum_neg_one_pow_finrank_eq_of_equiv`: isomorphic groups give one sum.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- Signs of residues modulo eight are multiplicative. -/
theorem neg_one_pow_val_add (i j : ZMod 8) :
    (-1 : ℤ) ^ (i + j).val = (-1) ^ i.val * (-1) ^ j.val := by
  revert i j
  decide

/-- A product of two signs twisted by the parity of an index gives the sign of the degree after
the index. -/
theorem neg_one_pow_val_succ_eq {n : ℤ} {a b : ℝ} {σ τ : ℤ} (hn : 0 < (-1 : ℝ) ^ n * (a * b))
    (ha : (SignType.sign a : ℤ) = -σ) (hb : (SignType.sign b : ℤ) = τ) :
    (-1 : ℤ) ^ ((n : ZMod 8).val + 1) = σ * τ := by
  have hpar : (-1 : ℝ) ^ n = ((-1 : ℤ) ^ (n : ZMod 8).val : ℤ) := by
    conv_lhs => rw [show n = ((n : ZMod 8).val : ℤ) + 2 * (4 * (n / 8)) by
      rw [ZMod.val_intCast]; omega, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast]
    simp
  have h := sign_pos hn
  rw [sign_mul, sign_mul, hpar] at h
  rw [← hb, show σ = -(SignType.sign a : ℤ) by omega, pow_succ]
  rcases neg_one_pow_eq_or ℤ (n : ZMod 8).val with e | e <;> rw [e] at h ⊢ <;>
    revert h <;> generalize SignType.sign a = x <;> generalize SignType.sign b = y <;>
    revert x y <;> simp <;> decide

section Algebra

variable {C : Type*} [AddCommGroup C] {D : C →ₗ[ℤ] C} {deg : ZMod 8 → Submodule ℤ C}

/-- The homology in a degree is of finite rank: that of the cycles less that of the boundaries. -/
theorem finite_finrank_degreeHomology (j : ZMod 8) [Module.Finite ℤ (deg j)]
    (hD : (deg (j + 1)).map D ≤ deg j ⊓ LinearMap.ker D) :
    Module.Finite ℤ (degreeHomology D deg j) ∧
      finrank ℤ (degreeHomology D deg j) + finrank ℤ ((deg (j + 1)).map D) =
        finrank ℤ (deg j ⊓ LinearMap.ker D : Submodule ℤ C) := by
  set Z : Submodule ℤ C := deg j ⊓ LinearMap.ker D
  have : Module.Finite ℤ Z :=
    Module.Finite.of_injective (Submodule.inclusion (inf_le_left : Z ≤ deg j))
      (Submodule.inclusion_injective _)
  let q : Z →+ degreeHomology D deg j := QuotientAddGroup.mk' _
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective _
  have hker : LinearMap.ker q.toIntLinearMap = ((deg (j + 1)).map D).comap Z.subtype := by
    ext x
    exact QuotientAddGroup.eq_zero_iff x
  refine ⟨Module.Finite.of_surjective q.toIntLinearMap hq, ?_⟩
  rw [← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hD), ← hker,
    ← (q.toIntLinearMap.quotKerEquivOfSurjective hq).finrank_eq,
    Submodule.finrank_quotient_add_finrank]

/-- The chains of a degree have the rank of their cycles and of their boundaries. -/
theorem finrank_cycles_add_boundaries (j : ZMod 8) [Module.Finite ℤ (deg j)] :
    finrank ℤ (deg j ⊓ LinearMap.ker D : Submodule ℤ C) + finrank ℤ ((deg j).map D) =
      finrank ℤ (deg j) := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.ker (D.domRestrict (deg j)))
  rw [(LinearMap.quotKerEquivRange (D.domRestrict (deg j))).finrank_eq,
    LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  rw [← h, add_comm, ← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe
    (inf_le_left : deg j ⊓ LinearMap.ker D ≤ deg j)), Submodule.comap_inf,
    Submodule.comap_subtype_self, top_inf_eq]

/-- **The signed ranks of the homology are those of the chains.** -/
theorem sum_neg_one_pow_finrank_degreeHomology [∀ j, Module.Finite ℤ (deg j)]
    (hdeg : ∀ j, (deg (j + 1)).map D ≤ deg j) (hsq : D ∘ₗ D = 0) :
    (∀ j, Module.Finite ℤ (degreeHomology D deg j)) ∧
      ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (degreeHomology D deg j) : ℤ) =
        ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (deg j) : ℤ) := by
  have hle : ∀ j, (deg (j + 1)).map D ≤ deg j ⊓ LinearMap.ker D := fun j =>
    le_inf (hdeg j) (Submodule.map_le_iff_le_comap.2 fun x _ => LinearMap.congr_fun hsq x)
  refine ⟨fun j => (finite_finrank_degreeHomology j (hle j)).1, ?_⟩
  have hH : ∀ j, (finrank ℤ (degreeHomology D deg j) : ℤ) = finrank ℤ (deg j) -
      finrank ℤ ((deg j).map D) - finrank ℤ ((deg (j + 1)).map D) := fun j => by
    have h1 := (finite_finrank_degreeHomology j (hle j)).2
    have h2 := finrank_cycles_add_boundaries (D := D) (deg := deg) j
    omega
  have hshift : ∑ j : ZMod 8, (-1 : ℤ) ^ j.val * (finrank ℤ ((deg (j + 1)).map D) : ℤ) =
      -∑ j : ZMod 8, (-1 : ℤ) ^ j.val * (finrank ℤ ((deg j).map D) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun j => ?_
    rw [Equiv.coe_addRight, neg_one_pow_val_add, show (1 : ZMod 8).val = 1 from rfl]
    ring
  simp only [hH, mul_sub, Finset.sum_sub_distrib, hshift]
  abel

/-- The signed ranks of the graded chains count the generators with their signs. -/
theorem sum_neg_one_pow_finrank_gradedPart {α : Type*} [Fintype α] (dg : α → ZMod 8) :
    ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedPart dg j) : ℤ) =
      ∑ a, (-1) ^ (dg a).val := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ dg fun a => (-1 : ℤ) ^ (dg a).val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(Finsupp.supportedEquivFinsupp {a | dg a = j}).finrank_eq, finrank_finsupp_self,
    Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2],
    Finset.sum_const, nsmul_eq_mul, mul_comm, ← Fintype.card_subtype]
  rfl

end Algebra

section Complex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] {P : PerturbationFamily e} {π : P.Element}
  (d : OrientationData P π)

/-- **The Euler characteristic is a count**: the groups in Floer's degrees have finite rank and
their signed ranks count the classes, each with the parity of one more than its grading. -/
theorem sum_neg_one_pow_finrank_gradedHomology [Fintype (IrreducibleCriticalClass P π)]
    {dg : IrreducibleCriticalClass P π → ZMod 8} (hdg : ∀ a, HasDegree a (dg a))
    (hd : ∀ j, (degreePart d (j + 1)).map (differential d) ≤ degreePart d j)
    (hsq : differential d ∘ₗ differential d = 0) :
    (∀ j, Module.Finite ℤ (gradedHomology d (j + 3))) ∧
      ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d (j + 3)) : ℤ) =
        ∑ a, (-1) ^ ((dg a).val + 1) := by
  obtain ⟨dg', hdg', heq⟩ := exists_degreePart_eq fun a => ⟨dg a, hdg a⟩
  obtain rfl : dg' = dg := funext fun a => by
    obtain ⟨B, hB, hg⟩ := (hdg a).1
    exact ((hdg' a).2 B hB _ hg).symm
  unfold gradedHomology
  rw [heq d] at hd ⊢
  obtain ⟨hfin, hsum⟩ := sum_neg_one_pow_finrank_degreeHomology hd hsq
  refine ⟨fun j => hfin (j + 3), ?_⟩
  rw [show (∑ a, (-1 : ℤ) ^ ((dg' a).val + 1)) = -∑ a, (-1 : ℤ) ^ (dg' a).val by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [pow_succ, mul_neg_one],
    ← sum_neg_one_pow_finrank_gradedPart, ← hsum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Equiv.addRight 3) _ _ fun j => ?_
  rw [Equiv.coe_addRight, neg_one_pow_val_add, show (3 : ZMod 8).val = 3 from rfl]
  ring

variable {e' : OrientedFrame o} {P' : PerturbationFamily e'} {π' : P'.Element}
  (d' : OrientationData P' π')

/-- **One model is enough**: data with isomorphic groups in all degrees have groups of finite rank
with the same signed sum of ranks. -/
theorem sum_neg_one_pow_finrank_eq_of_equiv
    (h : ∀ j, Nonempty (gradedHomology d j ≃+ gradedHomology d' j))
    (hfin : ∀ j, Module.Finite ℤ (gradedHomology d (j + 3))) :
    (∀ j, Module.Finite ℤ (gradedHomology d' (j + 3))) ∧
      ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d' (j + 3)) : ℤ) =
        ∑ j : ZMod 8, (-1) ^ j.val * (finrank ℤ (gradedHomology d (j + 3)) : ℤ) := by
  let φ : ∀ j, gradedHomology d j ≃ₗ[ℤ] gradedHomology d' j := fun j =>
    (h j).some.toIntLinearEquiv
  exact ⟨fun j => have := hfin j; Module.Finite.equiv (φ (j + 3)),
    Finset.sum_congr rfl fun j _ => by rw [(φ (j + 3)).finrank_eq]⟩

end Complex

end FarTopology.InstantonClosed

end
