/-
The Euler characteristic of the hat homology of a bigraded complex over F[U,V]/(UV).
-/
import Canon.Algebra.GradedEulerChar
import Canon.BorderedKnot.UVComplex
import Canon.Lemmas.Homology.EulerPoincare
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# The Euler characteristic of the hat homology

Setting `U` and `V` to zero turns a bigraded complex over `F[U, V] / (U V)` into a bigraded
complex of vector spaces on the same basis, so the Euler characteristic of its homology is the
signed count of the basis.

## Main results

* `BorderedKnot.BigradedUVComplex.IsComplex.hatDifferential_comp_self`,
  `BorderedKnot.BigradedUVComplex.IsComplex.hatDifferential_mem_hatPiece`: the hat complex.
* `BorderedKnot.BigradedUVComplex.IsComplex.gradedEulerChar_hatHomology`: the signed count.
-/

namespace BorderedKnot

namespace BigradedUVComplex

open AddMonoidAlgebra

set_option maxSynthPendingDepth 3

variable {C : BigradedUVComplex}

/-- Setting `U` and `V` to zero commutes with the differential. -/
theorem hatDifferential_mapRange (v : C.Gen →₀ UVRing) :
    C.hatDifferential (v.mapRange UVRing.augmentation (map_zero _)) =
      (C.differential v).mapRange UVRing.augmentation (map_zero _) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [Finsupp.mapRange_add (map_add _), map_add, map_add, Finsupp.mapRange_add (map_add _),
      ha, hb]
  | single g r =>
    have h : Finsupp.single g r = r • Finsupp.single g (1 : UVRing) := by simp
    rw [Finsupp.mapRange_single, h, map_smul, hatDifferential, Finsupp.linearCombination_single]
    ext y
    simp [map_mul]

/-- Setting `U` and `V` to zero sends the elements of a bidegree to those of the same
bidegree. -/
theorem mapRange_mem_hatPiece {d : ℤ} {s : ℚ} {v : C.Gen →₀ UVRing} (hv : v ∈ C.piece d s) :
    v.mapRange UVRing.augmentation (map_zero _) ∈ C.hatPiece d s := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, a, b, hd, hs, rfl⟩ := hv
    rw [Finsupp.mapRange_single]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rcases Nat.eq_zero_or_pos b with rfl | hb
      · refine Finsupp.single_mem_supported _ _ ⟨?_, ?_⟩
        · simpa using hd
        · simpa using hs
      · simp [UVRing.augmentation, UVRing.V, map_pow, zero_pow hb.ne']
    · simp [UVRing.augmentation, UVRing.U, map_mul, map_pow, zero_pow ha.ne']
  | zero => simp
  | add a b _ _ ha hb =>
    rw [Finsupp.mapRange_add (map_add _)]
    exact add_mem ha hb
  | smul r a _ ha =>
    rcases (by decide +revert : r = 0 ∨ r = 1) with rfl | rfl
    · rw [zero_smul, Finsupp.mapRange_zero]
      exact zero_mem _
    · rwa [one_smul]

/-- The differential of the hat complex squares to zero. -/
theorem IsComplex.hatDifferential_comp_self (hC : C.IsComplex) (v : C.Gen →₀ ZMod 2) :
    C.hatDifferential (C.hatDifferential v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single g r =>
    rw [hatDifferential, Finsupp.linearCombination_single, map_smul, ← hatDifferential,
      hatDifferential_mapRange, ← LinearMap.comp_apply, hC.1]
    simp

/-- The differential of the hat complex has bidegree `(-1, 0)`. -/
theorem IsComplex.hatDifferential_mem_hatPiece (hC : C.IsComplex) {d : ℤ} {s : ℚ}
    {v : C.Gen →₀ ZMod 2} (hv : v ∈ C.hatPiece d s) :
    C.hatDifferential v ∈ C.hatPiece (d - 1) s := by
  classical
  rw [hatPiece, Finsupp.mem_supported] at hv
  rw [← Finsupp.sum_single v, Finsupp.sum, map_sum]
  refine sum_mem fun g hg => ?_
  obtain ⟨rfl, rfl⟩ := hv hg
  rw [hatDifferential, Finsupp.linearCombination_single]
  exact Submodule.smul_mem _ _ (mapRange_mem_hatPiece (hC.2 _ _ _
    (Submodule.subset_span ⟨g, 0, 0, by simp, by simp, by simp⟩)))

/-- The dimension of a bidegree of the hat complex. -/
theorem finrank_hatPiece (d : ℤ) (s : ℚ) :
    Module.finrank (ZMod 2) (C.hatPiece d s) =
      Nat.card {g : C.Gen // C.maslov g = d ∧ C.alexander g = s} := by
  classical
  rw [hatPiece, (Finsupp.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    Nat.card_eq_fintype_card]
  rfl

/-- **The Euler characteristic of the hat homology is the signed count of the basis.** -/
theorem IsComplex.gradedEulerChar_hatHomology (hC : C.IsComplex) :
    Module.gradedEulerChar (ZMod 2) (fun (d : ℤ) (s : ℚ) => C.hatHomology d s) =
      ∑ g, single (C.alexander g) ((C.maslov g).negOnePow : ℤ) := by
  classical
  set P : ℤ → ℚ → Submodule (ZMod 2) (C.Gen →₀ ZMod 2) := fun i s => C.hatPiece (-i) s with hP
  have hrank : ∀ p : ℤ × ℚ, Module.finrank (ZMod 2) (P p.1 p.2) =
      Nat.card {g : C.Gen // (-C.maslov g, C.alexander g) = p} := fun p => by
    rw [hP, finrank_hatPiece]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun g => by
      rw [Prod.ext_iff]; exact and_congr_left fun _ => neg_eq_iff_eq_neg.symm)
  have hfin : (Function.support fun p : ℤ × ℚ =>
      Module.finrank (ZMod 2) (P p.1 p.2)).Finite := by
    refine (Set.finite_range fun g : C.Gen => (-C.maslov g, C.alexander g)).subset fun p hp => ?_
    by_contra hne
    have : IsEmpty {g : C.Gen // (-C.maslov g, C.alexander g) = p} :=
      ⟨fun g => hne ⟨g.1, g.2⟩⟩
    exact hp ((hrank p).trans Nat.card_of_isEmpty)
  have key := EulerPoincare.finsum_negOnePow_finrank_subquotient C.hatDifferential P
    (fun i s v _ => hC.hatDifferential_comp_self v)
    (fun i s v hv => by
      change C.hatDifferential v ∈ C.hatPiece (-(i + 1)) s
      rw [neg_add, ← sub_eq_add_neg]
      exact hC.hatDifferential_mem_hatPiece hv)
    hfin (fun s => (single s (1 : ℤ) : AddMonoidAlgebra ℤ ℚ))
  let sh : ℤ × ℚ ≃ ℤ × ℚ :=
    { toFun := fun p => (-p.1, p.2)
      invFun := fun p => (-p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  rw [Module.gradedEulerChar, ← finsum_comp_equiv sh]
  refine (finsum_congr fun p => ?_).trans (key.trans ?_)
  · have hshift : P (p.1 - 1) p.2 = C.hatPiece (-p.1 + 1) p.2 := by
      change C.hatPiece (-(p.1 - 1)) p.2 = _
      rw [neg_sub, sub_eq_neg_add]
    rw [smul_single, smul_eq_mul, mul_one, hshift]
    simp [sh, Int.negOnePow_neg]
    rfl
  · refine Eq.trans (finsum_congr fun p => ?_) ((EulerPoincare.finsum_card_fiber_smul
      (fun g : C.Gen => (-C.maslov g, C.alexander g))
      (fun p : ℤ × ℚ => (p.1.negOnePow : ℤ) • (single p.2 (1 : ℤ) : AddMonoidAlgebra ℤ ℚ))).trans
        (Finset.sum_congr rfl fun g _ => ?_))
    · rw [hrank, mul_smul, Nat.cast_smul_eq_nsmul, smul_comm]
    · simp [Int.negOnePow_neg]

end BigradedUVComplex

end BorderedKnot
