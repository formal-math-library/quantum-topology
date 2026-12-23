/-
Operators on fields that commute with dilations.
-/
import Canon.Lemmas.FieldTheory.BV.Dilation.Basic
import Canon.Lemmas.FieldTheory.BV.Insertion.Brackets
import Canon.Lemmas.FieldTheory.BV.Quantum.Laplacian.Leibniz

/-!
# Dilation-invariant theories

The coderivation of operators that commute with the pull-back of fields along dilations commutes
with dilations of observables.  So does the differential of the observables of a theory whose
brackets commute with the pull-back.

## Main results

* `BVTheory.coderivation_dilateJet`: coderivations that commute with dilations.
* `BVTheory.LInfinityTheory.ceDifferential_dilateJet`: the differential.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k l : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {w : Fin E.size → ℕ} {e : ℤ}

/-- The operator commutes with the pull-back of fields along dilations. -/
def IsDilationInvariant (w : Fin E.size → ℕ) (B : MultiOp E k) : Prop :=
  ∀ (t : ℝ) (s : Kernel E k), IsSmoothKernel s → ∀ y a,
    B (dilateKernel w t s) y a = t ^ w a * B s (t • y) a

/-- An operator that commutes with dilations does so in the first places of an array. -/
theorem IsDilationInvariant.applyFirst_dilateKernel {B : MultiOp E k} (h : IsDilationInvariant w B)
    (hB : IsInsertion e B) (t : ℝ) {s : Kernel E (k + l)} (hs : IsSmoothKernel s) :
    applyFirst B (dilateKernel w t s) = dilateKernel w t (applyFirst B s) := by
  funext y γ
  set y' : Fin l → EuclideanSpace ℝ (Fin n) := y ∘ Fin.natAdd 1
  set γ' : Fin l → Fin E.size := γ ∘ Fin.natAdd 1
  have ht : IsSmoothKernel (fun z α => s (Fin.append z (t • y')) (Fin.append α γ') : Kernel E k) :=
    contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hs _).comp
      (contMDiff_append.comp (contMDiff_id.prodMk contMDiff_const))
  have e1 : (fun x α => dilateKernel w t s (Fin.append x y') (Fin.append α γ') : Kernel E k) =
      t ^ (∑ j, w (γ' j)) • dilateKernel w t fun z α =>
        s (Fin.append z (t • y')) (Fin.append α γ') := by
    funext x α
    rw [dilateKernel_append]
    exact mul_left_comm _ _ _
  show B (fun x α => dilateKernel w t s (Fin.append x y') (Fin.append α γ')) _ _ = _
  rw [e1, hB.map_smul _ (ht.dilateKernel w t)]
  show _ * B _ _ _ = t ^ (∑ j, w (γ j)) * B _ _ _
  rw [h t _ ht, Fin.sum_univ_add, Fin.sum_univ_one, pow_add, mul_left_comm, ← mul_assoc]
  rfl

/-- A linear vector field commutes with dilations when the operator does. -/
theorem isDilationInvariant_linearInsertion {A : FieldOp E}
    (hA : ∀ (t : ℝ) (u : EuclideanSpace ℝ (Fin n) → Fin E.size → ℝ), ContDiff ℝ ∞ u → ∀ y a,
      A (fun z c => t ^ w c * u (t • z) c) y a = t ^ w a * A u (t • y) a) (k : ℕ) :
    IsDilationInvariant w (linearInsertion A k) := by
  intro t s hs y a
  rcases k with _ | _ | k
  · exact (mul_zero _).symm
  · refine Eq.trans (congrFun (congrFun (congrArg A (funext fun z => funext fun c => ?_)) y) a)
      (hA t _ (contMDiff_iff_contDiff.1 hs.contMDiff_const_slot) y a)
    show t ^ (∑ _j : Fin 1, w c) * _ = _
    rw [Fin.sum_univ_one]
    rfl
  · exact (mul_zero _).symm

theorem dilateKernel_degreeTwist (t : ℝ) (d : ℤ) (s : Kernel E k) :
    dilateKernel w t (degreeTwist d s) = degreeTwist d (dilateKernel w t s) :=
  funext fun _ => funext fun _ => mul_left_comm _ _ _

/-- **The coderivation of operators that commute with dilations commutes with them.** -/
theorem coderivation_dilateJet {P : (k : ℕ) → MultiOp E k} (hP : ∀ k, IsInsertion e (P k))
    (hw : ∀ k, IsDilationInvariant w (P k)) (t : ℝ) (O : Jet E) :
    coderivation e P (dilateJet w t O) = dilateJet w t (coderivation e P O) := by
  funext m s
  by_cases hs : IsSmoothKernel s
  · rw [coderivation_apply _ _ hs, dilateJet_apply _ _ hs, coderivation_apply _ _
      (hs.dilateKernel w t)]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun π _ => ?_
    have hp := Finset.mem_antidiagonal.mp p.2
    have h := ((hs.degreeTwist e).castKernel hp.symm).reindex π
    rw [coderivationArray, dilateJet_apply _ _ ((hP _).isSmoothKernel_applyFirst h),
      ← (hw _).applyFirst_dilateKernel (hP _) t h, dilateKernel_reindex, dilateKernel_castKernel,
      dilateKernel_degreeTwist, coderivationArray]
  · simp [coderivation, dilateJet, onSmooth_of_not _ hs]

/-- **The differential of observables commutes with dilations** when the brackets do. -/
theorem LInfinityTheory.ceDifferential_dilateJet
    (T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))) {w : Fin T.bundle.size → ℕ}
    (hw : ∀ k, IsDilationInvariant w (T.bracket k)) (t : ℝ) (O : Jet T.bundle) :
    T.ceDifferential (dilateJet w t O) = dilateJet w t (T.ceDifferential O) := by
  rw [T.ceDifferential_eq_coderivation, T.ceDifferential_eq_coderivation,
    coderivation_dilateJet T.isInsertion_bracket hw]

end BVTheory
