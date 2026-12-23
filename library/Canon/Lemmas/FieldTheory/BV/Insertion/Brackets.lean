/-
Polydifferential operators as insertions, above all the brackets of a local L∞ algebra.
-/
import Canon.Lemmas.FieldTheory.BV.BracketCalculus
import Canon.Lemmas.FieldTheory.BV.Insertion.Coderivation

/-!
# The brackets as insertions

A symmetric polydifferential operator on the fields is an insertion whose value at a point has
support in that point.  So is a bracket, with the degree one, and the Chevalley–Eilenberg
differential is the coderivation of the brackets.

## Main results

* `BVTheory.IsPolyDifferentialOperator.isInsertion`
* `BVTheory.LInfinityTheory.isInsertion_bracket`
* `BVTheory.LInfinityTheory.ceDifferential_eq_coderivation`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M]

namespace IsPolyDifferentialOperator

variable {E : FieldBundle n M} {k : ℕ} {B : MultiOp E k} (hB : IsPolyDifferentialOperator B)
include hB

/-- **Symmetric polydifferential operators on the fields are insertions.** -/
theorem isInsertion {e : ℤ} (hproj : ∀ s, IsSmoothKernel s → B (E.projectKernel s) = B s)
    (hdeg : ∀ s : Kernel E k, IsSmoothKernel s → ∀ x a,
      (∀ y α, E.wordDegree α + e = E.degree a → s y α = 0) → B s x a = 0)
    (hval : ∀ s, IsSmoothKernel s → E.projectField (B s) = B s)
    (hsymm : ∀ (π : Equiv.Perm (Fin k)) s, IsSmoothKernel s → B (reindex π s) = B s) :
    IsInsertion e B where
  isDistribution z c := (hB.evalFunctional_spec hproj hdeg z c).1
  isCompact_distSupport z c := (hB.evalFunctional_spec hproj hdeg z c).2.1
  isOfDegree z c := (hB.evalFunctional_spec hproj hdeg z c).2.2
  projectField_apply := hval
  apply_reindex := hsymm
  contMDiff_apply m j i Φ hΦ q₀ := by
    obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB (q₀.2 i)
    have := boundaryless_powModel n k
    have hdiag : ContMDiff ((𝓡 m).prod (powModel n j)) (powModel n k) ∞
        fun q : EuclideanSpace ℝ (Fin m) × (Fin j → M) => fun _ : Fin k => q.2 i :=
      contMDiff_pow_iff.2 fun _ => (contMDiff_pow_apply _).comp contMDiff_snd
    have hi : Continuous fun q : EuclideanSpace ℝ (Fin m) × (Fin j → M) => q.2 i :=
      (continuous_apply i).comp continuous_snd
    refine ((hD.contMDiff_apply_family
      (Φ := fun p : EuclideanSpace ℝ (Fin m) × (Fin j → M) => Φ p.1 p.2) hΦ).comp
      (contMDiff_id.prodMk hdiag) q₀).congr_of_eventuallyEq ?_
    filter_upwards [hi.continuousAt.eventually hBD] with q hq
    exact hq _ (hΦ.comp (contMDiff_const.prodMk contMDiff_id))

/-- The value of a polydifferential operator at a point has support in that point. -/
theorem exists_compact {U : Set M} :
    ∃ C ⊆ U, IsCompact C ∧ ∀ z c, distSupport (evalFunctional B z c) ⊆
      univ.pi fun _ => insert z C := by
  refine ⟨∅, empty_subset U, isCompact_empty, fun z c x hx => ?_⟩
  by_contra hxz
  obtain ⟨D, ⟨r, hD⟩, hBD⟩ := hB z
  replace hBD := hBD.self_of_nhds
  have := boundaryless_powModel n k
  refine notMem_distSupport (W := {fun _ : Fin k => z}ᶜ) isClosed_singleton.isOpen_compl
    (fun h => hxz fun i _ => by simp [show x = fun _ => z from h]) (fun w hw hws => ?_) hx
  rw [evalFunctional, onSmooth_apply _ hw.1, hBD _ hw.1]
  have h0 : w =ᶠ[𝓝 fun _ : Fin k => z] 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hws h rfl
  refine (congrFun (hD.apply_congr_nhds hw.1 isSmoothKernel_zero h0) c).trans ?_
  have h := hD.map_smul 0 w hw.1
  rw [zero_smul, zero_smul] at h
  rw [h]
  rfl

end IsPolyDifferentialOperator

namespace LInfinityTheory

variable [MeasurableSpace M] (T : LInfinityTheory n M)

/-- **The brackets are insertions of degree one.** -/
theorem isInsertion_bracket (k : ℕ) : IsInsertion 1 (T.bracket k) :=
  (T.isPolyDifferentialOperator k).isInsertion (T.bracket_projectKernel k) (T.bracket_eq_zero k)
    (T.projectField_bracket k) (T.bracket_reindex k)

/-- The value of a bracket at a point has support in that point. -/
theorem exists_compact_bracket {U : Set M} (k : ℕ) :
    ∃ C ⊆ U, IsCompact C ∧ ∀ z c, distSupport (evalFunctional (T.bracket k) z c) ⊆
      univ.pi fun _ => insert z C :=
  (T.isPolyDifferentialOperator k).exists_compact

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- **The Chevalley–Eilenberg differential is the coderivation of the brackets.** -/
theorem ceDifferential_eq_coderivation (O : Jet T.bundle) :
    T.ceDifferential O = coderivation 1 T.bracket O := by
  funext m w
  simp only [LInfinityTheory.ceDifferential, coderivation, coderivationArray, degreeTwist_one]

end LInfinityTheory

end BVTheory
