/-
The hypotheses of the invariance of torsions for a truncated ideal triangulation.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Collar
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Surface
import Canon.Lemmas.Hyperbolic.CuspModel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The cusp tori as a collared boundary

A space with a complete hyperbolic structure is a 3-manifold, being covered by the upper half
space.  The union of the cusp tori of an ideal triangulation is closed, not empty and has a
collar of height one; so, when the space without them has such a structure, it is a boundary as
in the invariance of torsions, along which the double is a closed 3-manifold.

## Main results

* `SpineCalculus.nonempty_chartedSpace_of_completeStructure`
* `SpineCalculus.Peripheral.nonempty_iUnion_cuspTorus`
* `SpineCalculus.Peripheral.exists_collar_iUnion_cuspTorus`
-/

noncomputable section

open Set Topology

namespace SpineCalculus

/-- A space with a complete hyperbolic structure is a 3-manifold. -/
theorem nonempty_chartedSpace_of_completeStructure {X : Type*} [TopologicalSpace X]
    (S : Hyperbolic.CompleteStructure X) :
    Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) := by
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hopen : IsOpen {p : ℂ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have he : IsOpenEmbedding fun p : Hyperbolic.UpperHalfSpace => L p.1 :=
    L.toHomeomorph.isOpenEmbedding.comp hopen.isOpenEmbedding_subtypeVal
  have : Nonempty Hyperbolic.UpperHalfSpace := ⟨⟨(0, 1), one_pos⟩⟩
  let _ := he.singletonChartedSpace
  exact ⟨S.proj_isCoveringMap.isLocalHomeomorph.chartedSpace
    (S.homeomorph.symm.surjective.comp Quotient.mk_surjective)⟩

namespace Peripheral

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The union of the cusp tori is not empty. -/
theorem nonempty_iUnion_cuspTorus [Nonempty M] (hI : ∀ t a, T.ideal t a) :
    (⋃ h, T.cuspTorus h).Nonempty := by
  obtain ⟨t, -, -⟩ := exists_tetMap_eq T (Classical.arbitrary M)
  let p : TuraevViro.truncatedTetrahedron (T.ideal t) := ⟨fun b => if b = 0 then 2 / 3 else 1 / 9,
    ⟨fun b => by beta_reduce; split_ifs <;> norm_num, by
      simp [Fin.sum_univ_four, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
        show (3 : Fin 4) ≠ 0 by decide]
      norm_num⟩, fun b _ => by beta_reduce; split_ifs <;> norm_num⟩
  exact ⟨_, mem_iUnion.2
    ⟨T.cuspAt t 0, mem_cuspTorus_iff.2 ⟨t, p, 0, hI t 0, rfl, by simp [p], rfl⟩⟩⟩

/-- The union of the cusp tori is closed and has a collar of height one. -/
theorem exists_collar_iUnion_cuspTorus (hI : ∀ t a, T.ideal t a) :
    IsClosed (⋃ h, T.cuspTorus h) ∧ ∃ c : ↥(⋃ h, T.cuspTorus h) × ↥(Ico (0 : ℝ) 1) → M,
      IsOpenEmbedding c ∧ ∀ b, c (b, ⟨0, by simp⟩) = b := by
  refine ⟨isClosed_iUnion_of_finite (Peripheral.isClosed_cuspTorus hI), ?_⟩
  have hscale : ∀ s : Ico (0 : ℝ) 1, (s : ℝ) / 6 ∈ Ico (0 : ℝ) (1 / 6) := fun s =>
    ⟨div_nonneg s.2.1 (by norm_num), div_lt_div_of_pos_right s.2.2 (by norm_num)⟩
  let e : Ico (0 : ℝ) 1 ≃ₜ Ico (0 : ℝ) (1 / 6) :=
    { toFun := fun s => ⟨s / 6, hscale s⟩
      invFun := fun s => ⟨s * 6, by have := s.2.1; have := s.2.2; constructor <;> linarith⟩
      left_inv := fun s => Subtype.ext (by ring)
      right_inv := fun s => Subtype.ext (by ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let g : ↥(⋃ h, T.cuspTorus h) × Ico (0 : ℝ) 1 ≃ₜ T.truncationSurface × Ico (0 : ℝ) (1 / 6) :=
    (Homeomorph.setCongr (Peripheral.iUnion_cuspTorus hI)).prodCongr e
  refine ⟨collar hI ∘ g, (isOpenEmbedding_collar hI).comp g.isOpenEmbedding, fun b => ?_⟩
  have h0 : g (b, ⟨0, by simp⟩) =
      (Homeomorph.setCongr (Peripheral.iUnion_cuspTorus hI) b, ⟨0, by norm_num⟩) :=
    Prod.ext rfl (Subtype.ext (show (0 : ℝ) / 6 = 0 by norm_num))
  rw [Function.comp_apply, h0, collar_zero]
  rfl

end Peripheral

end SpineCalculus

end
