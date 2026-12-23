/-
Irrational classes of decorated surfaces in the two parts of the library.
-/
import Canon.Bridge.Proofs.BHMV.RealCohomology
import Canon.Bridge.Proofs.CGP.State.Surface
import Canon.CGP.IrrationalClass
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Other.Proofs.TQFT.NonSemisimple.IrrationalClass

/-!
# Irrational classes in the two parts of the library

The values of a class of degree one on the integral homology classes are the values of a cocycle
on cycles in both parts of the library, and the cycles and the boundaries correspond.  So a decorated surface
has an irrational class in one library exactly when its image has one in the other.

## Main results

* `AlgebraicTopology.relativeCohomology.exists_homologyValue_iff`: the two sets of values on
  non-zero classes agree.
* `CGP.DecoratedSurface.isIrrational_toOther_iff`: irrationality is the same.
-/

open AlgebraicTopology CategoryTheory Set

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {S : Set X}

/-- A chain of degree one is a cycle in both parts of the library. -/
private theorem mem_singularCycles_iff (z : singularChain X 1) :
    otherChainEquiv X 1 z ∈ Canon.singularCycles X 0 ↔ singularChainBoundary X 1 z = 0 := by
  show Canon.singularBoundary X 0 (otherChainEquiv X 1 z) = 0 ↔ _
  rw [← otherChainEquiv_boundary, EmbeddingLike.map_eq_zero_iff]

/-- The classes of a cycle vanish together in the two parts of the library. -/
private theorem cycleClass_eq_zero_iff_other (z : singularChain X 1)
    (hz : singularChainBoundary X 1 z = 0) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 ((singularChainLinearEquivFinsupp ℤ X 1).symm z)
        = 0 ↔
      Canon.cycleClass X 0 ⟨otherChainEquiv X 1 z, (mem_singularCycles_iff z).2 hz⟩ = 0 := by
  have h := cycleClass_symm_eq_iff z 0 hz (map_zero _)
  rw [map_zero, cycleClass_zero, sub_zero] at h
  rw [h, Canon.cycleClass_eq_zero_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨otherChainEquiv X 2 a, by rw [← otherChainEquiv_boundary, ha]⟩
  · rintro ⟨w, hw⟩
    refine ⟨(otherChainEquiv X 2).symm w, ?_⟩
    rw [← otherChainEquiv_symm_boundary, hw, AddEquiv.symm_apply_apply]

/-- The two values of a class on the class of a cycle agree. -/
private theorem value_cycleClass (c : relativeCohomology ℤ X A S 1) (z : singularChain X 1)
    (hz : singularChainBoundary X 1 z = 0) :
    Canon.RelativeCohomologyOne.toHomologyHom (relativeCohomology.equivOther S c)
        (Canon.cycleClass X 0 ⟨otherChainEquiv X 1 z, (mem_singularCycles_iff z).2 hz⟩) =
      singularCohomologyB.kronecker ℤ X A 1 (relativeCohomology.forget ℤ X A S 1 c)
        (cycleClass ℤ (singularChainComplexB ℤ X) 1
          ((singularChainLinearEquivFinsupp ℤ X 1).symm z)) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [relativeCohomology.equivOther_mk, Canon.RelativeCohomologyOne.toHomologyHom_cycleClass]
  refine Eq.trans ?_ (kronecker_mk_cycleClass_symm
    (Submodule.inclusion (inf_le_right : relativeCocycles ℤ X A S 1 ≤ _) φ) z hz).symm
  exact evalChain_otherCochain φ.1 z

/-- **The values of a class on non-zero homology classes** are the same in the two parts of the library. -/
theorem relativeCohomology.exists_homologyValue_iff (c : relativeCohomology ℤ X A S 1) (v : A) :
    (∃ x : Canon.singularHomology 1 X, x ≠ 0 ∧
        Canon.RelativeCohomologyOne.toHomologyHom (relativeCohomology.equivOther S c) x = v) ↔
      ∃ x, x ≠ 0 ∧
        singularCohomologyB.kronecker ℤ X A 1 (relativeCohomology.forget ℤ X A S 1 c) x = v := by
  constructor
  · rintro ⟨x, hx, hv⟩
    obtain ⟨⟨z', hz'⟩, rfl⟩ := Canon.cycleClass_surjective x
    obtain ⟨z, rfl⟩ := (otherChainEquiv X 1).surjective z'
    have hz := (mem_singularCycles_iff z).1 hz'
    exact ⟨_, fun h => hx ((cycleClass_eq_zero_iff_other z hz).1 h),
      (value_cycleClass c z hz).symm.trans hv⟩
  · rintro ⟨x, hx, hv⟩
    obtain ⟨w, hw, rfl⟩ := exists_cycleClass ℤ 1 x
    obtain ⟨z, rfl⟩ := (singularChainLinearEquivFinsupp ℤ X 1).symm.surjective w
    have hz : singularChainBoundary X 1 z = 0 := by
      have h := LinearMap.congr_fun
        (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) 0)
        ((singularChainLinearEquivFinsupp ℤ X 1).symm z)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h
      rw [h]
      erw [(isCycle_succ_iff ℤ 0 _).1 hw]
      exact map_zero _
    exact ⟨_, fun h => hx ((cycleClass_eq_zero_iff_other z hz).2 h),
      (value_cycleClass c z hz).trans hv⟩

end AlgebraicTopology

namespace CGP.DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

/-- The identity of the two complements, backwards. -/
private def markComplInv : C(↥(MarkedPoint.pt '' S.marks)ᶜ, S.toOther.Punctured) :=
  ⟨fun v => ⟨v.1, fun h => v.2 (S.range_mark_pt.le h)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The map on homology of the identity of the two complements is bijective. -/
theorem bijective_singularHomologyMap_markCompl :
    Function.Bijective (Canon.singularHomologyMap 1 S.markCompl) := by
  refine Function.bijective_iff_has_inverse.2
    ⟨Canon.singularHomologyMap 1 S.markComplInv, fun x => ?_, fun x => ?_⟩
  · rw [← Canon.singularHomologyMap_comp,
      show S.markComplInv.comp S.markCompl = ContinuousMap.id _ from rfl,
      Canon.singularHomologyMap_id]
  · rw [← Canon.singularHomologyMap_comp,
      show S.markCompl.comp S.markComplInv = ContinuousMap.id _ from rfl,
      Canon.singularHomologyMap_id]

/-- **A class is irrational in one library exactly when it is in the other.** -/
theorem isIrrational_toOther_iff : S.toOther.IsIrrational ↔ S.IsIrrational := by
  have hval : ∀ x : Canon.singularHomology 1 S.toOther.Punctured,
      Canon.RelativeCohomologyOne.toHomologyHom S.toOther.omega x =
        -Canon.RelativeCohomologyOne.toHomologyHom
          (relativeCohomology.equivOther _ S.cohomologyClass)
          (Canon.singularHomologyMap 1 S.markCompl x) := fun x => by
    rw [map_neg, AddMonoidHom.neg_apply, Canon.RelativeCohomologyOne.toHomologyHom_map]
  have hneg : ∀ (t : ℚ) (a : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      -a = QuotientAddGroup.mk (t : ℂ) ↔ a = ((-t : ℚ) : ℂ) := fun t a => by
    rw [neg_eq_iff_eq_neg, Rat.cast_neg, QuotientAddGroup.mk_neg]
  have h := S.bijective_singularHomologyMap_markCompl
  constructor
  · intro hS x hx q hq
    obtain ⟨y, hy, hyv⟩ := (relativeCohomology.exists_homologyValue_iff _ _).2 ⟨x, hx, hq⟩
    obtain ⟨y', rfl⟩ := h.2 y
    refine hS y' (fun h0 => hy (by rw [h0, map_zero])) (-q) ?_
    rw [hval, hneg, neg_neg]
    exact hyv
  · intro hS x hx t ht
    rw [hval, hneg] at ht
    obtain ⟨y, hy, hyv⟩ := (relativeCohomology.exists_homologyValue_iff _ _).1
      ⟨_, fun h0 => hx (h.1 (h0.trans (map_zero _).symm)), ht⟩
    exact hS y hy _ hyv

end CGP.DecoratedSurface

end
