/-
Homologous curves of this library as core loops of bands.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.PairLoop
import Canon.Bridge.Proofs.Manifold.SingularChain
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.PointClass
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surface.BoundingPair
import Canon.Surface.Torelli

/-!
# Homologous curves and core loops

When loops running once round the cores of two bands, read as singular one-simplices, have equal
classes in the homology of the complement of the marked points, the classes of the two core loops
are equal or opposite.

## Main results

* `Canon.loopCycleClass_coreLoop_eq_or_eq_neg`
-/

noncomputable section

open Set Function AlgebraicTopology
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- A simplex with equal ends, read as a loop. -/
private def simplexLoop {X : Type} [TopologicalSpace X] (ρ₁ : C(stdSimplex ℝ (Fin 2), X))
    (h : ρ₁ (stdSimplex.vertex 0) = ρ₁ (stdSimplex.vertex 1)) :
    Path (ρ₁ (stdSimplexHomeomorphUnitInterval.symm 0))
      (ρ₁ (stdSimplexHomeomorphUnitInterval.symm 0)) where
  toFun t := ρ₁ (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun := ρ₁.continuous.comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := rfl
  target' := by
    have h0 : stdSimplexHomeomorphUnitInterval.symm 0 = stdSimplex.vertex (S := ℝ) (0 : Fin 2) :=
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (by simp)
    have h1 : stdSimplexHomeomorphUnitInterval.symm 1 = stdSimplex.vertex (S := ℝ) (1 : Fin 2) :=
      stdSimplexHomeomorphUnitInterval.symm_apply_eq.2 (by simp)
    rw [h0, h1, h]

/-- Simplices with equal classes in this library give loops with equal classes. -/
private theorem loopCycleClass_simplexLoop_eq {X : Type} [TopologicalSpace X]
    {ρ₁ ρ₂ : C(stdSimplex ℝ (Fin 2), X)} (hρ₁ : ρ₁ (stdSimplex.vertex 0) = ρ₁ (stdSimplex.vertex 1))
    (hρ₂ : ρ₂ (stdSimplex.vertex 0) = ρ₂ (stdSimplex.vertex 1))
    (h : AlgebraicTopology.cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 ρ₁) =
      AlgebraicTopology.cycleClass ℤ (singularChainComplexB ℤ X) 1
        (singularChainComplexB.ofSimplex ℤ 1 ρ₂)) :
    loopCycleClass (simplexLoop ρ₁ hρ₁) = loopCycleClass (simplexLoop ρ₂ hρ₂) := by
  have hsym : ∀ ρ : C(stdSimplex ℝ (Fin 2), X),
      singularChainComplexB.ofSimplex ℤ 1 ρ = (singularChainLinearEquivFinsupp ℤ X 1).symm
        (Finsupp.single (SingularSimplex.ofMap ρ) 1) := fun ρ => by
    rw [← singularChainLinearEquivFinsupp_singularSimplexChain, LinearEquiv.symm_apply_apply,
      singularSimplexChain_eq_ofSimplex]
    exact congrArg (singularChainComplexB.ofSimplex ℤ 1)
      (SingularSimplex.toMap_ofMap ρ).symm
  have hpath : ∀ (ρ : C(stdSimplex ℝ (Fin 2), X)) (hρ : ρ (stdSimplex.vertex 0) =
      ρ (stdSimplex.vertex 1)), otherChainEquiv X 1 (Finsupp.single (SingularSimplex.ofMap ρ) 1) =
        Hurewicz.chain (Hurewicz.pathSimplex (simplexLoop ρ hρ)) := fun ρ hρ => by
    rw [otherChainEquiv_single_ofMap, one_smul]
    refine congrArg Hurewicz.chain (ContinuousMap.ext fun x => ?_)
    exact (congrArg ρ (stdSimplexHomeomorphUnitInterval.symm_apply_apply x)).symm.trans rfl
  have hz : ∀ (ρ : C(stdSimplex ℝ (Fin 2), X)) (_ : ρ (stdSimplex.vertex 0) =
      ρ (stdSimplex.vertex 1)),
      singularChainBoundary X 1 (Finsupp.single (SingularSimplex.ofMap ρ) 1) = 0 := fun ρ hρ => by
    apply (otherChainEquiv X 0).injective
    exact (otherChainEquiv_boundary _).trans ((congrArg _ (hpath ρ hρ)).trans
      ((loopChain_mem_singularCycles (simplexLoop ρ hρ)).trans (map_zero _).symm))
  rw [hsym, hsym, cycleClass_symm_eq_iff _ _ (hz ρ₁ hρ₁) (hz ρ₂ hρ₂)] at h
  obtain ⟨a, ha⟩ := h
  rw [loopCycleClass, loopCycleClass, ← sub_eq_zero, ← map_sub, cycleClass_eq_zero_iff]
  refine ⟨otherChainEquiv X 2 a, ?_⟩
  rw [← otherChainEquiv_boundary, ha, map_sub, hpath ρ₁ hρ₁, hpath ρ₂ hρ₂]
  rfl

variable {S : ClosedOrientedManifold 2} {P : Set S.carrier} {a b : ℝ × ℝ → S.carrier}

/-- A simplex running once round a core gives a loop with the class of the core or its
negative. -/
private theorem loopCycleClass_simplexLoop (ha : IsAnnularBand (𝓡 2) a)
    (hP : Disjoint (range a) P) {ρ₁ : C(stdSimplex ℝ (Fin 2), ↥Pᶜ)}
    (hρ₁ : Surface.IsSimpleLoopAround ρ₁ (Subtype.val ⁻¹' Band.core a)) :
    loopCycleClass (simplexLoop ρ₁ hρ₁.1) = loopCycleClass (Band.coreLoop ha hP) ∨
      loopCycleClass (simplexLoop ρ₁ hρ₁.1) = -loopCycleClass (Band.coreLoop ha hP) := by
  have hmem : ∀ t, a (t, 0) ∈ Pᶜ := fun t => disjoint_left.1 hP (mem_range_self _)
  refine loopCycleClass_eq_or_eq_neg (ψ := fun t : ℝ => (⟨a (t, 0), hmem t⟩ : ↥Pᶜ))
    ((ha.contMDiff.continuous.comp (by fun_prop)).subtype_mk _)
    (fun t => Subtype.ext (ha.periodic t 0))
    (fun s t h => (ha.injective_mod _ _ (congrArg Subtype.val h)).2) (Band.coreLoop ha hP)
    (fun _ => rfl) (simplexLoop ρ₁ hρ₁.1) (fun s t h => ?_) ?_
  · have h0 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = 0 := by
      simp
    have h1 : stdSimplexHomeomorphUnitInterval (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = 1 := by
      simp
    rcases hρ₁.2.1 _ _ h with h' | ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl (stdSimplexHomeomorphUnitInterval.symm.injective h')
    · rw [Homeomorph.symm_apply_eq] at hs ht
      exact Or.inr (Or.inl ⟨hs.trans h0, ht.trans h1⟩)
    · rw [Homeomorph.symm_apply_eq] at hs ht
      exact Or.inr (Or.inr ⟨hs.trans h1, ht.trans h0⟩)
  · rintro _ ⟨s, rfl⟩
    have hx : ρ₁ (stdSimplexHomeomorphUnitInterval.symm s) ∈ Subtype.val ⁻¹' Band.core a :=
      hρ₁.2.2 ▸ mem_range_self _
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩

/-- **Homologous cores.**  If loops round two cores have equal classes then the two core loops
have equal or opposite classes. -/
theorem loopCycleClass_coreLoop_eq_or_eq_neg (ha : IsAnnularBand (𝓡 2) a)
    (hb : IsAnnularBand (𝓡 2) b) (hPa : Disjoint (range a) P) (hPb : Disjoint (range b) P)
    (h : ∃ ρ₁ ρ₂ : C(stdSimplex ℝ (Fin 2), ↥Pᶜ),
      Surface.IsSimpleLoopAround ρ₁ (Subtype.val ⁻¹' Band.core a) ∧
      Surface.IsSimpleLoopAround ρ₂ (Subtype.val ⁻¹' Band.core b) ∧
      AlgebraicTopology.cycleClass ℤ (singularChainComplexB ℤ ↥Pᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 ρ₁) =
        AlgebraicTopology.cycleClass ℤ (singularChainComplexB ℤ ↥Pᶜ) 1
          (singularChainComplexB.ofSimplex ℤ 1 ρ₂)) :
    loopCycleClass (Band.coreLoop ha hPa) = loopCycleClass (Band.coreLoop hb hPb) ∨
      loopCycleClass (Band.coreLoop ha hPa) = -loopCycleClass (Band.coreLoop hb hPb) := by
  obtain ⟨ρ₁, ρ₂, hρ₁, hρ₂, heq⟩ := h
  have he := loopCycleClass_simplexLoop_eq hρ₁.1 hρ₂.1 heq
  rcases loopCycleClass_simplexLoop ha hPa hρ₁ with h1 | h1 <;>
    rcases loopCycleClass_simplexLoop hb hPb hρ₂ with h2 | h2 <;> rw [h1, h2] at he
  · exact Or.inl he
  · exact Or.inr he
  · exact Or.inr (neg_eq_iff_eq_neg.1 he)
  · exact Or.inl (neg_injective he)

end Canon
