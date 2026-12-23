import Canon.CobordismProgram.Noncompact.Proofs.Positive.Data
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothingStep

/-!
# Smoothing frames with adapted labels

As the adapted labels are an open condition, small changes of the frame keep them.  So a family
deforms, with its members fixed and keeping adapted labels over a closed set of parameters, to one
with an extended frame.

## Main results

* `CobordismProgram.Noncompact.exists_labelledExtension`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow
open CobordismLow.DimensionOne (pullField pullFamily pullPoint fibre_total_pullFamily)
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismProgram.Noncompact

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- **Extended frames.** A deformation which changes only the frames keeps adapted labels over a
closed set of parameters and ends with an extended frame. -/
theorem exists_labelledExtension (x : StructuredFamily (fieldStructure labelType) m k b)
    {S : Set (TopologicalSimplex b.len)} (hS : IsClosed S)
    (hxS : ∀ s ∈ S, HasCriticalPointsIn IsLabelled (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      (∀ s r, (G.member s r).family = (atParam x s).family) ∧
      G.KeepsOver (HasCriticalPointsIn IsLabelled) S ∧ ∃ N, HasExtendedFrame y N := by
  obtain ⟨N, hN⟩ := Generic.exists_isChartBound x.family
  obtain ⟨ε, hε, htol⟩ := exists_frame_tolerance isOpenCondition_isLabelled x hN hS hxS
  have hC := isCompact_criticalSet hN
  obtain ⟨G, hnat, hfam, hlab, hdist, hfix, hext⟩ := exists_smooth_framing x hN hC
    criticalSet_subset (A := (∅ : Set (TopologicalSimplex b.len))) isClosed_empty
    (fun q _ h ↦ h.elim) (ε := fun _ ↦ ε) continuousOn_const fun _ _ ↦ hε
  let y := G b (ContinuousMap.id _) (ContinuousMap.const _ 1)
  let D : Tower.Deformation x y := {
    family := G
    natural := hnat
    start := fun u r hr ↦ hfix u r fun t ↦ Or.inl (hr t)
    finish := fun u r hr ↦ by
      rw [hnat]
      exact congrArg₂ (G _) (ContinuousMap.id_comp u).symm (ContinuousMap.ext hr) }
  refine ⟨y, D, fun s r ↦ hfam _ _, fun s hs r p c hc hcr ↦ ?_, N, ?_⟩
  · let u : C(TopologicalSimplex (SimplexCategory.mk 0).len, TopologicalSimplex b.len) :=
      ContinuousMap.const _ s
    have hp : p.1 ∈ (pullFamily u x.family).total := hfam u _ ▸ p.2
    have hfib : fibre (D.member s r).family.total p.1.2 = fibre x.family.total s := by
      refine (congrArg (fun F : BordismFamily 2 m k _ ↦ fibre F.total p.1.2) (hfam u _)).trans ?_
      rw [fibre_total_pullFamily]
      rfl
    obtain ⟨hi, ht⟩ := ((D.member s r).str : TangentField labelType _).isAdmissible p
    have hT : verticalTangent (D.member s r).family.total p.1 =
        verticalTangent x.family.total (pullPoint u x.family ⟨p.1, hp⟩).1 := by
      simp only [verticalTangent, hfib]
      rfl
    rw [show (value (D.member s r) p).2 = (value x (pullPoint u x.family ⟨p.1, hp⟩)).2 from
      hlab u _ p.1 p.2 hp]
    rw [hfib] at hc
    exact htol (pullPoint u x.family ⟨p.1, hp⟩) hs _ hi (fun i ↦ hT ▸ ht i)
      (hdist u _ p.1 p.2 hp) c hc hcr
  · have hy : y.family = x.family := (hfam _ _).trans (congrArg StructuredFamily.family
      (show pullField (ContinuousMap.id _) x = x from
        StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl))
    have hyN : Generic.IsChartBound y.family N := hy.symm ▸ hN
    obtain ⟨W, f, hW, hCW, hf, he⟩ := exists_smooth_extension hC (w := frameCoords y N)
      (S := inclPoint N ⁻¹' y.family.total) fun q hq ↦
        let ⟨_, _, hf', hqW'⟩ :=
          hext (ContinuousMap.id _) (ContinuousMap.const _ 1) (fun _ ↦ rfl) q (Or.inl hq)
        hf'.isSmoothableAt_frameCoords hqW'
    refine ⟨hyN, W, f, ⟨hW, hf, fun z hz h i ↦ ?_⟩, ?_⟩
    · rw [← congrFun (he ⟨hz, h⟩) i, inclLinear_frameCoords hyN h]
    · rwa [criticalSet_eq_image hyN, hy, ← criticalSet_eq_image hN]

end CobordismProgram.Noncompact
