import Canon.CobordismSingularities.Structured.Proofs.Excision.AllowedClasses
import Canon.CobordismSingularities.Structured.Proofs.Excision.Comparison.MovedPoints

/-!
# Moved members form a family of members with values

Of a representative the topology of values sees the frame and the vectors only.  These are moved
by linear maps which depend continuously on the folded point, time and parameter, so the moved
value at a point depends continuously on the point.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfigMove.continuous_moveClass`
* `CobordismSingularities.Structured.Excision.IsConfigMove.isFieldMemberFamily`
-/

open Set Filter Canon Canon.Bordism HigherBord CobordismLow
open CobordismSingularities.Excision (coordPart fold)
open scoped Topology

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ} {Q : Type} [TopologicalSpace Q]
  {v : Q → ConfigMember X m K} {b : Q → FamilyMember n m K} {foot : Ambient n → Q → Ambient n}
  {ψ : Q → ℕ → Ambient n → Ambient n} {D : Q → ℕ → Ambient n → Ambient n →ₗ[ℝ] Ambient n}

namespace IsConfigMove

variable (h : IsConfigMove v b foot ψ D)
include h

/-- Moved classes depend continuously on the point of the stratum and the class. -/
theorem continuous_moveClass (j : Fin (k + 1)) :
    Continuous fun w : strataSet v j × StratumValue X j ↦
      moveClass (ψ w.1.1.2) (D w.1.1.2) w.1.1.1 w.2 := by
  have hD : Continuous fun w : strataSet v j × Ambient n ↦ D w.1.1.2 j w.1.1.1 w.2 :=
    (h.continuousOn_map j).comp_continuous
      (f := fun w : strataSet v j × Ambient n ↦ (((w.1 : Ambient n × Q), w.2) :
        (Ambient n × Q) × Ambient n))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun w ↦ ⟨w.1.2, mem_univ _⟩
  have hrep : Continuous fun w : strataSet v j × StratumRep X j ↦
      moveRep k (ψ w.1.1.2) (D w.1.1.2) w.1.1.1 w.2 :=
    Rep.continuous_iff.2 ⟨(Rep.continuous_frame_vec (P := X.Frame j)).fst.comp continuous_snd,
      continuous_pi fun d ↦ hD.comp (continuous_fst.prodMk
        ((continuous_apply d).comp
          ((Rep.continuous_frame_vec (P := X.Frame j)).snd.comp continuous_snd)))⟩
  refine (IsOpenQuotientMap.id.prodMap (MulAction.isOpenQuotientMap_quotientMk
    (Γ := Matrix.orthogonalGroup (Fin (n - j)) ℝ) (T := StratumRep X j))).continuous_comp_iff.1 ?_
  exact continuous_quotient_mk'.comp hrep

/-- Moved values depend continuously on the folded point and the value. -/
theorem continuousOn_moveValue :
    ContinuousOn (fun w : Σ j : Fin (k + 1), StratumValue X j × (Ambient n × Q) ↦
        moveValue (ψ w.2.2.2) (D w.2.2.2) w.2.2.1 (⟨w.1, w.2.1⟩ : ConfigValue X))
      {w | w.2.2 ∈ strataSet v w.1} := by
  rintro ⟨j, p⟩ hp
  rw [ContinuousWithinAt, ← (Topology.IsOpenEmbedding.sigmaMk (i := j)).map_nhdsWithin_preimage_eq]
  refine tendsto_map'_iff.2 ?_
  have hsub : ContinuousOn (fun q : StratumValue X j × (Ambient n × Q) ↦
      moveClass (ψ q.2.2) (D q.2.2) q.2.1 q.1) {q | q.2 ∈ strataSet v j} := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (h.continuous_moveClass j).comp
      (f := fun q : {q : StratumValue X j × (Ambient n × Q) | q.2 ∈ strataSet v j} ↦
        ((⟨q.1.2, q.2⟩ : strataSet v j), q.1.1))
      (((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_fst.comp continuous_subtype_val))
  exact (continuous_sigmaMk.tendsto _).comp (hsub p hp)

/-- **Moved members form a family of members with values.** -/
theorem isFieldMemberFamily (hv : IsConfigFamily v) :
    IsFieldMemberFamily (movedMember v b foot ψ D) := by
  obtain ⟨w, hw, hwv⟩ := hv.fieldFamily.exists_value
  have hfm : ∀ p : totalSet b, (foot p.1.1 p.1.2, p.1.2) ∈ totalSet fun s ↦ (v s).base := fun p ↦ by
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    exact mem_iUnion.2 ⟨β, h.foot_mem β p.1.2 p.1.1 hβ⟩
  let u : totalSet b → ConfigValue X := fun p ↦ w ⟨_, hfm p⟩
  have hu : Continuous u := hw.comp ((h.continuous_foot.prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk hfm)
  let x : totalSet b → Ambient n := fun p ↦
    (foldedCoord (foot p.1.1 p.1.2).1 (u p), (foot p.1.1 p.1.2).2)
  have hfold : Continuous fun z : ℕ × (ℕ → ℝ) ↦ fold z.1 (coordPart n z.2) :=
    continuous_prod_of_discrete_left.2 fun c ↦ continuous_pi fun p ↦ by
      dsimp only [fold, coordPart]
      split_ifs <;> fun_prop
  have hx : Continuous x :=
    (hfold.comp (((continuous_of_discreteTopology (f := fun c : ℕ ↦ k - c)).comp
      (continuous_codim.comp hu)).prodMk h.continuous_foot.fst)).prodMk h.continuous_foot.snd
  let e : (Ambient n × Q) × ConfigValue X ≃ₜ
      Σ j : Fin (k + 1), StratumValue X j × (Ambient n × Q) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  have hmove : Continuous fun p : totalSet b ↦
      moveValue (ψ p.1.2) (D p.1.2) (x p) (u p) := by
    refine h.continuousOn_moveValue.comp_continuous
      (f := fun p : totalSet b ↦ e ((x p, p.1.2), u p))
      (e.continuous.comp ((hx.prodMk (continuous_snd.comp continuous_subtype_val)).prodMk hu))
      fun p ↦ ?_
    obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
    obtain ⟨u', hu', hs, -⟩ := h.exists_value hv hβ
    obtain rfl : u' = u p := Option.some_injective _ (hu'.symm.trans (hwv ⟨_, hfm p⟩).1)
    exact ⟨β, u p, hs, rfl⟩
  refine ⟨h.family, fun s e he ↦ if_neg he, _, hmove, fun p ↦ ⟨?_, trivial⟩⟩
  simp only [movedMember]
  rw [if_pos (show p.1.1 ∈ (b p.1.2).union from p.2), (hwv ⟨_, hfm p⟩).1]
  rfl

end IsConfigMove

end CobordismSingularities.Structured.Excision
