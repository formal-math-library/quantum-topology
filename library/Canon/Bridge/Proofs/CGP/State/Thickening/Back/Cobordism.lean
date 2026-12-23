/-
A cobordism of the other part of the library read in space as a decorated cobordism of this library.
-/
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Graph

/-!
# A cobordism read in space as a decorated cobordism

The graph of a reading, minus the class of the cobordism and its weight form a decorated
cobordism of this library in the same bordism.

## Main definitions

* `CGP.FaceReading.cobordism`: the decorated cobordism.

## Main results

* `CGP.FaceReading.exists_inner_strand`: every ribbon passes an inner point in the direction of
  its strand.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open scoped Manifold ContDiff Topology
open Canon.EmbeddedRibbonGraph (readVec)
open RibbonGraphB (level unitSquare openCube outward)
open QuantumGroup.UnrolledSl2

noncomputable section

namespace CGP.FaceReading

open Canon (collarModel differential)

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : Canon.DecoratedCobordism S.toOther S'.toOther} (F : FaceReading W)

omit F in
/-- A parameter in the open interval is an inner parameter of every strand, and its point is an
interior point. -/
theorem inner_parameter (e : W.graph.Strand) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ∈ interior (W.graph.domain e) ∧ (collarModel 2).IsInteriorPoint (W.graph.curve e t) := by
  refine ⟨?_, by_contra fun hb => ?_⟩
  · rcases e with i | i
    · exact interior_mono (subset_univ _) (by rw [isOpen_Ioo.interior_eq]; exact ht)
    · exact interior_mono Ioo_subset_Icc_self (by rw [isOpen_Ioo.interior_eq]; exact ht)
  · obtain ⟨i, b, k, -, rfl, -⟩ :=
      exists_free_of_boundary (W.graph.Icc_subset_domain' e (Ioo_subset_Icc_self ht)) hb
    fin_cases b <;> simp at ht

/-- The differential of the inverse at a point of a strand takes the velocity read in space to
the velocity. -/
theorem mfderiv_inverse_velocity (h : F.spaceNhd.Nonempty) (e : W.graph.Strand) {t : ℝ}
    (ht : t ∈ W.graph.domain e) (hint : (collarModel 2).IsInteriorPoint (W.graph.curve e t)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2) (F.inverse h) (F.isReading.strand e t)
      (deriv (F.isReading.strand e) t) = W.graph.velocity e t := by
  refine (congrArg _ (F.isReading.deriv_strand e ht)).trans ?_
  rw [F.isReading.strand_eq e ht]
  exact F.mfderiv_inverse h ⟨F.isReading.image_subset (W.graph.curve_mem e ht), hint⟩ _

variable (hI : W.HasAdaptedInCollar) (hO : W.HasAdaptedCollar)
  (K : W.graph.openGraph.Colouring (WeightModuleB r))
  (hK : ∀ e, K.ribbon (W.graph.ribbonEquiv e) = Bridge.ofOtherObj (W.graph.strandColour e))

/-- The colour of a strand is that of its ribbon. -/
theorem strandColour_eq (e : W.graph.Strand)
    (hK : ∀ e, K.ribbon (W.graph.ribbonEquiv e) = Bridge.ofOtherObj (W.graph.strandColour e)) :
    W.graph.strandColour e = Bridge.toOtherObj (K.ribbon (W.graph.ribbonEquiv e)) := by
  rw [hK, Bridge.toOtherObj_ofOtherObj]

/-- **Every ribbon passes an inner point in the direction of its strand.** -/
theorem exists_inner_strand (ρ : Fin (F.cobordismGraph hI hO K hK).diagram.graph.ribbons) :
    ∃ (h : (F.cobordismGraph hI hO K hK).nhd.Nonempty) (e : W.graph.Strand) (s t : ℝ),
      s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ interior (W.graph.domain e) ∧
      (F.cobordismGraph hI hO K hK).chart h ((F.cobordismGraph hI hO K hK).diagram.strand ρ s) =
        BordismB.ofOtherDiffeomorph W.bordism (W.graph.curve e t) ∧
      (∃ a : ℝ, 0 < a ∧ mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2)
        ((BordismB.ofOtherDiffeomorph W.bordism).symm ∘ (F.cobordismGraph hI hO K hK).chart h)
        ((F.cobordismGraph hI hO K hK).diagram.strand ρ s)
        (outward ((F.cobordismGraph hI hO K hK).diagram.graph.dir ρ) •
          deriv ((F.cobordismGraph hI hO K hK).diagram.strand ρ) s) =
          a • W.graph.velocity e t) ∧
      W.graph.strandColour e =
        Bridge.toOtherObj ((F.cobordismGraph hI hO K hK).diagram.colouring.ribbon ρ) := by
  obtain ⟨e, rfl⟩ := W.graph.ribbonEquiv.surjective ρ
  have hs : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hdom, hint⟩ := inner_parameter e hs
  have ht := W.graph.Icc_subset_domain' e (Ioo_subset_Icc_self hs)
  have h : F.spaceNhd.Nonempty :=
    ⟨_, mem_image_of_mem F.map ⟨F.isReading.image_subset (W.graph.curve_mem e ht), hint⟩⟩
  have hst : (F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) = F.isReading.strand e :=
    congrArg F.isReading.strand (W.graph.ribbonEquiv.symm_apply_apply e)
  refine ⟨h, e, 1 / 2, 1 / 2, hs, hdom, ?_, ⟨1, one_pos, ?_⟩, strandColour_eq K e hK⟩
  · show F.embedding h ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) (1 / 2)) = _
    rw [hst]
    exact F.chart_strand h e ht hint
  · show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (collarModel 2)
      ((BordismB.ofOtherDiffeomorph W.bordism).symm ∘ F.embedding h)
      ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) (1 / 2))
      (outward true • deriv ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e)) (1 / 2)) = _
    rw [hst, show (BordismB.ofOtherDiffeomorph W.bordism).symm ∘ F.embedding h = F.inverse h from
      funext fun q => (BordismB.ofOtherDiffeomorph W.bordism).symm_apply_apply _,
      RibbonGraphB.outward, if_pos rfl, one_smul, one_smul]
    exact F.mfderiv_inverse_velocity h e ht hint

/-- **The decorated cobordism of the reading.** -/
def cobordism : DecoratedCobordism S S' where
  toBordismB := BordismB.ofOther W.bordism
  graph := F.cobordismGraph hI hO K hK
  cohomologyClass := classBack W (F.support_cobordismGraph hI hO K hK)
  restrict_in := restrict_in_classBack W _
  restrict_out := restrict_out_classBack W _
  compatible := compatible_classBack W _ fun ρ => F.exists_inner_strand hI hO K hK ρ
  weight := W.weight
  admissible x hx := admissible_classBack W _ (fun e => by
    obtain ⟨h, e', s, t, hs, ht, hcurve, -, hcol⟩ :=
      F.exists_inner_strand hI hO K hK (W.graph.ribbonEquiv e)
    have hs' : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨hdom, hint⟩ := inner_parameter e hs'
    refine ⟨h, W.graph.ribbonEquiv e, 1 / 2, 1 / 2, hs', interior_subset hdom, ?_,
      strandColour_eq K e hK⟩
    show F.embedding h ((F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) (1 / 2)) = _
    rw [show (F.diagram hI hO K hK).strand (W.graph.ribbonEquiv e) = F.isReading.strand e from
      congrArg F.isReading.strand (W.graph.ribbonEquiv.symm_apply_apply e)]
    exact F.chart_strand h e (W.graph.Icc_subset_domain' e (Ioo_subset_Icc_self hs')) hint) x hx

end CGP.FaceReading

end
