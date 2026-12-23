import Canon.CobordismSingularities.Proofs.Excision.BandClass
import Canon.CobordismSingularities.Proofs.Excision.LinkedClasses
import Canon.CobordismSingularities.Proofs.Excision.Product

/-!
# Splittings of configurations with a band

The linkage of configurations with a band joins the cone linkage of the configurations with the
linkage of the band.  It joins no two parts, and a colouring which respects it gives the points of
the band over one point of the collar one colour, so it splits a configuration with a band into
configurations with bands.  So the union of the allowed parts of the band includes locally in the
linked narrow configurations with bands.

## Main definitions

* `CobordismSingularities.Excision.bandedLinkage X`: the linkage.

## Main results

* `CobordismSingularities.Excision.isClosed_bandedLinkage`.
* `CobordismSingularities.Excision.isSplitInvariant_isBand`: splittings keep bands.
* `CobordismSingularities.Excision.hasLinkedLabels_bandSub`, `isSplitClosed_bandSub`: the two
  properties of the configurations with a band that the Gamma step asks for.
* `CobordismSingularities.Excision.isLocal_attached_bandSub_le`: the Gamma step.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Opens (fieldBord value)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

variable {n k l : ℕ}

/-- Points over one point of the collar have equal absolute top radial and equal coordinates of the
deepest stratum. -/
theorem coords_eq_of_collarPoint_eq {p q : Point n l} (he : collarPoint k p = collarPoint k q) :
    |coordPart n p.1.1 0| = |coordPart n q.1.1 0| ∧ ∀ r, Generic.InLevel (k + 1) (k + 1) r →
      coordPart n p.1.1 r = coordPart n q.1.1 r := by
  have h : ∀ r ∈ collarCoords k,
      fold 1 (coordPart n p.1.1) r = fold 1 (coordPart n q.1.1) r := fun r hr ↦ by
    simpa [collarPoint, indicator_of_mem hr] using
      congrFun (congrArg (fun z : Point n l ↦ z.1.1) he) r
  refine ⟨by simpa [fold] using h 0 (mem_insert 0 _), fun r hr ↦ ?_⟩
  rcases hr with ⟨-, hr⟩ | hr
  · omega
  · have h1 : ¬ r < 1 := by omega
    simpa [fold, h1] using h r (mem_insert_of_mem _ (Or.inr hr))

/-- Points over one point of the collar within the width of the band are linked by it. -/
theorem mem_bandLinkage_of_collarPoint_eq {D : FieldType n} {p q : Point n l} {v w : D.Value}
    (hr : |coordPart n p.1.1 0| ≤ 1) (he : collarPoint k q = collarPoint k p) :
    ((p.1, v), (q.1, w)) ∈ bandLinkage D k :=
  ⟨(congrArg (fun z : Point n l ↦ z.1.2) he).symm,
    (sq_eq_sq_iff_abs_eq_abs _ _).2 (coords_eq_of_collarPoint_eq he.symm).1,
    (sq_le_one_iff_abs_le_one _).2 hr, (coords_eq_of_collarPoint_eq he.symm).2⟩

variable (X : SingularityShape n (k + 1))

/-- The linkage of configurations with a band. -/
def bandedLinkage : Linkage (bandType X) :=
  linkagePreimage Prod.fst (coneLinkage X) ∪ bandLinkage (bandType X) k

/-- The linkage of configurations with a band is closed. -/
theorem isClosed_bandedLinkage : IsClosed (bandedLinkage X) :=
  (isClosed_linkagePreimage (D := bandType X) ⟨Prod.fst, continuous_fst⟩
    (isClosed_coneLinkage X)).union (isClosed_bandLinkage _ _)

/-- Colourings which respect the linkage of the band split members with bands into such
members. -/
theorem isSplitInvariant_isBand :
    IsSplitInvariant (bandLinkage (bandType X) k)
      fun _ _ (y : StructuredFamily (fieldStructure (bandType X)) _ _ ⦋0⦌) ↦ IsBand y := by
  intro m K y N c hc hlink hy
  let π : (Tower.splitField y c hc).family.total → y.family.total := fun p ↦
    ⟨p.1, (Tower.mem_total_splitField y c hc).1 p.2⟩
  have hv : ∀ p, value (Tower.splitField y c hc) p = value y (π p) := fun p ↦
    (Tower.isPiece_splitField y c hc).value_eq p.1 p.2
  refine ⟨fun p hp hr ↦ ?_, fun p q hp hq hr e β hβ ↦ ?_, fun p q hp hr e x hx ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [hv] at hp
    obtain ⟨x, f, hf, hall, hex⟩ := hy.product (π p) hp hr
    refine ⟨x, f, hf, fun q e hq ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hv] at hq ⊢
      exact hall (π q) e hq
    · obtain ⟨q, hq, hqz⟩ := hex z hz
      refine ⟨⟨q.1, (Tower.mem_total_splitField y c hc).2 q.2⟩, hq, ?_⟩
      rw [hv]
      exact hqz
  · obtain ⟨h, rfl⟩ := (Tower.mem_part_splitField y c hc).1 hβ
    refine (Tower.mem_part_splitField y c hc).2 ⟨(π q).2, ?_⟩
    exact (hlink (π p) (π q) (congrArg Prod.snd e).symm
      (congrArg (fun z : Point n _ ↦ z.1.2) e).symm
      (mem_bandLinkage_of_collarPoint_eq (p := p.1) (q := q.1) hr e)).symm
  · rw [hv] at hp hx ⊢
    exact hy.wall (π p) (π q) hp hr e x hx
  · rw [hv] at hp ⊢
    exact hy.off (π p) hp

/-- The parts of configurations with a band respect their linkage. -/
theorem hasLinkedLabels_bandSub : HasLinkedLabels (bandedLinkage X) (bandSub X) :=
  HasLinkedLabels.union
    (HasLinkedLabels.anti (Z := anyWeight (BandWeight X) (configSub X)) (Z' := bandSub X)
      (HasLinkedLabels.valuePreimage (hasLinkedLabels_configSub X)) fun {_ _ _} h ↦ h.2)
    fun σ hσ ↦
      (IsBand.of_atParam ((mem_bandSub_iff σ).1 hσ).1).isLinkedConst_part
        ((mem_bandSub_iff σ).1 hσ).2

/-- Configurations with a band split along linked colourings are configurations with a band. -/
theorem isSplitClosed_bandSub (hk : k + 1 ≤ n) :
    IsSplitClosed (bandedLinkage X) (bandSub X) :=
  IsSplitClosed.memberInter
    (IsSplitClosed.mono (Z := anyWeight (BandWeight X) (configSub X))
      (IsSplitClosed.valuePreimage (isSplitClosed_configSub X hk)) subset_union_left)
    fun c hc hlink ↦ isSplitInvariant_isBand X c hc (hlink.mono subset_union_right)

/-- **The Gamma step for configurations with a band.** The union of the configurations inside the
lower set and inside the sets of the labels includes locally in the linked narrow ones. -/
theorem isLocal_attached_bandSub_le (hk : k + 1 ≤ n) :
    Local.IsLocal (Local.Sub.homOfLE (attached_valueSetSub_le (D := bandType X)
      (R := bandedLinkage X) (Z := bandSub X) (isOpen_bandLower X) (isOpen_bandUpper X))) :=
  isLocal_attached_valueSetSub_le (D := bandType X) _ _ (isExcisionClass_bandSub X)
    (hasLinkedLabels_bandSub X) (isSplitClosed_bandSub X hk)

end CobordismSingularities.Excision
