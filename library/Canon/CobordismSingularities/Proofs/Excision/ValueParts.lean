import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismLow.DimensionTwo.Proofs.Small.SiteParts

/-!
# Allowed parts read from points and values

An open set of pairs of a point of the ambient space and a value gives a condition at the points
of bordisms with fields, which only sees the member at the point.  So parts all of whose points
lie in one of a family of such sets form a property of parts, and the families inside one allowed
open set are those all of whose points lie in one of the sets.  The collar part of each label and
the part off the deepest stratum of a configuration are of this kind.

## Main definitions

* `CobordismSingularities.Excision.valuePoint Q`: the condition of a set of points with values.
* `CobordismSingularities.Excision.valueParts Q`: the parts inside one of a family of sets.

## Main results

* `CobordismSingularities.Excision.isPointProperty_valuePoint`, `isPartProperty_valueParts`.
* `CobordismSingularities.Excision.mem_singleSub_valueParts`.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Opens (fieldBord value)
open CobordismLow.Tower (PointProperty IsPointProperty PartProperty IsPartProperty singleSub)

variable {n : ℕ} {D : FieldType n}

/-- A point with its value lies in a given set. -/
def valuePoint (Q : Set (Canon.Bordism.Ambient n × D.Value)) : PointProperty D :=
  fun _ _ _ σ p ↦ (p.1.1, value σ p) ∈ Q

/-- An open set of points with values gives a condition at the points. -/
theorem isPointProperty_valuePoint {Q : Set (Canon.Bordism.Ambient n × D.Value)} (hQ : IsOpen Q) :
    IsPointProperty (valuePoint Q) where
  congr {_ _ _ _ a b σ τ p q} h := by
    have hp : (q.1.1, p.1.2) = p.1 := Prod.ext h.fst_eq rfl
    have hv : value τ q = value σ p := (h.value_eq q.1.1 q.2 (hp.symm ▸ p.2)).trans
      (congrArg (value σ) (Subtype.ext hp))
    show (q.1.1, value τ q) ∈ Q ↔ (p.1.1, value σ p) ∈ Q
    rw [hv, h.fst_eq]
  isOpen σ := hQ.preimage ((continuous_fst.comp continuous_subtype_val).prodMk
    (σ.str : TangentField D σ.family.total).continuous_value)

variable {ι : Type*}

/-- The parts all of whose points lie, with their values, in one of a family of sets. -/
def valueParts (Q : ι → Set (Canon.Bordism.Ambient n × D.Value)) : PartProperty D :=
  fun _ _ _ σ W ↦ (∀ p : σ.family.total, p.1 ∉ W) ∨
    ∃ i, CobordismLow.Tower.pointParts (valuePoint (Q i)) σ W

variable {Q : ι → Set (Canon.Bordism.Ambient n × D.Value)}

/-- The parts inside one of a family of open sets form a property of parts. -/
theorem isPartProperty_valueParts (hQ : ∀ i, IsOpen (Q i)) : IsPartProperty (valueParts Q) where
  piece hτ W h := by
    rcases h with h | ⟨i, h⟩
    · exact Or.inl fun q hq ↦ h ⟨_, hτ.mem_total q.1 q.2⟩ hq
    · exact Or.inr ⟨i, (isPointProperty_valuePoint (hQ i)).isPartProperty.piece hτ W h⟩
  window hw W hW h K hK hKW := by
    rcases h with h | ⟨i, h⟩
    · refine ⟨∅, isOpen_empty, fun z hz ↦ ?_, Or.inl fun _ hp ↦ hp⟩
      exact (h ⟨_, (hKW z hz).2.2⟩ (hKW z hz).2.1).elim
    · obtain ⟨W', hW', hKW', h'⟩ :=
        (isPointProperty_valuePoint (hQ i)).isPartProperty.window hw W hW h K hK hKW
      exact ⟨W', hW', hKW', Or.inr ⟨i, h'⟩⟩

/-- The families inside one allowed open set are those with no point or with all points in one of
the sets. -/
theorem mem_singleSub_valueParts (hQ : ∀ i, IsOpen (Q i)) {d : Local.Index n}
    {L : SimplexCategoryᵒᵖ} (σ : ((fieldBord D).obj d).obj L) :
    (singleSub (isPartProperty_valueParts hQ)).Mem σ ↔
      IsEmpty (StructuredFamily.family (σ : StructuredFamily (fieldStructure D) _ _ _)).total ∨
        ∃ i, ∀ p, valuePoint (Q i) (σ : StructuredFamily (fieldStructure D) _ _ _) p := by
  refine (Tower.mem_singleSub_iff (isPartProperty_valueParts hQ) fun W _ hW h ↦ ?_).trans
    ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure D) _ _ _)).total.eq_empty_or_nonempty with he | hne
    · exact Or.inl fun p _ ↦ eq_empty_iff_forall_notMem.1 he p.1 p.2
    · exact (h hne).imp (fun h' p _ ↦ h' p (hW p.2)) fun ⟨i, h'⟩ ↦ ⟨i, fun p _ ↦ h' p (hW p.2)⟩
  · exact h.imp (fun h ↦ ⟨fun p ↦ h p trivial⟩) fun ⟨i, h⟩ ↦ ⟨i, fun p ↦ h p trivial⟩
  · exact h.imp (fun h p _ ↦ h.false p) fun ⟨i, h⟩ ↦ ⟨i, fun p _ ↦ h p⟩

end CobordismSingularities.Excision
