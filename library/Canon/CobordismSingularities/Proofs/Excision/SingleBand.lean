import Canon.CobordismSingularities.Collar.Proofs.AttachLabels
import Canon.CobordismSingularities.Proofs.Excision.LinkedClasses
import Canon.CobordismSingularities.Proofs.Excision.ValueParts

/-!
# The families inside one allowed set, label by label

Let the allowed parts be those inside an open set of points with values for the lower part or
inside one of open sets, one for each label.  In a class of families those inside one allowed
set are the union of the families in the lower set and the families in the set of one label; when
the sets of two labels are disjoint the latter meet only in empty families, which lie in the
lower part.  So in a class with a linkage this union includes locally in the linked narrow
families.

## Main definitions

* `CobordismSingularities.Excision.labelSets Q₀ Q`: the family of sets.
* `CobordismSingularities.Excision.valueSetSub Q hQ Z`: the members of a class in one set.

## Main results

* `CobordismSingularities.Excision.attached_valueSetSub`: the union is the single part.
* `CobordismSingularities.Excision.isLocal_attached_valueSetSub_le`: the Gamma step.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow
open CobordismLow.Tower (pointSub singleSub)
open Collar (attached)

variable {n : ℕ} {D : FieldType n} {J : Type}

/-- The members of a class all of whose points lie, with their values, in an open set. -/
def valueSetSub (Q : Set (Canon.Bordism.Ambient n × D.Value)) (hQ : IsOpen Q)
    (Z : Local.Sub (fieldBord D)) : Local.Sub (fieldBord D) :=
  Local.Sub.inter (pointSub (isPointProperty_valuePoint hQ)) Z

variable (Q₀ : Set (Canon.Bordism.Ambient n × D.Value))
  (Q : J → Set (Canon.Bordism.Ambient n × D.Value))

/-- The set of the lower part and those of the labels. -/
def labelSets (i : Option J) : Set (Canon.Bordism.Ambient n × D.Value) :=
  i.elim Q₀ Q

variable {Q₀ Q} (hQ₀ : IsOpen Q₀) (hQ : ∀ x, IsOpen (Q x))

include hQ₀ hQ in
/-- All the sets are open. -/
theorem isOpen_labelSets : ∀ i, IsOpen (labelSets Q₀ Q i) :=
  fun i ↦ i.rec hQ₀ hQ

variable (Z : Local.Sub (fieldBord D))

/-- The members inside one allowed set are those in the lower set and those in the set of one
label. -/
theorem attached_valueSetSub :
    attached (valueSetSub Q₀ hQ₀ Z) (fun x ↦ valueSetSub (Q x) (hQ x) Z) =
      Local.Sub.inter (singleSub (isPartProperty_valueParts (isOpen_labelSets hQ₀ hQ))) Z := by
  have hL := isOpen_labelSets hQ₀ hQ
  refine Local.Sub.ext fun σ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with h | ⟨x, h⟩
    · exact ⟨(mem_singleSub_valueParts hL σ).2 (Or.inr ⟨none, h.1⟩), h.2⟩
    · exact ⟨(mem_singleSub_valueParts hL σ).2 (Or.inr ⟨some x, h.1⟩), h.2⟩
  · rcases (mem_singleSub_valueParts hL σ).1 h.1 with he | ⟨_ | x, hp⟩
    · exact Or.inl ⟨fun p ↦ he.false p |>.elim, h.2⟩
    · exact Or.inl ⟨hp, h.2⟩
    · exact Or.inr ⟨x, hp, h.2⟩

variable {R : Linkage D} {Z}

include hQ in
/-- The union lies in the linked narrow members of the class. -/
theorem attached_valueSetSub_le :
    attached (valueSetSub Q₀ hQ₀ Z) (fun x ↦ valueSetSub (Q x) (hQ x) Z) ≤
      Local.Sub.inter
        (linkedNarrowSub R (isPartProperty_valueParts (isOpen_labelSets hQ₀ hQ))) Z :=
  (attached_valueSetSub hQ₀ hQ Z).trans_le (le_linkedNarrowSub_inter _ le_rfl)

include hQ in
/-- **The Gamma step, label by label.** In a class with a linkage the union of the lower part and
the parts of the labels includes locally in the linked narrow members. -/
theorem isLocal_attached_valueSetSub_le (hZ : IsExcisionClass Z) (hlabel : HasLinkedLabels R Z)
    (hsplit : IsSplitClosed R Z) :
    Local.IsLocal (Local.Sub.homOfLE (attached_valueSetSub_le (R := R) hQ₀ hQ (Z := Z))) := by
  have key : ∀ {A : Local.Sub (fieldBord D)}
      (_ : Local.Sub.inter (singleSub (isPartProperty_valueParts (isOpen_labelSets hQ₀ hQ))) Z = A)
      (h : A ≤ Local.Sub.inter
        (linkedNarrowSub R (isPartProperty_valueParts (isOpen_labelSets hQ₀ hQ))) Z),
      Local.IsLocal (Local.Sub.homOfLE h) := by
    rintro _ rfl h
    exact isLocal_singleSub_le_linkedNarrowSub_of_split _ hZ hlabel hsplit h
  exact key (attached_valueSetSub hQ₀ hQ Z).symm _

end CobordismSingularities.Excision
