import Canon.CobordismLow.DimensionOne.Proofs.Open.OpenKan
import Canon.CobordismLow.Structured.Proofs.One.Circles.Setting
import Canon.CobordismLow.Structured.Proofs.Stage.HornFill

/-!
# The spaces of bordisms with fields and without compact pieces are Kan complexes

A horn of families with fields is filled by pulling any filler back along a retraction of the
simplex onto the horn, so each member of the new filler is a member of a face.  Hence conditions
on members cut out Kan complexes, among them having no compact piece.

## Main results

* `CobordismLow.DimensionOne.kanComplex_of_sameFieldMember`: conditions on members cut out Kan
  complexes.
* `CobordismLow.DimensionOne.kanComplex_openFieldBord`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

namespace CobordismLow.DimensionOne

variable {D : FieldType 1} {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

/-- A subcomplex of the bordisms with fields is a Kan complex if it contains every pullback of a
simplex each member of which is a member of a face in the subcomplex. -/
theorem kanComplex_of_sameFieldMember {d : Index} (A : ((fieldBord D).obj d).Subcomplex)
    (hA : ∀ {l : ℕ} (y : ((fieldBord D).obj d) _⦋l⦌),
      (∀ s, ∃ (a : SimplexCategory) (x : ((fieldBord D).obj d).obj (op a)) (t : _),
        x ∈ A.obj (op a) ∧ StructuredFamily.SameFieldMember y s x t) → y ∈ A.obj _) :
    SSet.KanComplex (A : SSet.{0}) := by
  have := kanComplex_fieldBord_obj D d
  refine Stage.kanComplex_of_pullback A (fun {l} ρ x ↦ pullField (a := ⦋l⦌) (b := ⦋l⦌) ρ x)
    (fun {l} ρ x j hj ↦ ?_) fun {l} ρ x hρ ↦ hA _ fun s ↦ ?_
  · exact ((pullField_map (b := ⦋l + 1⦌) (SimplexCategory.δ j) _).symm.trans
      ((pullField_pullField _ ρ x).trans (by rw [hj]))).trans
        (pullField_map (b := ⦋l + 1⦌) (SimplexCategory.δ j) x)
  · obtain ⟨j, hj, t, ht⟩ := hρ s
    refine ⟨⦋l⦌, _, t, hj, (sameFieldMember_pullField (a := ⦋l + 1⦌) (b := ⦋l + 1⦌) ρ x s).trans ?_⟩
    rw [ht]
    exact (StructuredFamily.sameFieldMember_reindex (b := ⦋l + 1⦌) x _ _).symm

/-- The values of the bordisms with fields without compact pieces are Kan complexes. -/
theorem kanComplex_openFieldBord (D : FieldType 1) (d : Index) :
    SSet.KanComplex ((openFieldBord D).obj d) :=
  kanComplex_of_sameFieldMember ((openFieldSub D).set d) fun _ h ↦
    HasNoCompactPiece.of_sameMember fun s ↦ by
      obtain ⟨a, x, t, hx, hs⟩ := h s
      exact ⟨_, _, t, hs.1, hx⟩

end CobordismLow.DimensionOne
