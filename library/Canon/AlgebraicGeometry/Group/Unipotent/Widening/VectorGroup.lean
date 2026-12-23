import Canon.AlgebraicGeometry.Group.Unipotent
import Mathlib.Algebra.Field.Equiv
import Mathlib.Algebra.Ring.Int.Field

open CategoryTheory

namespace AlgebraicGeometry.VectorGroupWidening

/-- `G_a^1` over `Spec ℤ` is a vector group.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2); Bhatt, Abelian varieties, Example 1.2.5.
Catalogue: nt-def-vector-group. -/
theorem isVectorGroup_vectorGroup_spec_int :
    GroupScheme.IsVectorGroup (GroupScheme.vectorGroup (Spec (.of ℤ)) 1) :=
  ⟨1, Iso.refl _, by dsimp; infer_instance⟩

/-- The assumption that is dropped fails at this instance: `Spec ℤ` is not isomorphic to the
spectrum of any field (`Spec` is fully faithful, so such an isomorphism would make `ℤ` a field).
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2); Bhatt, Abelian varieties, Example 1.2.5.
Catalogue: nt-def-vector-group. -/
theorem not_exists_field_spec_iso_spec_int :
    ¬ ∃ (k : Type) (_ : Field k), Nonempty (Spec (.of ℤ) ≅ Spec (.of k)) := by
  rintro ⟨k, _, ⟨e⟩⟩
  let f : CommRingCat.of k ≅ CommRingCat.of ℤ := (Spec.fullyFaithful.preimageIso e).unop
  exact Int.not_isField
    (MulEquiv.isField (Field.toIsField k) f.symm.commRingCatIsoToRingEquiv.toMulEquiv)

/-- The witness of width for the vector-group declarations: `G_a^1` over `Spec ℤ`, a base that is
the spectrum of no field, is a vector group.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2); Bhatt, Abelian varieties, Example 1.2.5.
Catalogue: nt-def-vector-group. -/
theorem isVectorGroup_widening :
    GroupScheme.IsVectorGroup (GroupScheme.vectorGroup (Spec (.of ℤ)) 1) ∧
      ¬ ∃ (k : Type) (_ : Field k), Nonempty (Spec (.of ℤ) ≅ Spec (.of k)) :=
  ⟨isVectorGroup_vectorGroup_spec_int, not_exists_field_spec_iso_spec_int⟩

/-- One instance over a field: `G_a^1` over `Spec ℚ` is a vector group, by the same reflexive term
as over `Spec ℤ`.
Original citation: Poonen (2017), Rational points on varieties, §5.4.1.
See more: Gille, Introduction to reductive group schemes over rings, §3.2 (Lemma 3.2.1, Remarks
3.2.2); Bhatt, Abelian varieties, Example 1.2.5.
Catalogue: nt-def-vector-group. -/
theorem isVectorGroup_vectorGroup_spec_rat :
    GroupScheme.IsVectorGroup (GroupScheme.vectorGroup (Spec (.of ℚ)) 1) :=
  ⟨1, Iso.refl _, by dsimp; infer_instance⟩

end AlgebraicGeometry.VectorGroupWidening
