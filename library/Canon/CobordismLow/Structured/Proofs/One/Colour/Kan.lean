import Canon.CobordismLow.Structured.Proofs.One.Colour.Constant
import Canon.CobordismLow.Structured.Proofs.One.Open.FieldKan

/-!
# The open bordisms with constant colours form Kan complexes

Having no compact piece and colours constant along components are conditions on members, so they
cut out Kan complexes of bordisms with structures.

## Main definitions

* `CobordismLow.DimensionOne.constantColourPart`: the open bordisms with constant colours.

## Main results

* `CobordismLow.DimensionOne.kanComplex_constantColourPart`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism

namespace CobordismLow.DimensionOne

variable {D : FieldType 1} {m : ℕ} {k : Fin 1 → ℕ} {a b : SimplexCategory}

variable {P : Type} [MulAction (Matrix.orthogonalGroup (Fin 1) ℝ) P] [TopologicalSpace P]
  [ContinuousConstSMul (Matrix.orthogonalGroup (Fin 1) ℝ) P]

/-- Families whose members are members of families with constant colours have constant colours. -/
theorem IsColourConstant.of_sameFieldMember
    {y : StructuredFamily (fieldStructure (structureClassType 1 P)) m k b}
    (h : ∀ s, ∃ (a : SimplexCategory)
      (x : StructuredFamily (fieldStructure (structureClassType 1 P)) m k a) (t : _),
      IsColourConstant x ∧ y.SameFieldMember s x t) :
    IsColourConstant y := by
  intro s e e' he he' hc
  obtain ⟨a, x, t, hx, hs, hv⟩ := h s
  have he₁ := (hs.mem_total_iff e).1 he
  have he₁' := (hs.mem_total_iff e').1 he'
  obtain ⟨u, v, v', hu, hu'⟩ := hx t e e' he₁ he₁' (memberAt_eq_of_sameMember hs ▸ hc)
  exact ⟨u, v, v', (hv e he he₁).trans hu, (hv e' he' he₁').trans hu'⟩

/-- The reindexed families of a family with constant colours have constant colours. -/
theorem IsColourConstant.reindex
    {σ : StructuredFamily (fieldStructure (structureClassType 1 P)) m k b}
    (h : IsColourConstant σ) (f : a ⟶ b) :
    IsColourConstant (σ.reindex some (fun _ ↦ OrderHom.id) f) :=
  IsColourConstant.of_sameFieldMember fun s ↦
    ⟨b, σ, _, h, StructuredFamily.sameFieldMember_reindex σ f s⟩

variable (P) in
/-- The open bordisms with constant colours. -/
noncomputable def constantColourPart (d : Index) :
    ((fieldBord (structureClassType 1 P)).obj d).Subcomplex where
  obj _ := {σ | HasNoCompactPiece σ.1 ∧ IsColourConstant σ}
  map f _ h := ⟨h.1.reindex _ _ _, h.2.reindex f.unop⟩

/-- The open bordisms with constant colours form a Kan complex. -/
theorem kanComplex_constantColourPart (d : Index) :
    SSet.KanComplex (constantColourPart P d : SSet.{0}) :=
  kanComplex_of_sameFieldMember (constantColourPart P d) fun _ h ↦
    ⟨HasNoCompactPiece.of_sameMember fun s ↦ by
      obtain ⟨a, x, t, hx, hs⟩ := h s
      exact ⟨_, _, t, hs.1, hx.1⟩,
    IsColourConstant.of_sameFieldMember fun s ↦ by
      obtain ⟨a, x, t, hx, hs⟩ := h s
      exact ⟨a, x, t, hx.2, hs⟩⟩

end CobordismLow.DimensionOne
