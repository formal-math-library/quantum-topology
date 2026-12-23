import Canon.CobordismLow.DimensionOne.Proofs.Circles.Pullback
import Canon.CobordismLow.Structured.Proofs.Opens.Fields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.KanFields

/-!
# One-dimensional bordisms with fields, and those without compact pieces

Framings and tangential structures are fields of tangential values; here are, for any kind of
field, the diagram of the continuous one-dimensional bordisms with such fields, its part without
compact pieces, and pullbacks of fields along continuous maps of parameters.

## Main definitions

* `CobordismLow.DimensionOne.fieldBord`: the continuous bordisms with fields of a kind.
* `CobordismLow.DimensionOne.openFieldBord`, `openFieldι`: those without compact pieces.
* `CobordismLow.DimensionOne.pullField`: pullback along a continuous map of parameters.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat

namespace CobordismLow.DimensionOne

open Local

/-- The continuous one-dimensional bordisms with fields of a kind, as a diagram. -/
noncomputable abbrev fieldBord (D : FieldType 1) : Diagram :=
  Opens.fieldBord D

/-- The simplices of the bordisms with fields without compact pieces. -/
noncomputable def openFieldSub (D : FieldType 1) : Local.Sub (fieldBord D) :=
  Local.Sub.ofMem (fun {_ _} σ ↦ HasNoCompactPiece σ.1) (fun _ _ h ↦ h.reindex _ _ _)
    fun _ _ _ h ↦ (h.reindex _ _ _).reindex _ _ _

/-- The bordisms with fields without compact pieces, as a diagram. -/
noncomputable abbrev openFieldBord (D : FieldType 1) : Diagram :=
  (openFieldSub D).toDiagram

/-- The inclusion of the bordisms with fields without compact pieces. -/
noncomputable abbrev openFieldι (D : FieldType 1) : openFieldBord D ⟶ fieldBord D :=
  (openFieldSub D).ι

/-- The values of the bordisms with fields are Kan complexes. -/
theorem kanComplex_fieldBord_obj (D : FieldType 1) (d : Index) :
    SSet.KanComplex ((fieldBord D).obj d) :=
  Canon.kanComplex_fieldStructure D (Bridge.toCanonGamma.obj d.1, d.2)

variable {n m : ℕ} {k : Fin n → ℕ} {a b c : SimplexCategory} {D : FieldType n}

/-- The pullback of a field along a continuous map of parameters. -/
noncomputable def pullTangentField
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (σ : BordismFamily n m k b.len) (φ : TangentField D σ.total) :
    TangentField D (pullFamily u σ).total where
  value p := φ.value (pullPoint u σ p)
  continuous_value := φ.continuous_value.comp (continuous_pullPoint u σ)
  isAdmissible p := by
    rw [show verticalTangent (pullFamily u σ).total p.1 =
        verticalTangent σ.total (p.1.1, u p.1.2) by
      simp only [verticalTangent, fibre_total_pullFamily]]
    exact φ.isAdmissible (pullPoint u σ p)

/-- The pullback of a family with fields along a continuous map of parameters. -/
noncomputable def pullField
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (σ : StructuredFamily (fieldStructure D) m k b) :
    StructuredFamily (fieldStructure D) m k a :=
  ⟨pullFamily u σ.1, pullTangentField u σ.1 σ.2⟩

/-- Pullbacks of families with fields compose. -/
theorem pullField_pullField (v : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex c.len))
    (σ : StructuredFamily (fieldStructure D) m k c) :
    pullField v (pullField u σ) = pullField (u.comp v) σ :=
  rfl

/-- The pullback along an affine map of simplices is the simplicial map, for families with
fields. -/
theorem pullField_map (f : a ⟶ b) (σ : StructuredFamily (fieldStructure D) m k b) :
    pullField (Canon.TopologicalSimplex.map f) σ = σ.reindex some (fun _ ↦ OrderHom.id) f :=
  StructuredFamily.eq_of_value_eq (pullFamily_map f σ.1) fun _ _ _ ↦ rfl

/-- A pullback has at each parameter the member of the family at the image, with the same values. -/
theorem sameFieldMember_pullField
    (u : C(Canon.TopologicalSimplex a.len, Canon.TopologicalSimplex b.len))
    (σ : StructuredFamily (fieldStructure D) m k b) (s : Canon.TopologicalSimplex a.len) :
    (pullField u σ).SameFieldMember s σ (u s) :=
  ⟨⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ Iff.rfl⟩, fun _ _ _ ↦ rfl⟩

end CobordismLow.DimensionOne
