import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Patches
import Canon.CobordismLow.Structured.Proofs.Opens.Fields

/-!
# Fields on families of patches

A value at each point of the domains of placed patches, continuous there and admissible on the
images of the derivatives, gives a field on the family of the patches over every simplex of
parameters, naturally in the simplex.  This serves patches of any dimension and fields of any
kind.

## Main definitions

* `CobordismGeneral.Values.patchField`: the family with its field.

## Main results

* `CobordismGeneral.Values.value_patchField`: the value at a point of a patch.
* `CobordismGeneral.Values.patchField_comp_map`: naturality in the simplex of parameters.
* `CobordismGeneral.Values.labelled_eq_patchField`: labelled families are a special case.
-/

open CategoryTheory Set Function Canon.Bordism
open CobordismLow (Patches MovingGrid)
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismGeneral.Values

variable {P : Type*} [TopologicalSpace P] [T2Space P] {n m : ℕ} {k : Fin n → ℕ} {D : FieldType n}
  {A : Patches P n m} {G : MovingGrid P k} (hA : A.IsPlaced G)
  {v : Fin A.num → (Fin n → ℝ) × P → D.Value} (hv : ∀ i, ContinuousOn (v i) (A.dom i))
  (hv' : ∀ i, ∀ q ∈ A.dom i, D.IsAdmissible
    ((LinearMap.range (A.deriv i q).toLinearMap).map (inclLinear n A.coords).toLinearMap) (v i q))
  {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

/-- The family of placed patches with the given values as field. -/
def patchField : StructuredFamily (fieldStructure D) m k a :=
  ⟨hA.family g, ({
    value := fun p ↦ v (hA.paramOf g p).1 ((hA.paramOf g p).2.1, g (hA.paramOf g p).2.2)
    continuous_value := continuous_iff_continuousAt.2 fun p ↦
      ((hA.continuousAt_comp g (F := v) hv (hA.paramOf_mem g p).1).comp
        (hA.continuous_paramOf g).continuousAt :)
    isAdmissible := fun p ↦ by
      obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff g p.1).1 p.2
      have htan : verticalTangent (hA.family g).total p.1 =
          (LinearMap.range (A.deriv i (u, g p.1.2)).toLinearMap).map
            (inclLinear n A.coords).toLinearMap :=
        (congrArg (fun M ↦ verticalTangent M p.1) (hA.total_family g)).trans
          (hA.verticalTangent_piece g _ trivial hu he)
      rw [htan, hA.paramOf_eq g p hu he]
      exact hv' i _ hu } : TangentField D (hA.family g).total)⟩

/-- The value of the field at a point of a patch. -/
theorem value_patchField (p : (patchField hA hv hv' g).family.total) {i : Fin A.num}
    {u : Fin n → ℝ} (hu : (u, g p.1.2) ∈ A.dom i) (he : A.point i (u, g p.1.2) = p.1.1) :
    value (patchField hA hv hv' g) p = v i (u, g p.1.2) := by
  change v (hA.paramOf g p).1 ((hA.paramOf g p).2.1, g (hA.paramOf g p).2.2) = _
  rw [hA.paramOf_eq g p hu he]

/-- The family with its field is natural in the simplex of parameters. -/
theorem patchField_comp_map (f : b ⟶ a) :
    patchField hA hv hv' (g.comp (Canon.TopologicalSimplex.map f)) =
      (patchField hA hv hv' g).reindex some (fun _ ↦ OrderHom.id) f := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_))
    fun p hp hp' ↦ ?_
  · change (p ∈ A.piece (g.comp (Canon.TopologicalSimplex.map f)) fun i ↦ A.label i = β) ↔ _
    refine (A.mem_piece_iff _ _ p).trans ⟨?_, ?_⟩
    · rintro ⟨i, u, hi, hu, he⟩
      refine ⟨?_, β, rfl, (A.mem_piece_iff g (fun i ↦ A.label i = β) _).2 ⟨i, u, hi, hu, he⟩⟩
      change timeParam p ∈ (G.grid (g.comp (Canon.TopologicalSimplex.map f))).box
      have ht : timeParam p =
          (A.time i (u, g (Canon.TopologicalSimplex.map f p.2)), p.2) := by
        rw [timeParam, ← he]; rfl
      rw [ht]
      exact (G.mem_box_grid _).2 (hA.mem_span hu)
    · rintro ⟨-, β', hβ, hp⟩
      obtain ⟨i, u, hi, hu, he⟩ := (A.mem_piece_iff g (fun i ↦ A.label i = β') _).1 hp
      exact ⟨i, u, hi.trans (Option.some_injective _ hβ), hu, he⟩
  · obtain ⟨i, u, hu, he⟩ := (hA.mem_total_family_iff _ p).1 hp
    refine (value_patchField hA hv hv' _ ⟨p, hp⟩ hu he).trans ?_
    exact (value_patchField hA hv hv' g
      (CobordismLow.Opens.basePoint (patchField hA hv hv' g) some (fun _ ↦ OrderHom.id) f ⟨p, hp'⟩)
      hu he).symm

/-- The labelled family of patches is the field of the pushed frames and the labels. -/
theorem labelled_eq_patchField {A : Patches P n m} (hA : A.IsPlaced G)
    {tag : Fin A.num → (Fin n → ℝ) × P → Fin n → Generation.Coord n}
    (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
    (g : C(Canon.TopologicalSimplex a.len, P))
    {v : Fin A.num → (Fin n → ℝ) × P → (labelType n).Value}
    (hv : ∀ i, ContinuousOn (v i) (A.dom i))
    (hv' : ∀ i, ∀ q ∈ A.dom i, (labelType n).IsAdmissible
      ((LinearMap.range (A.deriv i q).toLinearMap).map (inclLinear n A.coords).toLinearMap) (v i q))
    (h : ∀ i q, v i q = ((fun j ↦ inclLinear n A.coords (A.deriv i q (A.frame i q j))), tag i q)) :
    Sites.labelled hA ha g = patchField hA hv hv' g :=
  (Sites.eq_labelled hA ha g rfl (fun _ ↦ rfl) fun i _ p hu he ↦
    (value_patchField hA hv hv' g p hu he).trans (h i _)).symm

end CobordismGeneral.Values
