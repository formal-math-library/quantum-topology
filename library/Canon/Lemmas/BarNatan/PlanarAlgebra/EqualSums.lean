/-
Formal sums of curves in the disc up to planar isotopy.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.Isotopies
import Canon.Lemmas.BarNatan.EmbeddedLocal.TwoCircles
import Canon.Lemmas.BarNatan.PlanarAlgebra.Relabelled

/-!
# Formal sums up to planar isotopy

Formal sums of curves in the disc are equal up to planar isotopy if and only if they have the same
summands, up to their order and up to homeomorphisms of the disc that keep the points of the circle.
So equality up to planar isotopy is finer than isomorphism.

## Main results

* `RefinedNotions.isRelabelled_ofSum_iff`: equal formal sums.
* `RefinedNotions.exists_iso_not_isRelabelled`: isomorphic formal sums that are not equal.
-/

open CategoryTheory Set BarNatan BarNatan.EmbeddedCob3

noncomputable section

namespace RefinedNotions

variable {B : Set ℂ}

/-- The complex with the formal sum `M` in degree zero and nothing else. -/
def ofSum (M : Mat_ (EmbeddedCob3l B)) : Kom (Mat_ (EmbeddedCob3l B)) :=
  ⟨(HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M, 0, 0, fun i hi =>
    HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i (by
      rcases hi with hi | hi <;> omega)⟩

/-- **Formal sums are equal up to planar isotopy** if and only if they have the same summands up to
their order and up to homeomorphisms of the plane that keep the points of the unit circle. -/
theorem isRelabelled_ofSum_iff {k : ℕ} {b : Fin k → ℂ} (hb : StrictMono fun i => (b i).arg)
    (hn : ∀ i, ‖b i‖ = 1) (hB : range b = B) {M N : Mat_ (EmbeddedCob3l B)} :
    IsRelabelled (planarIsotopies B) (ofSum M) (ofSum N) ↔
      ∃ σ : M.ι ≃ N.ι, ∀ a, ∃ e : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ = 1 → e z = z) ∧
        e '' curve (M.X a).as = curve (N.X (σ a)).as := by
  have := EmbeddedLocal.isEquivalence_forget hb hB hn
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨σ, hσ, -⟩ : relabelling (planarIsotopies B) (X := M) (Y := N) (i.hom.hom.f 0) := hi 0
    refine ⟨σ, fun a => ?_⟩
    obtain ⟨e, he, h, -⟩ := (planarIsotopies_iff hb hB).1 (hσ a)
    exact ⟨e, he, h⟩
  · rintro ⟨σ, h⟩
    choose e he h using h
    choose i hi _ using fun a => exists_iso_planarIsotopies hb hB (he a) (h a)
    refine ⟨ObjectProperty.isoMk _ ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso
      (matIsoOfEquiv σ i)), fun r => ?_⟩
    by_cases hr : r = 0
    · subst hr
      have h1 : ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map
          (matIsoOfEquiv σ i).hom).f 0 = (matIsoOfEquiv σ i).hom := by
        simp [HomologicalComplex.single]
      exact h1 ▸ relabelling_matIsoOfEquiv σ i hi
    · have h0 : ∀ M : Mat_ (EmbeddedCob3l B), IsEmpty ((ofSum M).obj.X r).ι := fun M =>
        isEmpty_ι_of_isZero (fun _ h => Cob3l.not_isZero _
          ((EmbeddedCob3l.forget hb hB).map_isZero h))
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M r hr)
      have := h0 M
      have := h0 N
      exact relabelling_of_isEmpty _

/-- **Isomorphic formal sums need not be equal up to planar isotopy**: two circles beside each other
and two concentric circles. -/
theorem exists_iso_not_isRelabelled : ∃ M N : Mat_ (EmbeddedCob3l ∅), Nonempty (M ≅ N) ∧
    ¬ IsRelabelled (planarIsotopies ∅) (ofSum M) (ofSum N) := by
  obtain ⟨X, Y, ⟨i⟩, h⟩ := EmbeddedLocal.exists_iso_forall_image_ne
  refine ⟨(Mat_.embedding _).obj X, (Mat_.embedding _).obj Y, ⟨(Mat_.embedding _).mapIso i⟩,
    fun hXY => ?_⟩
  obtain ⟨σ, hσ⟩ := (isRelabelled_ofSum_iff (b := Fin.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (range_eq_empty _)).1 hXY
  obtain ⟨e, he, heX⟩ := hσ PUnit.unit
  exact h e he heX

end RefinedNotions

end
