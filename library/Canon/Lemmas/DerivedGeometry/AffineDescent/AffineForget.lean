import Canon.Lemmas.DerivedGeometry.AffineDescent.CopowerModels
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Calculus

/-!
# Slices over an affine are affine

For a strongly initial vertex of a left fibration over animated algebras, the map that forgets the
edge out of it is affine.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat CoherentNerve CommDGAlgCat

noncomputable section

namespace DerivedGeometry.AffineDescent

variable {k : Type u} [CommRing k] [Algebra ℚ k] {L : SSet.{u + 1}}
  {r : L ⟶ animatedAlgebras k}

/-- **Slices of an affine are affine.** -/
theorem isAffineMorphism_forget (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hr : leftFibrations r) {x : L _⦋0⦌} (hx : IsStronglyInitial x) (b : L _⦋0⦌) :
    IsAffineMorphism (altSlice.forget (SSet.const b : Δ[0] ⟶ L)) := by
  have := animatedAlgebras.quasicategory k
  have := hr.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration r
  refine isAffineMorphism_iff_forall_underObjects.2 fun a => ?_
  obtain ⟨ιa, hιa, ha⟩ := exists_slice_vertex a
  obtain ⟨ιb, hιb, hb⟩ := exists_slice_vertex b
  obtain ⟨R, ⟨ix⟩⟩ := exists_model hT (r.app _ x)
  obtain ⟨f⟩ := hx.nonempty_edge ((altSlice.forget (SSet.const b : Δ[0] ⟶ L)).app _ ιb)
  obtain ⟨E, ib, hE⟩ := exists_modelledMap_incl hT (f.map r) ix
  obtain ⟨F, ia, v, i₁, i₂, iv, -, -, ⟨z, hz, -⟩, -, -⟩ := exists_coproduct_push hT hr hx
    (altSlice.leftFibrations_forget _) (altSlice.leftFibrations_forget _) hιa hιb ix E ib
    (β := edgeClass f) hE
  rw [← ha]
  exact (exists_isStronglyInitial_pullback_iff (altSlice.leftFibrations_forget _) hιa _).1 ⟨z, hz⟩

end DerivedGeometry.AffineDescent

end
