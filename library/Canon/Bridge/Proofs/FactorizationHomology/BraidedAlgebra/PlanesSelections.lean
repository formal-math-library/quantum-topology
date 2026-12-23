/-
Morphisms that select planes are read as selections.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesComparison

/-!
# Selections in the algebra of planes

A morphism of families of planes whose members are selected planes with identity components goes
to the renumbering of half planes, whose value is a selection of the variables.  So the data of
coherent comparisons extend to all families of surfaces with identifications at projections.

* `HalfPlane.exists_planesMor_eq_inert`: the translation of a selection is a renumbering.
* `HalfPlane.ValComparison.hasSelections_planesPseudo`: selections are read as selections.
-/

universe w u

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

open Disk2Op PrTensor PrTensor.PrOp.Fam

/-- The translation of a selection of planes is a renumbering. -/
theorem exists_planesMor_eq_inert {m n : ℕ} (φ : planes.{u} m ⟶ planes.{u} n)
    (s : Fin n → Fin m) (h₁ : ∀ j, φ.1 (s j) = Sum.inr ⟨j, 𝟙 (Surface.plane.{u} false)⟩)
    (h₂ : ∀ i j, OperadicNerve.Fam.Hom.index φ i = some j → i = s j) :
    ∃ h : Mor.IsInert (OperadicNerve.Fam.Hom.index φ), planesMor φ = Mor.inert _ h := by
  refine ⟨fun j => ⟨s j, OperadicNerve.Fam.Hom.index_of_eq_inr φ (h₁ j), fun i hi => h₂ i j hi⟩,
    Mor.ext rfl fun i x hi hi' z => ?_⟩
  obtain rfl := h₂ i x hi'
  have hid : planeMemberMap φ (s x) = id := by
    simp [planeMemberMap, h₁ x, planeComplexMap_id]
  rw [disc_planesMor, hid, id_eq, spreadDisc.symm_apply_apply]
  exact (Mor.disc_inert _ _ hi' z).symm

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {σ : DiscCocone k A.carrier A.carrier orientation} {ψ : σ.oneDisc whole ≅ 𝟭 A.carrier}

/-- The data on families of planes read selections as selections. -/
theorem ValComparison.hasSelections_planesPseudo (V : ValComparison σ ψ) :
    V.planesPseudo.HasSelections := fun {m n} f s h₁ h₂ => by
  obtain ⟨h, e⟩ := exists_planesMor_eq_inert f s h₁ h₂
  refine ⟨eqToIso (congrArg (fun g => (Val σ m n).obj ⟨g⟩) e) ≪≫ inertAt σ ψ _ h ≪≫
    eqToIso (Functor.pi_ext _ _ fun j => ?_)⟩
  exact congrArg (fun i : Fin m => Pi.eval (fun _ : Fin m => A.carrier) i)
    (h₂ _ j (h j).choose_spec.1)

end FactorizationHomology.Bridge.HalfPlane

end
