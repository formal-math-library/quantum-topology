import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Family
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Slots
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.ClassicalLanglands.Mukai.ModelTransport
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift
import Canon.Lemmas.InfinityCat.SegalOfLocalization
import Canon.Lemmas.InfinityCat.TransportTensor

/-!
# The Segal conditions of a family of derived categories of quasi-coherent sheaves

In a family of derived categories of quasi-coherent sheaves the fibre over a scheme and `n` points
is the localization of the `n`-tuples of K-flat complexes at the tuples of quasi-isomorphisms, and
transport along `ρ^j` restricts to the `j`-th entry.  So for `n = 0, 2, 3` that fibre is the `n`-th
power of the fibre over one point.

## Main results

* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isEquivalence_toUnit`: no points.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isEquivalence_lift_rho`: two points.
* `AlgebraicGeometry.Scheme.IsDerivedQCohFamily.isEquivalence_lift_rho₃`: three points.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat InfinityCat.RelativeLocalization
  MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {L : nerve (KFlatTuple P) ⟶ E} {q : E ⟶ operatorBase P} (h : IsDerivedQCohFamily P L q)

open KFlatTuple

/-- The class of tuples of quasi-isomorphisms on one scheme. -/
abbrev kFlatTupleQuasiIso (X : Scheme.{u}) (n : ℕ) :
    MorphismProperty (Fin n → (isKFlatQuasicoherent X).FullSubcategory) :=
  MorphismProperty.pi fun _ => kFlatQuasiIso X

include h

/-- The localization of a family, at the vertical class. -/
theorem IsDerivedQCohFamily.isLocalizationAt_verticalQuasiIso :
    IsLocalizationAt (nerveEdges (verticalQuasiIso P)) L :=
  have : Quasicategory E := h.isLocalization.1
  (isLocalizationAt_verticalQuasiIso_iff P L).2 h.isLocalization

/-- The fibre over a scheme and `n` points is the localization of the tuples at the tuples of
quasi-isomorphisms. -/
theorem IsDerivedQCohFamily.isLocalizationAt_tupleFunctor (X : P.FullSubcategory) (n : ℕ) :
    IsLocalizationAt (nerveEdges (kFlatTupleQuasiIso X.obj.left n))
      (nerveMap (tupleFunctor X n) ≫
        fibreLift h.comp_proj ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})) := by
  have : Quasicategory E := h.isLocalization.1
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of n) : _ × FinPtd.{u + 1}))
  have hW := isStableVertical_verticalQuasiIso (P := P)
  have hl := isLocalizationAt_fibreLift (fun A {_} f => exists_isStronglyCocartesian A f) hW
    h.comp_proj h.isLocalizationAt_verticalQuasiIso ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})
  let e := (tupleFunctor X n).asEquivalence
  have hiso' : ∀ {i : P.FullSubcategoryᵒᵖ × FinPtd.{u + 1}} {a b : (proj.{u} (P := P)).Fiber i}
      (f : a ⟶ b) [IsIso f], verticalQuasiIso P f.1 := fun {i a b} f hf => by
    have : IsIso f.1 := inferInstanceAs (IsIso (Functor.Fiber.fiberInclusion.map f))
    obtain ⟨a, rfl⟩ := a
    exact hW.iso f.1 f.2
  have hiso {a b : (proj.{u} (P := P)).Fiber ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})}
      (f : a ⟶ b) [IsIso f] : verticalQuasiIso P f.1 := hiso' f
  refine isLocalizationAt_nerveMap_comp_of_deformation hl (tupleFunctor X n) e.inverse
    (fun K K' φ hφ => (verticalQuasiIso_ofHoms_iff φ).2 hφ)
    (fun a b f hf => (verticalQuasiIso_ofHoms_iff (e.inverse.map f)).1 ?_) e.unit (fun K i => ?_)
    e.counitInv fun a => hiso (e.counitInv.app a)
  · change verticalQuasiIso P ((tupleFunctor X n).map (e.inverse.map f)).1
    rw [show (tupleFunctor X n).map (e.inverse.map f) =
      e.counit.app a ≫ f ≫ e.counitInv.app b from e.fun_inv_map a b f]
    exact hW.comp _ _ (hiso (e.counit.app a)) (hW.comp f.1 _ hf (hiso (e.counitInv.app b)))
  · change QuasiIso (e.unit.app K i).hom
    have : IsIso (e.unit.app K i).hom := inferInstanceAs (IsIso
      ((Pi.eval _ i ⋙ (isKFlatQuasicoherent X.obj.left).ι).map (e.unit.app K)))
    infer_instance

/-- Transport along `ρ^j` restricts to the `j`-th entry. -/
theorem IsDerivedQCohFamily.areNaturallyEquivalent_comp_rho (X : P.FullSubcategory) {n : ℕ}
    (j : Fin n) {F : transportFibre.{u, u + 1} q (op X) n ⟶ transportFibre.{u, u + 1} q (op X) 1}
    (hF : IsAssociatedFunctor q (transportEdge.{u, u + 1} (𝟙 (op X)) (FinPtd.rho n j)) F) :
    AreNaturallyEquivalent ((nerveMap (tupleFunctor X n) ≫
        fibreLift h.comp_proj ((op X, FinPtd.of n) : _ × FinPtd.{u + 1})) ≫ F)
      (nerveMap (Pi.eval (fun _ : Fin n => (isKFlatQuasicoherent X.obj.left).FullSubcategory) j) ≫
        h.modelLocalization X) :=
  h.areNaturallyEquivalent_transport (tupleFunctor X n)
    (Pi.eval (fun _ : Fin n => (isKFlatQuasicoherent X.obj.left).FullSubcategory) j ⋙
      fibreFunctor X)
    (slotTrans X n j) (fun K => isStronglyCocartesian_slot K j) hF

/-- **No points.** The fibre over a scheme and no points is contractible. -/
theorem IsDerivedQCohFamily.isEquivalence_toUnit (X : P.FullSubcategory) :
    IsEquivalence (toUnit (transportFibre.{u, u + 1} q (op X) 0)) := by
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of 0) : _ × FinPtd.{u + 1}))
  have : ∀ K K' : Fin 0 → (isKFlatQuasicoherent X.obj.left).FullSubcategory,
      Subsingleton (K ⟶ K') := fun _ _ => ⟨fun _ _ => funext fun i => i.elim0⟩
  exact isEquivalence_toUnit_of_isLocalizationAt (h.isLocalizationAt_tupleFunctor X 0)

/-- **Two points.** The fibre over a scheme and two points is the square of the fibre over one. -/
theorem IsDerivedQCohFamily.isEquivalence_lift_rho (X : P.FullSubcategory)
    (G : Fin 2 → (transportFibre.{u, u + 1} q (op X) 2 ⟶ transportFibre.{u, u + 1} q (op X) 1))
    (hG : ∀ i, IsAssociatedFunctor q (transportEdge.{u, u + 1} (𝟙 (op X)) (FinPtd.rho 2 i)) (G i)) :
    IsEquivalence (lift (G 0) (G 1)) := by
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}))
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of 2) : _ × FinPtd.{u + 1}))
  exact isEquivalence_lift_of_isLocalizationAt (h.isLocalizationAt_modelLocalization X)
    (h.isLocalizationAt_tupleFunctor X 2) fun i => h.areNaturallyEquivalent_comp_rho X i (hG i)

/-- **Three points.** The fibre over a scheme and three points is the cube of the fibre over
one. -/
theorem IsDerivedQCohFamily.isEquivalence_lift_rho₃ (X : P.FullSubcategory)
    (G : Fin 3 → (transportFibre.{u, u + 1} q (op X) 3 ⟶ transportFibre.{u, u + 1} q (op X) 1))
    (hG : ∀ i, IsAssociatedFunctor q (transportEdge.{u, u + 1} (𝟙 (op X)) (FinPtd.rho 3 i)) (G i)) :
    IsEquivalence (lift (lift (G 0) (G 1)) (G 2)) := by
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of 1) : _ × FinPtd.{u + 1}))
  have := quasicategory_fibre q
    (nerveEquiv.symm ((op X, FinPtd.of 3) : _ × FinPtd.{u + 1}))
  exact isEquivalence_lift₃_of_isLocalizationAt (h.isLocalizationAt_modelLocalization X)
    (h.isLocalizationAt_tupleFunctor X 3) fun i => h.areNaturallyEquivalent_comp_rho X i (hG i)

end AlgebraicGeometry.Scheme
