import Canon.Lemmas.CategoryTheory.Triangulated.CoyonedaSupport
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.UnitHomologyAt
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.DerivedGeometry.CoherentSheaves

/-!
# Homology of quasi-coherent sheaves at a point

At each dg point the homology in degree zero of the module that a quasi-coherent sheaf gives is a
homological functor on the homotopy category of quasi-coherent sheaves whose elements on
coproducts are finitely supported, evaluation preserving small colimits; where it is finitely
generated, finitely many elements test whether a map kills it.

## Main results

* `DerivedGeometry.Prestack.exists_evaluationHomology`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  [HasShift (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  [HasCoproducts.{u} (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  [HasShift (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})) ℤ]
  [Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1}))]
  [HasZeroObject (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1}))]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})) n).Additive]
  [Pretriangulated (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1}))]

/-- The homology in degree zero at a dg point, as a homological functor of quasi-coherent sheaves
that commutes with coproducts. -/
theorem exists_evaluationHomology
    (ψ : SuspensionIso (QCoh Z : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj (QCoh Z : SSet.{u + 1})) (1 : ℤ)))
    (hdist : ∀ T : Triangle (hoFunctor.obj (QCoh Z : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T)
    (φ : SuspensionIso (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})
      (shiftFunctor (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})) (1 : ℤ)))
    (hdist' : ∀ T : Triangle (hoFunctor.obj
        (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hD : IsStableCategory (QCoh Z : SSet.{u + 1}))
    (hcD : SSet.IsCocomplete.{u} (QCoh Z : SSet.{u + 1}))
    (hM : IsStableCategory (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1}))
    (hcM : SSet.IsCocomplete.{u}
      (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1}))
    (hev : SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z y)) :
    ∃ h : (hoFunctor.obj (QCoh Z : SSet.{u + 1})) ⥤ AddCommGrpCat.{u + 1},
      h.IsHomological ∧
      (∀ (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) (n : ℤ), IsZero (h.obj ((hoObj F)⟦n⟧)) ↔
        ∀ a, ((valueTuple Z F y).obj a).toDGModule.HomologyVanishes (-n)) ∧
      (∀ (J : Type u) (Y : J → (hoFunctor.obj (QCoh Z : SSet.{u + 1}))) (x : h.obj (∐ Y)),
        ∃ s : Finset J, x = ∑ i ∈ s,
          h.map (CompactLocalizing.proj Y i ≫ Sigma.ι Y i) x) ∧
      ∀ F : (QCoh Z : SSet.{u + 1}) _⦋0⦌,
        (∀ a, ((valueTuple Z F y).obj a).toDGModule.HasFiniteHomology 0) →
          ∃ G : Finset (h.obj (hoObj F)), ∀ Y (f : hoObj F ⟶ Y),
            (∀ g ∈ G, h.map f g = 0) → h.map f = 0 := by
  have := hD.quasicategory
  have := hM.quasicategory
  have : HasCoproducts.{u} (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})) :=
    DiscreteDiagram.hasCoproducts.{u, u + 1} hcM
  let P := (hoFunctor.map (underlyingEvaluation Z y)).toFunctor
  obtain ⟨_, hP⟩ := exists_isTriangulated_of_preservesSmallColimits hev hM.exists_zero ψ φ
    hD.exists_zero (hasColimitsOfShape_of_isCocomplete hcD fun _ => inferInstance) hdist hdist'
  have hpres : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) P :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} (underlyingEvaluation Z y) hcD fun S hS =>
      (preservesSmallColimits_iff _).1 hev _ fun _ => hS
  obtain ⟨E, hE, hEv, hEf⟩ := exists_unit_at ((dgPoints.algebra Z).app _ y)
  refine ⟨P ⋙ preadditiveCoyoneda.obj (op E), inferInstance, fun F n => ?_,
    fun J Y x => exists_eq_sum_coyoneda_comp hE P Y x, fun F hF => ?_⟩
  swap
  · obtain ⟨G, hG⟩ : ∃ G : Finset (E ⟶ P.obj (hoObj F)), ∀ Y (f : P.obj (hoObj F) ⟶ Y),
        (∀ g ∈ G, g ≫ f = 0) → ∀ g : E ⟶ P.obj (hoObj F), g ≫ f = 0 :=
      hEf ((underlyingEvaluation Z y).app _ F) hF
    exact ⟨G, fun Y f hf => coyoneda_comp_map_eq_zero (E := E) P (G := G) hG f hf⟩
  let M : SSet.{u + 1} := (underlying (modProj ((dgPoints.algebra Z).app _ y)) : SSet.{u + 1})
  let x : M _⦋0⦌ := (underlyingEvaluation Z y).app _ F
  obtain ⟨z, hz⟩ : ∃ z : M _⦋0⦌, (hoObj z : hoFunctor.obj M) =
      (shiftFunctor (hoFunctor.obj M) n).obj (hoObj x : hoFunctor.obj M) := by
    obtain ⟨(a : M _⦋0⦌), ha⟩ := Truncated.HomotopyCategory.mk_surjective
      (V := (truncation 2).obj M) ((shiftFunctor (hoFunctor.obj M) n).obj (hoObj x))
    exact ⟨a, ha⟩
  let e : P.obj ((hoObj F : hoFunctor.obj (QCoh Z : SSet.{u + 1}))⟦n⟧) ≅
      (hoObj z : hoFunctor.obj M) :=
    (P.commShiftIso n).app _ ≪≫ eqToIso hz.symm
  rw [AddCommGrpCat.isZero_iff_subsingleton]
  have key : Subsingleton (E ⟶ P.obj ((hoObj F : hoFunctor.obj (QCoh Z : SSet.{u + 1}))⟦n⟧)) ↔
      ∀ f : E ⟶ (hoObj z : hoFunctor.obj M), f = 0 :=
    ⟨fun _ f => (cancel_mono e.inv).1 (Subsingleton.elim _ _),
      fun h => ⟨fun f g => (cancel_mono e.hom).1 ((h _).trans (h _).symm)⟩⟩
  refine key.trans ((hEv z).trans
    ((homologyVanishes_iff_of_shift_iso φ (eqToIso hz.symm) 0).trans ?_))
  rw [zero_sub]
  rfl

end DerivedGeometry.Prestack

end
