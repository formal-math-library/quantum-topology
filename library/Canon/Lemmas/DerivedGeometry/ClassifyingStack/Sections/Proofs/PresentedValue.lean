import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.DerivedGeometry.ExteriorProduct
import Canon.DerivedGeometry.Representation.VectorSpaces
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.HomologyVanishes
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Proofs.OrthogonalModel
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.OverEquivalentVertices
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Presentations and the value at the ground ring

A functor of sheaves on a classifying stack to complexes of representations that lifts pullback to
the point carries a sheaf to an object presented by complexes with the homology of the module of
the sheaf at the ground ring.

## Main results

* `DerivedGeometry.IsDerivedRepresentationCategory.homologyVanishes_iff_of_iso`;
* `DerivedGeometry.exists_module_of_presented`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace DerivedGeometry

namespace IsDerivedRepresentationCategory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}

/-- Complexes with isomorphic images in the derived category have isomorphic cohomology. -/
theorem nonempty_homology_iso_of_iso (h : IsDerivedRepresentationCategory k H p l)
    {M N : ComoduleComplex k H} {z w : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1)
    (hw : w.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1)
    (e : Nonempty (hoObj z ≅ hoObj w)) (i : ℤ) :
    Nonempty (M.toCochain.homology i ≅ N.toCochain.homology i) := by
  obtain ⟨m, -, hm⟩ := h.exists_derivedModel
  obtain ⟨a⟩ := hm z M ⟨h, z, hz, ⟨Iso.refl _⟩⟩ i
  obtain ⟨b⟩ := hm z N ⟨h, w, hw, e⟩ i
  exact ⟨a.symm ≪≫ b⟩

/-- Complexes with isomorphic images in the derived category have homology vanishing in the same
degrees. -/
theorem homologyVanishes_iff_of_iso (h : IsDerivedRepresentationCategory k H p l)
    {M N : ComoduleComplex k H} {z w : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1)
    (hw : w.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1)
    (e : Nonempty (hoObj z ≅ hoObj w)) (n : ℤ) :
    M.toDGModule.HomologyVanishes n ↔ N.toDGModule.HomologyVanishes n := by
  rw [M.homologyVanishes_iff, N.homologyVanishes_iff]
  exact (h.nonempty_homology_iso_of_iso hz hw e (-n)).some.isZero_iff

/-- Complexes with isomorphic images in the derived category have finite total cohomology
together. -/
theorem hasFiniteTotalCohomology_iff_of_iso (h : IsDerivedRepresentationCategory k H p l)
    {M N : ComoduleComplex k H} {z w : (underlying p : SSet.{u + 1}) _⦋0⦌}
    (hz : z.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex M).1)
    (hw : w.1 = l.app (op ⦋0⦌) (ComoduleTuple.objectVertex N).1)
    (e : Nonempty (hoObj z ≅ hoObj w)) :
    M.HasFiniteTotalCohomology ↔ N.HasFiniteTotalCohomology := by
  have key : ∀ {M N : ComoduleComplex k H},
      (∀ i, Nonempty (M.toCochain.homology i ≅ N.toCochain.homology i)) →
        M.HasFiniteTotalCohomology → N.HasFiniteTotalCohomology := fun {M N} he hM => by
    obtain ⟨h₁, h₂⟩ := M.hasFiniteTotalCohomology_iff.1 hM
    refine N.hasFiniteTotalCohomology_iff.2
      ⟨h₁.subset fun i hi hz => hi (hz.of_iso (he i).some.symm), fun i => ?_⟩
    have := h₂ i
    exact Module.Finite.equiv ((Comod.forget k H).mapIso (he i).some).toLinearEquiv
  have he := h.nonempty_homology_iso_of_iso hz hw e
  exact ⟨key he, key fun i => (he i).map Iso.symm⟩

end IsDerivedRepresentationCategory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {L₀ : SSet.{u + 1}} {p₀ : L₀ ⟶ NFin.{u + 1}} {l₀ : nerve (ComoduleTuple k k) ⟶ L₀}

/-- A functor that lifts pullback to the point takes a sheaf to an object whose presenting
complexes have the homology of the module of the sheaf at the ground ring. -/
theorem exists_module_of_presented {Z : Prestack k} (π : Prestack.point k ⟶ Z)
    (h₀ : IsDerivedRepresentationCategory k k p₀ l₀)
    {Φ : L ⟶ L₀} (hΦ : Φ ≫ p₀ = p)
    (hlΦ : AreNaturallyEquivalentOver p₀ (l ≫ Φ)
      (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀))
    {J : (Vect k : SSet.{u + 1}) ⟶ L₀}
    (hlJ : AreNaturallyEquivalentOver p₀ (constantForms (groundSemifree k) ≫ J)
      (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀))
    {F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L} (hF : F ≫ p = Prestack.qcohProj Z)
    (hFΦ : AreNaturallyEquivalentOver p₀ (F ≫ Φ)
      (Prestack.pullback π ≫
        Prestack.evaluation (Prestack.point k) (Prestack.groundPoint k) ≫ J))
    (x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌) :
    ∃ Q : SemifreeModule (groundAlgebra k).obj,
      Prestack.valueTuple Z x ((Prestack.dgPointsMap π).app _ (Prestack.groundPoint k)) =
        oneTuple (groundSemifree k) Q ∧
      (Prestack.underlyingPullback π ≫
          Prestack.underlyingEvaluation (Prestack.point k) (Prestack.groundPoint k)).app _ x =
        moduleObject (groundSemifree k) Q ∧
      ∀ M, IsPresentedBy p l ((InfinityCat.underlyingMap F hF).app _ x) M →
        (∀ n, M.toDGModule.HomologyVanishes n ↔ Q.toDGModule.HomologyVanishes n) ∧
          (M.HasFiniteTotalCohomology ↔
            (ComoduleComplex.ofDGModule Q.toDGModule).HasFiniteTotalCohomology) := by
  obtain ⟨Q, hQ⟩ := exists_eq_moduleObject (R := groundSemifree k)
    ((Prestack.underlyingPullback π ≫
      Prestack.underlyingEvaluation (Prestack.point k) (Prestack.groundPoint k)).app _ x)
  refine ⟨Q, ?_, hQ, fun M hM => ?_⟩
  · rw [← Prestack.valueTuple_pullback]
    exact congrArg (fun v => tupleOf ((moduleCategoryIncl (groundSemifree k)).app _ v)) hQ
  obtain ⟨-, z, hz, ⟨a⟩⟩ := hM
  let y := (InfinityCat.underlyingMap F hF).app (op ⦋0⦌) x
  obtain ⟨v, hv, ⟨b⟩⟩ := hFΦ.exists_iso_hoObj x.1 ((InfinityCat.underlyingMap Φ hΦ).app _ y) rfl
  let X : SemifreeOperators (groundAlgebra k) := ⟨FinPtd.of 1, fun _ => Q⟩
  have hX : (moduleObject (groundSemifree k) Q).1 =
      (constantForms (groundSemifree k)).app (op ⦋0⦌) (ComposableArrows.mk₀ X) :=
    Subtype.ext (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _)
      (ComposableArrows.ext₀ rfl))
  obtain ⟨v', hv', ⟨c⟩⟩ := hlJ.exists_iso_hoObj (ComposableArrows.mk₀ X) v
    (hv.trans (congrArg (J.app (op ⦋0⦌)) ((congrArg Subtype.val hQ).trans hX)))
  obtain ⟨w, hw, ⟨d⟩⟩ := hlΦ.exists_iso_hoObj (ComoduleTuple.objectVertex M).1
    ((InfinityCat.underlyingMap Φ hΦ).app _ z) (congrArg (Φ.app (op ⦋0⦌)) hz)
  let M₀ := M.restrict (Bialgebra.counitBialgHom k H)
  have hw' : w.1 = l₀.app (op ⦋0⦌) (ComoduleTuple.objectVertex M₀).1 :=
    hw.trans (congrArg (l₀.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  have hv'' : v'.1 = l₀.app (op ⦋0⦌)
      (ComoduleTuple.objectVertex (ComoduleComplex.ofDGModule Q.toDGModule)).1 :=
    hv'.trans (congrArg (l₀.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))
  let Ψ := (hoFunctor.map (InfinityCat.underlyingMap Φ hΦ)).toFunctor
  have e : Nonempty (hoObj w ≅ hoObj v') := ⟨d.symm ≪≫ Ψ.mapIso a.symm ≪≫ b ≪≫ c⟩
  exact ⟨fun n => h₀.homologyVanishes_iff_of_iso hw' hv'' e n,
    h₀.hasFiniteTotalCohomology_iff_of_iso hw' hv'' e⟩

end DerivedGeometry

end
