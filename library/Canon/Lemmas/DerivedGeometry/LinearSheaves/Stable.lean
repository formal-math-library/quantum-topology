import Canon.Lemmas.FurtherTheory.SheafColimits.Sheaves
import Canon.Lemmas.InfinityCat.Stable.StablePullbacks
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.FurtherNotions.PerfectStacks.ModulesStable

/-!
# Quasi-coherent sheaves form a stable infinity-category

Over an algebra over the rational numbers the modules over every semifree algebra form a stable
infinity-category, and base change preserves pushouts and zero objects.  So the coCartesian
sections over the points of a prestack, which are the quasi-coherent sheaves, form a stable
infinity-category.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.2.

## Main results

* `DerivedGeometry.LinearSheaves.isStableCategory_qcoh`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  DerivedGeometry DerivedGeometry.Prestack FurtherTheory.SheafColimits

namespace DerivedGeometry.LinearSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- Along every edge of algebras a transport of modules preserves pushouts and zero objects. -/
theorem exists_transport_exact {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t) :
    ∃ F, IsAssociatedFunctor (moduleOneProj k) f F ∧
      PreservesColimitsOfShape (Λ[2, 0] : SSet.{u + 1}) F ∧
      ∀ v, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) v →
        IsZeroVertex (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) (F.app _ v) := by
  have := quasicategory_dgAlgebra k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have hst := isStableCategory_moduleOne (k := k) fun R =>
    FurtherNotions.PerfectModules.isStableCategory_moduleCategory (R := R)
  have := (hst s).quasicategory
  have := (hst t).quasicategory
  let E : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hE : ∀ n, IsEmpty (E.obj n) := fun n => ⟨fun z => z.2.elim⟩
  have := hE (op ⦋0⦌)
  have : IsEmpty ((E ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (E _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨F, hF, hFc⟩ := exists_transport_preservesColimits (K := Λ[2, 0]) (fun n => by
    have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
    exact Countable.toSmall _) f
  obtain ⟨F', hF', hF'c⟩ := exists_transport_preservesColimits (K := E) (fun n => by
    have := hE n
    infer_instance) f
  refine ⟨F, hF, hFc, fun v hv => ?_⟩
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := E ⊗ Δ[1])
    (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1})
  have h₀ := isZeroVertex_of_isStronglyInitial (hst t).exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty (h ≫ F') _).1 (hF'c h v
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h v).2
        (isStronglyInitial_of_isHomInitial hv.1))))
  obtain ⟨e, he⟩ := (hF'.areNaturallyEquivalent hq rfl hF).exists_edge v
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact isZeroVertex_of_invStruct h₀ I

/-- **Quasi-coherent sheaves form a stable infinity-category.** -/
theorem isStableCategory_qcoh (Y : Prestack k) : IsStableCategory (QCoh Y : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  have hst := isStableCategory_moduleOne (k := k) fun R =>
    FurtherNotions.PerfectModules.isStableCategory_moduleCategory (R := R)
  obtain ⟨Ψ, -⟩ := exists_qcohIso hM Y
  exact isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections
    (hM.of_isPullback isPullback_moduleOneProj) rfl hst
    (fun v d => exists_isFinalCone_of_isStableCategory (hst v) d)
    (fun v => hasColimitsOfShape_moduleFibre (fun n => by
      have : Finite ((Λ[2, 0] : SSet.{u + 1}).obj n) := Subtype.finite
      exact Countable.toSmall _) v)
    exists_transport_exact)

end DerivedGeometry.LinearSheaves
