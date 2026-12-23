import Canon.Bridge.Proofs.DerivedGeometry.ClosedSupport.CellConservative
import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyDetection
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Flat coverings detect zero objects among modules

A module over a semifree algebra is zero when its transports along a family of flat maps are, the
spectra of the family covering that of `H₀`.  The resolution of a flat covering family of algebras
is such a family, so zero objects over a classical algebra are detected on Zariski coverings.

## Main results

* `DerivedGeometry.isZero_hoObj_of_forall_transport`: detection over semifree algebras.
* `DerivedGeometry.isZero_hoObj_of_forall_resolved_transport`: detection over classical algebras.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- A zero object of the homotopy category of a fibre is a zero vertex. -/
theorem isZero_hoObj_moduleOne_iff {s : (DGAlgebra k) _⦋0⦌}
    (x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌) :
    IsZero (SSet.hoObj x) ↔
      IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) x := by
  have := quasicategory_dgAlgebra k
  have hst := isStableCategory_moduleOne (k := k) isStableCategory_moduleCategory s
  have := hst.quasicategory
  obtain ⟨z, hz⟩ := hst.exists_zero
  exact ⟨fun h => isZeroVertex_of_iso ((isZero_hoObj hz).iso h) hz, isZero_hoObj⟩

/-- **Flat coverings of semifree algebras detect zero modules.** -/
theorem isZero_hoObj_of_forall_transport {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {ι : Sort*} {S : ι → {R : CommDGAlgCat.{u} k // IsSemifree R}} (φ : ∀ i, R.1 ⟶ (S i).1)
    (hflat : ∀ i, CommDGAlgCat.IsFlatMap (φ i))
    (hcover : ∀ p : PrimeSpectrum R.1.zeroHomology, ∃ i,
      p ∈ Set.range (PrimeSpectrum.comap (CommDGAlgCat.zeroHomologyMap (φ i)).toRingHom))
    (x : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i (F : (InfinityCat.fibre (moduleOneProj k) (algebraVertex R) : SSet.{u + 1}) ⟶
        InfinityCat.fibre (moduleOneProj k) (algebraVertex (S i))),
      IsAssociatedFunctor (moduleOneProj k) (algebraEdge (φ i)) F →
        IsZero (SSet.hoObj (F.app _ x))) :
    IsZero (SSet.hoObj x) := by
  refine (isZero_hoObj_moduleOne_iff x).2 ((isZeroVertex_moduleOne_iff x).2 fun n => ?_)
  refine SemifreeModule.homologyVanishes_of_baseChange φ hflat hcover _ fun i => ?_
  obtain ⟨F, hF⟩ := ((isCoCartesianFibration_moduleFamilyProj k).of_isPullback
    isPullback_moduleOneProj).exists_isAssociatedFunctor (algebraEdge (φ i))
  exact (isZeroVertex_transport_iff rfl hF x).1 ((isZero_hoObj_moduleOne_iff _).1 (h i F hF)) n

/-- The vertex of the resolution of an algebra is that of the resolved algebra. -/
theorem resolvedPoints_app_nerveEquiv_symm (A : CommAlgCat.{u} k) :
    (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A) = algebraVertex (resolvedObj k A) :=
  congrArg ((CoherentNerve.ofNerve _).app _) (ComposableArrows.ext₀ rfl)

/-- The edge of resolutions of a map of algebras is that of the resolution of the map. -/
theorem resolvedPoints_app_edgeMk {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    (resolvedPoints k).app _ (nerve.edgeMk φ).edge =
      (algebraEdge (R := resolvedObj k A) (S := resolvedObj k B)
        (resolutionMap ((degreeZeroAlgebras k).map φ))).edge :=
  congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _)
    (nerveMap_app_mk₁ (resolvedSemifree k) φ)

/-- **Flat coverings of classical algebras detect zero modules on the resolutions.** The
transports may be taken along any edge with the simplex of the resolution of the map. -/
theorem isZero_hoObj_of_forall_resolved_transport {A : CommAlgCat.{u} k} {ι : Sort*}
    {B : ι → CommAlgCat.{u} k} (φ : ∀ i, A ⟶ B i) (hflat : ∀ i, (φ i).hom.toRingHom.Flat)
    (hcover : ∀ p : PrimeSpectrum A, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (φ i).hom.toRingHom))
    {s : (DGAlgebra k) _⦋0⦌} (hs : s = (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm A))
    {t : ι → (DGAlgebra k) _⦋0⦌} (ht : ∀ i, t i = (resolvedPoints k).app (op ⦋0⦌) (nerveEquiv.symm (B i)))
    (x : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i (f : SSet.Edge s (t i)),
      f.edge = (resolvedPoints k).app _ (nerve.edgeMk (φ i)).edge →
      ∀ F, IsAssociatedFunctor (moduleOneProj k) f F → IsZero (SSet.hoObj (F.app _ x))) :
    IsZero (SSet.hoObj x) := by
  obtain rfl : s = algebraVertex (resolvedObj k A) :=
    hs.trans (resolvedPoints_app_nerveEquiv_symm A)
  obtain rfl : t = fun i => algebraVertex (resolvedObj k (B i)) :=
    funext fun i => (ht i).trans (resolvedPoints_app_nerveEquiv_symm (B i))
  exact isZero_hoObj_of_forall_transport (R := resolvedObj k A) (S := fun i => resolvedObj k (B i))
    (fun i => resolutionMap ((degreeZeroAlgebras k).map (φ i)))
    (fun i => isFlatMap_resolutionMap_degreeZero _ (hflat i))
    (exists_mem_range_comap_resolutionMap φ hcover) x
    fun i F hF => h i (algebraEdge _) (resolvedPoints_app_edgeMk (φ i)).symm F hF

end DerivedGeometry

end
