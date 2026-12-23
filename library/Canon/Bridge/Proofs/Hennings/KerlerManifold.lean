import Canon.Bridge.Proofs.Hennings.KerlerCategory
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.Manifold.OtherCopy
import Canon.Lemmas.ReshetikhinTuraev.SphereValue
import Canon.Lemmas.SingularHomology.EulerUniverse

/-!
# The two invariants on the bundled copy of a manifold

A closed connected oriented 3-manifold over any model has a bundled copy of the other part of the library.
Its first Betti number and its Reshetikhin–Turaev invariant for the representations of a
semisimple factorisable ribbon Hopf algebra are those of the copy.

## Main results

* `AlgebraicTopology.toNat_bettiNumber_eq_other`.
* `Hopf.FDRep.isInvariant_iff_eq`: the invariant of `Hopf.FDRep.ribbonCategory` has exactly the
  value of the copy.
-/

noncomputable section

open CategoryTheory Limits
open scoped Manifold ContDiff TensorProduct

/-- The first Betti numbers of the two parts of the library agree on homeomorphic spaces. -/
theorem AlgebraicTopology.toNat_bettiNumber_eq_other {M : Type*} [TopologicalSpace M] {X : Type}
    [TopologicalSpace X] (e : M ≃ₜ X) (n : ℕ) :
    (bettiNumber n M).toNat = (Canon.bettiNumber ℚ n X).toNat := by
  rw [toNat_bettiNumber_congr e, toNat_bettiNumber_eq_finrank_other, Canon.toNat_bettiNumber_rat]

namespace Hopf.FDRep

universe u v

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type v} [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H] {R : H ⊗[k] H} {v : H}
  (hv : IsRibbonElement k R v) (hR : Canon.IsFactorizable R)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I ∞ M] [ConnectedSpace M]
  {o : Manifold.Orientation I M} {T : Canon.ClosedOrientedManifold 3}
  (hT : o.Diffeomorphic (Manifold.Orientation.ofOther T.orientation))

include hR hT in
/-- The Reshetikhin–Turaev invariant of the representations has exactly one value on a connected
manifold, that of the bundled copy in the other part of the library. -/
theorem isInvariant_iff_eq {D x : k}
    (hD : letI : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
      D ^ 2 = TensorCat.premodularDim k (ribbonCategory hv).1.2) :
    letI := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
    letI := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
    letI := Canon.FinDimModule.ribbonCategory hv.toOther
    haveI := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
    haveI : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
      Canon.FinDimModule.finite_simpleClass
    haveI : Canon.IsModularCategory k (Canon.FinDimModule k H) :=
      hR.isModularCategory hv.toOther
    letI : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
    Canon.IsReshetikhinTuraevValue k (Canon.FinDimModule k H) D T.orientation x →
      ∀ z, ReshetikhinTuraev.IsInvariant k (ribbonCategory hv).1.2 D M o z ↔ z = x := by
  let _ := Canon.FinDimModule.braidedCategory hv.toOther.isUniversalRMatrix
  let _ := Canon.FinDimModule.rigidCategory hv.toOther.isUniversalRMatrix.antipode_bijective
  let _ := Canon.FinDimModule.ribbonCategory hv.toOther
  have := Canon.FinDimModule.isFusionCategory (k := k) (H := H)
  have : Finite (Canon.SimpleClass (Canon.FinDimModule k H)) :=
    Canon.FinDimModule.finite_simpleClass
  have : Canon.IsModularCategory k (Canon.FinDimModule k H) := hR.isModularCategory hv.toOther
  let _ : BraidedCategory (FDRep k H) := (ribbonCategory hv).1.1
  intro hx z
  obtain ⟨Φ, hΦ⟩ := hT
  have : ConnectedSpace T.carrier := Φ.toHomeomorph.surjective.connectedSpace Φ.continuous
  have hval : ∀ [Fintype (TensorCat.SimpleClass (FDRep k H))]
      [HasBiproduct fun a : TensorCat.SimpleClass (FDRep k H) => a.out] {n : ℕ}
      {w : List (Fin (n - 1) × Bool)},
      Braid.IsClosureSurgery w T.carrier (Manifold.Orientation.ofOther T.orientation) →
      ReshetikhinTuraev.braidClosureValue k (ribbonCategory hv).1.2 D w = x := by
    intro _ _ n w hw
    refine braidClosureValue_eq_otherValue hv hR hw ?_
    rwa [Manifold.Orientation.toOther_ofOther]
  constructor
  · rintro ⟨-, -, -, -, τ, hτ, rfl⟩
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    let _ : Unique (ConnectedComponents M) := uniqueOfSubsingleton (ConnectedComponents.mk x₀)
    rw [finprod_unique]
    obtain ⟨U, hU, n, w, hw, _, _, hz⟩ := hτ default
    obtain rfl : U = ⊤ := TopologicalSpace.Opens.ext
      (hU.trans (Set.eq_univ_of_forall fun y => Subsingleton.elim _ _))
    rw [hz]
    refine hval (hw.of_diffeomorphic ?_)
    have hbij : Function.Bijective (Subtype.val : (⊤ : TopologicalSpace.Opens M) → M) :=
      ⟨Subtype.val_injective, fun y => ⟨⟨y, True.intro⟩, rfl⟩⟩
    exact ⟨((Manifold.isLocalDiffeomorph_subtype_val ⊤).diffeomorphOfBijective hbij).trans Φ,
      Manifold.Orientation.Preserves.diffeomorph_trans
        (f := (Manifold.isLocalDiffeomorph_subtype_val ⊤).diffeomorphOfBijective hbij)
        (o.restrictOpens_preserves ⊤) hΦ⟩
  · rintro rfl
    have hmod := isModular_ribbonCategory hv hR
    obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery (Manifold.Orientation.ofOther T.orientation)
    have hF := hmod.1.1
    have : Finite (TensorCat.SimpleClass (FDRep k H)) := hmod.2.1
    have := TensorCat.IsLocallyFinite.hasFiniteBiproducts (k := k) (C := FDRep k H)
    have := Fintype.ofFinite (TensorCat.SimpleClass (FDRep k H))
    exact ReshetikhinTuraev.IsInvariant.of_isSurgeryValue hmod
      (isSimpleObject_of_simple_of_quasitriangular hv) hD
      ⟨n, w, hw.of_diffeomorphic ⟨Φ.symm, hΦ.diffeomorph_symm⟩, inferInstance, inferInstance,
        (hval hw).symm⟩

end Hopf.FDRep

end
