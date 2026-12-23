/-
The invariant of a manifold, connected or not, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.ClopenParts
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Bridge.Proofs.ReshetikhinTuraev.Surgery
import Canon.Bridge.Proofs.TensorCat.RibbonFusion
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Components.MultiplicativeValue

/-!
# The invariant of a manifold that need not be connected

`ReshetikhinTuraev.IsInvariant` multiplies surgery values over the components of a manifold, and
`Canon.IsMultiplicativeReshetikhinTuraevValue` over the summands of a decomposition of it as a
disjoint union.  Both relations hold of exactly the same scalars.

## Main results

* `ReshetikhinTuraev.isSurgeryValue_iff_other`: connected manifolds.
* `ReshetikhinTuraev.isInvariant_iff_multiplicativeValue`: all closed oriented manifolds.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory Limits

universe w v u

namespace ReshetikhinTuraev

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [Canon.IsModularCategory k C]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]
  {D : k} (hD : D ^ 2 = Canon.sphericalDim k C)

include hD

/-- The surgery values of a closed connected manifold are its values in the other part of the library. -/
theorem isSurgeryValue_iff_other {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (z : k) :
    IsInvariant.IsSurgeryValue k (TensorCat.otherTwist C) D M o z ↔
      Canon.IsReshetikhinTuraevValue k C D o.toOther z := by
  classical
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  obtain ⟨x, hx⟩ := Canon.Modular.exists_isReshetikhinTuraevValue M o.toOther hD
  have hval : ∀ [Fintype (TensorCat.SimpleClass C)]
      [HasBiproduct fun a : TensorCat.SimpleClass C => a.out] {n : ℕ}
      {w : List (Fin (n - 1) × Bool)}, Braid.IsClosureSurgery w M o → ∀ {y : k},
      Canon.IsReshetikhinTuraevValue k C D o.toOther y →
      braidClosureValue k (TensorCat.otherTwist C) D w = y := by
    intro _ _ n w h y hy
    exact ofFamily_eq_of_isClosureSurgery (θ := TensorCat.otherTwist C)
      (V := fun a : TensorCat.SimpleClass C => a.out) (fun _ => rfl) (fun _ => rfl)
      TensorCat.otherSimpleClassEquiv.symm (fun _ => ⟨Iso.refl _⟩) hD h hy
  constructor
  · rintro ⟨n, w, hw, _, _, rfl⟩
    rwa [hval hw hx]
  · intro hz
    obtain ⟨n, w, hw⟩ := Braid.exists_isClosureSurgery o
    have : Fintype (TensorCat.SimpleClass C) := Fintype.ofEquiv _ TensorCat.otherSimpleClassEquiv
    have := Abelian.hasFiniteBiproducts (C := C)
    exact ⟨n, w, hw, inferInstance, inferInstance, (hval hw hz).symm⟩

variable (hmod : TensorCat.IsModular k (TensorCat.otherTwist C))
  (hsimple : ∀ X : C, Simple X → IsSimpleObject k X)

include hmod hsimple

/-- The invariants of a closed oriented manifold are its multiplicative values in the other
part of the library. -/
theorem isInvariant_iff_multiplicativeValue (M : BordismB.ClosedOrientedManifold 3) (z : k) :
    IsInvariant k (TensorCat.otherTwist C) D M.carrier M.orientation z ↔
      Canon.IsMultiplicativeReshetikhinTuraevValue k C D M.toOther z := by
  classical
  have : Fintype (Canon.SimpleClass C) := Fintype.ofFinite _
  have hdim : D ^ 2 = TensorCat.premodularDim k (TensorCat.otherTwist C) := by
    have h := TensorCat.otherSphericalDim_eq k (TensorCat.isRibbon_otherTwist C) hmod.1
    rw [TensorCat.toOtherRibbonCategory_otherTwist] at h
    rw [hD, h]
  have hU : ∀ (N N' : Canon.ClosedOrientedManifold 3) (y y' : k),
      Canon.AreOrientedHomeomorphic N.orientation N'.orientation →
      Canon.IsReshetikhinTuraevValue k C D N.orientation y →
      Canon.IsReshetikhinTuraevValue k C D N'.orientation y' → y = y' :=
    fun _ _ _ _ h hy hy' =>
      Canon.Modular.isReshetikhinTuraevValue_eq_of_areOrientedHomeomorphic h hy hy'
  let X := M.toOther
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : Finite (ConnectedComponents M.carrier) := inferInstanceAs
    (Finite (ConnectedComponents X.carrier))
  let U : ConnectedComponents M.carrier → TopologicalSpace.Opens M.carrier := fun c =>
    ⟨ConnectedComponents.mk ⁻¹' {c},
      (isOpen_discrete {c}).preimage ConnectedComponents.continuous_coe⟩
  have hclosed : ∀ c, IsClosed (U c : Set M.carrier) := fun c =>
    (isClosed_discrete {c}).preimage ConnectedComponents.continuous_coe
  have hconn : ∀ c, ConnectedSpace (U c) := fun c => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    refine isConnected_iff_connectedSpace.1 ?_
    show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  have : ∀ c, CompactSpace (U c) := fun c => isCompact_iff_compactSpace.1 (hclosed c).isCompact
  have hcomp : ∀ τ : ConnectedComponents M.carrier → k,
      (∀ c, Canon.IsReshetikhinTuraevValue k C D (X.part (U c) (hclosed c)).orientation (τ c)) →
      Canon.IsMultiplicativeReshetikhinTuraevValue k C D X (∏ᶠ c, τ c) := by
    intro τ hτ
    have : Fintype (ConnectedComponents M.carrier) := Fintype.ofFinite _
    let e := (Fintype.equivFin (ConnectedComponents M.carrier)).symm
    refine ⟨hD, _, fun i => X.part (U (e i)) (hclosed _), fun i => τ (e i), ?_, fun i => hτ _, ?_⟩
    · refine X.areOrientedHomeomorphic_foldr_part (fun i => U (e i)) (fun i => hclosed _)
        (fun i j hij => ?_) fun x => ⟨e.symm x, by simp [U]⟩
      exact (Set.disjoint_singleton.2 (e.injective.ne hij)).preimage _
    · rw [finprod_eq_prod_of_fintype, e.prod_comp τ]
  have hsv : ∀ c (y : k),
      IsInvariant.IsSurgeryValue k (TensorCat.otherTwist C) D (U c)
          (M.orientation.restrictOpens (U c)) y ↔
        Canon.IsReshetikhinTuraevValue k C D (X.part (U c) (hclosed c)).orientation y :=
    fun c y => by
      have := hconn c
      rw [isSurgeryValue_iff_other hD, Manifold.Orientation.toOther_restrictOpens]
  have hfwd : ∀ z' : k, IsInvariant k (TensorCat.otherTwist C) D M.carrier M.orientation z' →
      Canon.IsMultiplicativeReshetikhinTuraevValue k C D X z' := by
    rintro z' ⟨-, -, -, -, τ, hτ, rfl⟩
    refine hcomp τ fun c => ?_
    obtain ⟨V, hV, hy⟩ := hτ c
    obtain rfl : V = U c := TopologicalSpace.Opens.ext hV
    exact (hsv c _).1 hy
  refine ⟨hfwd z, fun hz => ?_⟩
  have hex : ∀ c, ∃ y, Canon.IsReshetikhinTuraevValue k C D
      (X.part (U c) (hclosed c)).orientation y := fun c => by
    have := hconn c
    exact Canon.Modular.exists_isReshetikhinTuraevValue _ _ hD
  choose τ hτ using hex
  have hinv : IsInvariant k (TensorCat.otherTwist C) D M.carrier M.orientation (∏ᶠ c, τ c) :=
    ⟨⟨hmod, hsimple⟩, hdim, finrank_euclideanSpace_fin, inferInstance, τ,
      fun c => ⟨U c, rfl, (hsv c _).2 (hτ c)⟩, rfl⟩
  rwa [Canon.IsMultiplicativeReshetikhinTuraevValue.unique hU hz (hfwd _ hinv)]

end ReshetikhinTuraev

end
