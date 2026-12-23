import Canon.Bridge.Proofs.InfinityCat.FamilySheaves.LocalPushforward
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PushoutCommas

/-!
# Pushforward between perfect sheaves is pointwise

Let `v : K ⟶ S` and `z : L ⟶ K` be left fibrations with compactly generated sheaves with
dualisable compact objects on both, let pushforward along `z` preserve small colimits, let the
slices of `K` be affine over it and let the parameters have pushouts.  Over each slice pushforward
along the base change of `z` is pointwise, and it commutes with pullback to the slice, so
pushforward along `z` is pointwise (Ben-Zvi, Francis and Nadler, proof of Proposition 3.10).

## Main results

* `InfinityCat.FamilySheaves.IsModuleFamily.isAffineMorphism_slice_slice`
* `InfinityCat.FamilySheaves.IsModuleFamily.hasPointwisePushforward_slice`: over a slice.
* `InfinityCat.FamilySheaves.IsModuleFamily.hasPointwisePushforward_of_perfect`: the statement.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
open InfinityCat.SymmetricMonoidalInfinityCategory
open scoped Cardinal

noncomputable section

namespace InfinityCat.FamilySheaves.IsModuleFamily

open Operators DerivedGeometry

variable {M S K L : SSet.{u + 1}} {p : M ⟶ S ⊗ NFin.{u + 1}} [Quasicategory S]

/-- When the parameters have pushouts, the slices of a left fibration over them with a strongly
initial vertex are affine over it. -/
theorem isAffineMorphism_slice_slice
    (hS : HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
    {U : SSet.{u + 1}} [Quasicategory U] {x : U ⟶ S} (hx : leftFibrations x) {c : U _⦋0⦌}
    (hc : IsStronglyInitial c) (y : U _⦋0⦌) :
    IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ U)) := by
  obtain ⟨o, ho, -⟩ := exists_isStronglyInitial_slice y
  exact isAffineMorphism_of_hasPushouts hS hx
    (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ (altSlice.leftFibrations_forget _) hx) hc ho

variable (hp : IsModuleFamily p)
  (hS : HasColimitsOfShape (pushout intervalZero.{u + 1} intervalZero.{u + 1}) S)
  {v : K ⟶ S} (hv : leftFibrations v) {z : L ⟶ K} (hz : leftFibrations z) [Quasicategory K]
  (hL : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family (z ≫ v))))
  (hLd : ∀ x : (underlying (sheaves hp.family (z ≫ v)).proj : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family (z ≫ v)).proj x)
  {G : underlyingQCat (sheaves hp.family (z ≫ v)) ⟶ underlyingQCat (sheaves hp.family v)}
  (adj : InfinityCat.Adjunction (pullbackFunctor hp.family z (rfl : z ≫ v = z ≫ v)) G)
  (hG : SSet.PreservesSmallColimits.{u} G.hom)

include hS hv hz hL hLd adj hG in
/-- **Pushforward to an affine slice is pointwise.** -/
theorem hasPointwisePushforward_slice {U W : SSet.{u + 1}} {u : U ⟶ K} {a : W ⟶ L} {f : W ⟶ U}
    (hsq : IsPullback a f z u) (hu : leftFibrations u) (hua : IsAffineMorphism u) {c : U _⦋0⦌}
    (hc : IsStronglyInitial c) : HasPointwisePushforward p (u ≫ v) f := by
  have := hu.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration u
  refine hp.hasPointwisePushforward_local hv hsq hz hu hua hc hL hLd adj hG fun y => ?_
  obtain ⟨o, ho, hoy⟩ := exists_isStronglyInitial_slice y
  exact ⟨_, _, o, altSlice.leftFibrations_forget _, isAffineMorphism_slice_slice hS
    (SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _ hu hv) hc y, hoy, ho⟩

variable (hK : IsCompactlyGenerated.{u} (underlyingSSet (sheaves hp.family v)))
  (hKd : ∀ x : (underlying (sheaves hp.family v).proj : SSet.{u + 1}) _⦋0⦌,
    SSet.IsCardinalCompact.{u} ℵ₀ x → IsDualisable (sheaves hp.family v).proj x)
  (haff : ∀ y : K _⦋0⦌, IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ K)))

include hv hz hL hLd hK hKd adj hG haff in
omit hS in
/-- **Pushforward between perfect sheaves along a left fibration is pointwise.** -/
theorem hasPointwisePushforward_of_perfect : HasPointwisePushforward p v z := by
  have := hz.innerFibration
  have : Quasicategory L := quasicategory_of_innerFibration z
  refine hasPointwisePushforward_of_isStronglyFinal_mapSquare hp.family z adj fun y => ?_
  obtain ⟨o, ho, hoy⟩ := exists_isStronglyInitial_slice y
  let u := altSlice.forget (SSet.const y : Δ[0] ⟶ K)
  have hu : leftFibrations u := altSlice.leftFibrations_forget _
  have := hu.innerFibration
  have : Quasicategory (altSlice (SSet.const y : Δ[0] ⟶ K)) := quasicategory_of_innerFibration u
  have hsq : IsPullback (pullback.fst z u) (pullback.snd z u) z u := IsPullback.of_hasPullback z u
  obtain ⟨hP, hGu⟩ := hp.hasPointwisePushforward_and_forall_adjoint hv hu (haff y)
  obtain ⟨Gu, adju, hgu, hguc⟩ :=
    hp.exists_adjunction_affine hv (rfl : u ≫ v = u ≫ v) hu (haff y)
  obtain ⟨Ga, adja, ha, -⟩ := hp.exists_adjunction_baseChange hv hsq hz hu (haff y)
  obtain ⟨Gf, ⟨adjf⟩⟩ := hp.exists_adjunction_localPushforward hv hsq hz hu (haff y) ho hL
  exact ⟨_, _, u, pullback.fst z u, pullback.snd z u, hsq, o, hu, hoy, ho,
    hp.isStronglyFinal_mapSquare_of_square hsq.w adj hG adju hgu hguc adja adjf hK hKd
      (hp.satisfiesProjectionFormula_sheaves _ _ hL hLd adja ha) hz hsq.flip hP⟩

end InfinityCat.FamilySheaves.IsModuleFamily

end
