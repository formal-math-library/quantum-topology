/-
The cofibre sequence of the realisations of the restrictions of a spatial refinement.
-/
import Canon.Lemmas.BoxMap.WedgeCofibred
import Canon.Lemmas.Burnside.CubePlusOrder
import Canon.Lemmas.Burnside.RealizationMap
import Canon.Lemmas.Burnside.RestrictMaps
import Canon.Lemmas.HomotopyCoherent.HocolimCofibreSequence

/-!
# The cofibre sequence of the restrictions of a spatial refinement

Let `R` be a spatial refinement of a diagram `F` in the Burnside category of the shape of the
cube `2^n`, and let `T ≤ S` be convex families of subsets of the sets of `F` whose difference
`U = S ∖ T` is convex. When the maps of the wedges of spheres form strict maps from the
restriction of `R` to `T` to its restriction to `S`, and from there to its restriction to `U`,
the induced maps of the realisations form a cofibre sequence: the realisation of the
restriction to `T` is a subspace of that of the restriction to `S`, its inclusion is a
cofibration, and the realisation of the restriction to `U` is the quotient.

## Main results

* `Burnside.SpatialRefinement.isCofibreSequence_restrictStrictMap`: the cofibre sequence
  `|R_T| → |R_S| → |R_{S ∖ T}|`.
-/

universe u

open CategoryTheory HomotopyCoherentDiagram BoxMap Set Topology

namespace Burnside

namespace SpatialRefinement

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}
  (R : SpatialRefinement F k) {T S U : ∀ v : Cube n, Set (F.obj ⟨v⟩).carrier}

/-- **The cofibre sequence of the restrictions of a spatial refinement.** Let `T ≤ S` be convex
families of subsets of the sets of a diagram `F` on the cube, with convex difference
`U = S ∖ T`, such that the maps of the wedges of spheres are strict maps from the restriction
of a spatial refinement `R` of `F` to `T` to its restriction to `S` and from the restriction to
`S` to the restriction to `U`; this holds when no element of a correspondence of `F` goes from
`T` to `S ∖ T`. Then the induced maps `|R_T| → |R_S| → |R_U|` of the realisations form a
cofibre sequence. -/
theorem isCofibreSequence_restrictStrictMap (hT : IsConvexFamily F T) (hS : IsConvexFamily F S)
    (hU : IsConvexFamily F U) (hTS : ∀ v, T v ⊆ S v) (hdiff : ∀ v, U v = S v \ T v)
    (h₁ : ∀ ⦃x y : Cube n⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ T x → (F.map f.toLoc).target a ∈ T y →
      (F.map f.toLoc).target a ∈ S y → (F.map f.toLoc).source a ∈ S x)
    (h₂ : ∀ ⦃x y : Cube n⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ T x → (F.map f.toLoc).source a ∈ S x →
      (F.map f.toLoc).target a ∈ S y → (F.map f.toLoc).target a ∈ T y)
    (h₁' : ∀ ⦃x y : Cube n⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ S x → (F.map f.toLoc).target a ∈ S y →
      (F.map f.toLoc).target a ∈ U y → (F.map f.toLoc).source a ∈ U x)
    (h₂' : ∀ ⦃x y : Cube n⦄ (f : x ⟶ y) (a : (F.map f.toLoc).carrier),
      (F.map f.toLoc).source a ∈ S x → (F.map f.toLoc).source a ∈ U x →
      (F.map f.toLoc).target a ∈ U y → (F.map f.toLoc).target a ∈ S y) :
    IsCofibreSequence
      (Hocolim.map (CubePlus.extendStrictMap (R.restrictStrictMap hT hS h₁ h₂)))
      (Hocolim.map (CubePlus.extendStrictMap (R.restrictStrictMap hS hU h₁' h₂'))) := by
  have hcT := compactSpace_wedge (Burnside.restrict F T hT) k
  have hcS := compactSpace_wedge (Burnside.restrict F S hS) k
  have hcU := compactSpace_wedge (Burnside.restrict F U hU) k
  have hUS : ∀ v, U v ⊆ S v := fun v => by
    rw [hdiff v]
    exact sdiff_subset
  refine Hocolim.isCofibreSequence_map CubePlus.eq_of_hom (CubePlus.chainLengthLE n) _ _
    (fun c => ?_) (fun c => ?_) (fun c => ?_) (fun c a => ?_) (fun c a a' h hne => ?_)
  · exact CubePlus.Space.map_injective (fun v => Wedge.subsetMap_injective (hTS v)) c
  · cases c with
    | vertex v =>
      have e : range ((CubePlus.extendStrictMap (R.restrictStrictMap hT hS h₁ h₂)).toFun
          (CubePlus.vertex v)) = range (Wedge.map (k := k) (inclusion (hTS v))) :=
        congrArg range (funext (Wedge.subsetMap_eq_map (hTS v)))
      rw [e]
      exact Wedge.cofibred_range_map _
    | star =>
      rw [CubePlus.range_extendStrictMap_toFun_star]
      exact cofibred_univ
  · exact CubePlus.Space.map_surjective (fun v => Wedge.subsetMap_surjective (hUS v)) c
  · cases c with
    | vertex v =>
      refine Wedge.subsetMap_eq_base_iff_mem_range (hTS v) (fun x hx => ?_) a
      rw [hdiff v]
      exact ⟨fun hxT hxU => hxU.2 hxT, fun hxU => by_contra fun hxT => hxU ⟨hx, hxT⟩⟩
    | star => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  · cases c with
    | vertex v =>
      exact (Wedge.subsetMap_eq_subsetMap (S v) (U v) h).resolve_right fun hh => hne hh.1
    | star => rfl

end SpatialRefinement

end Burnside
