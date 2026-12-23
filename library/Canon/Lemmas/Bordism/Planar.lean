/-
Bordisms between closed oriented 1-manifolds carried by collared subsets of the plane.
-/
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# Planar bordisms

A compact subset `S` of the complex plane which is the union of its interior and of the image of
a collar `c : [0, ∞) × (M ⊔ N) → S` of its boundary, for closed oriented 1-manifolds `M` and `N`,
is a bordism from `M` to `N` as soon as `c` preserves orientation on `[0, ∞) × M` and reverses
it on `[0, ∞) × N`, for the standard orientation of the plane.

## Main definitions

* `BordismB.ofPlanarCollar c hS hc hcover hin hout`: this bordism.
* `BordismB.ofPlanarCollarVal c hS hc hcover hin hout`: its inclusion into the plane, an
  injective smooth map which preserves orientation and detects the smoothness of maps into the
  bordism.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1} {S : Set ℂ}

/-- The bordism from `M` to `N` carried by a compact subset `S` of the plane, from a collar
`c : [0, ∞) × (M ⊔ N) → S` (`BordismB.IsPlanarCollar`) whose image together with the interior of
`S` covers `S`.  The smooth structure of `S` is the one for which the inclusion of its interior
and the collar are local diffeomorphisms; the orientation is the one for which the inclusion of
`S` into the plane preserves orientation; the two collars are the restrictions of `c` to
`[0, ∞) × M` and to `[0, ∞) × N`. -/
def ofPlanarCollar (c : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → S) (hS : IsCompact S)
    (hc : IsPlanarCollar S c) (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c)
    (hin : (halfLine.prod M.orientation).Preserves PlanarDomain.planeOrientation
      fun p => (c (p.1, Sum.inl p.2) : ℂ))
    (hout : (halfLine.prod N.orientation).Reverses PlanarDomain.planeOrientation
      fun p => (c (p.1, Sum.inr p.2) : ℂ)) :
    BordismB M N :=
  letI := hc.chartedSpace hcover
  haveI := hc.isManifold hcover
  { carrier := S
    compactSpace := isCompact_iff_compactSpace.1 hS
    orientation := hc.orientation hcover
      (bijective_mfderiv_of_inl_of_inr (fun p => (hin p).bijective_mfderiv)
        fun p => (hout p).bijective_mfderiv)
    inCollar := fun p => c (p.1, Sum.inl p.2)
    outCollar := fun p => c (p.1, Sum.inr p.2)
    isLocalDiffeomorph_inCollar := hc.isLocalDiffeomorph_inl hcover
    injective_inCollar := hc.injective_inl
    preserves_inCollar := fun p => hc.preservesAt_of_coe hcover _ (hin p)
      ((hc.isLocalDiffeomorph_inl hcover p).mdifferentiableAt (by simp))
    isLocalDiffeomorph_outCollar := hc.isLocalDiffeomorph_inr hcover
    injective_outCollar := hc.injective_inr
    reverses_outCollar := fun p => hc.preservesAt_neg_of_coe hcover _ (hout p)
      ((hc.isLocalDiffeomorph_inr hcover p).mdifferentiableAt (by simp))
    disjoint_range := hc.disjoint_range_inl_inr
    boundary_eq := hc.boundary_eq_union hcover }

section Realisation

variable (c : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) → S) (hS : IsCompact S)
  (hc : IsPlanarCollar S c) (hcover : ∀ z : S, (z : ℂ) ∈ interior S ∨ z ∈ range c)
  (hin : (halfLine.prod M.orientation).Preserves PlanarDomain.planeOrientation
    fun p => (c (p.1, Sum.inl p.2) : ℂ))
  (hout : (halfLine.prod N.orientation).Reverses PlanarDomain.planeOrientation
    fun p => (c (p.1, Sum.inr p.2) : ℂ))

/-- The inclusion into the plane of the bordism carried by a subset `S` of the plane. -/
def ofPlanarCollarVal : (ofPlanarCollar c hS hc hcover hin hout).carrier → ℂ :=
  fun z : S => (z : ℂ)

/-- The inclusion of a planar bordism into the plane is injective. -/
theorem injective_ofPlanarCollarVal :
    Injective (ofPlanarCollarVal c hS hc hcover hin hout) :=
  Subtype.val_injective

/-- The image of a planar bordism in the plane is the subset that carries it. -/
theorem range_ofPlanarCollarVal : range (ofPlanarCollarVal c hS hc hcover hin hout) = S :=
  Subtype.range_coe

/-- The inclusion of a planar bordism into the plane is smooth. -/
theorem contMDiff_ofPlanarCollarVal :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ofPlanarCollarVal c hS hc hcover hin hout) :=
  hc.contMDiff_subtypeVal hcover

/-- A map into a planar bordism is smooth at a point as soon as it is smooth there as a map into
the plane. -/
theorem contMDiffAt_of_ofPlanarCollarVal_comp {EZ HZ : Type} [NormedAddCommGroup EZ]
    [NormedSpace ℝ EZ] [TopologicalSpace HZ] (J : ModelWithCorners ℝ EZ HZ) {Z : Type}
    [TopologicalSpace Z] [ChartedSpace HZ Z]
    (f : Z → (ofPlanarCollar c hS hc hcover hin hout).carrier) (z₀ : Z)
    (hf : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ (ofPlanarCollarVal c hS hc hcover hin hout ∘ f) z₀) :
    ContMDiffAt J (𝓡∂ 2) ∞ f z₀ :=
  hc.contMDiffAt_of_coe hcover hf

/-- The inclusion of a planar bordism into the plane preserves orientation. -/
theorem preserves_ofPlanarCollarVal :
    (ofPlanarCollar c hS hc hcover hin hout).orientation.Preserves PlanarDomain.planeOrientation
      (ofPlanarCollarVal c hS hc hcover hin hout) :=
  hc.preserves_subtypeVal hcover
    (bijective_mfderiv_of_inl_of_inr (fun p => (hin p).bijective_mfderiv)
      fun p => (hout p).bijective_mfderiv)

/-- The incoming collar of a planar bordism, read in the plane. -/
theorem ofPlanarCollarVal_inCollar (p : EuclideanHalfSpace 1 × M.carrier) :
    ofPlanarCollarVal c hS hc hcover hin hout
      ((ofPlanarCollar c hS hc hcover hin hout).inCollar p) = c (p.1, Sum.inl p.2) :=
  rfl

/-- The outgoing collar of a planar bordism, read in the plane. -/
theorem ofPlanarCollarVal_outCollar (p : EuclideanHalfSpace 1 × N.carrier) :
    ofPlanarCollarVal c hS hc hcover hin hout
      ((ofPlanarCollar c hS hc hcover hin hout).outCollar p) = c (p.1, Sum.inr p.2) :=
  rfl

end Realisation

end BordismB
