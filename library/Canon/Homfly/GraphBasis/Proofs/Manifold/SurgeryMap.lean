/-
The gluing map of a surgery along one tube, read between bordisms.
-/
import Canon.DGGPR.Proofs.Spanning.Compression.CarrySurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm

/-!
# The gluing map of a surgery

Surgery along one tube inside a bordism, given on its `toOther` copy, read through the
identification: the core is a closed curve of inner points and the gluing map carries its
complement diffeomorphically, keeping orientations and collars, onto that of the new core.

## Main definitions

* `SkeinStructure.GraphBasis.surgeryMap`, `SkeinStructure.GraphBasis.coreSet`.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Function Filter

noncomputable section

namespace SkeinStructure.GraphBasis

variable {M N : ClosedOrientedManifold 2} {V V' : BordismB M N}

/-- The gluing map between two bordisms, from one between their `toOther` copies. -/
def surgeryMap (f : V.toOther.carrier → V'.toOther.carrier) (x : V.carrier) : V'.carrier :=
  V'.toOtherPoint.symm (f (V.toOtherPoint x))

/-- The core of a tube of the `toOther` copy, in the bordism itself. -/
def coreSet (τ : Circle × ℂ → V.toOther.carrier) : Set V.carrier :=
  V.toOtherPoint.symm '' Canon.coreCircle τ

/-- The core in the two parts of the library. -/
theorem mem_coreSet_iff {τ : Circle × ℂ → V.toOther.carrier} {x : V.carrier} :
    x ∈ coreSet τ ↔ V.toOtherPoint x ∈ Canon.coreCircle τ := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Equiv.apply_symm_apply]
  · exact fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩

/-- The surgery along one tube has as core of `τ` the one of the family. -/
theorem iUnion_const_core {τ : Circle × ℂ → V.toOther.carrier} :
    (⋃ _ : Fin 1, Canon.coreCircle τ) = Canon.coreCircle τ := iUnion_const _

section

variable {τ : Circle × ℂ → V.toOther.carrier} {σ : Circle × ℂ → V'.toOther.carrier}
  {f : V.toOther.carrier → V'.toOther.carrier}
  (h : V.toOther.IsSurgeryAlong V'.toOther (fun _ : Fin 1 => τ) (fun _ => σ) f)
include h

/-- The tube of a surgery is oriented. -/
theorem isOrientedTube_of_surgery :
    Canon.IsOrientedTube V.toOther.orientation (Canon.coreCircle τ) τ :=
  h.gluing.link.tube 0

/-- The tube consists of inner points. -/
theorem isInteriorPoint_tube (p : Circle × ℂ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (V.toOtherPoint.symm (τ p)) := by
  refine ((V.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).2 ?_
  show (Canon.collarModel 2).IsInteriorPoint (V.toOtherPoint (V.toOtherPoint.symm (τ p)))
  rw [Equiv.apply_symm_apply]
  exact h.range_subset 0 (mem_range_self p)

/-- The new tube consists of inner points. -/
theorem isInteriorPoint_newTube (p : Circle × ℂ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint (V'.toOtherPoint.symm (σ p)) := by
  refine ((V'.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).2 ?_
  show (Canon.collarModel 2).IsInteriorPoint (V'.toOtherPoint (V'.toOtherPoint.symm (σ p)))
  rw [Equiv.apply_symm_apply]
  exact h.range_newTube_subset 0 (mem_range_self p)

/-- The core is closed. -/
theorem isClosed_coreSet : IsClosed (coreSet τ) := by
  have : coreSet τ = V.toOtherDiffeomorph ⁻¹' Canon.coreCircle τ :=
    Set.ext fun x => mem_coreSet_iff
  rw [this]
  exact (iUnion_const_core ▸ h.isClosed_cores).preimage V.toOtherDiffeomorph.continuous

/-- The core is inside. -/
theorem isInteriorPoint_of_mem_coreSet {x : V.carrier} (hx : x ∈ coreSet τ) :
    (𝓡∂ (2 + 1)).IsInteriorPoint x := by
  obtain ⟨_, ⟨z, rfl⟩, rfl⟩ := hx
  exact isInteriorPoint_tube h _

/-- The ends miss the core. -/
theorem boundaryMap_notMem_coreSet (y : M.carrier ⊕ N.carrier) : V.boundaryMap y ∉ coreSet τ :=
  fun hy => (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
    (isInteriorPoint_of_mem_coreSet h hy)
    (show V.boundaryMap y ∈ (𝓡∂ (2 + 1)).boundary V.carrier by
      rw [← V.range_boundaryMap]; exact ⟨y, rfl⟩)

/-- Off the core the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_surgeryMap {x : V.carrier} (hx : x ∉ coreSet τ) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (surgeryMap f) x :=
  ((V.toOtherDiffeomorph.isLocalDiffeomorph x).comp _ _
    (h.isLocalDiffeomorphAt (p := V.toOtherPoint x)
      (by rw [iUnion_const_core]; exact fun hm => hx (mem_coreSet_iff.2 hm)))).comp _ _
    (V'.toOtherDiffeomorph.symm.isLocalDiffeomorph _)

/-- Off the core the gluing map keeps the orientation. -/
theorem preservesAt_surgeryMap {x : V.carrier} (hx : x ∉ coreSet τ) :
    V.orientation.PreservesAt V'.orientation (surgeryMap f) x := by
  refine DGGPR.Spanning.preservesAt_of_toOther
    ((isLocalDiffeomorphAt_surgeryMap h hx).mdifferentiableAt (by simp)) ?_
  have e : V'.toOtherPoint ∘ surgeryMap f ∘ V.toOtherPoint.symm = f := funext fun p => by
    simp [surgeryMap]
  rw [e]
  exact h.gluing.orientation _ fun _ hm => hx (mem_coreSet_iff.2 hm)

/-- The gluing map is injective off the core. -/
theorem injOn_surgeryMap : InjOn (surgeryMap f) (coreSet τ)ᶜ := fun x hx y hy e =>
  V.toOtherPoint.injective (h.gluing.injOn
    (by rw [iUnion_const_core]; exact fun hm => hx (mem_coreSet_iff.2 hm))
    (by rw [iUnion_const_core]; exact fun hm => hy (mem_coreSet_iff.2 hm))
    (V'.toOtherPoint.symm.injective e))

/-- The gluing map carries the outside of one core onto that of the other. -/
theorem image_surgeryMap : surgeryMap f '' (coreSet τ)ᶜ = (coreSet σ)ᶜ := by
  have e := h.gluing.image_compl
  rw [iUnion_const, iUnion_const] at e
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ hy
    refine e.le (mem_image_of_mem f (show V.toOtherPoint x ∈ (Canon.coreCircle τ)ᶜ from
      fun hm => hx (mem_coreSet_iff.2 hm))) ?_
    simpa [surgeryMap] using mem_coreSet_iff.1 hy
  · intro hy
    obtain ⟨p, hp, hpe⟩ := e.ge (show V'.toOtherPoint y ∈ (Canon.coreCircle σ)ᶜ from
      fun hm => hy (mem_coreSet_iff.2 hm))
    exact ⟨V.toOtherPoint.symm p, fun hm => hp (by simpa using mem_coreSet_iff.1 hm), by
      simp [surgeryMap, hpe]⟩

/-- Near the incoming end the gluing map respects the collars. -/
theorem surgeryMap_inCollar (y : M.carrier) :
    surgeryMap f ∘ V.inCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] V'.inCollar := by
  have ht := (continuous_swap (X := EuclideanHalfSpace 1) (Y := M.carrier)).tendsto
    (Manifold.halfLineMk 0, y)
  rw [Prod.swap_prod_mk, halfLineMk_zero] at ht
  rw [halfLineMk_zero]
  refine (ht.eventually (h.comp_inCollar y)).mono fun q hq => V'.toOtherPoint.injective ?_
  simp only [surgeryMap, comp_apply, Equiv.apply_symm_apply]
  exact hq

/-- Near the outgoing end the gluing map respects the collars. -/
theorem surgeryMap_outCollar (y : N.carrier) :
    surgeryMap f ∘ V.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] V'.outCollar := by
  have ht := (continuous_swap (X := EuclideanHalfSpace 1) (Y := N.carrier)).tendsto
    (Manifold.halfLineMk 0, y)
  rw [Prod.swap_prod_mk, halfLineMk_zero] at ht
  rw [halfLineMk_zero]
  refine (ht.eventually (h.comp_outCollar y)).mono fun q hq => V'.toOtherPoint.injective ?_
  simp only [surgeryMap, comp_apply, Equiv.apply_symm_apply]
  exact hq

end

end SkeinStructure.GraphBasis

end
