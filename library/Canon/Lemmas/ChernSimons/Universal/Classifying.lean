/-
Classifying maps of bundles of compact groups with a regular second countable total space.
-/
import Canon.Lemmas.Topology.ClassifyingMap
import Canon.Lemmas.Topology.FiberBundle.PrincipalBundle
import Canon.Topology.FiberBundle.Principal
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Classifying maps of bundles of compact groups

The projection of a principal bundle with compact group is open and closed, so the base inherits
regularity and second countability from the total space and every such bundle has a classifying
map into each universal bundle.

## Main results

* `PrincipalBundle.isPrincipalBundle_inv`: the projection, for the left action by inverses.
* `PrincipalBundle.regularSpace_base`: the base is regular.
* `PrincipalBundle.exists_isClassifyingMap_inv`: a classifying map exists.
-/

open Bundle MulOpposite Set Topology
open scoped Pointwise

universe u v

namespace PrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {B : Type v} [TopologicalSpace B]
  (P : PrincipalBundle.{u} G B)

/-- The projection of a principal bundle is a principal bundle for the left action by inverses. -/
theorem isPrincipalBundle_inv :
    letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
    IsPrincipalBundle G P.proj := by
  intro b
  obtain ⟨e, hb, he⟩ := P.exists_trivialization b
  refine ⟨e, hb, fun p hp g => ?_⟩
  have hmem : op g⁻¹ • p ∈ e.source := by
    rw [e.mem_source, P.proj_smul]
    exact e.mem_source.mp hp
  refine ⟨hmem, Prod.ext ?_ (he p hp g⁻¹)⟩
  show (e (op g⁻¹ • p)).1 = (e p).1
  rw [e.coe_fst hmem, P.proj_smul, e.coe_fst hp]

/-- The saturation of a set is the union of its translates. -/
theorem preimage_image_proj_eq_smul (C : Set P.E) :
    P.proj ⁻¹' (P.proj '' C) = (fun x : Gᵐᵒᵖ × P.E => x.1 • x.2) '' (univ ×ˢ C) := by
  ext p
  constructor
  · rintro ⟨c, hc, hcp⟩
    obtain ⟨g, hg⟩ := P.exists_smul_eq hcp
    exact ⟨(op g, c), ⟨mem_univ _, hc⟩, hg⟩
  · rintro ⟨⟨g, c⟩, ⟨-, hc⟩, rfl⟩
    exact ⟨c, hc, (P.proj_smul g c).symm⟩

/-- The base of a bundle of a compact group with regular total space is regular. -/
theorem regularSpace_base [CompactSpace G] [IsTopologicalGroup G] [RegularSpace P.E] :
    RegularSpace B := by
  have hq := P.isOpenQuotientMap_proj
  have : CompactSpace Gᵐᵒᵖ := MulOpposite.opHomeomorph.compactSpace
  have hclosed : IsClosedMap P.proj := fun C hC => by
    rw [← hq.isQuotientMap.isClosed_preimage]
    have h : P.proj ⁻¹' (P.proj '' C) = (univ : Set Gᵐᵒᵖ) • C := by
      rw [P.preimage_image_proj_eq_smul, ← image2_smul]
      exact image_prod (fun (g : Gᵐᵒᵖ) p => g • p)
    rw [h]
    exact hC.smul_left_of_isCompact isCompact_univ
  have hfib : ∀ b, IsCompact (P.proj ⁻¹' {b}) := fun b => by
    obtain ⟨p, rfl⟩ := P.surjective_proj b
    rw [← image_singleton, P.preimage_image_proj_eq_smul]
    exact (isCompact_univ.prod isCompact_singleton).image continuous_smul
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun b s hs => ?_
  obtain ⟨U, hUs, hU, hbU⟩ := mem_nhds_iff.1 hs
  obtain ⟨K, hK, hKcl, hKU⟩ :=
    (hfib b).exists_isOpen_closure_subset
      ((hU.preimage hq.continuous).mem_nhdsSet.2 fun p (hp : P.proj p = b) => by
        simpa [hp] using hbU)
  refine ⟨P.proj '' closure K, ?_, hclosed _ isClosed_closure,
    (image_subset_iff.2 hKU).trans hUs⟩
  obtain ⟨p, rfl⟩ := P.surjective_proj b
  exact Filter.mem_of_superset ((hq.isOpenMap K hK).mem_nhds
    ⟨p, hKcl rfl, rfl⟩) (image_mono subset_closure)

/-- A bundle of a compact group with regular second countable total space over a Hausdorff base has
a classifying map into every universal bundle. -/
theorem exists_isClassifyingMap_inv [CompactSpace G] [IsTopologicalGroup G] [T2Space B]
    [RegularSpace P.E] [SecondCountableTopology P.E] {EG BG : Type*} [TopologicalSpace EG]
    [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG} (hξ : IsUniversalPrincipalBundle G ξ) :
    letI : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
    ∃ γ : C(B, BG), IsPrincipalBundle.IsClassifyingMap G ξ P.proj γ := by
  let _ : MulAction G P.E := MulAction.compHom P.E (MulEquiv.inv' G).toMonoidHom
  have hp := P.isPrincipalBundle_inv
  have hq := P.isOpenQuotientMap_proj
  have := P.regularSpace_base
  have : SecondCountableTopology B := hq.isQuotientMap.secondCountableTopology hq.isOpenMap
  have : T3Space B := {}
  let _ : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
  exact hξ.exists_isClassifyingMap hp

end PrincipalBundle
