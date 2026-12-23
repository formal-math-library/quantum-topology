/-
The embedded cobordisms between two smoothings, modulo the local relations, are a tube theory.
-/
import Canon.BarNatan.Bracket.EmbeddedCob3Local
import Canon.Lemmas.BarNatan.EmbeddedLocal.InsideChange
import Canon.Lemmas.BarNatan.EmbeddedLocal.TubeTheory
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Models
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Value

/-!
# The tube theory of embedded cobordisms

The surfaces in the solid cylinder from one smoothing to another may be changed at will inside
compact parts of the open cylinder, and their classes in `Cob³/l` respect isotopies, the sphere
relation and the relation `4Tu`.  So they form a tube theory on the open cylinder.

## Main results

* `RefinedNotions.EmbeddedLocal.tubeTheory S S'`: the tube theory.
-/

open Set Metric Function Manifold CategoryTheory FurtherNotions.AnnularCobordism
open BarNatan BarNatan.CylinderCobordism BarNatan.EmbeddedCob3
open ComparisonTheorems.WehrliEmbedded hiding curve
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions.EmbeddedLocal

/-- A surface that is a round sphere in a window has this sphere as a component. -/
theorem hasSphereComponent_of_preimage {U : Set (ℂ × ℝ)} {e : ℂ × ℝ → ℂ × ℝ} (hU : IsClosed U)
    (he : IsWindow (interior solidCylinder) e)
    (h : e ⁻¹' U = FurtherNotions.AnnularCobordism.sphere) : HasSphereComponent U := by
  set S := FurtherNotions.AnnularCobordism.sphere with hS
  have hsc : IsCompact S := isCompact_iff_compactSpace.2 sphereHomeomorph.symm.compactSpace
  have hcon : IsConnected S := FurtherNotions.AnnularCobordism.isConnected_sphere
  have he' := he.isOpenEmbedding
  have hUe : U ∩ range e = e '' S := by rw [← h, image_preimage_eq_inter_range]
  have hd : U = e '' S ∪ U \ range e := by rw [← hUe, inter_union_sdiff]
  obtain ⟨q, hq⟩ := hcon.nonempty
  have hqU : e q ∈ e '' S := mem_image_of_mem e hq
  have hc : connectedComponentIn U (e q) = e '' S := by
    rw [hd, FurtherNotions.connectedComponentIn_union_left (hsc.image he'.continuous).isClosed
      (hU.sdiff he'.isOpen_range)
      (disjoint_left.2 fun x hx hx' => hx'.2 (image_subset_range _ _ hx)) hqU]
    exact (hcon.image e he'.continuous.continuousOn).isPreconnected.connectedComponentIn hqU
  refine ⟨e q, (hUe.symm.subset hqU).1, ?_, ?_⟩
  · rw [hc, ← interior_solidCylinder]
    exact (image_subset_range _ _).trans he.range_subset
  · rw [hc]
    exact ⟨(he'.isEmbedding.homeomorphImage S).symm.trans sphereHomeomorph⟩

variable {B : Set ℂ}

/-- The surfaces of the cobordisms from the smoothing `S` to the smoothing `S'`. -/
def IsEmbedded (S S' : EmbeddedCob3 B) (U : Set (ℂ × ℝ)) : Prop :=
  IsCobordism B (curve S') (curve S) U ∧ IsVertical U

open Classical in
/-- The class of a surface in `Cob³/l`. -/
def embeddedCls (S S' : EmbeddedCob3 B) (U : Set (ℂ × ℝ)) :
    EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S' :=
  if h : IsEmbedded S S' U then EmbeddedCob3l.homMk (homMk U h.1 h.2) else 0

variable {S S' : EmbeddedCob3 B} {U F K : Set (ℂ × ℝ)}

theorem embeddedCls_eq (h : IsEmbedded S S' U) :
    embeddedCls S S' U = EmbeddedCob3l.homMk (homMk U h.1 h.2) :=
  dif_pos h

/-- The class of a cobordism with a closed sphere among its components is zero. -/
theorem embeddedCls_eq_zero (h : IsEmbedded S S' U) (hs : HasSphereComponent U) :
    embeddedCls S S' U = 0 := by
  rw [embeddedCls_eq h]
  exact (EmbeddedCob3l.quotient_map_eq (Or.inl (AddSubgroup.subset_closure
    ⟨U, h.1, h.2, hs, sub_zero _⟩))).trans ((EmbeddedCob3l.quotient B).map_zero _ _)

/-- **The tube theory of embedded cobordisms.**  Its surfaces are the cobordisms from the smoothing
`S` to the smoothing `S'`, and its classes are the morphisms of `Cob³/l`. -/
def tubeTheory (S S' : EmbeddedCob3 B) :
    TubeTheory (interior solidCylinder) (EmbeddedCob3l.of S ⟶ EmbeddedCob3l.of S') where
  IsSurface := IsEmbedded S S'
  cls := embeddedCls S S'
  isOpen := isOpen_interior
  isClosed h := h.1.2.2.1.isClosed
  isSurfaceAt h p hp := isSurfaceAt_of_isNeatSurface h.1.2.2.2.2.1 hp.1 hp.2
  change h hF hs hK hKΩ hFU := isCobordism_change h.1 h.2 hF hs hK hKΩ hFU
  cls_eq_of_isotopicIn {U U'} h h' hUU := by
    rw [embeddedCls_eq h, embeddedCls_eq h']
    exact congrArg EmbeddedCob3l.homMk (Quotient.sound hUU.boundaryIsotopic)
  cls_eq_zero_of_sphere h he hUe :=
    embeddedCls_eq_zero h (hasSphereComponent_of_preimage h.1.2.2.1.isClosed he hUe)
  cls_fourTube {C e} h he hC hCC := by
    rw [embeddedCls_eq (h 0), embeddedCls_eq (h 1), embeddedCls_eq (h 2), embeddedCls_eq (h 3)]
    refine ((EmbeddedCob3l.quotient B).map_add.symm.trans (EmbeddedCob3l.quotient_map_eq
      (Or.inr (Or.inr ?_)))).trans (EmbeddedCob3l.quotient B).map_add
    exact AddSubgroup.subset_closure ⟨C, e, fun k => (h k).1, fun k => (h k).2,
      ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩, hC, hCC, rfl⟩

end RefinedNotions.EmbeddedLocal
