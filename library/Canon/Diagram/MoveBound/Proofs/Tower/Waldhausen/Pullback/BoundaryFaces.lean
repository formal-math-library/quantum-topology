/-
Unmatched faces and the boundary of a list.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideLoop
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.ClosedSphere
import Canon.Lemmas.LowDimensionalTopology.Tower.PlacedOrder

/-!
# Unmatched faces and the boundary

The boundary of a manifold given by a list is made of the triangles in one tetrahedron only.  Such
a triangle is a face without a partner, and a face without a partner is such a triangle.

## Main results

* `LowDimensionalTopology.Tower.exists_unmatched_face_of_mem_edgeSet`: a boundary point is on such a face.
* `LowDimensionalTopology.Tower.placeMap_mem_edgeSet_of_ends`: an edge of a dart not glued is in the boundary.

This file contains auxiliary lemmas only.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Knottedness NormalSurfaces.Knottedness.PatternedComplex Canon.Chartwise
open NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open NormalSurfaces.Knottedness.Simplicial (apex far ends_ne)
open StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {σ : Fin (tetraList d).length → Equiv.Perm (Fin 4)}

/-- A point of the boundary is placed on a face without a partner. -/
theorem exists_unmatched_face_of_mem_edgeSet (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ edgeSet (tetrahedraSpace d)) :
    ∃ (u : Fin (tetraList d).length) (w : stdSimplex ℝ (Fin 4)) (e : Fin 4),
      placeMap (fun t => V t ∘ σ t) u w = z ∧ (w : Fin 4 → ℝ) e = 0 ∧
        ∀ q, ¬ Stage.Matched (fun t => V t ∘ σ t) (u, e) q := by
  classical
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  have hinj' : ∀ t, Injective (V t ∘ σ t) := fun t => (hinj t).comp (σ t).injective
  rw [edgeSet, image_boundary_eq_sideSpace hman, space_spanComplex, mem_iUnion₂] at hz
  obtain ⟨w, hw, hstd, hzero⟩ := hz
  obtain ⟨hw3, hdeg⟩ := Canon.TriangleSurface.mem_boundaryTriangles.1 (Finset.mem_coe.1 hw)
  rw [← card_tetrahedra_eq_degree hd hV hinj hne w, Finset.card_eq_one] at hdeg
  obtain ⟨t, ht⟩ := hdeg
  have himage : ∀ u, Finset.univ.image (V u ∘ σ u) = Finset.univ.image (V u) := fun u =>
    Finset.coe_injective (by
      rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ, image_univ]
      exact (σ u).surjective.range_comp _)
  have hwt : w ⊆ Finset.univ.image (V t ∘ σ t) :=
    (himage t).symm ▸ (Finset.mem_filter.1 (ht.symm.subset (Finset.mem_singleton_self t))).2
  obtain ⟨e, he⟩ : ∃ e, (V t ∘ σ t) e ∉ w := by
    by_contra! hall
    have h4 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 4))) (V t ∘ σ t)
      (fun b _ => hall b) (hinj' t).injOn
    simp [hw3] at h4
  obtain ⟨c, hc, hcz⟩ := exists_placeMap_eq hinj' (t := t) hstd fun k hk => by
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (hwt (by_contra fun h => hk (hzero k h)))
    exact ⟨b, hb⟩
  refine ⟨t, ⟨c, hc⟩, e, hcz, ?_, fun q hq => hq.1 ?_⟩
  · show c e = 0
    rw [← placeMap_apply_label hinj' t c e, hcz]
    exact hzero _ he
  · refine Finset.mem_singleton.1 (ht ▸ Finset.mem_filter.2 ⟨Finset.mem_univ q.1, ?_⟩)
    rw [← himage]
    intro k hk
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (hwt hk)
    have hmem : (V t ∘ σ t) b ∈ Stage.faceSet (fun t => V t ∘ σ t) (t, e) :=
      Finset.mem_image.2 ⟨b, Finset.mem_erase.2
        ⟨fun h : b = e => he (h ▸ hk), Finset.mem_univ b⟩, rfl⟩
    rw [← hq.2] at hmem
    obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 hmem
    exact Finset.mem_image.2 ⟨b', Finset.mem_univ b', hb'⟩

/-- An edge of a dart that is not glued lies in the boundary. -/
theorem placeMap_mem_edgeSet_of_ends (hd : IsTetrahedronList d)
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {h : IsStageData fun t => V t ∘ σ t} {e : Fin h.simplicialComplex.size}
    (he : h.simplicialComplex.kind e ≠ .glued) {w : Fin 4 → ℝ} (hw : w ∈ stdSimplex ℝ (Fin 4))
    (hends : ∀ c, c ≠ (dartEquiv h e).2.1 → c ≠ far (dartEquiv h e).2 → w c = 0) :
    placeMap (fun t => V t ∘ σ t) (dartEquiv h e).1 w ∈ edgeSet (tetrahedraSpace d) := by
  classical
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  have hinj' : ∀ t, Injective (V t ∘ σ t) := fun t => (hinj t).comp (σ t).injective
  set v := fun t => V t ∘ σ t
  set t := (dartEquiv h e).1
  set a := apex (dartEquiv h e).2
  have hun : ∀ q, ¬ Stage.Matched v (t, a) q := fun q hq =>
    he (Simplicial.glueFun_of_matched h hq).1
  obtain ⟨l, hl, hlt⟩ : ∃ l ∈ d.2, ∀ b, (V t b : ℕ) ∈ l := by
    obtain ⟨V₁, hV₁, -, -, hmem₁, -⟩ := exists_memberLabels hd
    obtain rfl : V₁ = V :=
      funext fun t => funext fun b => Fin.ext ((hV₁ t b).symm.trans (hV t b))
    obtain ⟨l, hl, hr⟩ := hmem₁ t
    exact ⟨l, hl, fun b => (hr _).1 (mem_range_self b)⟩
  have hX : placeMap v t w ∈ tetrahedraSpace d :=
    NormalSurfaces.Conjugacy.mem_tetrahedraSpace.2 ⟨l, hl,
      NormalSurfaces.Conjugacy.mem_faceSet.1 (placeMap_mem_faceSet (v := v) hinj'
        (fun b => hlt (σ t b)) hw)⟩
  obtain ⟨hcard, hone⟩ := card_face_eq_and_card_tetrahedra_eq_one (v := v) (v₀ := V) hinj'
    (fun u => (σ u).surjective.range_comp _) hun
  refine ⟨⟨_, hX⟩, mem_boundary_of_card_eq_one hd hV hman hcard hone fun i hi => ?_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, v t c = i := by
    by_contra hcon
    push Not at hcon
    exact hi (placeMap_apply_of_notMem t w hcon)
  refine Finset.mem_image.2 ⟨c, Finset.mem_erase.2 ⟨fun h' : c = a => hi ?_,
    Finset.mem_univ c⟩, hc⟩
  subst hc
  refine (placeMap_apply_label hinj' t w c).trans (hends c ?_ ?_)
  · exact h' ▸ (ends_ne _).2.1.symm
  · exact h' ▸ (ends_ne _).2.2.symm

end LowDimensionalTopology.Tower
