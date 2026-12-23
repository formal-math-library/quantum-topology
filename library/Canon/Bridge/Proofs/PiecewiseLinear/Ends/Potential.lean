import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PL.DoubleCover

/-!
# Cocycles on a subdivided cone

A cone is contractible, so a mod 2 cocycle on the edges of a subdivision of a cone is a
coboundary: the double cover has a section, glued from lifts of the cones over the faces.

* `Canon.Ends.IsConeOnSurface.exists_potential`: the coboundary.
-/

open Set Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K₀ K : SimplicialComplex ℝ E} {v : E}

/-- A cocycle on the edges of a subdivided cone is the coboundary of a potential, which can be
given any value at the vertex. -/
theorem IsConeOnSurface.exists_potential (hK₀ : IsConeOnSurface K₀ v) (hsub : IsSubdivision K K₀)
    (hK : K.faces.Finite) {c : E → E → ZMod 2} (hc : IsEdgeCocycle K c) (i : ZMod 2) :
    ∃ φ : E → ZMod 2, φ v = i ∧ ∀ s ∈ K.faces, ∀ x ∈ s, ∀ y ∈ s, c x y = φ x + φ y := by
  classical
  let V := hK.toFinset.biUnion id
  have hV : ∀ s ∈ K.faces, s ⊆ V := fun s hs x hx ↦
    Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hx⟩
  obtain ⟨e, he, hev⟩ : ∃ e ∈ (DoubleCover.complex V hc hV).space, e.1 = v := by
    have : v ∈ K.space := hsub.space_eq.symm ▸
      openFace_subset_space hK₀.vertex_mem (by rw [openFace_singleton]; rfl)
    rwa [← DoubleCover.image_fst hc hV] at this
  have hlift : ∀ s : {s // s ∈ K₀.faces ∧ v ∈ s}, ∃ g : E → E × (V × ZMod 2 → ℝ),
      ContinuousOn g (convexHull ℝ (s.1 : Set E)) ∧
      MapsTo g (convexHull ℝ (s.1 : Set E)) (DoubleCover.complex V hc hV).space ∧
      (∀ x ∈ convexHull ℝ (s.1 : Set E), (g x).1 = x) ∧ g v = e := fun s ↦ by
    obtain ⟨g, hg, h⟩ := DoubleCover.exists_lift hc hV hK (convex_convexHull ℝ _)
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _)
      (fun x hx ↦ hsub.space_eq.symm ▸ K₀.convexHull_subset_space s.2.1 hx)
      (subset_convexHull ℝ _ s.2.2) he hev
    exact ⟨g, hg.1, h⟩
  choose g hgc hgm hgf hgv using hlift
  have hagree : ∀ s t, EqOn (g s) (g t)
      (convexHull ℝ (s.1 : Set E) ∩ convexHull ℝ (t.1 : Set E)) := fun s t ↦
    DoubleCover.eqOn_of_fst_eq hc hV hK
      ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)).isPreconnected
      ((hgc s).mono inter_subset_left) ((hgc t).mono inter_subset_right)
      ((hgm s).mono inter_subset_left subset_rfl) ((hgm t).mono inter_subset_right subset_rfl)
      (fun x hx ↦ (hgf s x hx.1).trans (hgf t x hx.2).symm)
      ⟨subset_convexHull ℝ _ s.2.2, subset_convexHull ℝ _ t.2.2⟩ ((hgv s).trans (hgv t).symm)
  have hcov : ∀ x ∈ K₀.space, ∃ s : {s // s ∈ K₀.faces ∧ v ∈ s},
      x ∈ convexHull ℝ (s.1 : Set E) := fun x hx ↦ by
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht, hst, -, hvt⟩ := hK₀.exists_tetrahedron hs
    exact ⟨⟨t, ht, hvt⟩, convexHull_mono (Finset.coe_subset.2 hst) hxs⟩
  let σ : E → E × (V × ZMod 2 → ℝ) := fun x ↦
    if h : x ∈ K₀.space then g (hcov x h).choose x else e
  have hσ : ∀ s, EqOn σ (g s) (convexHull ℝ (s.1 : Set E)) := fun s x hx ↦ by
    have h : x ∈ K₀.space := K₀.convexHull_subset_space s.2.1 hx
    simp only [σ, dif_pos h]
    exact hagree _ s ⟨(hcov x h).choose_spec, hx⟩
  have : Finite {s // s ∈ K₀.faces ∧ v ∈ s} :=
    (hK₀.finite.subset fun s hs ↦ hs.1).to_subtype
  have hσc : ContinuousOn σ K₀.space := by
    refine ((locallyFinite_of_finite fun s : {s // s ∈ K₀.faces ∧ v ∈ s} ↦
      convexHull ℝ (s.1 : Set E)).continuousOn_iUnion
      (fun s ↦ s.1.finite_toSet.isClosed_convexHull ℝ)
      fun s ↦ (hgc s).congr (hσ s)).mono fun x hx ↦ mem_iUnion.2 (hcov x hx)
  have hσm : MapsTo σ K₀.space (DoubleCover.complex V hc hV).space := fun x hx ↦ by
    obtain ⟨s, hs⟩ := hcov x hx
    rw [hσ s hs]
    exact hgm s hs
  obtain ⟨φ, hφ⟩ := DoubleCover.exists_coboundary_of_section hc hV hK hσc hσm fun x hx ↦ by
    obtain ⟨s, hs⟩ := hcov x hx
    rw [hσ s hs]
    exact hgf s x hs
  refine ⟨fun w ↦ φ w + (φ v + i), ?_, fun s hs x hx y hy ↦ ?_⟩
  · simp only [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  · simp only
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
    exact hφ s hs (hsub.space_eq ▸ K.convexHull_subset_space hs) x hx y hy

end Canon.Ends
