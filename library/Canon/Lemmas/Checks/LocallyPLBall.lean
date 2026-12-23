/-
Complexes whose points have neighbourhoods that are images of a simplex under piecewise linear
embeddings.
-/
import Canon.Topology.PiecewiseLinear.LocallyFinite
import Canon.Lemmas.DefectTQFT.PL.AffineImage
import Canon.Lemmas.PiecewiseLinear.Cells
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Lemmas.SimplicialComplex.PLComposition

/-!
# Piecewise linear manifolds by embedded simplices

A complex in which every point has a neighbourhood piecewise linearly homeomorphic to the standard
`n`-simplex is given in the library with a complex that triangulates the neighbourhood. Here the
neighbourhood is the image of an injective piecewise linear map of the standard simplex, with no
complex chosen, and the two are shown to be the same.

## Main results

* `Checks.LocallyPLBall.exists_image_complex`: the image of a finite complex under an injective
  piecewise linear map is the space of a complex piecewise linearly homeomorphic to it.
* `Checks.LocallyPLBall.isLocallyPLBall_iff`: the two forms agree.
-/

open Geometry Geometry.SimplicialComplex Set Topology

namespace Checks.LocallyPLBall

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A piecewise linear map into the space of a finite complex `A`, each simplex of which lies in a
simplex of `K`, is piecewise linear as a map into `K`. -/
theorem isPiecewiseLinear_of_isPLMap {L : SimplicialComplex ℝ F} {A K : SimplicialComplex ℝ E}
    (hA : A.faces.Finite)
    (hAK : ∀ s ∈ A.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E))
    {f : L.space → K.space} (hfA : ∀ y, (f y : E) ∈ A.space)
    (hf : L.IsPLMap fun y => (f y : E)) : L.IsPiecewiseLinear K f := by
  obtain ⟨hL, T, hT, hTL, hTf⟩ := hf
  choose! a ha using hTf
  obtain ⟨T', hT', hsp, href, himage⟩ := exists_subdivision_image_subset T hT L hL
    (fun _ => AffineMap.id ℝ F) fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      exact hTL.le (convexHull_subset_space hs hx)
  choose! r hr hrsub using href
  obtain ⟨T'', hT'', hsp', href', himage'⟩ := exists_subdivision_image_subset T' hT' A hA
    (fun s => a (r s)) fun s hs => by
      rintro _ ⟨x, hx, rfl⟩
      have hxT : x ∈ T.space := convexHull_subset_space (hr s hs) (hrsub s hs hx)
      exact ha (r s) (hr s hs) ⟨x, hTL.le hxT⟩ (hrsub s hs hx) ▸ hfA ⟨x, hTL.le hxT⟩
  refine ⟨T'', hsp'.trans (hsp.trans hTL), fun σ hσ => ?_, fun _ _ => hT''.subset fun s hs => hs.1,
    fun σ hσ => ?_⟩
  · obtain ⟨s, hs, hσs⟩ := href' σ hσ
    obtain ⟨t, ht, hst⟩ := himage s hs (r s) (hr s hs) (hrsub s hs)
    exact ⟨t, ht, AffineMap.id ℝ F, fun x hx => ⟨rfl, hst ⟨x, hσs hx, rfl⟩⟩⟩
  · obtain ⟨s, hs, hσs⟩ := href' σ hσ
    obtain ⟨u, hu, hDu⟩ := himage' σ hσ s hs hσs
    obtain ⟨t, ht, hut⟩ := hAK u hu
    exact ⟨t, ht, a (r s), fun x hx =>
      ⟨ha (r s) (hr s hs) _ (hrsub s hs (hσs hx)), hut (hDu (mem_image_of_mem _ hx))⟩⟩

/-- **The image of a finite complex under an injective piecewise linear map.** Let `f` be an
injective piecewise linear map from the space of a finite complex `L` to the space of `K`. There is
a complex `A` whose space is the image of `f`, each simplex of which lies in a simplex of `K`, and
which is piecewise linearly homeomorphic to `L`. -/
theorem exists_image_complex {L : SimplicialComplex ℝ F} {K : SimplicialComplex ℝ E}
    (hL : L.faces.Finite) {f : L.space → K.space} (hf : Function.Injective f)
    (hpl : L.IsPiecewiseLinear K f) :
    ∃ A : SimplicialComplex ℝ E, Nonempty (PLEquiv A L) ∧ A.space = range (fun y => (f y : E)) ∧
      ∀ s ∈ A.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) := by
  classical
  obtain ⟨T, hTL, href, hfin, hTf⟩ := hpl
  have hT : T.faces.Finite := by
    refine (hL.biUnion fun t ht => hfin t ht).subset fun s hs => ?_
    obtain ⟨t, ht, a, ha⟩ := href s hs
    refine mem_biUnion ht ⟨hs, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := ha ⟨x, convexHull_subset_space hs hx⟩ hx
    rwa [← h1] at h2
  choose! t ht a ha using hTf
  -- the map on the ambient space
  let g : F → E := fun y => if h : y ∈ L.space then f ⟨y, h⟩ else 0
  have hg : ∀ y : L.space, g y = f y := fun y => dif_pos y.2
  have hga : ∀ s ∈ T.faces, ∀ y ∈ convexHull ℝ (s : Set F), g y = a s y ∧
      a s y ∈ convexHull ℝ (t s : Set E) := fun s hs y hy => by
    have hyT : y ∈ T.space := convexHull_subset_space hs hy
    have h := ha s hs ⟨y, hyT⟩ hy
    exact ⟨(hg ⟨y, hTL.le hyT⟩).trans h.1, h.2⟩
  have hinj : InjOn g T.space := fun y hy z hz hyz => by
    have h := hg ⟨y, hTL.le hy⟩
    have h' := hg ⟨z, hTL.le hz⟩
    exact congrArg Subtype.val (hf (Subtype.ext (h.symm.trans (hyz.trans h'))))
  have haff : ∀ s ∈ T.faces, ∀ w : F → ℝ, (∀ v ∈ s, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
      g (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v • g v := fun s hs w hw hw1 => by
    rw [(hga s hs _ (Finset.mem_convexHull'.2 ⟨w, hw, hw1, rfl⟩)).1]
    have e := Finset.map_affineCombination s _root_.id w hw1 (a s)
    rw [s.affineCombination_eq_linear_combination _ _ hw1,
      s.affineCombination_eq_linear_combination _ _ hw1] at e
    refine e.trans (Finset.sum_congr rfl fun v hv => ?_)
    rw [(hga s hs v (subset_convexHull ℝ _ hv)).1]
    rfl
  set A := T.imageOfAffineOnFaces g hinj haff with hA
  have hAfin : A.faces.Finite := hT.image _
  have hsp : A.space = range (fun y => (f y : E)) := by
    rw [hA, space_imageOfAffineOnFaces, hTL]
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, (hg ⟨y, hy⟩).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y, y.2, hg y⟩
  let e : L.space ≃ A.space := Equiv.ofBijective (fun y => ⟨f y, hsp.ge ⟨y, rfl⟩⟩)
    ⟨fun y z h => hf (Subtype.ext (congrArg (fun z : A.space => (z : E)) h)), fun z => by
      obtain ⟨y, hy⟩ := hsp.le z.2
      exact ⟨y, Subtype.ext hy⟩⟩
  have he : ∀ y, (e y : E) = g y := fun y => (hg y).symm
  refine ⟨A, ⟨⟨e.symm, ⟨hAfin, A, hAfin, rfl, ?_⟩, hL, T, hT, hTL,
    fun s hs => ⟨a s, fun y hy => ?_⟩⟩⟩, hsp, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨b, hb⟩ := PiecewiseLinear.exists_affine_leftInverse
      (convex_convexHull ℝ (s : Set F)) (a s) fun y hy z hz hyz =>
        hinj (convexHull_subset_space hs hy) (convexHull_subset_space hs hz)
          ((hga s hs y hy).1.trans (hyz.trans (hga s hs z hz).1.symm))
    refine ⟨b, fun z hz => ?_⟩
    obtain ⟨w, hw, hw1, hz'⟩ := Finset.mem_convexHull'.1 hz
    have hs' : InjOn g s := fun y hy z hz => hinj (convexHull_subset_space hs
      (subset_convexHull ℝ _ hy)) (convexHull_subset_space hs (subset_convexHull ℝ _ hz))
    rw [Finset.sum_image hs'] at hw1 hz'
    have hw' : ∀ v ∈ s, 0 ≤ w (g v) := fun v hv => hw _ (Finset.mem_image_of_mem g hv)
    have hy : ∑ v ∈ s, w (g v) • v ∈ convexHull ℝ (s : Set F) :=
      Finset.mem_convexHull'.2 ⟨fun v => w (g v), hw', hw1, rfl⟩
    have hzg : (z : E) = g (∑ v ∈ s, w (g v) • v) :=
      hz'.symm.trans (haff s hs (fun v => w (g v)) hw' hw1).symm
    have hz2 : z = e ⟨_, hTL.le (convexHull_subset_space hs hy)⟩ := by
      rw [Subtype.ext_iff, he, hzg]
    rw [hzg, (hga s hs _ hy).1, hb _ hy, hz2]
    exact congrArg Subtype.val (e.symm_apply_apply _)
  · exact (he y).trans (hga s hs y hy).1
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨t s, ht s hs, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    rw [Finset.coe_image]
    rintro _ ⟨v, hv, rfl⟩
    have h := hga s hs v (subset_convexHull ℝ _ hv)
    exact h.1 ▸ h.2

/-- **Piecewise linear manifolds by embedded simplices.** A complex `K` is locally a piecewise
linear `n`-ball exactly when every point of its polyhedron has a neighbourhood that is the image of
the standard `n`-simplex under an injective piecewise linear map. -/
theorem isLocallyPLBall_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) (n : ℕ) :
    K.IsLocallyPLBall n ↔ ∀ x : K.Polyhedron, ∃ f : (stdSimplex n).space → K.Polyhedron,
      Function.Injective f ∧ (stdSimplex n).IsPiecewiseLinear K f ∧ range f ∈ 𝓝 x := by
  refine forall_congr' fun x => ⟨?_, ?_⟩
  · rintro ⟨A, ⟨e⟩, hAK, hx⟩
    have hsub : A.space ⊆ K.space := fun y hy => by
      obtain ⟨s, hs, hys⟩ := mem_space_iff.1 hy
      obtain ⟨t, ht, hst⟩ := hAK s hs
      exact convexHull_subset_space ht (hst hys)
    refine ⟨fun y => ⟨e.symm y, hsub (e.symm y).2⟩, fun y z h => ?_,
      isPiecewiseLinear_of_isPLMap e.isPLMap_toFun.1 hAK (fun y => (e.symm y).2) e.isPLMap_invFun,
      Filter.mem_of_superset hx fun y hy => ⟨e.toEquiv ⟨y.1, hy⟩, ?_⟩⟩
    · exact e.symm.injective (Subtype.ext (congrArg (fun z : K.space => (z : E)) h))
    · exact congrArg (fun z : A.space => (⟨z, hsub z.2⟩ : K.space))
        (e.toEquiv.symm_apply_apply ⟨y.1, hy⟩)
  · rintro ⟨f, hf, hpl, hx⟩
    obtain ⟨A, hA, hsp, hAK⟩ := exists_image_complex (finite_faces_onFinsupp _) hf hpl
    refine ⟨A, hA, hAK, Filter.mem_of_superset hx ?_⟩
    rintro _ ⟨y, rfl⟩
    exact hsp.ge ⟨y, rfl⟩

end Checks.LocallyPLBall
