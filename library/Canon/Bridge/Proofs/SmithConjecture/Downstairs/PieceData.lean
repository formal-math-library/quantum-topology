/-
The piece behind a torus whose preimage is modelled by an invariant surface is a periodic exterior.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.SmithConjecture.Core.Compress
import Canon.Bridge.Proofs.SmithConjecture.Core.OffSideCircle
import Canon.Bridge.Proofs.SmithConjecture.InvariantCircle
import Canon.Bridge.Proofs.SmithConjecture.PieceExterior
import Canon.Bridge.Proofs.SmithConjecture.QuotientExterior.Action
import Canon.Lemmas.Knot.ExteriorDouble
import Canon.Lemmas.Manifold3.MoebiusInessential
import Canon.Other.Proofs.Lemmas.Manifold.DenseInterior

/-!
# The piece behind a torus of a periodic exterior

Let a torus `F` of the orbit space of the exterior of an invariant tube bound a toral piece `C`
away from the boundary, and let an equivariant homeomorphism of the sphere onto a periodic
polyhedron carry the preimage of `F` onto a connected invariant surface, injective off the axis,
with a loop that is not null-homotopic in it. Then the preimage of `C` is carried onto the closed
side of the surface off the axis, so it contains an invariant circle over `F` which normally
generates its group, and `C` is a periodic exterior.

## Main results

* `SmithConjecture.isPeriodicExterior_side`
-/

open Metric Set Function Topology Geometry NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff

noncomputable section

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SmithConjecture

variable {K : Knot.Link (𝓡 3) S3 1} (T : Knot.Tube K) {g : S3 → S3} {p : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K' : SimplicialComplex ℝ E} {L : E ≃L[ℝ] E} {P : E → ℝ} {S : Set E}

/-- **The piece behind a torus.** A toral piece away from the boundary, bounded by an inner torus
whose preimage is modelled by a connected invariant surface with an essential loop, injective off
the axis, is a periodic exterior. -/
theorem isPeriodicExterior_side (hp : p.Prime) (hg : Continuous g) (hper : g^[p] = id)
    (hfix : fixedPoints g = K.carrier) (hgX : MapsTo g T.exterior T.exterior)
    {π : C(↥T.exterior, M)} (hπ : IsCoveringMap π) (hsurj : Surjective π)
    (hfib : ∀ a b, π a = π b ↔ ∃ i, g^[i] (a : S3) = b) {F C : Set M} (hF : IsInnerTorus F)
    (hCc : IsClosed C) (hfr : frontier C = F) (hCb : Disjoint C (Canon.manifoldBoundary 3 M))
    (hC : IsToralPiece C) (hbd : Canon.manifoldBoundary 3 C = Subtype.val ⁻¹' F)
    (Φ : S3 ≃ₜ K'.space) (hΦ : ∀ x, L (Φ x) = Φ (g x))
    (hΦS : (fun a : ↥T.exterior => (Φ a : E)) '' (π ⁻¹' F) = S)
    (hS : IsInvariantSurface K' L p P S) (hSc : _root_.IsConnected S)
    (hinj : IsInjectiveOffAxis K'.space L S) {a : S} {q : Path a a}
    (hq : ¬ q.Homotopic (Path.refl a)) :
    IsPeriodicExterior C p := by
  obtain ⟨hχ, hfixS, η, r, j, hP, hr, hrη, hWm, hWb, hcells, hj, hess, hjg, hmeet⟩ :=
    hS.exists_torus_disc hSc hinj hq
  let φ : ↥T.exterior → E := fun a => (Φ a : E)
  have hφ : IsEmbedding φ :=
    IsEmbedding.subtypeVal.comp (Φ.isEmbedding.comp IsEmbedding.subtypeVal)
  have hnofix : ∀ a : ↥T.exterior, g a ≠ a := fun a =>
    T.iterate_ne_of_mem_exterior hp hper hfix a.2 one_pos hp.one_lt
  have hFC : F ⊆ C := hfr ▸ hCc.frontier_subset
  have hint : C \ F = interior C := by rw [← hfr, self_sdiff_frontier]
  -- the image of the preimage of the piece
  set A := φ '' (π ⁻¹' C)
  have hAc : IsClosed A := by
    have := isCompact_iff_compactSpace.1 T.isCompact_exterior
    exact ((hCc.preimage π.continuous).isCompact.image hφ.continuous).isClosed
  have hAK : A ⊆ K'.space := image_subset_iff.2 fun a _ => (Φ a).2
  have hSA : S ⊆ A := hΦS ▸ image_mono (preimage_mono hFC)
  have hAfix : Disjoint A (axis K'.space L) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨a, -, rfl⟩ ⟨-, hLa⟩
    exact hnofix a (Φ.injective (Subtype.ext ((hΦ a).symm.trans hLa)))
  have hsd : A \ S = φ '' (π ⁻¹' interior C) := by
    rw [← hint, ← hΦS, preimage_sdiff, image_sdiff hφ.injective]
  have hAo : ∃ O, IsOpen O ∧ A \ S = O ∩ K'.space := by
    let Y : Set S3 :=
      (fun y : ↥(TopManifold.boundary 3 ↥T.exterior)ᶜ => ((y : ↥T.exterior) : S3)) ''
        {y | π y ∈ interior C}
    have hY : IsOpen Y := T.isOpenEmbedding_interior_exterior.isOpenMap _
      (isOpen_interior.preimage (π.continuous.comp continuous_subtype_val))
    obtain ⟨O, hO, hOY⟩ := isOpen_induced_iff.1 (Φ.isOpenMap Y hY)
    refine ⟨O, hO, ?_⟩
    rw [hsd]
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hab : a ∉ TopManifold.boundary 3 ↥T.exterior := fun h =>
        disjoint_left.1 hCb (interior_subset ha)
          (TopManifold.boundary_eq_other_of_chartedSpace.subset
          ((TopManifold.mem_boundary_iff_of_isLocalHomeomorph hπ.isLocalHomeomorph a).2 h))
      exact ⟨hOY.superset (mem_image_of_mem Φ ⟨⟨a, hab⟩, ha, rfl⟩), (Φ a).2⟩
    · rintro ⟨hxO, hxK⟩
      obtain ⟨_, ⟨y, hy, rfl⟩, hyx⟩ := hOY.subset (show (⟨x, hxK⟩ : K'.space) ∈ _ from hxO)
      exact ⟨y.1, hy, congrArg Subtype.val hyx⟩
  have hne : (A \ S).Nonempty := by
    have := hC.connectedSpace
    obtain ⟨c, hc⟩ := hC.isOrientableManifold.1.dense_manifoldInterior.nonempty
    obtain ⟨x, hx⟩ := hsurj c
    refine hsd ▸ ⟨φ x, x, hint.subset ⟨show π x ∈ C from hx ▸ c.2, fun h => ?_⟩, rfl⟩
    rw [hx] at h
    exact (hbd.superset h : c ∈ Canon.manifoldBoundary 3 C) hc
  obtain ⟨e, he, heS, heg, hgen⟩ := hS.exists_generating_circle hSc hχ hfixS hP hr hrη hWm hWb
    hcells hj hess hjg hmeet hAc hAK hSA hAfix hAo hne
  -- back to the exterior
  let h : ↥(π ⁻¹' C) ≃ₜ A :=
    ((hφ.comp IsEmbedding.subtypeVal).toHomeomorph).trans
      (Homeomorph.setCongr (by rw [range_comp, Subtype.range_coe]))
  have hhval : ∀ x, (h x : E) = φ x := fun _ => rfl
  let f : ↥T.exterior → ↥T.exterior := fun a => ⟨g a, hgX a.2⟩
  have hfi : ∀ i (a : ↥T.exterior), ((f^[i] a : ↥T.exterior) : S3) = g^[i] a := fun i a =>
    (Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) i) a
  have hfibf : ∀ a b, π a = π b ↔ ∃ i, f^[i] a = b := fun a b =>
    (hfib a b).trans (exists_congr fun i =>
      ⟨fun h => Subtype.ext ((hfi i a).trans h),
        fun h => (hfi i a).symm.trans (congrArg Subtype.val h)⟩)
  have hper' : f^[p] = id := funext fun a => Subtype.ext ((hfi p a).trans (congrFun hper _))
  have hfree : ∀ a, f a ≠ a := fun a ha => hnofix a (congrArg Subtype.val ha)
  have hfc : Continuous f := (hg.comp continuous_subtype_val).subtype_mk _
  have hLφ : ∀ a, L (φ a) = φ (f a) := fun a => hΦ a
  let e' : C(Circle, ↥(π ⁻¹' C)) := (h.symm : C(A, ↥(π ⁻¹' C))).comp e
  have he' : ∀ z, φ (e' z) = e z := fun z =>
    (hhval _).symm.trans (congrArg Subtype.val (h.apply_symm_apply (e z)))
  have hfe : MapsTo f (range fun z => (e' z : ↥T.exterior))
      (range fun z => (e' z : ↥T.exterior)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, hw⟩ := heg ⟨z, rfl⟩
    refine ⟨w, hφ.injective ?_⟩
    rw [he', ← hLφ, he']
    exact hw
  obtain ⟨w, c₀, -, hc₀, hcover, hshift, hw⟩ := exists_generating_loop hp hfc hper' hfree
    (fun a => ((hfibf a (f a)).2 ⟨1, rfl⟩).symm) e' (h.symm.injective.comp he) hfe fun z => by
      have hs := (FundamentalGroup.map_homeomorph_bijective h.symm (e z)).2
      rw [← Subgroup.map_top_of_surjective _ hs, ← hgen z, Subgroup.map_normalClosure _ _ hs]
      have he : FundamentalGroup.map e' z = (FundamentalGroup.map
          (h.symm : C(A, ↥(π ⁻¹' C))) (e z)).comp (FundamentalGroup.map e z) :=
        MonoidHom.ext fun x => FundamentalGroup.map_comp_apply _ e z x
      rw [he, MonoidHom.range_comp, Subgroup.coe_map]
  refine isPeriodicExterior_piece hp hπ hsurj hfc hper' hfree hfibf hF hFC hC hbd w c₀ (fun z => ?_)
    hcover hshift hw
  obtain ⟨y, hy⟩ := hc₀ ⟨z, rfl⟩
  have hyS : (e y : E) ∈ S := heS y
  rw [← hΦS, ← he' y] at hyS
  obtain ⟨b, hb, hby⟩ := hyS
  rw [← hy]
  show π (e' y : ↥T.exterior) ∈ F
  rwa [← hφ.injective hby]

end SmithConjecture
