/-
Triangulations pulled back along linear maps that are injective on each simplex.
-/
import Canon.Manifold3.Hyperbolisation.Proofs.Hierarchy.Triangulated.Tower
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face

/-!
# Pullbacks of triangulations along linear maps

Let a linear map be injective on each simplex of a complex `K₀` and let the images of these
simplices be full subcomplexes of a complex `K`. The simplices inside those of `K₀` that the map
carries to simplices of `K` then triangulate the space of `K₀`, and a set that is a full subcomplex
of `K₀` stays one.

## Main results

* `Manifold3.exists_linearPullback`: the pulled back triangulation.
-/

open Set Geometry

namespace Manifold3

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {K : SimplicialComplex ℝ E} {K₀ : SimplicialComplex ℝ E'} {q : E' →ₗ[ℝ] E}

/-- The intersection property of the pulled back simplices. -/
private theorem inter_subset_of_pullback [DecidableEq E]
    (hinj : ∀ σ ∈ K₀.faces, InjOn q (convexHull ℝ (σ : Set E')))
    (hfull : ∀ σ ∈ K₀.faces, IsFullIn K (q '' convexHull ℝ (σ : Set E')))
    {s t σ τ : Finset E'} (hσ : σ ∈ K₀.faces) (hτ : τ ∈ K₀.faces)
    (hsσ : (s : Set E') ⊆ convexHull ℝ (σ : Set E'))
    (htτ : (t : Set E') ⊆ convexHull ℝ (τ : Set E'))
    (hs : s.image q ∈ K.faces) (ht : t.image q ∈ K.faces) :
    convexHull ℝ (s : Set E') ∩ convexHull ℝ (t : Set E') ⊆
      convexHull ℝ ((s : Set E') ∩ t) := by
  classical
  rintro x ⟨hxs, hxt⟩
  have hxσ := convexHull_min hsσ (convex_convexHull ℝ _) hxs
  have hxτ := convexHull_min htτ (convex_convexHull ℝ _) hxt
  have hxρ : x ∈ convexHull ℝ ((σ ∩ τ : Finset E') : Set E') := by
    rw [Finset.coe_inter]
    exact K₀.inter_subset_convexHull hσ hτ ⟨hxσ, hxτ⟩
  have hρ : σ ∩ τ ∈ K₀.faces := K₀.down_closed hσ Finset.inter_subset_left
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hxρ⟩))
  have himg : ∀ u : Finset E', x ∈ convexHull ℝ (u : Set E') →
      q x ∈ convexHull ℝ ((u.image q : Finset E) : Set E) := fun u hu => by
    rw [Finset.coe_image, ← q.image_convexHull]
    exact mem_image_of_mem q hu
  have hu : q x ∈ convexHull ℝ ((s.image q ∩ t.image q : Finset E) : Set E) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨himg s hxs, himg t hxt⟩
  obtain ⟨c, hcu, hcne, hxc⟩ := Canon.exists_mem_openFace hu
  have hc : c ∈ K.faces := K.down_closed hs (hcu.trans Finset.inter_subset_left) hcne
  obtain ⟨w, ⟨hw, hwρ⟩, hxw⟩ := mem_iUnion₂.1 ((hfull _ hρ).symm.subset (mem_image_of_mem q hxρ))
  have hcw := Canon.face_subset_of_mem hc hw hxc hxw
  have hσρ : convexHull ℝ ((σ ∩ τ : Finset E') : Set E') ⊆ convexHull ℝ (σ : Set E') :=
    convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_left)
  have hτρ : convexHull ℝ ((σ ∩ τ : Finset E') : Set E') ⊆ convexHull ℝ (τ : Set E') :=
    convexHull_mono (Finset.coe_subset.2 Finset.inter_subset_right)
  have hcq : (c : Set E) ⊆ q '' ((s : Set E') ∩ t) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := hwρ (hcw hv)
    obtain ⟨a, ha, hqa⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hcu hv)).1
    obtain ⟨b, hb, hqb⟩ := Finset.mem_image.1 (Finset.mem_inter.1 (hcu hv)).2
    have haz : a = z := hinj σ hσ (hsσ ha) (hσρ hz) hqa
    have hbz : b = z := hinj τ hτ (htτ hb) (hτρ hz) hqb
    exact ⟨z, ⟨haz ▸ ha, hbz ▸ hb⟩, rfl⟩
  have hqy := convexHull_mono hcq (Canon.openFace_subset_convexHull c hxc)
  rw [← q.image_convexHull] at hqy
  obtain ⟨y, hy, hyx⟩ := hqy
  have hyσ := convexHull_min (inter_subset_left.trans hsσ) (convex_convexHull ℝ _) hy
  rwa [hinj σ hσ hxσ hyσ hyx.symm]

/-- **Pulling back a triangulation.** A linear map that is injective on each simplex of `K₀`, with
images full in `K`, carries each simplex of a triangulation of the space of `K₀` to one of `K`;
every full subcomplex of `K₀` stays full, inside the simplices of `K₀` in it. -/
theorem exists_linearPullback (hK : K.faces.Finite) (hK₀ : K₀.faces.Finite)
    (hinj : ∀ σ ∈ K₀.faces, InjOn q (convexHull ℝ (σ : Set E')))
    (hfull : ∀ σ ∈ K₀.faces, IsFullIn K (q '' convexHull ℝ (σ : Set E'))) :
    ∃ K' : SimplicialComplex ℝ E', K'.faces.Finite ∧ K'.space = K₀.space ∧
      (∀ s ∈ K'.faces, InjOn q (convexHull ℝ (s : Set E'))) ∧
      (∀ s ∈ K'.faces, ∃ σ ∈ K₀.faces,
        convexHull ℝ (s : Set E') ⊆ convexHull ℝ (σ : Set E')) ∧
      (∀ s ∈ K'.faces, ∃ t ∈ K.faces, q '' (s : Set E') = t) ∧
      ∀ B : Set E', IsFullIn K₀ B → IsFullIn K' B ∧
        ∀ s ∈ K'.faces, (s : Set E') ⊆ B → ∃ β ∈ K₀.faces,
          (β : Set E') ⊆ B ∧ convexHull ℝ (s : Set E') ⊆ convexHull ℝ (β : Set E') := by
  classical
  let K' : SimplicialComplex ℝ E' :=
    { faces := {s | ∃ σ ∈ K₀.faces, (s : Set E') ⊆ convexHull ℝ (σ : Set E') ∧
        s.image q ∈ K.faces}
      isRelLowerSet_faces := by
        rintro s ⟨σ, hσ, hsσ, hs⟩
        refine ⟨Finset.image_nonempty.1 (K.nonempty_of_mem_faces hs), fun u hu hne => ?_⟩
        exact ⟨σ, hσ, (Finset.coe_subset.2 hu).trans hsσ,
          K.down_closed hs (Finset.image_subset_image hu) (hne.image q)⟩
      indep := by
        rintro s ⟨σ, hσ, hsσ, hs⟩
        refine AffineIndependent.of_comp q.toAffineMap ?_
        let e : s ↪ s.image q := ⟨fun x => ⟨q x, Finset.mem_image_of_mem q x.2⟩,
          fun x y h => Subtype.ext (hinj σ hσ (hsσ x.2) (hsσ y.2) (congrArg Subtype.val h))⟩
        exact (K.indep hs).comp_embedding e
      inter_subset_convexHull := by
        rintro s t ⟨σ, hσ, hsσ, hs⟩ ⟨τ, hτ, htτ, ht⟩
        exact inter_subset_of_pullback hinj hfull hσ hτ hsσ htτ hs ht }
  have hsub : ∀ s ∈ K'.faces, ∃ σ ∈ K₀.faces,
      convexHull ℝ (s : Set E') ⊆ convexHull ℝ (σ : Set E') := by
    rintro s ⟨σ, hσ, hsσ, -⟩
    exact ⟨σ, hσ, convexHull_min hsσ (convex_convexHull ℝ _)⟩
  have hcover : ∀ σ ∈ K₀.faces, ∀ x ∈ convexHull ℝ (σ : Set E'), ∃ s ∈ K'.faces,
      (s : Set E') ⊆ convexHull ℝ (σ : Set E') ∧ x ∈ convexHull ℝ (s : Set E') := by
    intro σ hσ x hx
    obtain ⟨w, ⟨hw, hwσ⟩, hxw⟩ := mem_iUnion₂.1 ((hfull σ hσ).symm.subset (mem_image_of_mem q hx))
    let g := Function.invFunOn q (convexHull ℝ (σ : Set E'))
    have hg : ∀ v ∈ w, g v ∈ convexHull ℝ (σ : Set E') ∧ q (g v) = v := fun v hv =>
      Function.invFunOn_pos (hwσ hv)
    have hgw : (w.image g).image q = w := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun v hv => (hg v hv).2).trans Finset.image_id
    have hsσ : ((w.image g : Finset E') : Set E') ⊆ convexHull ℝ (σ : Set E') := fun y hy => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      exact (hg v hv).1
    refine ⟨w.image g, ⟨σ, hσ, hsσ, by rwa [hgw]⟩, hsσ, ?_⟩
    rw [← hgw, Finset.coe_image, ← q.image_convexHull] at hxw
    obtain ⟨y, hy, hyx⟩ := hxw
    rwa [hinj σ hσ hx (convexHull_min hsσ (convex_convexHull ℝ _) hy) hyx.symm]
  refine ⟨K', ?_, ?_, fun s hs => ?_, hsub, fun s hs => ?_, fun B hB => ?_⟩
  · refine (hK₀.biUnion fun σ _ => hK.image fun w =>
      w.image (Function.invFunOn q (convexHull ℝ (σ : Set E')))).subset ?_
    rintro s ⟨σ, hσ, hsσ, hs⟩
    refine mem_biUnion hσ ⟨s.image q, hs, ?_⟩
    dsimp only
    rw [Finset.image_image]
    exact (Finset.image_congr fun v hv =>
      (hinj σ hσ).leftInvOn_invFunOn (hsσ hv)).trans Finset.image_id
  · refine Subset.antisymm (iUnion₂_subset fun s hs => ?_) fun x hx => ?_
    · obtain ⟨σ, hσ, h⟩ := hsub s hs
      exact h.trans (K₀.convexHull_subset_space hσ)
    · obtain ⟨σ, hσ, hxσ⟩ := SimplicialComplex.mem_space_iff.1 hx
      obtain ⟨s, hs, -, hxs⟩ := hcover σ hσ x hxσ
      exact K'.convexHull_subset_space hs hxs
  · obtain ⟨σ, hσ, h⟩ := hsub s hs
    exact (hinj σ hσ).mono h
  · obtain ⟨σ, hσ, -, ht⟩ := hs
    exact ⟨s.image q, ht, (Finset.coe_image).symm⟩
  · have hBsub : ∀ β ∈ K₀.faces, (β : Set E') ⊆ B → convexHull ℝ (β : Set E') ⊆ B :=
      fun β hβ hβB x hx => hB.subset (mem_biUnion (x := β) ⟨hβ, hβB⟩ hx)
    have hin : ∀ s ∈ K'.faces, (s : Set E') ⊆ B → ∃ β ∈ K₀.faces,
        (β : Set E') ⊆ B ∧ convexHull ℝ (s : Set E') ⊆ convexHull ℝ (β : Set E') := by
      intro s hs hsB
      obtain ⟨v, hv⟩ := K'.nonempty_of_mem_faces hs
      obtain ⟨σ, hσ, hsσ, -⟩ := hs
      let β := σ.filter fun z => z ∈ B
      have key : (s : Set E') ⊆ convexHull ℝ (β : Set E') := by
        intro z hz
        obtain ⟨α, ⟨hα, hαB⟩, hzα⟩ := mem_iUnion₂.1 (hB.symm.subset (hsB hz))
        refine convexHull_mono ?_ (K₀.inter_subset_convexHull hσ hα ⟨hsσ hz, hzα⟩)
        exact fun u hu => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hu.1, hαB hu.2⟩)
      have hne : β.Nonempty :=
        Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨v, key hv⟩)
      exact ⟨β, K₀.down_closed hσ (Finset.filter_subset _ _) hne,
        fun u hu => (Finset.mem_filter.1 hu).2, convexHull_min key (convex_convexHull ℝ _)⟩
    refine ⟨Subset.antisymm (iUnion₂_subset fun s hs => ?_) fun x hx => ?_, hin⟩
    · obtain ⟨β, hβ, hβB, h⟩ := hin s hs.1 hs.2
      exact h.trans (hBsub β hβ hβB)
    · obtain ⟨α, ⟨hα, hαB⟩, hxα⟩ := mem_iUnion₂.1 (hB.symm.subset hx)
      obtain ⟨s, hs, hsα, hxs⟩ := hcover α hα x hxα
      exact mem_biUnion (x := s) ⟨hs, hsα.trans (hBsub α hα hαB)⟩ hxs

end Manifold3
