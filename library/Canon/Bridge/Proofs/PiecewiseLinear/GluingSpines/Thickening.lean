/-
A thickening of a spine determines the manifold off the boundary.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Polyhedra
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineFrame

/-!
# Thickenings

A product end whose core has a compact neighbourhood embedded in a three-manifold complex `M`, the
core going onto a spine and the neighbourhood onto a neighbourhood of it, is the thickened
manifold of the spine off its boundary, by a map which near the core is the embedding.

## Main results

* `Canon.GluingSpines.IsSpineFrame.exists_homeomorph_of_thickening`.
-/

noncomputable section

open Set Function Topology Geometry Geometry.SimplicialComplex

namespace Canon.GluingSpines.IsSpineFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : SimplicialComplex ℝ E} {T B Q : Set E}

/-- A product end with a neighbourhood of its core embedded about a spine is the frame off its
boundary. -/
theorem exists_homeomorph_of_thickening (hF : IsSpineFrame M T B)
    (hQ : IsSpineRelBoundary T B Q) {A : Type*} [TopologicalSpace A] [T2Space A]
    (P : ProductEnd A) (hne : P.core.Nonempty) {g : A → E} {N : Set A} (hN : IsCompact N)
    (hPN : P.core ⊆ interior N) (hgc : ContinuousOn g N) (hgi : InjOn g N)
    (hgM : MapsTo g N M.space) (hgQ : g '' P.core = Q) (hgN : ∀ y ∈ Q, g '' N ∈ 𝓝[M.space] y) :
    ∃ (G : A ≃ₜ ↥(T \ B)) (U : Set A), IsOpen U ∧ P.core ⊆ U ∧ U ⊆ N ∧
      ∀ x ∈ U, (G x : E) = g x := by
  classical
  obtain ⟨⟨P', hP'⟩, -⟩ := hF.exists_ends hQ
  have hQW : Q ⊆ T \ B := hQ.2.1
  obtain ⟨d, hd⟩ := hne
  have : Nonempty ↥(T \ B) := ⟨⟨g d, hQW (hgQ ▸ mem_image_of_mem g hd)⟩⟩
  have hNc : CompactSpace N := isCompact_iff_compactSpace.1 hN
  let gM : N → M.space := fun x => ⟨g x, hgM x.2⟩
  have hgM' : IsEmbedding gM := (Continuous.isClosedEmbedding (hgc.domRestrict.subtype_mk _)
    fun x y h => Subtype.ext (hgi x.2 y.2 (congrArg Subtype.val h))).isEmbedding
  let R : Set M.space := Subtype.val ⁻¹' (T \ B) ∩ interior (Subtype.val ⁻¹' (g '' N))
  have hR : IsOpen R := hF.isOpen.inter isOpen_interior
  have hRg : R ⊆ range gM := fun y hy => by
    obtain ⟨x, hx, hxy⟩ : (y : E) ∈ g '' N :=
      interior_subset (s := Subtype.val ⁻¹' (g '' N)) hy.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  obtain ⟨V, hV, hVR⟩ := isOpen_induced_iff.1 (hR.preimage hgM'.continuous)
  let O : Set A := interior N ∩ V
  have hO : IsOpen O := isOpen_interior.inter hV
  have hON : O ⊆ N := inter_subset_left.trans interior_subset
  have hOR : ∀ x (hx : x ∈ O), gM ⟨x, hON hx⟩ ∈ R := fun x hx =>
    hVR.subset (show (⟨x, hON hx⟩ : N) ∈ Subtype.val ⁻¹' V from hx.2)
  have hPO : P.core ⊆ O := fun x hx => by
    refine ⟨hPN hx, hVR.superset (show (⟨x, interior_subset (hPN hx)⟩ : N) ∈ gM ⁻¹' R from ?_)⟩
    have hxQ : g x ∈ Q := hgQ ▸ mem_image_of_mem g hx
    exact ⟨hQW hxQ, mem_interior_iff_mem_nhds.2 (preimage_coe_mem_nhds_subtype.2 (hgN _ hxQ))⟩
  let g' : A → ↥(T \ B) := fun x => if h : g x ∈ T \ B then ⟨g x, h⟩ else Classical.arbitrary _
  have hg' : ∀ x ∈ O, (g' x : E) = g x := fun x hx => by
    simp only [g', dif_pos (show g x ∈ T \ B from (hOR x hx).1)]
  have hgo : IsOpenEmbedding (O.domRestrict g') := by
    let j : ↥(T \ B) → M.space := inclusion (sdiff_subset.trans hF.subset)
    have hj : IsEmbedding j := IsEmbedding.inclusion _
    have hje : j ∘ O.domRestrict g' = gM ∘ inclusion hON :=
      funext fun x => Subtype.ext (hg' _ x.2)
    have hemb : IsEmbedding (O.domRestrict g') := IsEmbedding.of_comp
      (hj.continuous_iff.2 (hje ▸ hgM'.continuous.comp (continuous_inclusion hON)))
      hj.continuous (hje ▸ hgM'.comp (IsEmbedding.inclusion hON))
    refine ⟨hemb, ?_⟩
    obtain ⟨V₂, hV₂, hV₂eq⟩ := hgM'.isInducing.isOpen_iff.1
      ((isOpen_interior (s := N)).preimage (continuous_subtype_val (p := (· ∈ N))))
    have hrange : range (O.domRestrict g') = j ⁻¹' (R ∩ V₂) := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        rw [mem_preimage, show j (O.domRestrict g' x) = gM (inclusion hON x) from congrFun hje x]
        exact ⟨hOR x x.2, hV₂eq.superset x.2.1⟩
      · intro hy
        obtain ⟨x, hx⟩ := hRg hy.1
        have hxO : (x : A) ∈ O := ⟨hV₂eq.subset (show gM x ∈ V₂ by rw [hx]; exact hy.2),
          hVR.superset (show gM x ∈ R by rw [hx]; exact hy.1)⟩
        exact ⟨⟨x, hxO⟩, hj.injective ((congrFun hje ⟨x, hxO⟩).trans hx)⟩
    rw [hrange]
    exact (hR.inter hV₂).preimage hj.continuous
  have hcore : g' '' P.core = P'.core := by
    rw [hP']
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_preimage, hg' _ (hPO hx), ← hgQ]
      exact mem_image_of_mem g hx
    · intro hy
      obtain ⟨z, hz, hzy⟩ := hgQ.superset (show (y : E) ∈ Q from hy)
      exact ⟨z, hz, Subtype.ext ((hg' _ (hPO hz)).trans hzy)⟩
  obtain ⟨G, U, hU, hPU, hGU⟩ := P.exists_homeomorph P' hO hPO hgo hcore
  refine ⟨G, U ∩ O, hU.inter hO, subset_inter hPU hPO, fun x hx => hON hx.2, fun x hx => ?_⟩
  rw [hGU hx.1, hg' x hx.2]

end Canon.GluingSpines.IsSpineFrame
