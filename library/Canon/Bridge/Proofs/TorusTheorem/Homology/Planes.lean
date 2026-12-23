/-
An equivariant plane for each lifted face.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Boundary
import Canon.Bridge.Proofs.TorusTheorem.Homology.Deck

/-!
# The plane of a lifted face

Each lifted face gets a plane over the boundary, in a way that commutes with the deck
transformations: that of its vertices over the boundary when it has one.

## Main results

* `TorusTheorem.exists_plane`: the planes of the lifted faces.
* `TorusTheorem.exists_vertex_pieceAt`: every plane is that of a vertex.
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces outside)

variable {M T E : Type} [TopologicalSpace M] [TopologicalSpace T] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [ChartedSpace (EuclideanHalfSpace 3) M]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

include h

/-- There is a plane over the boundary. -/
theorem nonempty_piece : Nonempty (Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M)) := by
  obtain ⟨x, hx⟩ := h.bounded.boundary_nonempty
  obtain ⟨z, rfl⟩ := h.universal.surjective x
  exact ⟨h.universal.pieceAt w₀ _ z hx⟩

/-- The covering space of a lifted piece is locally path connected. -/
theorem locallyPathConnectedSpace_cover : LocallyPathConnectedSpace T := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 3) M
  exact Canon.locallyPathConnectedSpace_of_isLocalHomeomorph
    h.universal.isCoveringMap.isLocalHomeomorph

variable [FiniteDimensional ℝ E]

/-- The vertices over the boundary of one lifted face have one plane. -/
theorem pieceAt_vertex_eq {a : Finset T} (ha : a ∈ liftedFaces p K ρ) {v v' : T} (hv : v ∈ a)
    (hv' : v' ∈ a) (hb : p v ∈ Canon.manifoldBoundary 3 M)
    (hb' : p v' ∈ Canon.manifoldBoundary 3 M) :
    h.universal.pieceAt w₀ _ v hb = h.universal.pieceAt w₀ _ v' hb' := by
  obtain ⟨q, hq, haq⟩ := h.covered.exists_mem_tetrahedra ha
  exact pieceAt_eq_of_mem_component h.covered h.image_space h.universal w₀ h.outside_eq hb hb'
    (h.same_plane q hq v (haq hv) v' (haq hv') (h.outside_eq.symm ▸ hb) (h.outside_eq.symm ▸ hb'))

/-- Each lifted face has a plane, moved as the face is, which is that of its vertices over the
boundary. -/
theorem exists_plane :
    ∃ f : Finset T → Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M),
      (∀ (δ : Canon.deckTransformations p), ∀ a ∈ liftedFaces p K ρ,
        f (a.image (δ • ·)) = h.universal.deckLoop w₀ δ • f a) ∧
      ∀ a ∈ liftedFaces p K ρ, ∀ v ∈ a, ∀ hb : p v ∈ Canon.manifoldBoundary 3 M,
        f a = h.universal.pieceAt w₀ _ v hb := by
  have := h.universal.simplyConnectedSpace
  have := locallyPathConnectedSpace_cover h
  obtain ⟨wd⟩ := nonempty_piece h w₀
  let rep : Finset E → Finset T := fun s =>
    if hs : ∃ b ∈ liftedFaces p K ρ, b.image (coord ∘ p) = s then hs.choose else ∅
  let val : Finset T → Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M) := fun b =>
    if hb : ∃ v ∈ b, p v ∈ Canon.manifoldBoundary 3 M then
      h.universal.pieceAt w₀ _ hb.choose hb.choose_spec.2
    else wd
  have hrep : ∀ a ∈ liftedFaces p K ρ, rep (a.image (coord ∘ p)) ∈ liftedFaces p K ρ ∧
      ∃ δ : Canon.deckTransformations p, a = (rep (a.image (coord ∘ p))).image (δ • ·) := by
    intro a ha
    have hex : ∃ b ∈ liftedFaces p K ρ, b.image (coord ∘ p) = a.image (coord ∘ p) := ⟨a, ha, rfl⟩
    simp only [rep, dif_pos hex]
    obtain ⟨hb, he⟩ := hex.choose_spec
    generalize hex.choose = b at hb he
    obtain ⟨s, hs, σ, hσ, rfl⟩ := ha
    obtain ⟨s', hs', τ, hτ, rfl⟩ := hb
    rw [h.covered.image_coord (h.covered.subset hs) hσ,
      h.covered.image_coord (h.covered.subset hs') hτ] at he
    subst he
    obtain ⟨y, hy⟩ := K.nonempty_of_mem_faces hs
    have hy' := subset_convexHull ℝ (s' : Set E) hy
    obtain ⟨δ, hδ⟩ := Canon.exists_deckTransformation_apply_eq h.covered.isCoveringMap
      (show p (σ y) = p (τ y) by rw [hσ.2 y hy', hτ.2 y hy'])
    refine ⟨⟨s', hs', τ, hτ, rfl⟩, δ, ?_⟩
    rw [Finset.image_image]
    exact Finset.image_congr fun v hv =>
      h.covered.eqOn_lift hσ (isSimplexLift_deck δ hτ) hy' hδ.symm (subset_convexHull ℝ _ hv)
  choose hrepm δf hδf using hrep
  refine ⟨fun a => if ha : a ∈ liftedFaces p K ρ then
    h.universal.deckLoop w₀ (δf a ha) • val (rep (a.image (coord ∘ p))) else wd, ?_, ?_⟩
  · intro δ a ha
    have ha' := image_deck_mem δ ha
    simp only [dif_pos ha, dif_pos ha', smul_smul, ← deckLoop_mul]
    have hu : δf _ ha' = δ * δf a ha := by
      have h1 := hδf _ ha'
      have hc := image_deck_coord (coord := coord) δ a
      rw [hc] at h1
      have h2 : (rep (a.image (coord ∘ p))).image ((δ * δf a ha) • ·) = a.image (δ • ·) := by
        conv_rhs => rw [hδf a ha, Finset.image_image]
        exact Finset.image_congr fun v _ => mul_smul δ (δf a ha) v
      refine (inv_mul_eq_one.1 (eq_one_of_image_deck h.universal h.covered (hrepm a ha) ?_)).symm
      calc (rep (a.image (coord ∘ p))).image (((δ * δf a ha)⁻¹ * δf _ ha') • ·)
          = ((rep (a.image (coord ∘ p))).image (δf _ ha' • ·)).image ((δ * δf a ha)⁻¹ • ·) := by
            rw [Finset.image_image]
            exact Finset.image_congr fun v _ => mul_smul _ _ v
        _ = rep (a.image (coord ∘ p)) := by
            rw [← h1, ← h2, Finset.image_image]
            exact (Finset.image_congr fun v _ => inv_smul_smul _ v).trans Finset.image_id
    rw [hu, image_deck_coord]
  · intro a ha v hv hb
    simp only [dif_pos ha]
    obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 ((hδf a ha) ▸ hv)
    have hub : p u ∈ Canon.manifoldBoundary 3 M := by
      rw [← (δf a ha).2 u]
      show p (δf a ha • u) ∈ _
      rwa [huv]
    have hex : ∃ v ∈ rep (a.image (coord ∘ p)), p v ∈ Canon.manifoldBoundary 3 M := ⟨u, hu, hub⟩
    simp only [val, dif_pos hex]
    rw [pieceAt_vertex_eq h w₀ (hrepm a ha) hex.choose_spec.1 hu hex.choose_spec.2 hub,
      ← pieceAt_smul h.universal w₀ (δf a ha) hub]
    congr 1

/-- Every plane is that of a vertex of a lifted face. -/
theorem exists_vertex_pieceAt (w : Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M)) :
    ∃ t : LiftedCell p K ρ 2, (∃ q : LiftedCell p K ρ 3,
      ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q) ∧ ∃ v ∈ t.1,
        ∃ hb : p v ∈ Canon.manifoldBoundary 3 M, h.universal.pieceAt w₀ _ v hb = w := by
  obtain ⟨z, hz, rfl⟩ := h.universal.exists_pieceAt_eq w₀ w
  have hzo : p z ∈ outside K ρ := h.outside_eq ▸ hz
  obtain ⟨t, hzt, hq⟩ := exists_boundaryCell h.covered h.image_space hzo
  obtain ⟨v, hv⟩ := carrier_nonempty h.covered h.image_space z
  have hj := joinedIn_carrier h.covered h.image_space hzo hv
  have hb : p v ∈ Canon.manifoldBoundary 3 M := h.outside_eq ▸ hj.source_mem
  refine ⟨t, hq, v, hzt hv, hb, (h.universal.pieceAt_eq_iff w₀ hb hz).2 ?_⟩
  exact h.outside_eq ▸ hj

end TorusTheorem
