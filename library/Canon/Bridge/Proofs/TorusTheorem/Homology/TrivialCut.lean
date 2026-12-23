/-
Cuts of a lifted piece for the trivial subgroup.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.Incidence
import Canon.Bridge.Proofs.TorusTheorem.Homology.NoCut

/-!
# Cuts for the trivial subgroup

A cut of the planes for the trivial subgroup makes a cut of the lifted tetrahedra, by their
planes. One side of this is small, as there is no large cut, so no plane is on that side.

## Main results

* `TorusTheorem.IsLiftedPiece.trivial_cut`
-/

open Set Topology Geometry
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

open Canon.SphereTheorem (IsCoveredPolyhedron IsSmall cutTriangles liftedFaces outside tetrahedra)

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

/-- The plane of a moved face is the moved plane. -/
theorem planeOf_image (δ : Canon.deckTransformations p) {a : Finset T}
    (ha : a ∈ liftedFaces p K ρ) :
    h.planeOf w₀ (a.image (δ • ·)) = h.universal.deckLoop w₀ δ • h.planeOf w₀ a :=
  (exists_plane h w₀).choose_spec.1 δ a ha

/-- Only finitely many triangles lie between the tetrahedra on the two sides of a cut of the
planes for the trivial subgroup. -/
theorem finite_cutTriangles {Z : Set (Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M))}
    (hZ : IsCut (⊥ : Subgroup (FundamentalGroup M (p w₀))) Z) :
    (cutTriangles p K ρ {q ∈ tetrahedra p K ρ | h.planeOf w₀ q ∈ Z}).Finite := by
  have := h.universal.simplyConnectedSpace
  have := locallyPathConnectedSpace_cover h
  obtain ⟨R, hR, hRsub, hreps⟩ := exists_finite_reps h.covered
  choose F hF using hZ.2
  let up : Finset T → Set (Finset T) := fun b =>
    {x | ∃ y : LiftedCell p K ρ 2, ∃ q : LiftedCell p K ρ 3, y.1 = b ∧ b ⊆ q.1 ∧ x = q.1}
  have hup : ∀ b, (up b).Finite := by
    intro b
    by_cases hb : b ∈ liftedFaces p K ρ ∧ b.card = 3
    · refine ((finite_setOf_cell_superset h.covered ⟨b, hb⟩).image Subtype.val).subset ?_
      rintro _ ⟨y, q, -, hq, rfl⟩
      exact ⟨q, hq, rfl⟩
    · refine finite_empty.subset ?_
      rintro _ ⟨y, q, rfl, -, -⟩
      exact hb y.2
  refine (hR.biUnion fun b _ => (hup b).biUnion fun x _ => (hup b).biUnion fun x' _ =>
    (F (h.planeOf w₀ x) (h.planeOf w₀ x')).finite_toSet.image
      fun g => b.image (((deckLoopEquiv h.universal w₀).symm g) • ·)).subset ?_
  rintro t ⟨htc, q, ⟨hq, hqZ⟩, q', ⟨hq', hq'Z⟩, htq, htq'⟩
  obtain ⟨b, hb, δ, rfl⟩ := hreps t
    (IsCoveredPolyhedron.down_closed hq.1 htq (Finset.card_pos.1 (by omega)))
  have hinj : ∀ δ : Canon.deckTransformations p, Function.Injective fun v : T => δ • v :=
    fun δ => MulAction.injective δ
  rw [Finset.card_image_of_injective _ (hinj δ)] at htc
  have hback : ∀ x ∈ tetrahedra p K ρ, b.image (δ • ·) ⊆ x →
      ∃ x₀ ∈ up b, x₀ ∈ liftedFaces p K ρ ∧ x = x₀.image (δ • ·) := by
    intro x hx hbx
    refine ⟨x.image (δ⁻¹ • ·), ⟨⟨b, hRsub hb, htc⟩, ⟨x.image (δ⁻¹ • ·), image_deck_mem _ hx.1,
      by rw [Finset.card_image_of_injective _ (hinj δ⁻¹), hx.2]⟩, rfl, fun v hv => ?_, rfl⟩,
      image_deck_mem _ hx.1, ?_⟩
    · exact Finset.mem_image.2 ⟨δ • v, hbx (Finset.mem_image_of_mem _ hv), inv_smul_smul δ v⟩
    · rw [Finset.image_image]
      exact ((Finset.image_congr fun v _ => smul_inv_smul δ v).trans Finset.image_id).symm
  obtain ⟨x, hx, hxm, rfl⟩ := hback q hq htq
  obtain ⟨x', hx', hxm', rfl⟩ := hback q' hq' htq'
  rw [planeOf_image h w₀ δ hxm] at hqZ
  have hne : h.universal.deckLoop w₀ δ • h.planeOf w₀ x' ∉ Z := by
    rw [← planeOf_image h w₀ δ hxm']
    exact fun hh => hq'Z ⟨hq', hh⟩
  obtain ⟨f, hf, hfg⟩ := hF _ _ (h.universal.deckLoop w₀ δ) fun e => hne (e.1 hqZ)
  rw [Subgroup.mem_bot, mul_inv_eq_one] at hfg
  refine mem_iUnion₂.2 ⟨b, hb, mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2 ⟨x', hx', f, hf, ?_⟩⟩⟩
  simp only [← hfg, ← deckLoopEquiv_apply, MulEquiv.symm_apply_apply]

/-- Each plane is that of a lifted tetrahedron with a vertex over the boundary. -/
theorem exists_tetrahedron_planeOf_eq
    (w : Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M)) :
    ∃ q ∈ tetrahedra p K ρ, (∃ v ∈ q, p v ∈ outside K ρ) ∧ h.planeOf w₀ q = w := by
  obtain ⟨t, ⟨q, hq⟩, v, hv, hb, rfl⟩ := exists_vertex_pieceAt h w₀ w
  have hvq : v ∈ q.1 := (hq q).2 rfl hv
  exact ⟨q.1, q.2, ⟨v, hvq, h.outside_eq ▸ hb⟩, h.planeOf_eq w₀ q.2.1 hvq hb⟩

variable [Canon.IsPLManifold (𝓡∂ 3) M]

include h in
/-- **The only cuts for the trivial subgroup are the trivial ones.** -/
theorem trivial_cut (Z : Set (Canon.Piece (p w₀) (Canon.manifoldBoundary 3 M)))
    (hZ : IsCut (⊥ : Subgroup (FundamentalGroup M (p w₀))) Z) : Z = ∅ ∨ Z = univ := by
  have hcut : Canon.SphereTheorem.IsCut p K ρ {q ∈ tetrahedra p K ρ | h.planeOf w₀ q ∈ Z} := by
    refine ⟨fun q hq => hq.1, finite_cutTriangles h w₀ hZ, fun q hq q' hq' v hv v' hv' hvo hc => ?_⟩
    have hb : p v ∈ Canon.manifoldBoundary 3 M := h.outside_eq ▸ hvo
    have hb' : p v' ∈ Canon.manifoldBoundary 3 M :=
      h.outside_eq ▸ (connectedComponentIn_subset (p ⁻¹' outside K ρ) v hc : p v' ∈ outside K ρ)
    simp only [mem_ofPred_eq, hq, hq', true_and, h.planeOf_eq w₀ hq.1 hv hb,
      h.planeOf_eq w₀ hq'.1 hv' hb',
      pieceAt_eq_of_mem_component h.covered h.image_space h.universal w₀ h.outside_eq hb hb' hc]
  rcases not_and_or.1 (not_and.1 (h.not_isLargeCut _) hcut) with hs | hs
  · refine Or.inl (eq_empty_iff_forall_notMem.2 fun w hw => ?_)
    obtain ⟨q, hq, ⟨v, hv, hvo⟩, rfl⟩ := exists_tetrahedron_planeOf_eq h w₀ w
    exact (not_not.1 hs).2 q ⟨hq, hw⟩ v hv hvo
  · refine Or.inr (eq_univ_iff_forall.2 fun w => by_contra fun hw => ?_)
    obtain ⟨q, hq, ⟨v, hv, hvo⟩, rfl⟩ := exists_tetrahedron_planeOf_eq h w₀ w
    exact (not_not.1 hs).2 q ⟨hq, fun hh => hw hh.2⟩ v hv hvo

end IsLiftedPiece

end TorusTheorem

end
