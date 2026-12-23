/-
The last level of a ladder: balls with a bounded map of their spheres.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.Extend
import Canon.Lemmas.LowDimensionalTopology.Tower.CutLadder
import Canon.Lemmas.LowDimensionalTopology.Tower.InversePieces
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedronComponents
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Balls over a common target

Two unions of balls whose spheres go one to one onto one set are matched ball by ball through the
spheres.  A ball of space is straightened by a homeomorphism of space, and the map of the spheres
is coned.

## Main results

* `LowDimensionalTopology.Tower.IsBallsOver.exists_inverse`: bounded inverse on the spheres.
* `LowDimensionalTopology.Tower.IsBallsOver.exists_homeomorph`: **the map of the balls**.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : ℕ} {B : Set V}
  {X X' : Set (EuclideanSpace ℝ (Fin 3))} {g g' : EuclideanSpace ℝ (Fin 3) → V}

/-- The map of the spheres onto the target has a continuous inverse with boundedly many pieces. -/
theorem IsBallsOver.exists_inverse [FiniteDimensional ℝ V] (h : IsBallsOver L B X g) :
    ∃ e, HasPiecesOn ((128 * L + 8) ^ 12 * 3 ^ (Module.finrank ℝ V * L ^ 2)) e B ∧
      ContinuousOn e B ∧ MapsTo e B (frontier X) ∧ InvOn e g (frontier X) B := by
  classical
  obtain ⟨T, hT, -, -, hU, hfr⟩ := h.isPolyhedronWith.exists_complex_affine
    (hasPiecesOn_affine (AffineMap.id ℝ (EuclideanSpace ℝ (Fin 3))) X) continuous_id.continuousOn
  set T₀ := T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) =>
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier X
  have hcov : frontier X =
      ⋃ i : Fin T₀.card, convexHull ℝ
        ((T₀.equivFin.symm i).1 : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine subset_antisymm (fun x hx => ?_) (iUnion_subset fun i =>
      (Finset.mem_filter.1 (T₀.equivFin.symm i).2).2)
    obtain ⟨s, hs, hsub, hxs⟩ := hfr x hx
    exact mem_iUnion.2 ⟨T₀.equivFin ⟨s, Finset.mem_filter.2 ⟨hs, hsub⟩⟩, by simpa using hxs⟩
  have hpieces := HasPiecesOn.invFunOn
    (P := fun i => convexHull ℝ ((T₀.equivFin.symm i).1 : Set (EuclideanSpace ℝ (Fin 3))))
    (f := g) (fun i => convex_convexHull ℝ _) (hcov ▸ h.pieces)
    (fun i => h.continuousOn.mono ((subset_iUnion _ i).trans hcov.symm.subset))
    (hcov ▸ h.bijOn.injOn)
  rw [← hcov, h.bijOn.image_eq] at hpieces
  have hinv : InvOn (Function.invFunOn g (frontier X)) g (frontier X) B :=
    h.bijOn.invOn_invFunOn
  have hmaps : MapsTo (Function.invFunOn g (frontier X)) B (frontier X) :=
    h.bijOn.surjOn.mapsTo_invFunOn
  refine ⟨_, hpieces.mono (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans
    (hT.trans_eq (by simp)))), ?_, hmaps, hinv⟩
  rw [continuousOn_iff_isClosed]
  intro C hC
  have hfc : IsCompact (frontier X) :=
    h.isPolyhedronWith.isCompact.of_isClosed_subset isClosed_frontier
      h.isPolyhedronWith.isClosed.frontier_subset
  refine ⟨g '' (frontier X ∩ C), ((hfc.inter_right hC).image_of_continuousOn
    (h.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyC, hy⟩
    exact ⟨⟨_, ⟨hmaps hy, hyC⟩, hinv.2 hy⟩, hy⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hy⟩
    exact ⟨by rw [mem_preimage, hinv.1 hx]; exact hxC, hy⟩

/-- The spheres of the components are connected. -/
theorem IsBallsOver.isConnected_frontier (h : IsBallsOver L B X g) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ X) : IsConnected (frontier (connectedComponentIn X x)) := by
  obtain ⟨φ⟩ := h.sphere x hx
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1
      (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) _ zero_le_one)
  have := φ.symm.surjective.connectedSpace φ.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- **The map of the balls.**  Straightenings with `K` pieces of the balls on both sides give a
map with boundedly many pieces that is `g` followed by the inverse of `g'` on the spheres. -/
theorem IsBallsOver.exists_homeomorph [FiniteDimensional ℝ V] {K : ℕ}
    (hK : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), IsPolyhedronWith L C → IsConnected C →
      (interior C).Nonempty →
      Nonempty (frontier C ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ∃ (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3))
        (c : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))),
        HasPieces K h ∧ h '' frontier C = frontier (convexHull ℝ (range c)))
    (h : IsBallsOver L B X g) (h' : IsBallsOver L B X' g') :
    ∃ G, HasPiecesOn
        (L * (4 * K ^ 4 * ((128 * L + 8) ^ 12 * 3 ^ (Module.finrank ℝ V * L ^ 2) * L))) G X ∧
      ContinuousOn G X ∧ BijOn G X X' ∧ BijOn G (frontier X) (frontier X') ∧
      EqOn (g' ∘ G) g (frontier X) := by
  classical
  obtain ⟨e, -, hec, hem, hinv⟩ := h.exists_inverse
  obtain ⟨e', he', hec', hem', hinv'⟩ := h'.exists_inverse
  set φ := e' ∘ g
  set ψ := e ∘ g'
  have hφm : MapsTo φ (frontier X) (frontier X') := hem'.comp h.bijOn.mapsTo
  have hψm : MapsTo ψ (frontier X') (frontier X) := hem.comp h'.bijOn.mapsTo
  have hψφ : ∀ x ∈ frontier X, ψ (φ x) = x := fun x hx => by
    simp [φ, ψ, hinv'.2 (h.bijOn.mapsTo hx), hinv.1 hx]
  have hφψ : ∀ y ∈ frontier X', φ (ψ y) = y := fun y hy => by
    simp [φ, ψ, hinv.2 (h'.bijOn.mapsTo hy), hinv'.1 hy]
  have hφb : BijOn φ (frontier X) (frontier X') :=
    InvOn.bijOn ⟨hψφ, hφψ⟩ hφm hψm
  have hφc : ContinuousOn φ (frontier X) := hec'.comp h.continuousOn h.bijOn.mapsTo
  have hψc : ContinuousOn ψ (frontier X') := hec.comp h'.continuousOn h'.bijOn.mapsTo
  have hX := h.isPolyhedronWith
  have hX' := h'.isPolyhedronWith
  -- a sphere goes to a sphere
  have hsphere : ∀ x ∈ X, ∃ x' ∈ X', φ '' frontier (connectedComponentIn X x) =
      frontier (connectedComponentIn X' x') := fun x hx => by
    have hfC := hX.frontier_connectedComponentIn hx
    obtain ⟨a, ha⟩ := (h.isConnected_frontier hx).nonempty
    rw [hfC] at ha
    have ha' : φ a ∈ X' := hX'.isClosed.frontier_subset (hφm ha.1)
    have hfC' := hX'.frontier_connectedComponentIn ha'
    have hsub : φ '' frontier (connectedComponentIn X x) ⊆ connectedComponentIn X' (φ a) :=
      ((h.isConnected_frontier hx).image φ
        (hφc.mono
          (by rw [hfC]; exact inter_subset_left))).isPreconnected.subset_connectedComponentIn
        (mem_image_of_mem φ (by rw [hfC]; exact ha))
        (image_subset_iff.2 fun z hz => hX'.isClosed.frontier_subset (hφm (by
          rw [hfC] at hz; exact hz.1)))
    refine ⟨φ a, ha', subset_antisymm ?_ fun y hy => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have := hsub (mem_image_of_mem φ hz)
      rw [hfC] at hz
      rw [hfC']
      exact ⟨hφm hz.1, this⟩
    · have hback : ψ '' frontier (connectedComponentIn X' (φ a)) ⊆ connectedComponentIn X x := by
        rw [connectedComponentIn_eq ha.2]
        refine ((h'.isConnected_frontier ha').image ψ
          (hψc.mono
            (by rw [hfC']; exact inter_subset_left))).isPreconnected.subset_connectedComponentIn
          ⟨φ a, by rw [hfC']; exact ⟨hφm ha.1, mem_connectedComponentIn ha'⟩, hψφ a ha.1⟩
          (image_subset_iff.2 fun z hz => hX.isClosed.frontier_subset (hψm (by
            rw [hfC'] at hz; exact hz.1)))
      have hy' : y ∈ frontier X' := by rw [hfC'] at hy; exact hy.1
      exact ⟨ψ y, hfC ▸ ⟨hψm hy', hback (mem_image_of_mem ψ hy)⟩, hφψ y hy'⟩
  -- the extension over one ball
  have hext : ∀ C : Set (EuclideanSpace ℝ (Fin 3)), ∃ F : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3), ∀ x ∈ X, C = connectedComponentIn X x →
        ∃ x' ∈ X', φ '' frontier C = frontier (connectedComponentIn X' x') ∧
          HasPiecesOn (4 * K ^ 4 * ((128 * L + 8) ^ 12 * 3 ^ (Module.finrank ℝ V * L ^ 2) * L))
            F C ∧
          ContinuousOn F C ∧ BijOn F C (connectedComponentIn X' x') ∧ EqOn F φ (frontier C) := by
    intro C
    by_cases hC : ∃ x ∈ X, C = connectedComponentIn X x
    · obtain ⟨x, hx, rfl⟩ := hC
      obtain ⟨x', hx', himg⟩ := hsphere x hx
      obtain ⟨k, c, hk, hkc⟩ := hK _ (hX.connectedComponentIn hx)
        (isConnected_connectedComponentIn_iff.2 hx) (h.interior_nonempty x hx) (h.sphere x hx)
      obtain ⟨k', c', hk', hkc'⟩ := hK _ (hX'.connectedComponentIn hx')
        (isConnected_connectedComponentIn_iff.2 hx') (h'.interior_nonempty x' hx')
        (h'.sphere x' hx')
      have hfr : frontier (connectedComponentIn X x) ⊆ frontier X :=
        (hX.frontier_connectedComponentIn hx).subset.trans inter_subset_left
      obtain ⟨F, hF, hFc, hFb, hFφ⟩ := (isStraightened_of_homeomorph k hk c
          (hX.connectedComponentIn hx).isCompact (h.interior_nonempty x hx) hkc).exists_extension
        (isStraightened_of_homeomorph k' hk' c' (hX'.connectedComponentIn hx').isCompact
          (h'.interior_nonempty x' hx') hkc')
        ((he'.comp h.pieces h.bijOn.mapsTo).mono_set hfr) (hφc.mono hfr)
        (himg ▸ (hφb.injOn.mono hfr).bijOn_image)
      exact ⟨F, fun y hy hyC => ⟨x', hx', himg, by simpa using hF, hFc, hFb, hFφ⟩⟩
    · exact ⟨id, fun x hx hxC => absurd ⟨x, hx, hxC⟩ hC⟩
  choose F hF using hext
  obtain ⟨G, hG, hGc, hGF⟩ := hX.exists_componentwise (fun x => F (connectedComponentIn X x))
    (fun x _ y _ hxy => by simp only [hxy])
    (fun x hx => (hF _ x hx rfl).choose_spec.2.2.1)
    (fun x hx => (hF _ x hx rfl).choose_spec.2.2.2.1)
  have hGφ : EqOn G φ (frontier X) := fun x hx => by
    have hx' := hX.isClosed.frontier_subset hx
    obtain ⟨-, -, -, -, -, -, hFφ⟩ := hF _ x hx' rfl
    rw [hGF x hx' (mem_connectedComponentIn hx')]
    exact hFφ (by rw [hX.frontier_connectedComponentIn hx']; exact
      ⟨hx, mem_connectedComponentIn hx'⟩)
  refine ⟨G, hG, hGc, ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun y hy => ?_⟩,
    hφb.congr hGφ.symm, fun x hx => ?_⟩
  · obtain ⟨x', -, -, -, -, hb, -⟩ := hF _ x hx rfl
    rw [hGF x hx (mem_connectedComponentIn hx)]
    exact connectedComponentIn_subset _ _ (hb.mapsTo (mem_connectedComponentIn hx))
  · obtain ⟨x', hx', hix, -, -, hbx, -⟩ := hF _ x hx rfl
    obtain ⟨y', hy', hiy, -, -, hby, -⟩ := hF _ y hy rfl
    rw [hGF x hx (mem_connectedComponentIn hx), hGF y hy (mem_connectedComponentIn hy)] at hxy
    have h₁ := connectedComponentIn_eq (hbx.mapsTo (mem_connectedComponentIn hx))
    have h₂ := connectedComponentIn_eq (hby.mapsTo (mem_connectedComponentIn hy))
    rw [hxy, ← h₂] at h₁
    -- equal spheres come from one component
    have hfx := hX.frontier_connectedComponentIn hx
    have hfy := hX.frontier_connectedComponentIn hy
    obtain ⟨a, ha⟩ := (h.isConnected_frontier hx).nonempty
    obtain ⟨b, hb, hba⟩ : φ a ∈ φ '' frontier (connectedComponentIn X y) := by
      rw [hiy, ← h₁, ← hix]
      exact mem_image_of_mem φ ha
    rw [hfx] at ha
    rw [hfy] at hb
    obtain rfl := hφb.injOn hb.1 ha.1 hba
    have hC : connectedComponentIn X x = connectedComponentIn X y :=
      (connectedComponentIn_eq ha.2).trans (connectedComponentIn_eq hb.2).symm
    refine hby.injOn (hC ▸ mem_connectedComponentIn hx) (mem_connectedComponentIn hy) ?_
    rwa [← hC] at hxy ⊢
  · obtain ⟨b, hb⟩ := (h'.isConnected_frontier hy).nonempty
    rw [hX'.frontier_connectedComponentIn hy] at hb
    have ha := hX.isClosed.frontier_subset (hψm hb.1)
    obtain ⟨x', hx', him, -, -, hbx, -⟩ := hF _ _ ha rfl
    have hmem : b ∈ connectedComponentIn X' x' := by
      have : φ (ψ b) ∈ frontier (connectedComponentIn X' x') := him ▸ mem_image_of_mem φ (by
        rw [hX.frontier_connectedComponentIn ha]
        exact ⟨hψm hb.1, mem_connectedComponentIn ha⟩)
      rw [hφψ b hb.1] at this
      exact (hX'.connectedComponentIn hx').isClosed.frontier_subset this
    obtain ⟨x, hx, rfl⟩ := hbx.surjOn ((connectedComponentIn_eq hmem).trans
      (connectedComponentIn_eq hb.2).symm ▸ mem_connectedComponentIn hy)
    exact ⟨x, connectedComponentIn_subset _ _ hx, hGF _ ha hx⟩
  · show g' (G x) = g x
    rw [hGφ hx]
    exact hinv'.2 (h.bijOn.mapsTo hx)

end LowDimensionalTopology.Tower
