/-
Isotopies of the product of two spheres pushed off a ball.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Isotopy.Extension
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Class
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Homogeneity
import Canon.Lemmas.Lasagna.SphereSquare.Puncture.Loop

/-!
# Isotopies pushed off a ball

An isotopy of `S² × S²` which takes a compact set lying off a ball to such a set, with connected
complement, agrees near the first set at its end with an isotopy supported off the ball: the loop
of the centre is undone by rotations, and the ball is shrunk off the track.

## Main results

* `Manifold.exists_isotopy_of_shrink`: the track is moved into an open set.
* `Lasagna.SphereSquare.exists_isotopy_avoiding`: the isotopy supported off the ball.
* `Lasagna.SphereSquare.exists_isFixingIsotopy_off_ball`: a set moved off the ball.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

/-- A family of diffeomorphisms, followed by the inverse of a diffeomorphism which fixes a
compact set and its final place, is extended to an isotopy supported in an open set holding the
moved track, with the same end on the compact set. -/
theorem Manifold.exists_isotopy_of_shrink {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] {charts : ChartedSpace E M}
    {J : ModelWithCorners ℝ E E} (hJ : J = 𝓘(ℝ, E)) {hM : IsManifold J ∞ M} [T2Space M]
    [SigmaCompactSpace M] (Ψ : ℝ → M ≃ₘ^∞⟮J, J⟯ M)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun q : ℝ × M => Ψ q.1 q.2) (h0 : ∀ x, Ψ 0 x = x)
    (s : M ≃ₘ^∞⟮J, J⟯ M) {U L : Set M} (hU : IsOpen U) (hL : IsCompact L)
    (hs : ∀ x ∈ L, s x = x) (hs' : ∀ x ∈ L, s (Ψ 1 x) = Ψ 1 x)
    (htrack : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ L, s.symm (Ψ t x) ∈ U) :
    ∃ (Φ : ℝ → M ≃ₘ^∞⟮J, J⟯ M) (C : Set M),
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × M => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun q : ℝ × M => (Φ q.1).symm q.2) ∧
      (∀ y, Φ 0 y = y) ∧ IsClosed C ∧ C ⊆ U ∧ (∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ∀ x ∈ L, Φ 1 x = Ψ 1 x := by
  subst hJ
  obtain ⟨Φ, σ, h1, h2, h3, ⟨C, hC, hCU, hfix⟩, -, -, hσ1, -, hΦ⟩ :=
    HandleCalculus.Isotopy.exists_isotopy_of_family (F := fun q : ℝ × M => s.symm (Ψ q.1 q.2))
      isOpen_univ (s.symm.contMDiff.comp hΨ).contMDiffOn hL (subset_univ L)
      (fun t _ => ((Ψ t).trans s.symm).injective.injOn)
      (fun t _ x _ => (((Ψ t).trans s.symm).mfderivToContinuousLinearEquiv (by simp) x).injective)
      hU htrack
  refine ⟨Φ, C, h1, h2, h3, hC.isClosed, hCU, hfix, fun x hx => ?_⟩
  have h4 : ∀ y, s y = y → s.symm y = y := fun y hy =>
    s.injective ((s.apply_symm_apply y).trans hy.symm)
  have h := hΦ 1 x hx
  simp only [hσ1, h0, h4 x (hs x hx), h4 _ (hs' x hx)] at h
  exact h

namespace Lasagna.SphereSquare

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The two-sphere. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The product of two two-spheres is connected. -/
theorem preconnectedSpace_prod : PreconnectedSpace (S2 × S2) := by
  have : PreconnectedSpace S2 := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  infer_instance

/-- Two points of `S² × S²` off a compact set with connected complement are exchanged by an
isotopy which fixes a neighbourhood of the set. -/
theorem exists_isFixingIsotopy_apply_eq_nhds {K : Set (S2 × S2)} (hK : IsCompact K)
    (hc : IsPreconnected Kᶜ) {x y : S2 × S2} (hx : x ∉ K) (hy : y ∉ K) :
    ∃ ρ : ℝ → (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2),
      IsFixingIsotopy ρ ∧ ρ 1 x = y ∧ ∀ᶠ z in 𝓝ˢ K, ∀ t, ρ t z = z := by
  have : LocallyPathConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))) :=
    inferInstanceAs
      (LocallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
  have : LocallyPathConnectedSpace (S2 × S2) :=
    ChartedSpace.locallyPathConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2))) _
  obtain ⟨γ, hγ⟩ :=
    ((hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected).1 ⟨⟨x, hx⟩, hc⟩).joinedIn
      x hx y hy
  obtain ⟨L, hL, hKL, hLγ⟩ := exists_compact_between hK
    (isCompact_range γ.continuous).isClosed.isOpen_compl fun z hz ⟨t, ht⟩ => hγ t (ht ▸ hz)
  have hrange : range γ ⊆ Lᶜ := fun z hz h => hLγ h hz
  set V := connectedComponentIn Lᶜ x
  have hsub : range γ ⊆ V := (isPreconnected_range γ.continuous).subset_connectedComponentIn
    ⟨0, γ.source⟩ hrange
  obtain ⟨ρ, hρ, hfix, hρ1⟩ := exists_isFixingIsotopy_apply_eq (I := (𝓡 2).prod (𝓡 2))
    (hL.isClosed.isOpen_compl.connectedComponentIn (x := x)) isPreconnected_connectedComponentIn
    (fun z _ => BoundarylessManifold.isInteriorPoint) (hsub ⟨0, γ.source⟩)
    (hsub ⟨1, γ.target⟩)
  exact ⟨ρ, hρ, hρ1, eventually_nhdsSet_iff_exists.2 ⟨interior L, isOpen_interior, hKL,
    fun z hz t => hfix t z fun h => connectedComponentIn_subset _ _ h (interior_subset hz)⟩⟩

/-- **An isotopy pushed off a ball.** -/
theorem exists_isotopy_avoiding (φ : Ball productOrientation)
    {ψ : ℝ → (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2)}
    (hψ : IsFixingIsotopy ψ) {K : Set (S2 × S2)} (hK : IsCompact K) (hKφ : K ⊆ φ.imageᶜ)
    (hKψ : ψ 1 '' K ⊆ φ.imageᶜ) (hc : IsPreconnected (ψ 1 '' K)ᶜ) :
    ∃ (Φ : ℝ → (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2))
      (C : Set (S2 × S2)),
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod (𝓡 2)) ∞
        (fun q : ℝ × (S2 × S2) => Φ q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod (𝓡 2))) ((𝓡 2).prod (𝓡 2)) ∞
        (fun q : ℝ × (S2 × S2) => (Φ q.1).symm q.2) ∧
      (∀ y, Φ 0 y = y) ∧ IsClosed C ∧ C ⊆ φ.imageᶜ ∧ (∀ t, ∀ y ∉ C, Φ t y = y) ∧
      ∀ x ∈ K, ⇑(Φ 1) =ᶠ[𝓝 x] ⇑(ψ 1) := by
  set p := φ.centre
  have hp : p ∈ φ.image := mem_image_of_mem _ (mem_closedBall_self zero_le_one)
  -- the centre brought back at the end
  obtain ⟨ρ, hρ, hρ1, hρfix⟩ := exists_isFixingIsotopy_apply_eq_nhds
    (hK.image (ψ 1).continuous) hc (x := ψ 1 p) (y := p)
    (fun ⟨z, hz, he⟩ => hKφ hz ((ψ 1).injective he ▸ hp)) fun h => hKψ h hp
  have hψ' := hψ.trans hρ
  set ψ' := fun u => (ψ u).trans (ρ u)
  have hend : ψ' 1 p = p := hρ1
  -- the loop of the centre undone
  obtain ⟨Q, hQ, hQc, hQid⟩ := exists_isFixingIsotopy_undo
    (c := fun t => ψ' t p) (hψ'.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  have hΨ := hψ'.trans hQ
  set Ψ := fun u => (ψ' u).trans (Q u)
  have hΨp : ∀ t, Ψ t p = p := fun t => (hQc t).trans (hψ'.apply_zero p)
  have hΨ1 : ∀ x, Ψ 1 x = ψ' 1 x := fun x =>
    hQid 1 (hend.trans (hψ'.apply_zero p).symm) _
  -- a compact neighbourhood with both ends off the ball
  have hnear : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Ψ 1 y = ψ 1 y := fun x hx =>
    ((ψ 1).continuous.tendsto x).eventually
      ((eventually_nhdsSet_iff_forall.1 hρfix) _ (mem_image_of_mem _ hx)) |>.mono
      fun y hy => (hΨ1 y).trans (hy 1)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK
    (φ.isCompact_image.isClosed.isOpen_compl.inter
      (φ.isCompact_image.isClosed.isOpen_compl.preimage (Ψ 1).continuous))
    fun x hx => ⟨hKφ hx, show Ψ 1 x ∈ φ.imageᶜ from
      (hnear x hx).self_of_nhds ▸ hKψ (mem_image_of_mem _ hx)⟩
  -- the ball shrunk off the track
  set T := (fun q : ℝ × (S2 × S2) => Ψ q.1 q.2) '' (Icc 0 1 ×ˢ L)
  have hT : IsCompact T := (isCompact_Icc.prod hL).image hΨ.contMDiff.continuous
  have hpT : φ.centre ∉ T := fun ⟨⟨t, x⟩, ⟨_, hx⟩, he⟩ =>
    (hLU hx).1 ((Ψ t).injective (he.trans (hΨp t).symm) ▸ hp)
  obtain ⟨s, hs, hsfix, hsdisj⟩ := exists_isFixingIsotopy_shrink φ hT.isClosed hpT
    (hL.union (hL.image (Ψ 1).continuous)).isClosed.isOpen_compl (O := (L ∪ Ψ 1 '' L)ᶜ)
    fun z hz h => by
      rcases h with h | ⟨y, hy, rfl⟩
      · exact (hLU h).1 hz
      · exact (hLU hy).2 hz
  obtain ⟨Φ, C, h1, h2, h3, h4, h5, h6, h7⟩ := Manifold.exists_isotopy_of_shrink
    (charts := (inferInstance : ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) (S2 × S2)))
    (hM := (inferInstance : IsManifold ((𝓡 2).prod (𝓡 2)) ∞ (S2 × S2)))
    (modelWithCornersSelf_prod (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
      (F := EuclideanSpace ℝ (Fin 2))).symm Ψ hΨ.contMDiff hΨ.apply_zero (s 1)
    φ.isCompact_image.isClosed.isOpen_compl hL (fun x hx => hsfix 1 x fun h => h (.inl hx))
    (fun x hx => hsfix 1 _ fun h => h (.inr (mem_image_of_mem _ hx)))
    fun t ht x hx h => disjoint_left.1 hsdisj
      (show Ψ t x ∈ s 1 '' φ.image from ⟨_, h, (s 1).apply_symm_apply _⟩)
      ⟨(t, x), ⟨ht, hx⟩, rfl⟩
  refine ⟨Φ, C, h1, h2, h3, h4, h5, h6, fun x hx => ?_⟩
  filter_upwards [hnear x hx, isOpen_interior.mem_nhds (hKL hx)] with y hy hyL
  exact (h7 y (interior_subset hyL)).trans hy

/-- A compact set which is not everything is moved off a ball by an isotopy. -/
theorem exists_isFixingIsotopy_off_ball (φ : Ball productOrientation) {K : Set (S2 × S2)}
    (hK : IsCompact K) (hne : Kᶜ.Nonempty) :
    ∃ S : ℝ → (S2 × S2) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 2), (𝓡 2).prod (𝓡 2)⟯ (S2 × S2),
      IsFixingIsotopy S ∧ S 1 '' K ⊆ φ.imageᶜ := by
  have := preconnectedSpace_prod
  obtain ⟨q, hq⟩ := hne
  obtain ⟨ρ, hρ, -, hρ1⟩ := exists_isFixingIsotopy_apply_eq (I := (𝓡 2).prod (𝓡 2))
    isOpen_univ isPreconnected_univ (fun z _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ q) (mem_univ φ.centre)
  obtain ⟨s, hs, -, hsdisj⟩ := exists_isFixingIsotopy_shrink φ
    (hK.image (ρ 1).continuous).isClosed (fun ⟨z, hz, he⟩ => hq
      ((ρ 1).injective (he.trans hρ1.symm) ▸ hz))
    isOpen_univ (subset_univ _)
  refine ⟨_, hρ.trans hs.reverse.1, ?_⟩
  rintro _ ⟨z, hz, rfl⟩ h
  refine disjoint_left.1 hsdisj (mem_image_of_mem (s 1) h) ⟨z, hz, ?_⟩
  show ρ 1 z = s 1 ((s 1).symm.trans (s (1 - 1)) (ρ 1 z))
  rw [hs.reverse.2, (s 1).apply_symm_apply]

end Lasagna.SphereSquare

end
