/-
Compressing discs of a level as collared sets of its side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.NotInjectiveStep
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Topology.Order.IsLocallyClosed

/-!
# Discs of a side as collared sets

A loop in a regular level that is null in the side above it but not null after a map of the level
gives, by the loop theorem, a disc of the side.  A chart about the disc makes it a collared set of
the side whose collar meets the level over the rim only, so that the rim is a collared circle of
the level.

## Main results

* `CyclicSurgery.exists_restrict`: the part of a collared set in a closed subspace;
* `CyclicSurgery.exists_discCut`: the disc as a collared set.
-/

noncomputable section

open Set Metric Function Topology Canon
open scoped Manifold ContDiff

namespace CyclicSurgery

/-- The part of a collared set in a closed subspace that its collar meets over that part only is a
collared set of the subspace. -/
theorem exists_restrict {X F : Type*} [TopologicalSpace X] [TopologicalSpace F] (C : TwoSidedCut X)
    {ι : C(F, X)} (hι : IsClosedEmbedding ι)
    (hC : ∀ s t, C.collar (s, t) ∈ range ι ↔ (s : X) ∈ range ι) :
    ∃ (D : TwoSidedCut F) (hD : MapsTo ι D.surface C.surface), D.surface = ι ⁻¹' C.surface ∧
      ∀ (s : D.surface) t, ι (D.collar (s, t)) = C.collar (⟨ι s, hD s.2⟩, t) := by
  have hmem : ∀ p : (ι ⁻¹' C.surface) × ℝ,
      C.collar (⟨ι p.1, p.1.2⟩, p.2) ∈ range ι := fun p => (hC _ _).2 (mem_range_self _)
  choose f hf using hmem
  let j : (ι ⁻¹' C.surface) × ℝ → C.surface × ℝ := fun p => (⟨ι p.1, p.1.2⟩, p.2)
  have hj : IsEmbedding j := by
    refine IsEmbedding.prodMap ?_ IsEmbedding.id
      (f := fun s : ι ⁻¹' C.surface => (⟨ι s, s.2⟩ : C.surface))
    exact IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (hι.isEmbedding.comp IsEmbedding.subtypeVal)
  have hιf : ι ∘ f = C.collar ∘ j := funext hf
  have hfc : Continuous f := hι.isEmbedding.continuous_iff.2
    (hιf ▸ C.isOpenEmbedding.continuous.comp hj.continuous)
  refine ⟨{
    surface := ι ⁻¹' C.surface
    collar := f
    isCompact := hι.isCompact_preimage C.isCompact
    isOpenEmbedding := ⟨IsEmbedding.of_comp hfc hι.continuous
      (hιf ▸ C.isOpenEmbedding.isEmbedding.comp hj), ?_⟩
    collar_zero := fun s => hι.injective ((hf (s, 0)).trans (C.collar_zero _)) },
    fun x hx => hx, rfl, fun s t => hf (s, t)⟩
  have hr : range f = ι ⁻¹' range C.collar := by
    refine Subset.antisymm ?_ fun y ⟨⟨s, t⟩, hy⟩ => ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨j p, (hf p).symm⟩
    · obtain ⟨z, hz⟩ := (hC s t).1 ⟨y, hy.symm⟩
      refine ⟨(⟨z, show ι z ∈ C.surface from hz ▸ s.2⟩, t), hι.injective ?_⟩
      rw [hf, ← hy]
      exact congrArg (fun s => C.collar (s, t)) (Subtype.ext hz)
  exact hr ▸ C.isOpenEmbedding.isOpen_range.preimage hι.continuous

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {V : Set N} {H : N → ℝ}

/-- A loop in the level that is null in the side and not null after a map of the level gives a
collared disc of the side whose collar meets the level over its rim only, and whose rim is not
null after the map and is cut out of the level by a function regular on it. -/
theorem exists_discCut (hV : IsOpen V) (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H V)
    (hreg : ∀ x ∈ V, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {f : EuclideanSpace ℝ (Fin 2) → N} (hf : ContinuousOn f (closedBall 0 1))
    (hfV : MapsTo f (closedBall 0 1) {x | x ∈ V ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ V ∧ H x = 0}))
    (hγ : ∀ p, (γ p : N) = f p) {Y : Type*} [TopologicalSpace Y]
    (ρ : C({x // x ∈ V ∧ H x = 0}, Y)) (hnull : ¬ (ρ.comp γ).Nullhomotopic) :
    ∃ (C : TwoSidedCut {x // x ∈ V ∧ 0 ≤ H x})
      (φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ C.surface)
      (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ V ∧ H x = 0})),
      (∀ s t, H (C.collar (s, t) : N) = 0 ↔ H (s : {x // x ∈ V ∧ 0 ≤ H x}) = 0) ∧
      (∀ p, H ((φ p : {x // x ∈ V ∧ 0 ≤ H x}) : N) = 0 ↔
        ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ z, (δ z : N) = (φ ⟨z, sphere_subset_closedBall z.2⟩ : {x // x ∈ V ∧ 0 ≤ H x})) ∧
      ¬ (ρ.comp δ).Nullhomotopic ∧
      ∃ (O : Set N) (G : N → ℝ), IsOpen O ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O ∧
        (∀ y, (y ∈ O ∧ G y = 0 ∧ H y = 0) ↔ ∃ z, (δ z : N) = y) ∧
        ∀ z, ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H (δ z) v = (0 : ℝ) ∧
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G (δ z) v ≠ (0 : ℝ) := by
  obtain ⟨O, G, φ₀, δ, hO, hOV, hG, hφc, hφi, hφr, hrim, hdG, hind, hδ, hδn⟩ :=
    exists_smooth_levelDisc_of_map hV hH hreg hf hfV γ hγ ρ hnull
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have hOi : O ⊆ (𝓡∂ 3).interior N := fun x _ => by
    have hb : (𝓡∂ 3).boundary N = ∅ := boundary_halfSpaceChartedSpace (𝓡 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
    rw [← (𝓡∂ 3).compl_boundary, hb, compl_empty]
    trivial
  have hd : ∀ {g : N → ℝ}, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g O → ∀ x ∈ O, ∀ v,
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v : ℝ) = mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g x
        ((isLocalDiffeomorph_id_spaceHalfCharts N).mfderivToContinuousLinearEquiv (by simp) x v) :=
    fun hg x hx v => mfderiv_spaceHalfCharts_apply hO hg hx v
  obtain ⟨e, -, he, -, heφ, hside, htgt⟩ := exists_compressionChart_of_levelDisc
    (S := {x | H x = 0}) hO hOi (contMDiffOn_spaceHalfCharts hG)
    (contMDiffOn_spaceHalfCharts (hH.mono hOV)) (fun x _ => Iff.rfl) hφc hφi hφr hrim
    (fun x hx => by
      obtain ⟨v, hv⟩ := hdG x hx
      exact ⟨_, fun h => hv ((hd hG x (hφr.le hx).1 v).trans h)⟩)
    (fun x hx h0 => by
      by_contra h
      push Not at h
      exact hreg x (hOV (hφr.le hx).1) h0 (ContinuousLinearMap.ext fun v =>
        (hd (hH.mono hOV) x (hφr.le hx).1 v).trans (h _)))
    (fun x hx h0 => by
      obtain ⟨v, hv0, hv⟩ := hind x hx h0
      exact ⟨_, (hd (hH.mono hOV) x (hφr.le hx).1 v).symm.trans hv0,
        fun h => hv ((hd hG x (hφr.le hx).1 v).trans h)⟩)
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hsrc : ∀ (p : B) (t : Ioo (-1 : ℝ) 1),
      ((p : EuclideanSpace ℝ (Fin 2)), (t : ℝ)) ∈ e.source :=
    fun p t => he.source_eq ▸ ⟨mem_ball_zero_iff.2
      ((mem_closedBall_zero_iff.1 p.2).trans_lt one_lt_two), t.2⟩
  let g : B × Ioo (-1 : ℝ) 1 → {x // x ∈ V ∧ 0 ≤ H x} := fun q =>
    ⟨e (q.1, (q.2 : ℝ)), hOV (htgt (e.map_source (hsrc q.1 q.2))),
      (hside _ (hsrc q.1 q.2)).2 (mem_closedBall_zero_iff.1 q.1.2)⟩
  have hg : IsOpenEmbedding g := by
    let k : B × Ioo (-1 : ℝ) 1 → e.source := fun q => ⟨_, hsrc q.1 q.2⟩
    have hk : IsEmbedding k := IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal)
    have hek := e.isOpenEmbedding_restrict.isEmbedding.comp hk
    refine ⟨IsEmbedding.of_comp (hek.continuous.subtype_mk _) continuous_subtype_val hek, ?_⟩
    have hr : range g = Subtype.val ⁻¹' e.target := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨q, rfl⟩
        exact e.map_source (hsrc q.1 q.2)
      · have hs := e.map_target hx
        have hle : ‖(e.symm x).1‖ ≤ 1 := (hside _ hs).1 (by rw [e.right_inv hx]; exact x.2.2)
        have ht : (e.symm (x : N)).2 ∈ Ioo (-1 : ℝ) 1 := (he.source_eq ▸ hs).2
        exact ⟨(⟨_, mem_closedBall_zero_iff.2 hle⟩, ⟨_, ht⟩), Subtype.ext (e.right_inv hx)⟩
    exact hr ▸ e.open_target.preimage continuous_subtype_val
  let φX : B → {x // x ∈ V ∧ 0 ≤ H x} := fun p =>
    ⟨φ₀ p, hOV (hφr.le ⟨p, rfl⟩).1, (hφr.le ⟨p, rfl⟩).2.2⟩
  have hφX : IsClosedEmbedding φX :=
    (hφc.subtype_mk _).isClosedEmbedding fun p q h => hφi (congrArg Subtype.val h)
  let h := hφX.isEmbedding.toHomeomorph
  let sq₀ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let sq : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight (sq₀.symm ⟨0, by simp⟩)).trans sq₀
  have hval : ∀ (p : B) (t : ℝ), (g (h.symm (h p), sq t) : N) = e (p, (sq t : ℝ)) := fun p t => by
    rw [h.symm_apply_apply]
  refine ⟨{
    surface := range φX
    collar := g ∘ (h.symm.prodCongr sq)
    isCompact := isCompact_range hφX.continuous
    isOpenEmbedding := hg.comp (h.symm.prodCongr sq).isOpenEmbedding
    collar_zero := fun s => ?_ }, h, δ, fun s t => ?_, hrim, hδ, hδn, O, G, hO, hG,
    fun y => ⟨fun hy => ?_, ?_⟩, fun z => ?_⟩
  · obtain ⟨p, rfl⟩ := h.surjective s
    refine Subtype.ext ((hval p 0).trans ?_)
    rw [show (sq 0 : ℝ) = 0 by simp [sq]]
    exact heφ p
  · obtain ⟨p, rfl⟩ := h.surjective s
    show H (g (h.symm (h p), sq t)) = 0 ↔ H (φ₀ p) = 0
    rw [hval, hrim]
    exact he.mem_iff _ (hsrc p (sq t))
  · obtain ⟨p, rfl⟩ := hφr.symm.subset (show y ∈ {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y} from
      ⟨hy.1, hy.2.1, hy.2.2.ge⟩)
    exact ⟨⟨p, mem_sphere_zero_iff_norm.2 ((hrim p).1 hy.2.2)⟩, hδ _⟩
  · rintro ⟨z, rfl⟩
    have hz := hφr.subset ⟨⟨z, sphere_subset_closedBall z.2⟩, (hδ z).symm⟩
    exact ⟨hz.1, hz.2.1, (δ z).2.2⟩
  · rw [hδ]
    exact hind _ ⟨_, rfl⟩ ((hrim _).2 (mem_sphere_zero_iff_norm.1 z.2))

end CyclicSurgery

end
