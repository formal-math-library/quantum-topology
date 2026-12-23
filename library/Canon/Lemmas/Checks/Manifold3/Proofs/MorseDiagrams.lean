/-
Smooth pointed Heegaard diagrams are the diagrams of Morse functions.
-/
import Canon.Bridge.Proofs.Export.Invariant.SplittingFlow
import Canon.Bridge.Proofs.Kuperberg.MiddleSurfaceCode
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.Links2.Proofs.Morse.HeegaardFlow
import Canon.Lemmas.Links3.HeegaardDiagram.PairGradientLike
import Canon.Lemmas.Manifold3.GenusBound.SurfaceBicollar
import Canon.Lemmas.Manifold3.SmoothHeegaard

/-!
# Pointed Heegaard diagrams and Morse functions

A pointed Heegaard diagram is given by circles which bound discs on the two sides of a Heegaard
surface.  Sarkar and Wang read it off from a self-indexing Morse function and a gradient-like field:
the surface is the level `3 / 2`, and the circles flow down to the critical points of index one and
up to those of index two.  On a closed oriented smooth three-manifold the two descriptions give the
same smooth diagrams with one basepoint.

Sarkar and Wang, *An algorithm for computing some Heegaard Floer homologies*, Section 2.1.

## Main results

* `Checks.MorseDiagrams.isDiagramOfFlow_of_isConnected`: circles which cut the surface into one
  piece and bound discs are read off from a Morse function.
* `Checks.MorseDiagrams.isDiagramOfFlow`: so is every smooth diagram with one basepoint.
* `Checks.MorseDiagrams.isPointedHeegaardDiagram`: what is read off from a Morse function is a
  pointed diagram, if the circles cross transversally.
* `Checks.MorseDiagrams.isPointedHeegaardDiagram_iff`: the two together.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open Manifold HeegaardFloer FloerAnalysis

namespace Checks.MorseDiagrams

variable {g : ℕ}

section Push

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  (Φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)

open Export.IsDiagramOfFlow in
/-- A diffeomorphism carries a common normal form of a function and a field to one. -/
theorem hasMorseZero_pushField {f : M → ℝ} {w : ∀ q : M, TangentSpace (𝓡 3) q} {p : M} {k : ℕ}
    (h : HasMorseZero f w p k) :
    HasMorseZero (f ∘ Φ.symm) (pushField (𝓡 3) (𝓡 3) Φ w) (Φ p) k := by
  obtain ⟨e, he, hp, hp0, hw⟩ := h
  refine ⟨chartMap Φ.toHomeomorph e, chartMap_mem_maximalAtlas (I := 𝓡 3) Φ le_rfl he,
    ?_, by simp [hp0], fun q' hq' => ?_⟩
  · rw [chartMap_source]
    exact mem_image_of_mem _ hp
  rw [chartMap_source] at hq'
  obtain ⟨q, hq, rfl⟩ := hq'
  have hs : Φ.symm (Φ q) = q := Φ.symm_apply_apply q
  have hd : MDifferentiableAt (𝓡 3) (𝓡 3) e q :=
    ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
      (by simp)
  have he' : (chartMap Φ.toHomeomorph e : OpenPartialHomeomorph N _) (Φ.toHomeomorph q) = e q :=
    congrArg e hs
  refine ⟨?_, ?_⟩
  · rw [he', ← (hw q hq).1]
    exact congrArg f hs
  · rw [he', ← (hw q hq).2]
    show (mfderiv (𝓡 3) (𝓡 3) (e ∘ Φ.symm) (Φ q) (pushField (𝓡 3) (𝓡 3) Φ w (Φ q)) :
      EuclideanSpace ℝ (Fin 3)) = _
    rw [mfderiv_comp_apply (Φ q) (hs.symm ▸ hd) (Φ.symm.mdifferentiable (by simp) _),
      pushField_diffeomorph_apply, mfderiv_symm_mfderiv]
    exact congrArg (fun p => (mfderiv (𝓡 3) (𝓡 3) e p (w q) : EuclideanSpace ℝ (Fin 3))) hs

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The points of a level on trajectories towards a zero, carried along by a diffeomorphism. -/
theorem image_setOf_level (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡 3) q) (c : ℝ) (p : M)
    (l : Filter ℝ) :
    Φ '' {q | f q = c ∧ ∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ l (𝓝 p)} =
      {q | (f ∘ Φ.symm) q = c ∧ ∃ γ : ℝ → N, IsMIntegralCurve γ (pushField (𝓡 3) (𝓡 3) Φ w) ∧
        γ 0 = q ∧ Tendsto γ l (𝓝 (Φ p))} := by
  have hback : pushField (𝓡 3) (𝓡 3) Φ.symm (pushField (𝓡 3) (𝓡 3) Φ w) = w := funext fun r => by
    obtain ⟨r, rfl⟩ := surjective_coe Φ.symm r
    obtain ⟨r, rfl⟩ := surjective_coe Φ r
    rw [pushField_diffeomorph_apply, pushField_diffeomorph_apply, mfderiv_symm_mfderiv,
      Φ.symm_apply_apply]
  ext q
  obtain ⟨q, rfl⟩ := surjective_coe Φ q
  rw [(injective_coe Φ).mem_set_image, mem_ofPred_eq, mem_ofPred_eq, comp_apply, Φ.symm_apply_apply]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨γ, hγ, rfl, hl⟩
    exact ⟨_, isMIntegralCurve_pushField Φ hγ, rfl, (Φ.continuous.tendsto p).comp hl⟩
  · rintro ⟨γ, hγ, h0, hl⟩
    refine ⟨Φ.symm ∘ γ, hback ▸ isMIntegralCurve_pushField Φ.symm hγ, ?_, ?_⟩
    · rw [comp_apply, h0, Φ.symm_apply_apply]
    · simpa [comp_def] using (Φ.symm.continuous.tendsto (Φ p)).comp hl

/-- A diffeomorphism carries the diagram of a gradient-like flow to one. -/
theorem isDiagramOfFlow_image {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : Export.IsDiagramOfFlow H₁ H₂ α β) :
    Export.IsDiagramOfFlow (Φ '' H₁) (Φ '' H₂) (fun i => Φ ∘ α i) fun j => Φ ∘ β j := by
  obtain ⟨_, _, f, w, a₀, b₀, a, b, ⟨hf, hw, ha, hb, h0, h1, h2, h3, hpos⟩, rfl, rfl, hα, hβ⟩ := h
  refine ⟨Φ.toHomeomorph.compactSpace, Φ.toHomeomorph.t2Space, f ∘ Φ.symm,
    pushField (𝓡 3) (𝓡 3) Φ w, Φ a₀, Φ b₀, Φ ∘ a, Φ ∘ b, ⟨hf.comp Φ.symm.contMDiff, ?_,
      (injective_coe Φ).comp ha, (injective_coe Φ).comp hb, hasMorseZero_pushField Φ h0,
      fun i => hasMorseZero_pushField Φ (h1 i), fun i => hasMorseZero_pushField Φ (h2 i),
      hasMorseZero_pushField Φ h3, fun q hq => ?_⟩, ?_, ?_, fun i => ?_, fun i => ?_⟩
  · have h' := contMDiffOn_pushField (injective_coe Φ) Φ.isLocalDiffeomorph isOpen_univ
      hw.contMDiffOn
    rw [image_univ, (surjective_coe Φ).range_eq] at h'
    exact contMDiffOn_univ.1 h'
  · obtain ⟨q, rfl⟩ := surjective_coe Φ q
    have hq' : q ∉ insert a₀ (range a) ∪ insert b₀ (range b) := fun hm => hq <| by
      rw [range_comp, range_comp, ← image_insert_eq, ← image_insert_eq, ← image_union]
      exact mem_image_of_mem Φ hm
    rw [mfderiv_comp_apply (Φ q) (hf.mdifferentiable (by simp) _)
      (Φ.symm.mdifferentiable (by simp) _), pushField_diffeomorph_apply, mfderiv_symm_mfderiv]
    convert hpos q hq' using 3
    rw [Φ.symm_apply_apply]
  · ext q
    obtain ⟨q, rfl⟩ := surjective_coe Φ q
    simp [(injective_coe Φ).mem_set_image]
  · ext q
    obtain ⟨q, rfl⟩ := surjective_coe Φ q
    simp [(injective_coe Φ).mem_set_image]
  · rw [range_comp, hα]
    exact image_setOf_level Φ f w _ _ _
  · rw [range_comp, hβ]
    exact image_setOf_level Φ f w _ _ _

end Push

section Middle

variable {N : Canon.ClosedOrientedManifold 3} {H : Canon.HeegaardFlow N} (m : H.MiddleSurface)

/-- The middle surface without the circles that come from the saddles of index one is connected. -/
theorem isPreconnected_level_diff (e : Fin g ≃ H.zeros 1) {c : Fin g → Circle → N.carrier}
    (hr : ∀ i, range (c i) = (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1) :
    IsPreconnected ((range fun p => m.collar (p, 0)) \ Manifold3.circleSet c) := by
  obtain ⟨B⟩ := m.nonempty_saddleBands
  have hinj : Injective fun p => m.collar (p, 0) := fun x y h => congrArg Prod.fst (m.injective h)
  have himg : (fun p => m.collar (p, 0)) '' (⋃ i, (B.core (e i)).range)ᶜ =
      (range fun p => m.collar (p, 0)) \ Manifold3.circleSet c := by
    rw [image_compl_eq_range_sdiff_image hinj, image_iUnion]
    simp only [B.range_core, ← hr]
    rfl
  rw [← himg]
  exact (B.isCutSystem_core e e.injective).2.isPreconnected.image _
    (m.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)).continuousOn

/-- The middle surface of a flow, with the circles that come from the zeros of index one and those
that go to the zeros of index two, is the diagram of a gradient-like flow. -/
theorem isDiagramOfFlow_middleSurface (e : Fin g ≃ H.zeros 1) (e' : Fin g ≃ H.zeros 2)
    {α β : Fin g → Circle → N.carrier}
    (hα : ∀ i, range (α i) = (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1)
    (hβ : ∀ i, range (β i) = (fun p => m.collar (p, 0)) '' m.reverse.comingFrom (e' i).1) :
    Export.IsDiagramOfFlow (m.sideBelow 0) (m.reverse.sideBelow 0) α β := by
  obtain ⟨f, hf, hpos, h0, hlow, hhigh, hz⟩ := SpinClass.exists_function_cut_isMorseChart m
  have hcrit : ∀ p, Canon.IsCriticalPoint (𝓡 3) f p → ∃ i, p ∈ H.zeros i := fun p hp =>
    H.exists_mem_zeros p (by_contra fun h => (hpos p h).ne' (by rw [Canon.differential, hp.2]; rfl))
  have hnd : ∀ i, ∀ p ∈ H.zeros i, Canon.IsNondegenerateCriticalPoint (𝓡 3) f p := fun i p hp => by
    obtain ⟨-, φ, -, h⟩ := hz i p hp
    exact h.isNondegenerateCriticalPoint (hf.contMDiffAt.of_le (by norm_cast))
  have hz2 : H.reverse.zeros 1 = H.zeros 2 := H.reverse_zeros (i := 1) (by norm_num)
  have hl : closure m.lowSide = m.sideBelow 0 := by
    rw [closure_eq_self_union_frontier, m.closure_lowSide.1]
    simp only [Canon.HeegaardFlow.MiddleSurface.lowSide, Canon.HeegaardFlow.MiddleSurface.sideBelow,
      union_assoc, ← image_union, ← prod_union, Iio_union_right]
  have hh : m.lowSideᶜ = m.reverse.sideBelow 0 := by
    have h1 := m.reverse_sideBelow 0
    rw [neg_zero] at h1
    rw [h1, m.compl_lowSide, Canon.HeegaardFlow.MiddleSurface.highSide, union_left_comm,
      ← image_union, ← prod_union, singleton_union, Ioi_insert]
  have hlevel : f ⁻¹' {3 / 2} = range fun p => m.collar (p, 0) := by
    refine Subset.antisymm (fun x hx => ?_) (range_subset_iff.2 h0)
    obtain ⟨p, t, rfl⟩ := m.exists_collar_eq (fun h => (hlow x (.inl h)).ne hx)
      fun h => (hhigh x (.inl h)).ne' hx
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact absurd hx (hlow _ (.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩)).ne
    · exact ⟨p, rfl⟩
    · exact absurd hx (hhigh _ (.inr ⟨(p, t), ⟨trivial, ht⟩, rfl⟩)).ne'
  rw [← hl, ← hh]
  refine m.isDiagramOfFlow (f := f) ⟨⟨hf, fun p hp => ?_⟩, fun p hp => ?_⟩
    ⟨H.contMDiff_field, fun x hx => hpos x fun h => hx ?_, fun p hp => ?_⟩
    (fun i p hp => ⟨(hnd i p hp).2.2.1, (hz i p hp).1⟩) hcrit hlevel e
    (e'.trans (Equiv.subtypeEquivRight fun x => by rw [hz2])) hα hβ
  · obtain ⟨i, hi⟩ := hcrit p hp
    exact hnd i p hi
  · obtain ⟨i, hi⟩ := hcrit p hp
    obtain ⟨h1, φ, -, h2⟩ := hz i p hi
    exact ⟨i, ⟨(H.isLinearZero i p hi).1, φ, h2⟩, h1⟩
  · obtain ⟨i, hi⟩ := H.exists_mem_zeros x h
    exact (hnd i x hi).2.2.1
  · obtain ⟨i, hi⟩ := hcrit p hp
    obtain ⟨-, φ, h1, h2⟩ := hz i p hi
    exact ⟨i, φ, h2, h1.differential_apply⟩

end Middle

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}

/-- The surface of a smooth splitting, as a smoothly embedded closed surface. -/
theorem exists_surface (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ (T : Canon.ClosedOrientedManifold 2) (ι : T.carrier → M),
      IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι ∧ range ι = H₁ ∩ H₂ ∧ Surface.IsOfType T.carrier g 0 0 := by
  have hs := h.isHeegaardSplitting
  have := hs.compactSpace
  obtain ⟨L, b, hb, hbi, -, h1, h2, hsub⟩ := Manifold3.GenusBound.exists_bicollar_of_splitting
    (M := { carrier := M, orientation := o }) h
  have hb' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ b := fun p => (hb p).contMDiffAt
  have hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ fun x : L.carrier => b (0, x) := by
    refine (isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hb'.comp (contMDiff_const.prodMk contMDiff_id),
        fun x y e => congrArg Prod.snd (hbi e), fun x => ?_⟩
    have hd : HasMFDerivAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun x : L.carrier => ((0 : ℝ), x)) x
        ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      (hasMFDerivAt_const (0 : ℝ) x).prodMk (hasMFDerivAt_id x)
    have hc := ((hb'.mdifferentiable (by simp) (0, x)).hasMFDerivAt).comp x hd
    rw [show mfderiv (𝓡 2) (𝓡 3) (fun x : L.carrier => b (0, x)) x = _ from hc.mfderiv]
    refine Injective.comp (g := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) b (0, x)) ?_
      fun u v e => congrArg Prod.snd e
    rw [← (hb (0, x)).mfderivToContinuousLinearEquiv_coe (by simp)]
    exact ((hb (0, x)).mfderivToContinuousLinearEquiv (by simp)).injective
  have hr : range (fun x : L.carrier => b (0, x)) = H₁ ∩ H₂ := by
    refine Subset.antisymm (range_subset_iff.2 fun x => ⟨(h1 _).2 le_rfl, (h2 _).2 le_rfl⟩) ?_
    rintro _ hp
    obtain ⟨⟨t, x⟩, rfl, rfl⟩ := hsub hp
    exact ⟨x, rfl⟩
  exact ⟨L.toOther, _, hι, hr, hs.isOfType_inter.of_homeomorph
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- Disjoint smooth circles on the surface whose complement is connected are a cut system. -/
theorem exists_cutVertex {T : Canon.ClosedOrientedManifold 2} {ι : T.carrier → M}
    (hι : IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ ι) (hT : Surface.IsOfType T.carrier g 0 0)
    {c : Fin g → Circle → M} (hc : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (c i))
    (hr : ∀ i, range (c i) ⊆ range ι)
    (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
    (hcon : IsConnected (range ι \ Manifold3.circleSet c)) :
    ∃ (a : Fin g → Circle → T.carrier) (v : Canon.CutVertex g T.carrier), (∀ i, ι ∘ a i = c i) ∧
      (∀ i, IsEmbedding (a i)) ∧ ∀ i, (v.curve i).range = range (a i) := by
  choose a ha using fun (i : Fin g) (u : Circle) => hr i (mem_range_self u)
  have ha' : ∀ i, ι ∘ a i = c i := fun i => funext (ha i)
  have hs : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i) := fun i => by
    have hi : ContMDiff (𝓡 1) (𝓡 2) ∞ (a i) := (ContMDiff.iff_comp_isImmersion hι.isImmersion).2
      ⟨hι.isEmbedding.continuous_iff.2 (ha' i ▸ (hc i).isEmbedding.continuous),
        ha' i ▸ (hc i).contMDiff⟩
    obtain ⟨-, h2, h3⟩ := (isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (hc i)
    rw [← ha' i] at h2 h3
    refine (isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨hi, h2.of_comp, fun u => ?_⟩
    have h := h3 u
    rw [mfderiv_comp u (hι.contMDiff.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) u)]
      at h
    exact Injective.of_comp h
  have := hT.connectedSpace
  have himg : ι '' (⋃ i, range (a i))ᶜ = range ι \ Manifold3.circleSet c := by
    rw [image_compl_eq_range_sdiff_image hι.isEmbedding.injective, image_iUnion]
    simp only [← range_comp, ha']
    rfl
  obtain ⟨v, hv⟩ := Surface.exists_cutVertex_of_circles hT.isSurfaceOfType
    (Diffeomorph.refl (𝓡 2) T.carrier ∞) hs
    (fun i j hij => (disjoint_image_iff hι.isEmbedding.injective).1 <| by
      simpa only [← range_comp, ha'] using hd hij)
    ⟨(himg ▸ hcon.nonempty).of_image,
      hι.isEmbedding.isInducing.isPreconnected_image.1 (himg ▸ hcon.isPreconnected)⟩
  exact ⟨a, v, ha', fun i => (hs i).isEmbedding, fun i => (hv i).trans (image_id _)⟩

/-- **Circles which cut the surface into one piece and bound discs are read off from a Morse
function.**  On each side there are as many disjoint smooth circles as the genus. -/
theorem isDiagramOfFlow_of_isConnected (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β i))
    (hαs : ∀ i, range (α i) ⊆ H₁ ∩ H₂) (hβs : ∀ i, range (β i) ⊆ H₁ ∩ H₂)
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    (hαc : IsConnected ((H₁ ∩ H₂) \ Manifold3.circleSet α))
    (hβc : IsConnected ((H₁ ∩ H₂) \ Manifold3.circleSet β))
    (hαb : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₁ ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = α i u)
    (hβb : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₂ ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = β i u) :
    Export.IsDiagramOfFlow H₁ H₂ α β := by
  have := h.isHeegaardSplitting.compactSpace
  obtain ⟨T, ι, hι, hr, hT⟩ := exists_surface o h
  have := hT.connectedSpace
  obtain ⟨a, va, ha, hae, hav⟩ := exists_cutVertex hι hT hα (fun i => hr ▸ hαs i) hαd (hr ▸ hαc)
  obtain ⟨b, vb, hb, hbe, hbv⟩ := exists_cutVertex hι hT hβ (fun i => hr ▸ hβs i) hβd (hr ▸ hβc)
  obtain ⟨N, H, m, Φ, φ, e, e', hΦ, hU, hV, he, he'⟩ := SpinClass.exists_flow_of_cutVertices
    (N := { carrier := M, orientation := o.toOther }) va vb hι.contMDiff hι.isEmbedding
    ((isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hι).2.2 h.isHeegaardSplitting hr hav hbv
    hae hbe
    (fun i => by
      obtain ⟨F, hF, hFU, hFb⟩ := hαb i
      exact ⟨⟨fun z => ⟨F z, hFU (mem_range_self z)⟩, hF.subtype_mk _⟩, fun z u hz =>
        (hFb z u hz).trans (congrFun (ha i) u).symm⟩)
    (fun i => by
      obtain ⟨F, hF, hFU, hFb⟩ := hβb i
      exact ⟨⟨fun z => ⟨F z, hFU (mem_range_self z)⟩, hF.subtype_mk _⟩, fun z u hz =>
        (hFb z u hz).trans (congrFun (hb i) u).symm⟩)
  have key := isDiagramOfFlow_image Φ (isDiagramOfFlow_middleSurface m e e'
    (α := fun i u => m.collar (φ (a i u), 0)) (β := fun i u => m.collar (φ (b i u), 0))
    (fun i => by rw [← he, ← range_comp, ← range_comp]; rfl)
    (fun i => by rw [← he', ← range_comp, ← range_comp]; rfl))
  rw [hU, hV] at key
  have hc : ∀ {c : Fin g → Circle → M} {d : Fin g → Circle → T.carrier}, (∀ i, ι ∘ d i = c i) →
      (fun i => Φ ∘ fun u => m.collar (φ (d i u), 0)) = c := fun h =>
    funext fun i => funext fun u => (hΦ _).trans (congrFun (h i) u)
  rwa [hc ha, hc hb] at key

/-- **Every smooth diagram with one basepoint is read off from a Morse function.** -/
theorem isDiagramOfFlow (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β i)) {w : Fin 1 → M}
    (hP : Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) :
    Export.IsDiagramOfFlow H₁ H₂ α β :=
  isDiagramOfFlow_of_isConnected o h hα hβ hP.lower_subset hP.upper_subset hP.lower_disjoint
    hP.upper_disjoint hP.isHeegaardDiagram.lower_connected hP.isHeegaardDiagram.upper_connected
    (fun i => let ⟨F, hF, hFU, _, hFb⟩ := hP.lower_bounds i; ⟨F, hF.continuous, hFU, hFb⟩)
    fun i => let ⟨F, hF, hFU, _, hFb⟩ := hP.upper_bounds i; ⟨F, hF.continuous, hFU, hFb⟩

open Canon Published2.Links.Morse in
/-- The diagram of a gradient-like flow lies on a middle surface of the flow. -/
theorem exists_middleSurface [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (h : Export.IsDiagramOfFlow H₁ H₂ α β) :
    ∃ (H : HeegaardFlow ⟨M, o.toOther⟩) (m : H.MiddleSurface) (e : Fin g ≃ H.zeros 1)
      (e' : Fin g ≃ H.reverse.zeros 1), m.sideBelow 0 = H₁ ∧ m.reverse.sideBelow 0 = H₂ ∧
      (∀ i, range (α i) = (fun p => m.collar (p, 0)) '' m.comingFrom (e i).1) ∧
      ∀ i, range (β i) = (fun p => m.collar (p, 0)) '' m.reverse.comingFrom (e' i).1 := by
  obtain ⟨-, -, f, v, a₀, b₀, a, b, hp, rfl, rfl, hα, hβ⟩ := h
  have hF := Published3.HeegaardDiagram.isHeegaardFlow_of_pair hp
  obtain ⟨H, rfl⟩ := exists_heegaardFlow (M := ⟨M, o.toOther⟩) hF
  have hf := isSelfIndexing_iff.2 hF.isSelfIndexing
  have hg := (isGradientLike_iff.1 hF.isGradientLike).2
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := hf.1.1
  have := connectedSpace_of_heegaardFlow H
  obtain ⟨m₀⟩ := H.nonempty_middleSurface
  have hz : ∀ {i p}, p ∈ H.zeros i ↔ Manifold.IsCriticalPoint (𝓡 3) f p ∧
      Manifold.morseIndexB (𝓡 3) f p = i := fun {i p} => (mem_zeros_iff H.toLinearZeroFlow).trans
    (isLinearZero_iff.symm.trans (isLinearZero_iff_isCriticalPoint hF.isGradientLike))
  have hval : ∀ i, ∀ p ∈ H.zeros i, Canon.IsCriticalPoint (𝓡 3) f p ∧ f p = i := fun i p hi =>
    ⟨(hz.1 hi).1, (hF.isSelfIndexing.apply_eq p (hz.1 hi).1).trans (congrArg _ (hz.1 hi).2)⟩
  obtain ⟨τ, hτ, hlevel⟩ := m₀.exists_levelTime hf hg hval
  obtain ⟨m, φ, -, hm, -⟩ := m₀.exists_shift hτ
  have hlev : ∀ x, f x = 3 / 2 ↔ ∃ p, m.collar (p, 0) = x := fun x => by
    refine (Set.ext_iff.1 hlevel x).trans ⟨fun ⟨p, hp⟩ => ⟨φ p, (hm p).trans hp⟩, fun ⟨p, hp⟩ =>
      ⟨φ.symm p, (hm _).symm.trans ?_⟩⟩
    rw [φ.apply_symm_apply, hp]
  have h0 : ∀ p, f (m.collar (p, 0)) = 3 / 2 := fun p => (hlev _).2 ⟨p, rfl⟩
  have hmono : ∀ x, Monotone fun t => f (H.flow t x) := fun x => hg.monotone_height H.isFlow hfs x
  have hlim : ∀ {l : Filter ℝ} {x q : M} {i : ℕ}, q ∈ H.zeros i →
      Tendsto (fun t => H.flow t x) l (𝓝 q) →
        Tendsto (fun t => f (H.flow t x)) l (𝓝 (i : ℝ)) := fun hq h => by
    have := (hfs.continuous.tendsto _).comp h
    rwa [(hval _ _ hq).2] at this
  have hlow : m.sideBelow 0 ⊆ {x | f x ≤ 3 / 2} := by
    rintro x ((hx | ⟨q, hq, hx⟩) | ⟨⟨p, t⟩, ⟨-, ht : t ≤ 0⟩, rfl⟩) <;> show f _ ≤ 3 / 2
    · rw [(hval 0 x hx).2]
      norm_num
    · have := (hmono x).ge_of_tendsto (hlim hq hx) 0
      simp only [H.isFlow.map_zero] at this
      norm_num at this
      linarith
    · have h := hmono (m.collar (p, 0)) ht
      simpa only [m.flow_collar, add_zero, h0] using h
  have hr := m.reverse_sideBelow 0
  rw [neg_zero] at hr
  have hhigh : m.reverse.sideBelow 0 ⊆ {x | 3 / 2 ≤ f x} := by
    rw [hr]
    rintro x ((hx | ⟨q, hq, hx⟩) | ⟨⟨p, t⟩, ⟨-, ht : 0 ≤ t⟩, rfl⟩) <;> show 3 / 2 ≤ f _
    · rw [(hval 3 x hx).2]
      norm_num
    · have := (hmono x).le_of_tendsto (hlim hq hx) 0
      simp only [H.isFlow.map_zero] at this
      norm_num at this
      linarith
    · have h := hmono (m.collar (p, 0)) ht
      simpa only [m.flow_collar, add_zero, h0] using h
  have hcov := m.sideBelow_union_reverse 0
  rw [neg_zero] at hcov
  obtain ⟨-, h1, h2, -⟩ := Published3.HeegaardDiagram.setOf_isCriticalPoint_of_pair hp
  have hz2 : H.reverse.zeros 1 = H.zeros 2 := H.reverse_zeros (i := 1) (by norm_num)
  have hcurve : ∀ (z : m.surface.carrier) (γ : ℝ → M),
      IsMIntegralCurve γ (fun x => (H.field x : TangentSpace (𝓡 3) x)) → γ 0 = m.collar (z, 0) →
      γ = fun t => m.collar (z, t) := fun z γ hγ hγ0 =>
    (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (H.contMDiff_field.of_le (by simp)) hγ
      (H.isFlow.isIntegralCurve (m.collar (z, 0))) (t₀ := 0) (by rw [hγ0, H.isFlow.map_zero])).trans
        (funext fun t => by rw [m.flow_collar, add_zero])
  have horb : ∀ z : m.surface.carrier, IsMIntegralCurve (fun t => m.collar (z, t))
      (fun x => (H.field x : TangentSpace (𝓡 3) x)) := fun z => by
    rw [show (fun t => m.collar (z, t)) = fun t => H.flow t (m.collar (z, 0)) from
      funext fun t => by rw [m.flow_collar, add_zero]]
    exact H.isFlow.isIntegralCurve _
  refine ⟨H, m, (Equiv.ofInjective a hp.2.2.1).trans (Equiv.subtypeEquivRight fun x => by
    rw [← h1]; exact hz.symm), (Equiv.ofInjective b hp.2.2.2.1).trans
      (Equiv.subtypeEquivRight fun x => by rw [← h2, hz2]; exact hz.symm),
    hlow.antisymm fun x hx => ?_, hhigh.antisymm fun x hx => ?_, fun i => ?_, fun i => ?_⟩
  · refine (hcov.ge (mem_univ x)).elim id fun h => ?_
    obtain ⟨p, rfl⟩ := (hlev x).1 (le_antisymm hx (hhigh h))
    exact m.collar_mem_sideBelow_iff.2 le_rfl
  · refine (hcov.ge (mem_univ x)).elim (fun h => ?_) id
    obtain ⟨p, rfl⟩ := (hlev x).1 (le_antisymm (hlow h) hx)
    exact hr ▸ Or.inr ⟨(p, 0), ⟨trivial, mem_Ici.2 le_rfl⟩, rfl⟩
  · rw [hα]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, γ, hγ, hγ0, hl⟩
      obtain ⟨z, rfl⟩ := (hlev x).1 hx
      obtain rfl := hcurve z γ hγ hγ0
      exact ⟨z, hl, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨h0 z, _, horb z, rfl, hz⟩
  · rw [hβ]
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨hx, γ, hγ, hγ0, hl⟩
      obtain ⟨z, rfl⟩ := (hlev x).1 hx
      obtain rfl := hcurve z γ hγ hγ0
      exact ⟨z, m.mem_reverse_comingFrom_collar_iff.2 hl, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨h0 z, _, horb z, rfl, m.mem_reverse_comingFrom_collar_iff.1 hz⟩

open Canon in
/-- **The diagram of a gradient-like flow is a pointed Heegaard diagram**, if its circles cross
transversally, with any point of the surface off the circles. -/
theorem isPointedHeegaardDiagram [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (h : Export.IsDiagramOfFlow H₁ H₂ α β) (hα : ∀ i, IsEmbedding (α i))
    (hβ : ∀ i, IsEmbedding (β i)) (ht : ∀ p ∈ Manifold3.circleSet α ∩ Manifold3.circleSet β,
      ∃ c, Manifold3.IsCrossingChart (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) p c)
    {w : Fin 1 → M} (hw : w 0 ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β)) :
    Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w := by
  obtain ⟨H, m, e, e', rfl, rfl, hr, hr'⟩ := exists_middleSurface o h
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = range fun p => m.collar (p, 0) := by
    have h := m.sideBelow_inter_reverse 0
    rwa [neg_zero, prod_singleton, image_image, image_univ] at h
  have hrev : ∀ p : m.surface.carrier, m.reverse.collar (p, 0) = m.collar (p, 0) := fun p =>
    congrArg m.collar (Prod.ext rfl neg_zero)
  have hs : Manifold3.IsHeegaardSplitting g (m.sideBelow 0) (m.reverse.sideBelow 0) := by
    have h := m.isHeegaardSplitting 0
    rw [neg_zero] at h
    have hg : (H.zeros 1).card = g := by simpa using (Fintype.card_congr e).symm
    exact hg ▸ Bridge.isHeegaardSplitting_ofOther h
  have hinj : Injective fun p => m.collar (p, 0) := fun x y h => congrArg Prod.fst (m.injective h)
  have hcα := isPreconnected_level_diff m e hr
  have hcβ := isPreconnected_level_diff m.reverse e' (c := β) fun i =>
    (hr' i).trans (image_congr' fun p => (hrev p).symm)
  have hlev : (range fun p => m.reverse.collar (p, 0)) = m.sideBelow 0 ∩ m.reverse.sideBelow 0 :=
    (congrArg range (funext hrev)).trans hmid.symm
  rw [hlev] at hcβ
  rw [← hmid] at hcα
  have hsub : ∀ {s : Set m.surface.carrier} {T : Set M}, T = (fun p => m.collar (p, 0)) '' s →
      T ⊆ m.sideBelow 0 ∩ m.reverse.sideBelow 0 := fun h => by
    rw [h, hmid]
    exact image_subset_range _ _
  have hcomp : ∀ {c : Fin g → Circle → M},
      IsPreconnected ((m.sideBelow 0 ∩ m.reverse.sideBelow 0) \ Manifold3.circleSet c) →
      w 0 ∈ (m.sideBelow 0 ∩ m.reverse.sideBelow 0) \ Manifold3.circleSet c →
      ∀ x ∈ (m.sideBelow 0 ∩ m.reverse.sideBelow 0) \ Manifold3.circleSet c, ∃! i, w i ∈
        connectedComponentIn ((m.sideBelow 0 ∩ m.reverse.sideBelow 0) \ Manifold3.circleSet c) x :=
    fun hc hw x hx => ⟨0, (hc.subset_connectedComponentIn hx subset_rfl) hw,
      fun _ _ => Subsingleton.elim _ _⟩
  refine ⟨hs, hα, hβ, fun i => hsub (hr i), fun i => hsub (hr' i), fun i j hij => ?_,
    fun i j hij => ?_, fun i => ?_, fun i => ?_, ht, one_pos, injective_of_subsingleton _,
    fun i => Subsingleton.elim i 0 ▸ hw, hcomp hcα ⟨hw.1, fun h => hw.2 (.inl h)⟩,
    hcomp hcβ ⟨hw.1, fun h => hw.2 (.inr h)⟩⟩
  · show Disjoint (range (α i)) (range (α j))
    rw [hr, hr]
    refine disjoint_image_of_injective hinj (disjoint_left.2 fun z hz hz' => hij ?_)
    exact e.injective (Subtype.ext (tendsto_nhds_unique hz hz'))
  · show Disjoint (range (β i)) (range (β j))
    rw [hr', hr']
    refine disjoint_image_of_injective hinj (disjoint_left.2 fun z hz hz' => hij ?_)
    exact e'.injective (Subtype.ext (tendsto_nhds_unique hz hz'))
  · obtain ⟨D, hD, hDU, hDF, hDb⟩ := Manifold3.exists_disc_of_boundsDiscSystem
      (m.boundsDiscSystem_sideBelow e) i (hα i) (hr i)
    exact ⟨D, hD, hDU, fun z => ⟨fun h => (hDF z).1 ⟨hDU (mem_range_self z), h⟩,
      fun h => ((hDF z).2 h).2⟩, hDb⟩
  · obtain ⟨D, hD, hDU, hDF, hDb⟩ := Manifold3.exists_disc_of_boundsDiscSystem
      (m.boundsDiscSystem_sideBelow_reverse e') i (hβ i) (hr' i)
    exact ⟨D, hD, hDU, fun z => ⟨fun h => (hDF z).1 ⟨h, hDU (mem_range_self z)⟩,
      fun h => ((hDF z).2 h).1⟩, hDb⟩

/-- **Pointed Heegaard diagrams with one basepoint are the diagrams of Morse functions.**  Smooth
circles `α`, `β` and a point on the surface of a smooth Heegaard splitting of a closed oriented
three-manifold are a pointed Heegaard diagram exactly when a self-indexing Morse function with one
minimum and one maximum and a gradient-like field give the splitting and the circles, the circles
cross transversally, and the point lies off them. -/
theorem isPointedHeegaardDiagram_iff (o : Manifold.Orientation (𝓡 3) M)
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂)
    (hα : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (α i))
    (hβ : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (β i)) {w : Fin 1 → M} :
    Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w ↔ Export.IsDiagramOfFlow H₁ H₂ α β ∧
      (∀ p ∈ Manifold3.circleSet α ∩ Manifold3.circleSet β, ∃ c, Manifold3.IsCrossingChart
        (H₁ ∩ H₂) (Manifold3.circleSet α) (Manifold3.circleSet β) p c) ∧
      w 0 ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) := by
  have := h.isHeegaardSplitting.compactSpace
  exact ⟨fun hP => ⟨isDiagramOfFlow o h hα hβ hP, hP.transverse, hP.basepoint_mem 0⟩,
    fun ⟨h1, h2, h3⟩ => isPointedHeegaardDiagram o h1 (fun i => (hα i).isEmbedding)
      (fun i => (hβ i).isEmbedding) h2 h3⟩

end Checks.MorseDiagrams
