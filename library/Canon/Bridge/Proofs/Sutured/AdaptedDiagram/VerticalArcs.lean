/-
Crossing arcs of a good decomposing surface made vertical.
-/
import Canon.Lemmas.Sutured.Decomposition.MoveDecomposition
import Canon.Lemmas.Sutured.VerticalArcs.CollarMotion

/-!
# Vertical crossing arcs

In a sutured manifold without tori an isotopy near the annuli that keeps `R₊`, `R₋` and the annuli
moves a good decomposing surface to one whose trace in every collar consists of vertical segments
up to height three.  The moved surface is good, has the same decompositions and the same outer
`Spin^c` structures.

## Main definitions

* `Sutured.DecomposingSurface.HasVerticalArcs S`

## Main results

* `Sutured.DecomposingSurface.exists_hasVerticalArcs`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ' : SuturedManifold o'}

namespace DecomposingSurface

/-- In every collar the surface is a union of vertical segments up to height three. -/
def HasVerticalArcs (S : DecomposingSurface γ) : Prop :=
  ∀ i z, ∀ t ∈ Icc (-3 : ℝ) 3, γ.collar i (z, t) ∈ S.carrier →
    ∀ t' ∈ Icc (-3 : ℝ) 3, γ.collar i (z, t') ∈ S.carrier

variable (S : DecomposingSurface γ) {G : ℝ → M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M}

/-- The image of the trace in an annulus under a stage of an isotopy that maps the collar to
itself and keeps the annuli. -/
private theorem image_trace (hG : γ.IsPreservingIsotopy G) (i : Fin γ.numAnnuli)
    (hrange : ∀ p, G 1 (γ.collar i p) ∈ range (γ.collar i))
    (hrange' : ∀ p, (G 1).symm (γ.collar i p) ∈ range (γ.collar i)) :
    (fun p => G 1 (S.tube p)) '' {p | p.2 = 0} ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} =
      G 1 '' (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) := by
  have key : ∀ x, G 1 x ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} ↔
      x ∈ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := fun x => by
    constructor
    · rintro ⟨p, hp, he⟩
      obtain ⟨q, hq⟩ := hrange' p
      rw [he, Diffeomorph.symm_apply_apply] at hq
      refine ⟨q, (SuturedManifold.collar_mem_annuli_iff i q).1 ?_, hq⟩
      rw [hq, ← hG.mem_annuli_iff 1, ← he]
      exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, hq⟩ := hrange p
      refine ⟨q, (SuturedManifold.collar_mem_annuli_iff i q).1 ?_, hq⟩
      rw [hq, hG.mem_annuli_iff 1]
      exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
  ext y
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hy⟩
    exact ⟨_, ⟨mem_image_of_mem _ hp, (key _).1 hy⟩, rfl⟩
  · rintro ⟨_, ⟨⟨p, hp, rfl⟩, hy⟩, rfl⟩
    exact ⟨mem_image_of_mem (fun p => G 1 (S.tube p)) hp, (key _).2 hy⟩

variable {S}

/-- A stage of a preserving isotopy that is a strip motion over every collar and makes a good
surface vertical gives it a decomposing tube. -/
private theorem IsGood.isDecomposingTube_moved (hS : S.IsGood) (hT : γ.tori = ∅)
    (hG : γ.IsPreservingIsotopy G) {g : Fin γ.numAnnuli → ℝ → ℂ → ℂ}
    (hg : ∀ i, IsStripMotion (g i))
    (hGg : ∀ i s z, G s (γ.collarCover i z) = γ.collarCover i (g i s z))
    (hvert : ∀ i z, ∀ t ∈ Icc (-3 : ℝ) 3, γ.collar i (z, t) ∈ G 1 '' S.carrier →
      ∀ t' ∈ Icc (-3 : ℝ) 3, γ.collar i (z, t') ∈ G 1 '' S.carrier) :
    IsDecomposingTube γ fun p => G 1 (S.tube p) := by
  obtain ⟨hsm, hopen, hbij, hbd, -, hfib, hann⟩ := S.isDecomposingTube
  refine ⟨(G 1).contMDiff.comp hsm, (G 1).toHomeomorph.isOpenEmbedding.comp hopen, fun p => ?_,
    fun p => ?_, ?_, fun x hx t ht => ?_, fun i y hy => Or.inl ?_⟩
  · rw [show (fun p => G 1 (S.tube p)) = G 1 ∘ S.tube from rfl,
      mfderiv_comp p ((G 1).mdifferentiable (by simp) _) ((hsm p).mdifferentiableAt (by simp))]
    exact (((G 1).isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (hbij p)
  · rw [← hbd p]
    exact ((G 1).isLocalDiffeomorph (S.tube p)).isBoundaryPoint_iff (by simp) |>.symm
  · intro y hy
    simp [hT] at hy
  · simp only [hG.mem_rPlus_iff, hG.mem_rMinus_iff, hG.mem_annuli_iff]
    exact hfib x hx t ht
  have hrange : ∀ p, G 1 (γ.collar i p) ∈ range (γ.collar i) := fun p => by
    obtain ⟨z, -, hz⟩ := γ.exists_collarCover_eq i p
    rw [← hz, hGg]
    exact mem_range_self _
  obtain ⟨g', -, hgi⟩ := (hg i).exists_symm
  have hrange' : ∀ p, (G 1).symm (γ.collar i p) ∈ range (γ.collar i) := fun p => by
    obtain ⟨z, -, hz⟩ := γ.exists_collarCover_eq i p
    refine ⟨(Circle.exp (g' 1 z).re, (g' 1 z).im), ?_⟩
    show γ.collarCover i (g' 1 z) = _
    refine (G 1).injective ?_
    show G 1 (γ.collarCover i (g' 1 z)) = G 1 ((G 1).symm (γ.collar i p))
    rw [Diffeomorph.apply_symm_apply, hGg, (hgi 1 z).2, hz]
  rw [S.image_trace hG i hrange hrange'] at hy ⊢
  obtain ⟨x, hx, rfl⟩ := hy
  have himage : connectedComponentIn
      (G 1 '' (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1})) (G 1 x) =
      G 1 '' connectedComponentIn (S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) x :=
    ((G 1).toHomeomorph.image_connectedComponentIn hx).symm
  rw [himage]
  rcases hann i x hx with hC | hC
  swap
  · exact absurd hC (hS.not_isSutureLikeCircle i hx)
  set F : Set M := S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} with hF
  set C := connectedComponentIn F x with hCdef
  have hCsub : C ⊆ F := connectedComponentIn_subset F x
  obtain ⟨⟨φ, w₀, w₁, h0, h1⟩, -⟩ := hC
  let ψ : unitInterval ≃ₜ ↥(G 1 '' C) := φ.trans ((G 1).toHomeomorph.image C)
  have hψ : ∀ r, (ψ r : M) = G 1 (φ r : M) := fun r => rfl
  -- the ends
  have hend : ∀ e ∈ ({-1, 1} : Set ℝ), ∀ w, ∃ w', G 1 (γ.collar i (w, e)) = γ.collar i (w', e) := by
    intro e he w
    obtain ⟨z, hz, hze⟩ := γ.exists_collarCover_eq i (w, e)
    exact ⟨Circle.exp (g i 1 z).re, by
      rw [← hze, hGg, SuturedManifold.collarCover, ((hg i).edge e he 1 z).2 hz]⟩
  obtain ⟨v₀, hv₀⟩ := hend (-1) (by simp) w₀
  obtain ⟨v₁, hv₁⟩ := hend 1 (by simp) w₁
  have hψ0 : (ψ 0 : M) = γ.collar i (v₀, -1) := by rw [hψ, h0, hv₀]
  have hψ1 : (ψ 1 : M) = γ.collar i (v₁, 1) := by rw [hψ, h1, hv₁]
  refine ⟨⟨ψ, v₀, v₁, hψ0, hψ1⟩, ?_⟩
  -- a vertical segment through a point of the arc at the suture is in the arc
  have hseg : ∀ w : Circle, γ.suture i w ∈ G 1 '' C → γ.collar i (w, -1) ∈ G 1 '' C := by
    intro w hw
    rw [hCdef, ← himage] at hw ⊢
    rw [connectedComponentIn_eq hw]
    refine ((isPreconnected_Icc (a := (-1 : ℝ)) (b := 0)).image (fun t => γ.collar i (w, t))
      ((γ.collar i).contMDiff.continuous.comp (Continuous.prodMk_right w)).continuousOn
      ).subset_connectedComponentIn ⟨0, by simp, rfl⟩ ?_ ⟨-1, by simp, rfl⟩
    rintro _ ⟨t, ht, rfl⟩
    have hmem : γ.collar i (w, t) ∈ G 1 '' S.carrier :=
      hvert i w 0 (by norm_num)
        (image_mono inter_subset_left (connectedComponentIn_subset _ _ hw)) t
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← S.image_trace hG i hrange hrange', show (fun p => G 1 (S.tube p)) '' {p | p.2 = 0} =
      G 1 '' S.carrier from (image_image (G 1) S.tube _).symm]
    exact ⟨hmem, (w, t), ⟨ht.1, ht.2.trans zero_le_one⟩, rfl⟩
  -- the arc meets the bottom edge at its first end alone
  have hbot : ∀ w : Circle, γ.collar i (w, -1) ∈ G 1 '' C → w = v₀ := by
    intro w hw
    obtain ⟨r, hr⟩ := ψ.surjective ⟨_, hw⟩
    have hr' : (ψ r : M) = γ.collar i (w, -1) := congrArg Subtype.val hr
    rcases eq_or_lt_of_le r.2.1 with h | h
    · rw [show r = 0 from Subtype.ext h.symm, hψ0] at hr'
      exact (congrArg Prod.fst ((γ.collar_isEmbedding i).injective hr')).symm
    rcases eq_or_lt_of_le r.2.2 with h' | h'
    · rw [show r = 1 from Subtype.ext h', hψ1] at hr'
      exact absurd (congrArg Prod.snd ((γ.collar_isEmbedding i).injective hr')) (by norm_num)
    exfalso
    obtain ⟨z, hz, hze⟩ := γ.exists_collarCover_eq i (w, -1)
    have hφr : γ.collarCover i (g' 1 z) = (φ r : M) := by
      refine (G 1).injective ?_
      show G 1 (γ.collarCover i (g' 1 z)) = G 1 (φ r : M)
      rw [hGg, (hgi 1 z).2, hze, ← hr', hψ]
    have hlt := S.abs_im_lt_of_path (c := fun t => (φ (projIcc 0 1 zero_le_one t) : M))
      (a := 0) (b := 1) (s := r) ⟨h, h'⟩ (by fun_prop)
      (fun a ha b hb hab => by
        simpa [projIcc_of_mem _ ha, projIcc_of_mem _ hb] using φ.injective (Subtype.ext hab))
      (fun t _ => hCsub (φ _).2) (z := g' 1 z) (by rw [hφr, projIcc_val])
    have h1' := (hg i).edge (-1) (by simp) 1 (g' 1 z)
    rw [(hgi 1 z).2] at h1'
    rw [h1'.1 hz] at hlt
    norm_num at hlt
  -- it meets the suture
  have hmem : ∀ r, ∃ p, γ.collar i p = (ψ r : M) := fun r => by
    obtain ⟨p, -, hp⟩ := (hCsub (φ r).2).2
    rw [hψ, ← hp]
    exact hrange p
  choose p hp using hmem
  have hpc : Continuous p := by
    rw [(γ.collar_isEmbedding i).continuous_iff, show γ.collar i ∘ p = fun r => (ψ r : M) from
      funext hp]
    exact continuous_subtype_val.comp ψ.continuous
  have hp0 : p 0 = (v₀, -1) := (γ.collar_isEmbedding i).injective ((hp 0).trans hψ0)
  have hp1 : p 1 = (v₁, 1) := (γ.collar_isEmbedding i).injective ((hp 1).trans hψ1)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (continuous_snd.comp hpc) (c := (0 : ℝ))
    ⟨0, by simp [hp0]⟩ ⟨1, by simp [hp1]⟩
  have hsut : γ.suture i (p r).1 ∈ G 1 '' C := by
    rw [SuturedManifold.suture, show ((p r).1, (0 : ℝ)) = p r from Prod.ext rfl hr.symm, hp r]
    exact (ψ r).2
  exact ⟨(p r).1, hsut, fun w hw => (hbot w (hseg w hw)).trans (hbot _ (hseg _ hsut)).symm⟩

/-- Without tori, a good decomposing surface can be replaced by one with vertical arcs in every
collar, without changing the decomposition and the outer `Spin^c` structures. -/
theorem exists_hasVerticalArcs (hT : γ.tori = ∅) (hS : S.IsGood) (h : S.IsDecomposition γ') :
    ∃ S' : DecomposingSurface γ, S'.IsGood ∧ S'.HasVerticalArcs ∧ S'.IsDecomposition γ' ∧
      ∀ s, S'.IsOuter s ↔ S.IsOuter s := by
  choose g hg hgv using hS.exists_stripMotion_collarCover
  obtain ⟨G, hG, hGg⟩ := γ.exists_collarsMotion hg
  have hvert : ∀ i w, ∀ t ∈ Icc (-3 : ℝ) 3, γ.collar i (w, t) ∈ G 1 '' S.carrier →
      ∀ t' ∈ Icc (-3 : ℝ) 3, γ.collar i (w, t') ∈ G 1 '' S.carrier := by
    intro i w t ht hw t' ht'
    obtain ⟨g', -, hgi⟩ := (hg i).exists_symm
    obtain ⟨z, hz, hze⟩ := γ.exists_collarCover_eq i (w, t)
    have hmem : z ∈ g i 1 '' (γ.collarCover i ⁻¹' S.carrier) := by
      refine ⟨g' 1 z, ?_, (hgi 1 z).2⟩
      obtain ⟨x, hx, hxe⟩ := hw
      show γ.collarCover i (g' 1 z) ∈ S.carrier
      rwa [show γ.collarCover i (g' 1 z) = x from (G 1).injective (by
        show G 1 (γ.collarCover i (g' 1 z)) = G 1 x
        rw [hGg, (hgi 1 z).2, hze, hxe])]
    set z' : ℂ := ⟨z.re, t'⟩
    obtain ⟨y, hy, hye⟩ := hgv i z z' (by rw [hz]; exact abs_le.2 ht) (abs_le.2 ht') rfl hmem
    refine ⟨γ.collarCover i y, hy, ?_⟩
    rw [hGg, hye]
    have h1 := (γ.collar_isEmbedding i).injective hze
    show γ.collar i (Circle.exp z.re, t') = γ.collar i (w, t')
    rw [show Circle.exp z.re = w from congrArg Prod.fst h1]
  have hTube := hS.isDecomposingTube_moved hT hG hg hGg hvert
  have hcar : (S.withTube _ hTube).carrier = G 1 '' S.carrier :=
    (image_image (G 1) S.tube _).symm
  refine ⟨S.withTube _ hTube, ⟨hS.nonempty_boundary, fun x hx => ?_, fun x hx => ?_⟩,
    fun i w t ht hw t' ht' => ?_, h.withTube_moved hG hT hTube fun _ => rfl,
    fun s => S.isOuter_withTube_iff hG hT hTube fun _ => rfl⟩
  · obtain ⟨y, hy, hR⟩ := hS.meets_rPlus x hx
    exact ⟨y, hy, (hG.mem_rPlus_iff 1 _).2 hR⟩
  · obtain ⟨y, hy, hR⟩ := hS.meets_rMinus x hx
    exact ⟨y, hy, (hG.mem_rMinus_iff 1 _).2 hR⟩
  · rw [hcar] at hw ⊢
    exact hvert i w t ht hw t' ht'

end DecomposingSurface

end Sutured
