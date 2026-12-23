/-
The two closed surfaces parallel to the frontiers of both pieces, with their labels.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Between
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Pushed

/-!
# Both pushed surfaces

A copy of the pushed surface of each piece, moved a little into that piece, leaves between the two
copies a neighbourhood of the torus with the surface.  Made smooth together, the copies carry the
cosets of the groups of the two spines and the region between them those of the group that both
generate.

## Main results

* `CyclicSurgery.Split.exists_pushedPair_labelled`
-/

open Set Metric Topology Real
open scoped Manifold ContDiff unitInterval NNReal
open CyclicSurgery.Compress

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type*} [TopologicalSpace M] (S : Split M)

/-- The exchanged split has the same low part of the collar. -/
theorem swap_collar_low : S.swap.collar '' {p | p.2 ≤ 1} = S.collar '' {p | p.2 ≤ 1} := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨⟨u, θ⟩, r⟩, hr, rfl⟩
    exact ⟨((u, θ * Circle.exp (π / S.num)), r), hr, rfl⟩
  · rintro _ ⟨⟨⟨u, θ⟩, r⟩, hr, rfl⟩
    refine ⟨((u, θ * (Circle.exp (π / S.num))⁻¹), r), hr, ?_⟩
    show S.collar ((u, θ * (Circle.exp (π / S.num))⁻¹ * Circle.exp (π / S.num)), r) = _
    rw [inv_mul_cancel_right]

/-- The flat charts of the exchanged split. -/
theorem swap_flat
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0)) :
    ∀ n ∈ S.swap.surface, n ∉ range S.swap.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source,
          (y ∈ S.swap.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.swap.pieceTwo ↔ (Φ y).2 ≤ 0) := by
  intro n hn hnc
  obtain ⟨Φ, hn', hΦ⟩ := hflat n (S.swap_surface ▸ hn) fun ⟨⟨⟨u, θ⟩, r⟩, hq⟩ => hnc
    ⟨((u, θ * (Circle.exp (π / S.num))⁻¹), r), by
      show S.collar ((u, θ * (Circle.exp (π / S.num))⁻¹ * Circle.exp (π / S.num)), r) = n
      rw [inv_mul_cancel_right, hq]⟩
  refine ⟨Φ.transHomeomorph ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ)), hn',
    fun y hy => ?_⟩
  show (y ∈ S.pieceTwo ↔ 0 ≤ -(Φ y).2) ∧ (y ∈ S.pieceOne ↔ -(Φ y).2 ≤ 0)
  rw [neg_nonneg, neg_nonpos]
  exact ⟨(hΦ y hy).2, (hΦ y hy).1⟩

variable {x₀ : M} (hx : x₀ ∈ S.surface)

/-- The labels of the common outer part of both sides by the cosets of the group that both spines
generate. -/
theorem exists_common_labelling [T2Space M] (hsurf : IsPathConnected S.surface)
    (hxt : x₀ ∈ range S.torus) :
    ∃ L : Canon.Labelling (fun (g : FundamentalGroup M x₀) (v : FundamentalGroup M x₀ ⧸
        (loopsIn (A := S.tubesOne) (.inl hx) ⊔
          loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hx)))) => g • v)
        (S.pushedAllTwo ∩ S.swap.pushedAllTwo),
      ∀ hm, L.toFun x₀ hm (.refl x₀) = (1 : FundamentalGroup M x₀) := by
  have hY := S.isPathConnected_tubesOne hsurf
  have hY' := S.swap.isPathConnected_tubesOne (S.swap_surface.symm ▸ hsurf)
  have hsubA : S.surface ⊆ S.swap.tubesOne := fun y hy => .inl (S.swap_surface.ge hy)
  have hA2 : S.swap.tubesOne ⊆ S.pieceTwo := S.swap.tubesOne_subset_pieceOne
  have hroute : ∀ y ∈ S.swap.tubesOne ∪ S.tubesOne, ∃ γ : Path x₀ y,
      (y ∈ S.swap.tubesOne → ∀ t, γ t ∈ S.swap.tubesOne) ∧
        (y ∈ S.tubesOne → ∀ t, γ t ∈ S.tubesOne) := by
    intro y hy
    by_cases hs : y ∈ S.surface
    · obtain ⟨γ, hγ⟩ := hsurf.joinedIn x₀ hx y hs
      exact ⟨γ, fun _ t => hsubA (hγ t), fun _ t => .inl (hγ t)⟩
    rcases hy with hy | hy
    · obtain ⟨γ, hγ⟩ := hY'.joinedIn x₀ (hsubA hx) y hy
      exact ⟨γ, fun _ => hγ, fun hB => absurd ⟨S.tubesOne_subset_pieceOne hB, hA2 hy⟩ hs⟩
    · obtain ⟨γ, hγ⟩ := hY.joinedIn x₀ (.inl hx) y hy
      exact ⟨γ, fun hA => absurd ⟨S.tubesOne_subset_pieceOne hy, hA2 hA⟩ hs, fun _ => hγ⟩
  have hmem : ∀ m : ℤ, Even m → ∀ u, ∀ t ∈ Icc (m : ℝ) (m + 1),
      S.torus (u, S.rimAngle t) ∈ S.swap.tubesOne := fun m hm u t ht => by
    rw [swap_tubesOne]
    exact .inr ⟨(S.torus_mem_piece_of_mem_Icc m ht).1 hm, mem_range_self _⟩
  obtain ⟨L, hL⟩ := S.exists_spineLabelling (A := S.swap.tubesOne) (B := S.tubesOne)
    (hsubA hx) (.inl hx)
    (K := loopsIn (A := S.tubesOne) (.inl hx) ⊔
      loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hx)))
    le_sup_right le_sup_left hroute
    (fun y hy => hy.1.elim (fun h => hsubA h) fun h => absurd h.2 hy.2)
    (fun q r s hq hr _ => by
      rw [swap_tubesOne] at hq
      rcases hq with hq | ⟨-, q', hq'⟩
      · exact hsubA ⟨(S.collar_mem_pieceOne _).2 ((S.collar_mem_pieceOne _).1 hq.1 :),
          (S.collar_mem_pieceTwo _).2 ((S.collar_mem_pieceTwo _).1 hq.2 :)⟩
      · exact (hr (congrArg Prod.snd (S.isOpenEmbedding_collar.injective hq')).symm).elim)
    fun m => (Int.even_or_odd m).imp (hmem m) fun hm u t ht =>
      .inr ⟨(S.torus_mem_piece_of_mem_Icc m ht).2 hm, mem_range_self _⟩
  obtain ⟨f, F, hfix, h1, h2, hlow⟩ := S.exists_squash
  refine ⟨pullbackLabelling L (F.comp (.refl ⟨Subtype.val, continuous_subtype_val⟩)) fun z => ?_,
    fun hm => (pullbackLabelling_refl _ _ _ hm (.inl (hsubA hx)) fun s => hfix s _ hxt).trans hL⟩
  have hlow' : (z : M) ∈ S.collar '' {p | p.2 ≤ 1} → f z ∈ S.swap.tubesOne ∪ S.tubesOne := fun h =>
    (S.union_eq_univ ▸ mem_univ (f z) : f z ∈ S.pieceOne ∪ S.pieceTwo).elim
      (fun ha => .inr (.inr ⟨ha, hlow h⟩)) fun hb => .inl (by
        rw [swap_tubesOne]
        exact .inr ⟨hb, hlow h⟩)
  rcases z.2.1 with h | h
  swap
  · exact hlow' h
  rcases z.2.2 with h' | h'
  · exact .inr (.inl ⟨h1 h', h2 h⟩)
  · exact hlow' (S.swap_collar_low.le h')

/-- **The labelled pair.**  Copies of both pushed surfaces, made smooth together, are labelled by
the cosets of the groups of their spines; their complement by the cosets of the group that the
spines generate, between them, and a point, beyond them.  The base point on the torus has the
trivial coset. -/
theorem exists_pushedPair_labelled {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (S : Split M)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (hsurf : IsPathConnected S.surface) {x₀ : M} (hx : x₀ ∈ S.surface)
    (hxt : x₀ ∈ range S.torus) (hxb : x₀ ∈ (𝓡∂ 3).boundary M) :
    ∃ T : Set M, Canon.IsSmoothTwoSidedSurface T ∧ T ∩ Canon.manifoldBoundary 3 M = ∅ ∧
      ∃ (hx' : x₀ ∈ Tᶜ)
        (Lc : Canon.Labelling (fun (g : FundamentalGroup M x₀)
          (v : (FundamentalGroup M x₀ ⧸ (loopsIn (A := S.tubesOne) (.inl hx) ⊔
            loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hx)))) ⊕ Unit) =>
              Sum.map (g • ·) id v) Tᶜ)
        (_ : Canon.Labelling (fun (g : FundamentalGroup M x₀)
          (v : (FundamentalGroup M x₀ ⧸ loopsIn (A := S.tubesOne) (.inl hx)) ⊕
            (FundamentalGroup M x₀ ⧸
              loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hx)))) =>
              Sum.map (g • ·) (g • ·) v) T),
        Lc.toFun x₀ hx' (.refl x₀) = Sum.inl (QuotientGroup.mk 1) := by
  obtain ⟨Lp⟩ := S.exists_pushedAll_labelling hx hsurf
  obtain ⟨Lm⟩ := S.swap.exists_pushedAll_labelling (S.swap_surface.ge hx)
    (S.swap_surface.symm ▸ hsurf)
  obtain ⟨L₀, hL₀⟩ := S.exists_common_labelling hx hsurf hxt
  obtain ⟨C₁, C₂, Tp, Tm, hC, hC₁, hC₂, hcov, hlev, hTp, hTm, hd, hK, g, F, hg, hfix, hgp, hgm⟩ :=
    (S.hasLevelCharts_pushedAll hflat).exists_between S.isClosed_pushedAllOne
      S.isClosed_pushedAllTwo S.pushedAllOne_union_pushedAllTwo
      (S.swap.hasLevelCharts_pushedAll (S.swap_flat hflat)) S.swap.isClosed_pushedAllOne
      S.swap.isClosed_pushedAllTwo S.swap.pushedAllOne_union_pushedAllTwo
      (fun y hy h => hy (.inl h.1)) (fun y hy h => hy (.inl h.1))
  have hsub : ∀ {A : Set M}, A ⊆ Tp ∪ Tm → A ⊆ C₂ := fun h y hy => (hlev.ge (h hy)).2
  let ip : C(Tp, C₂) := ⟨Set.inclusion (hsub subset_union_left), continuous_inclusion _⟩
  let im : C(Tm, C₂) := ⟨Set.inclusion (hsub subset_union_right), continuous_inclusion _⟩
  let actS := fun (g : FundamentalGroup M x₀)
    (v : (FundamentalGroup M x₀ ⧸ loopsIn (A := S.tubesOne) (.inl hx)) ⊕
      (FundamentalGroup M x₀ ⧸ loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hx)))) =>
        Sum.map (g • ·) (g • ·) v
  let L₁ : Canon.Labelling actS Tp :=
    mapLabelling (pullbackLabelling Lp (F.comp (.refl ip)) fun z => hgp (ip z) z.2) Sum.inl
      fun _ _ => rfl
  let L₂ : Canon.Labelling actS Tm :=
    mapLabelling (pullbackLabelling Lm (F.comp (.refl im)) fun z => hgm (im z) z.2) Sum.inr
      fun _ _ => rfl
  let act := fun (g : FundamentalGroup M x₀) (v : (FundamentalGroup M x₀ ⧸
    (loopsIn (A := S.tubesOne) (.inl hx) ⊔
      loopsIn (A := S.swap.tubesOne) (.inl (S.swap_surface.ge hx)))) ⊕ Unit) =>
        Sum.map (g • ·) id v
  let Lout : Canon.Labelling act C₁ᶜ :=
    mapLabelling ((pullbackLabelling L₀ F hg).restrict
      fun y hy => (hcov.ge (mem_univ y)).resolve_left hy) Sum.inl fun _ _ => rfl
  let Lin : Canon.Labelling act C₂ᶜ :=
    { toFun := fun _ _ _ => Sum.inr ()
      map_loop := fun _ _ _ _ => rfl
      map_path := fun _ _ _ _ _ _ _ => rfl }
  let Lc : Canon.Labelling act (C₁ ∩ C₂)ᶜ :=
    (Lout.union Lin hC₁.isOpen_compl hC₂.isOpen_compl
      fun y hy₁ hy₂ => absurd (hcov.ge (mem_univ y)) (not_or.2 ⟨hy₁, hy₂⟩)).restrict
      (compl_inter _ _).subset
  obtain ⟨T, hT, hoff, hx', Lc', Ls', hLc'⟩ := hC.exists_smooth_labelled hC₁ hC₂ hcov hxb Lc
    ((closedUnionLabelling L₁ L₂ hTp hTm hd).restrict hlev.le)
  refine ⟨T, hT, hoff, hx', Lc', Ls', hLc'.trans ?_⟩
  have hlow : x₀ ∈ S.collar '' {p | p.2 ≤ 1} := by
    obtain ⟨q, rfl⟩ := hxt
    exact ⟨(q, 0), show (0 : ℝ≥0) ≤ 1 from zero_le, rfl⟩
  have hxK : x₀ ∈ S.pushedAllTwo ∩ S.swap.pushedAllTwo :=
    ⟨.inr hlow, .inr (S.swap_collar_low.ge hlow)⟩
  refine (dif_pos (hK hxK)).trans ?_
  exact congrArg Sum.inl ((pullbackLabelling_refl _ F hg _ hxK
    fun s => hfix _ hxK s).trans (hL₀ _))

end CyclicSurgery.Split

end
