/-
Discs with connected traces, separated and joined to the open set they came from.
-/
import Canon.Lemmas.DiscEmbedding.Good.JoinUpper
import Canon.Lemmas.DiscEmbedding.Good.TrimmedCaps
import Canon.Lemmas.DiscEmbedding.Proofs.Good.SeparatedDiscs

/-!
# An open set of null loops in which the rims bound

Let `U₁` be a thin open set about the compact `K` whose loops off the body `G` die in `W`, and `U`
one component of `U₁ \ G`, holding what `K` has off `G`.  Discs with rims in that part, with
connected traces in `U`, finitely many meetings with `K` and dual tori in `U \ K`, are separated.
As they miss `G`, they join a neighbourhood of `K` in `U₁` to an open set whose loops off `G` die in
`W`, in which one component holds the discs and what `K` has off `G`.

## Main results

* `DiscEmbedding.DualTori.exists_separatedRoom`: the open set.
-/

open Set Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] [IsManifold J 1 M]
  [T2Space M] [SecondCountableTopology M] [LocallyPathConnectedSpace M] {ι : Type*} [Finite ι]
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (Module.finrank ℝ (ℂ × ℂ)))}
  {o : Manifold.Orientation J M} {D : PlumbedDiscs J M ι} {G W U₁ U K : Set M}

/-- **Separated discs beside a thin set.**  Discs on rims in `K`, whose traces in the component `U`
of the thin set are connected, give discs on the same rims in an open `V` with null loops which
holds a neighbourhood of `K` less `G`, in one component of `V` with all of `K \ G`. -/
theorem DualTori.exists_separatedRoom (hdim : finrank ℝ EM = 4)
    (hD : D.PreservesOrientation ν o) (hG : IsClosed G) (hGs : IsSurfaceCovered J G)
    (hW : IsOpen W) (hWc : IsPathConnected W) (hWi : W ⊆ J.interior M) (hWG : Disjoint W G)
    (hU₁ : IsOpen U₁) (hU₁i : U₁ ⊆ J.interior M) (hU₁W : U₁ \ G ⊆ W)
    (hloops : ∀ γ : C(Circle, ↥W), (∀ z, (γ z : M) ∈ U₁) → γ.Nullhomotopic)
    (hU : IsOpen U) (hUc : IsPathConnected U) (hUU₁ : U ⊆ U₁ \ G)
    (hrest : IsOpen ((U₁ \ G) \ U)) (hK : IsCompact K) (hKs : IsSurfaceCovered J K)
    (hKU₁ : K ⊆ U₁) (hKU : K \ G ⊆ U)
    (hpieces : ∃ (m : ℕ) (C : Fin m → Set M), (∀ k, IsPreconnected (C k)) ∧ K \ G = ⋃ k, C k)
    (hrim : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ K \ G)
    (hball : ∀ i x, ‖x‖ < 1 → D.toFun i (x, 0) ∈ W)
    (htrace : ∀ i, IsPreconnected {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ U})
    (hfin : ∀ i, {x : ℂ | ‖x‖ < 1 ∧ D.toFun i (x, 0) ∈ K}.Finite)
    (hpairs : ∀ pq ∈ D.pairs, D.toFun pq.1.1 (pq.1.2, 0) ∉ K)
    (DT : DualTori J (U \ K)ᶜ D) :
    ∃ (N V : Set M) (k₀ : M) (D' : PlumbedDiscs J M ι), IsOpen N ∧ K ⊆ N ∧ N ⊆ J.interior M ∧
      IsOpen V ∧ V ⊆ W ∧ N \ G ⊆ V ∧ k₀ ∈ V ∧ K \ G ⊆ pathComponentIn V k₀ ∧
      D'.support ⊆ pathComponentIn V k₀ ∧
      (∀ i x, ‖x‖ = 1 → D'.toFun i (x, 0) = D.toFun i (x, 0)) ∧
      ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ V) → c.Homotopic (Path.refl x) := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (I := J)
  have hUW : U ⊆ W := hUU₁.trans hU₁W
  have hdie : ∀ {A : Set M}, A ⊆ U₁ → ∀ (x : ↥W) (c : Path x x), (∀ t, (c t : M) ∈ A) →
      c.Homotopic (Path.refl x) := fun {A} hA x c hc => by
    obtain ⟨γ, hγ⟩ := FundamentalGroup.exists_circleMap c
    obtain rfl : γ 1 = x := by simpa using hγ 0
    rw [← show FundamentalGroup.circleLoop γ = c from Path.ext (funext hγ)]
    refine (FundamentalGroup.circleLoop_homotopic_refl_iff γ).2 (hloops γ fun z => ?_)
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    rw [hγ t]
    exact hA (hc t)
  have hUnull : ∀ (p : ↥U) (c : Path p p),
      (c.map (continuous_inclusion hUW)).Homotopic (Path.refl _) := fun p c =>
    hdie (hUU₁.trans sdiff_subset) _ _ fun t => (c t).2
  obtain ⟨S, _, hSo, hSm, hST⟩ := hKs.exists_family
  have hUK : IsPathConnected (U \ K) := isPathConnected_diff_surfaces (by omega) hSo hSm
    hK.isClosed hST hU (fun x hx => hWi (hUW hx)) hUc
  have hrim' : ∀ i x, ‖x‖ = 1 → D.toFun i (x, 0) ∈ K ∩ W := fun i x hx =>
    ⟨(hrim i x hx).1, hUW (hKU (hrim i x hx))⟩
  obtain ⟨D', hrimD', hballD', hself, htie⟩ := DT.exists_separated hdim hD hK.isClosed hU hW hUW
    hWi hUnull hUK (fun i x hx => ⟨(hrim' i x hx).1, hKU (hrim i x hx)⟩) hball htrace hfin
    (fun i x hx h => hKU ⟨h, disjoint_left.1 hWG (hball i x hx)⟩) hpairs
  have hrimK : ∀ i, D'.rim i ⊆ K ∩ W := fun i => by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hx
    show D'.toFun i (x, 0) ∈ K ∩ W
    rw [hrimD' i x hx]
    exact hrim' i x hx
  obtain ⟨N₁, V₁, hV₁W, hN₁, hV₁, hKN₁, hNV₁, hDV₁, hn₁⟩ := D'.exists_separated_nbhd hW hU hUc
    hUW hUnull hK (fun y hy => hKU ⟨hy.1, disjoint_left.1 hWG hy.2⟩) hrimK
    (fun i x hx => hballD' i x (mem_ball_zero_iff.1 hx)) hself htie
  -- the discs are apart from the body
  have hDW : D'.support ⊆ W := hDV₁.trans hV₁W
  have hDc : IsCompact D'.support := isCompact_iUnion fun i =>
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn ((D'.contMDiffOn i).continuousOn.comp
      (by fun_prop) fun x hx =>
        ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D'.radius_pos⟩)
  obtain ⟨Ω, Γ, hΩ, hΓ, hDΩ, hGΓ, hΩΓ⟩ :=
    SeparatedNhds.of_isCompact_isClosed hDc hG (hWG.mono_left hDW)
  set O₁ := N₁ ∩ U ∪ V₁ ∩ Ω
  set O₂ := N₁ ∩ Γ ∩ ((U₁ \ G) \ U)
  set M₂ := N₁ ∩ U₁ ∩ Γ ∪ O₁
  have hO₁ : IsOpen O₁ := (hN₁.inter hU).union (hV₁.inter hΩ)
  have hM₂ : IsOpen M₂ := ((hN₁.inter hU₁).inter hΓ).union hO₁
  have hO₁W : O₁ ⊆ W := union_subset (inter_subset_right.trans hUW) (inter_subset_left.trans hV₁W)
  have hM₂i : M₂ ⊆ J.interior M :=
    union_subset (fun y hy => hU₁i hy.1.2) (hO₁W.trans hWi)
  have hsplit : ∀ y ∈ M₂, y ∉ G → y ∈ O₁ ∪ O₂ := by
    rintro y (⟨⟨h1, h2⟩, h3⟩ | hy) hyG
    · by_cases hyU : y ∈ U
      · exact Or.inl (Or.inl ⟨h1, hyU⟩)
      · exact Or.inr ⟨⟨h1, h3⟩, ⟨h2, hyG⟩, hyU⟩
    · exact Or.inl hy
  have hKM₂ : K ⊆ M₂ := fun y hy => by
    by_cases hyG : y ∈ G
    · exact Or.inl ⟨⟨hKN₁ hy, hKU₁ hy⟩, hGΓ hyG⟩
    · exact Or.inr (Or.inl ⟨hKN₁ hy, hKU ⟨hy, hyG⟩⟩)
  have hloops₂ : ∀ γ : C(Circle, ↥W), (∀ z, (γ z : M) ∈ M₂) → γ.Nullhomotopic := fun γ hγ => by
    rw [← FundamentalGroup.circleLoop_homotopic_refl_iff]
    set c := FundamentalGroup.circleLoop γ
    have hpre : IsPreconnected (range fun t => (c t : M)) :=
      isPreconnected_range (continuous_subtype_val.comp c.continuous)
    have hsub : (range fun t => (c t : M)) ⊆ O₁ ∪ O₂ := range_subset_iff.2 fun t =>
      hsplit _ (hγ _) (disjoint_left.1 hWG (c t).2)
    have hdisj : Disjoint O₁ O₂ := disjoint_left.2 fun y hy hy₂ => hy.elim
      (fun h => hy₂.2.2 h.2) fun h => disjoint_left.1 hΩΓ h.2 hy₂.1.2
    have hO₂ : IsOpen O₂ := (hN₁.inter hΓ).inter hrest
    by_cases hone : ((range fun t => (c t : M)) ∩ O₁).Nonempty
    · have hin := hpre.subset_left_of_subset_union hO₁ hO₂ hdisj hsub hone
      have hV : ∀ t, (c t : M) ∈ V₁ := fun t => (hin (mem_range_self t)).elim
        (fun h => hNV₁ h) fun h => h.1
      let c' : Path (⟨γ 1, by simpa using hV 0⟩ : ↥V₁) ⟨γ 1, by simpa using hV 0⟩ :=
        { toFun := fun t => ⟨c t, hV t⟩
          continuous_toFun := by fun_prop
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by simp) }
      exact hn₁ _ c'
    · refine hdie (subset_rfl (a := U₁)) _ c fun t => ?_
      rcases hsub (mem_range_self t) with h | h
      · exact absurd ⟨_, mem_range_self t, h⟩ hone
      · exact h.2.1.1
  have hDM₂ : D'.support ⊆ M₂ := fun y hy => Or.inr (Or.inr ⟨hDV₁ hy, hDΩ hy⟩)
  obtain ⟨m, C, hCpre, hCeq⟩ := hpieces
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨N, V, k₀, hN, hKN, hNM, hV, hVW, hNV, hk₀, hTV, hn⟩ :=
    exists_isOpen_join_diff hdim hW hWc hWi hWG hG hGs hM₂ hM₂i
      (fun y hy => (hsplit y hy.1 hy.2).elim (fun h => hO₁W h) fun h => hU₁W h.2.1) hloops₂
      (hK.union hDc) (hKs.union D'.isSurfaceCovered_support) (union_subset hKM₂ hDM₂)
      ⟨m + r, Fin.append C fun k => D'.disc (e.symm k), fun k => by
        refine k.addCases (fun a => ?_) fun a => ?_
        · simpa using hCpre a
        · rw [Fin.append_right]
          exact (convex_closedBall (0 : ℂ) 1).isPreconnected.image _
            ((D'.contMDiffOn (e.symm a)).continuousOn.comp (by fun_prop) fun x hx =>
              ⟨closedBall_subset_ball one_lt_two hx, mem_ball_self D'.radius_pos⟩), by
        rw [union_sdiff_distrib, hCeq, (hWG.mono_left hDW).sdiff_eq_left]
        ext y
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (⟨a, ha⟩ | hy)
          · exact ⟨Fin.castAdd r a, by simpa using ha⟩
          · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
            exact ⟨Fin.natAdd m (e i), by simpa using hi⟩
        · rintro ⟨k, hk⟩
          induction k using Fin.addCases with
          | left a => exact Or.inl ⟨a, by simpa using hk⟩
          | right a => exact Or.inr (mem_iUnion.2 ⟨_, by simpa using hk⟩)⟩
  exact ⟨N, V, k₀, D', hN, subset_union_left.trans hKN, hNM.trans hM₂i, hV, hVW, hNV, hk₀,
    (sdiff_subset_sdiff_left subset_union_left).trans hTV,
    fun y hy => hTV ⟨Or.inr hy, disjoint_left.1 hWG (hDW hy)⟩, hrimD', hn⟩

end DiscEmbedding

end
