/-
Labels for one sheet of a curve over a small open set of the target.
-/
import Canon.Lemmas.BareCurves.Exact.NearLevel
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.LabelOrders
import Canon.Lemmas.BareCurves.NearMaps
import Canon.Lemmas.BareCurves.NearValues
import Canon.Lemmas.BareCurves.SheetLabels

/-!
# Labels for one sheet

Where a map is immersed one of its sheets over a small open set of the target, the window, is
embedded.  There are labels for the sheets of all bare maps such that one label is the indicator of
this sheet over the window, and the labels of the maps nearby are `0` or `1` there.

## Main results

* `BareCurves.exists_mem_nhds_injOn`: immersed points.
* `BareCurves.exists_window`: a window for one sheet.
* `BareCurves.IsTamedFamily.exists_sheetLabels`: labels for sheets, with one parameter at most.
* `BareCurves.IsTamedFamily.exists_sheetWindow`: labels for one sheet over a window.
-/

open Filter Function Manifold Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Windows

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [LocallyConnectedSpace S] {X : Type*}
  [TopologicalSpace X] [T2Space X] {f : S → X} (hf : Continuous f) {q : S}

include hf

/-- Over a small open set the points of `F`, an embedded part of `S`, are one component. -/
private theorem exists_forall_mem_iff {F A : Set S} (hF : IsClosed F) (hA : IsOpen A) (hAF : A ⊆ F)
    (hq : q ∈ A) (hi : InjOn f F) {N : Set X} (hN : IsOpen N) (hqN : f q ∈ N) :
    ∃ W ⊆ N, IsOpen W ∧ f q ∈ W ∧
      ∀ p, f p ∈ W → (p ∈ connectedComponentIn (f ⁻¹' W) q ↔ p ∈ F) := by
  let B := connectedComponentIn (A ∩ f ⁻¹' N) q
  have hB : IsOpen B := (hA.inter (hN.preimage hf)).connectedComponentIn
  have hBA : B ⊆ A ∩ f ⁻¹' N := connectedComponentIn_subset _ _
  have hqB : q ∈ B := mem_connectedComponentIn ⟨hq, hqN⟩
  have hne {p} (hp : p ∈ B) : f p ∉ f '' (F \ B) := by
    rintro ⟨p', hp', h⟩
    exact hp'.2 (hi hp'.1 (hAF (hBA hp).1) h ▸ hp)
  let W := N ∩ (f '' (F \ B))ᶜ
  have hFB {p} (hp : p ∈ F) (hpW : f p ∈ W) : p ∈ B :=
    by_contra fun h => absurd (mem_image_of_mem f (show p ∈ F \ B from ⟨hp, h⟩)) hpW.2
  have hWp {p} (hp : p ∈ connectedComponentIn (f ⁻¹' W) q) : f p ∈ W :=
    connectedComponentIn_subset (f ⁻¹' W) q hp
  refine ⟨W, inter_subset_left, hN.inter ((hF.sdiff hB).isCompact.image hf).isClosed.isOpen_compl,
    ⟨hqN, hne hqB⟩, fun p hpW => ⟨fun hp => ?_, fun hp => ?_⟩⟩
  · refine hAF (hBA (IsPreconnected.subset_left_of_subset_union hB hF.isOpen_compl
      (disjoint_compl_right.mono_left fun p hp => hAF (hBA hp).1) (fun p hp => ?_)
        ⟨q, mem_connectedComponentIn (F := f ⁻¹' W) ⟨hqN, hne hqB⟩, hqB⟩
          isPreconnected_connectedComponentIn hp)).1
    by_cases h : p ∈ F
    · exact .inl (hFB h (hWp hp))
    · exact .inr h
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (F := f ⁻¹' W) hqB
      (fun p hp => ⟨(hBA hp).2, hne hp⟩) (hFB hp hpW)

/-- **A window for one sheet** of a map that is injective near a point. -/
theorem exists_window [T2Space S] {U : Set S} (hU : U ∈ 𝓝 q) (hi : InjOn f U) {N : Set X}
    (hN : N ∈ 𝓝 (f q)) : ∃ W ⊆ N, IsOpen W ∧ f q ∈ W ∧
      InjOn f (connectedComponentIn (f ⁻¹' W) q) := by
  obtain ⟨F, hF, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset hU
  obtain ⟨W, hWN, hW, hqW, h⟩ := exists_forall_mem_iff hf hFc isOpen_interior interior_subset
    (mem_interior_iff_mem_nhds.2 hF) (hi.mono hFU) isOpen_interior (mem_interior_iff_mem_nhds.2 hN)
  exact ⟨W, hWN.trans interior_subset, hW, hqW, (hi.mono hFU).mono fun p hp =>
    (h p (connectedComponentIn_subset (f ⁻¹' W) q hp)).1 hp⟩

end Windows

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **Immersed points**: near them the map is injective. -/
theorem exists_mem_nhds_injOn {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] {u : S → X}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p : S} (hp : Injective (curveDeriv (E := E) u p)) :
    ∃ U ∈ 𝓝 p, InjOn u U := by
  have h1 := (tendsC1_of_contMDiff (I'' := 𝓘(ℝ, ℝ)) (K := univ) (w := fun _ : ℝ => u)
    ((hu.of_le (by simp)).comp contMDiff_snd) 0).eventually_eq_of_eq
      (fun _ => hu.mdifferentiable (by simp)) (hu.mdifferentiable (by simp)) (mem_univ p) hp
  have h2 : ∀ᶠ q in 𝓝 (p, p), u q.1 = u q.2 → q.1 = q.2 :=
    (Filter.eventually_prod_iff.1 h1).elim fun _ h => by
      obtain ⟨h3, pb, h4, h5⟩ := h
      exact h4.mono fun q hq => h5 h3.self_of_nhds hq
  rw [nhds_prod_eq] at h2
  obtain ⟨U, hU, h⟩ := mem_prod_self_iff.1 h2
  exact ⟨U, hU, fun a ha b hb hab => h (mk_mem_prod ha hb) hab⟩

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  (h : IsTamedFamily w σ J J₀ i) {t : T} {u : BareMap (range i)}
  (hu : IsNearlyHolomorphic (σ t) (J t) u)

include h hu

/-- **Labels for sheets.** Let `u` be a nearly holomorphic map whose fibre over `x₀` is totally
disconnected.  There are labels such that over a neighbourhood `N` of `x₀` those of the maps near
`u` are `0` or `1`, and one is `1`.  The sheets of `u` are as small as we wish. -/
theorem IsTamedFamily.exists_sheetLabels {x₀ : X} (hx₀ : x₀ ∉ range i)
    (hfib : IsTotallyDisconnected (u.toFun ⁻¹' {x₀})) {Q : Set (u.carrier × u.carrier)}
    (hQ : IsOpen Q) (hQ' : ∀ p, (p, p) ∈ Q) :
    ∃ N ∈ 𝓝 x₀, ∃ (n : ℕ) (D : Labels σ J (range i) n ℝ),
      (∀ t v k p, D.label t v k p ∈ Icc (0 : ℝ) 1) ∧
      (∀ k p q, D.label t u k p ≠ 0 → D.label t u k q ≠ 0 → (p, q) ∈ Q) ∧
      ∀ᶠ q in nearLevel σ J t u, ∀ p, q.2.toFun p ∈ N →
        ∃ k, (fun k' => D.label q.1 q.2 k' p) = Pi.single k 1 := by
  obtain ⟨τ, hτ⟩ := (finrank_le_iff_exists_linearMap (R := ℝ) (M := T) (M' := ℝ)).1
    (by simpa using h.finrank_le_one)
  obtain ⟨π, hπ⟩ := τ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hτ)
  have hπτ (t) : π (τ t) = t := LinearMap.congr_fun hπ t
  have hc : Continuous π := π.continuous_of_finiteDimensional
  have hc' : Continuous τ := τ.continuous_of_finiteDimensional
  have hne : (nearly (σ (π (τ t))) (J (π (τ t))) u ∅).NeBot := by
    rw [hπτ]
    exact NeBot.mono (pure_neBot (a := ⟨u, id⟩)) (le_inf (BareMap.pure_le_exactApproach
      (e := .refl _ _ _) BorderedRiemannSurface.isBiholomorphism_refl rfl ∅) (by simpa using hu))
  obtain ⟨N, hN, n, D, G, hD, hG, hDQ, hDG⟩ := BareCurves.exists_sheetLabels
    (σ := fun s => σ (π s)) (J := fun s => J (π s)) h.isSmoothEmbedding
    (fun s => IsSmoothFamily.comp (h.isSmoothFamily (π s)) univ_mem
      π.toContinuousLinearMap.contDiff.contDiffOn) (fun s => h.isTamed _)
    (fun s K hK ε hε => (hc.tendsto s).eventually (h.isContinuousFamily _ K hK ε hε))
    (fun s => h.isLagrangianEmbedding _) h.isClosed_range hne hx₀ hfib hQ hQ'
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Labels σ J (range i) n ℝ, ∀ t, D₁.label t = D.label (τ t) := by
    have h1 := D.exists_comap hc'
    rwa [show (fun t => σ (π (τ t))) = σ from funext fun t => congrArg σ (hπτ t),
      show (fun t => J (π (τ t))) = J from funext fun t => congrArg J (hπτ t)] at h1
  simp only [← hD₁] at hD hDQ
  refine ⟨N, hN, n, D₁, fun t v k p => by rw [hD₁]; exact hD _ _ _ _, hDQ,
    eventually_nearLevel_iff.2 ⟨{q | (τ q.1, q.2) ∈ G}, fun q hq P => ?_, hG, fun q hq p hp => by
      rw [hD₁]
      exact (hDG _ hq).1 p hp⟩⟩
  obtain ⟨O, hO, hPO, δ, hδ, h1⟩ := (hDG _ hq).2 P
  simp only [hπτ] at h1
  have hJ : IsAlmostComplexStructure (J q.1) := (h.isSmoothFamily q.1).isAlmostComplexStructure
  have hw := h.isSmoothEmbedding.isEmbedding.continuous
  have h2 : IsOpen {x : q.2.carrier × X | ‖w x.2 - w (q.2.toFun x.1)‖ < δ} :=
    isOpen_lt ((hw.comp continuous_snd).sub
      (hw.comp (q.2.continuous_toFun.comp continuous_fst))).norm continuous_const
  filter_upwards [((hc'.tendsto q.1).prodMap tendsto_id).eventually h1,
    (eventually_nearly_exists_diffeomorph h.isSmoothEmbedding hJ (h.isTamed q.1)
      (h.isLagrangianEmbedding q.1) h.isClosed_range q.2 P hO hPO
      (eventually_forall_mem_of_isHomeomorph q.2 P h2 fun p => by simpa using hδ)).prod_inr _]
    with q' h3 h4 hχ
  obtain ⟨θ, hθ, hθU⟩ := h4 hχ
  exact (h3 θ.toHomeomorph (fun p hp => hθ hp) fun p =>
    (hθU θ.toHomeomorph.isHomeomorph p).le).1

/-- **A window with labels for one sheet** of a nearly holomorphic map, near a point where it is
immersed. -/
theorem IsTamedFamily.exists_sheetWindow {q : u.carrier} (hq : u.toFun q ∉ range i)
    (hq' : Injective (curveDeriv (E := E) u.toFun q))
    (hfib : IsTotallyDisconnected (u.toFun ⁻¹' {u.toFun q})) {N : Set X} (hN : N ∈ 𝓝 (u.toFun q)) :
    ∃ W ⊆ N, IsOpen W ∧ u.toFun q ∈ W ∧ InjOn u.toFun (connectedComponentIn (u.toFun ⁻¹' W) q) ∧
      ∃ (n : ℕ) (D : Labels σ J (range i) n ℝ), (∀ t v k p, D.label t v k p ∈ Icc (0 : ℝ) 1) ∧
        (∃ k, ∀ p, u.toFun p ∈ W →
          D.label t u k p = (connectedComponentIn (u.toFun ⁻¹' W) q).indicator 1 p) ∧
        ∀ᶠ q in nearLevel σ J t u, ∀ k p, q.2.toFun p ∈ W → D.label q.1 q.2 k p = 0 ∨
          D.label q.1 q.2 k p = 1 := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  obtain ⟨U, hU, hi⟩ := exists_mem_nhds_injOn hu.1 hq'
  obtain ⟨F, hF, hFc, hFU⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 hU)
  obtain ⟨N', hN', n, D, hD, hDQ, hDN⟩ := h.exists_sheetLabels hu hq hfib
    (Q := (Fᶜ ×ˢ univ) ∪ (univ ×ˢ interior U))
    ((hFc.isOpen_compl.prod isOpen_univ).union (isOpen_univ.prod isOpen_interior)) fun p => by
      by_cases hp : p ∈ F
      exacts [.inr ⟨trivial, hFU hp⟩, .inl ⟨hp, trivial⟩]
  have key {t' : T} {v : BareMap (range i)} {p : v.carrier}
      (hp : ∃ k, (fun k' => D.label t' v k' p) = Pi.single k 1) (k) :
      D.label t' v k p = 0 ∨ D.label t' v k p = 1 := by
    obtain ⟨k', hk'⟩ := hp
    rw [show D.label t' v k p = _ from congrFun hk' k]
    by_cases hk : k = k'
    · exact .inr (by rw [hk, Pi.single_eq_same])
    · exact .inl (Pi.single_eq_of_ne hk 1)
  have h1 := self_of_nearLevel hDN
  -- the label of the sheet
  obtain ⟨k, hk⟩ := h1 q (mem_of_mem_nhds hN')
  have hkq : D.label t u k q = 1 := (congrFun hk k).trans (Pi.single_eq_same k 1)
  have hf := (D.contMDiff t u k).continuous
  have hsub : {p | 1 / 2 ≤ D.label t u k p} ⊆ U := fun p hp => by
    have h3 := hDQ k q p (by rw [hkq]; exact one_ne_zero) fun h => by norm_num [h] at hp
    exact interior_subset (h3.resolve_left fun h => h.1 (mem_of_mem_nhds hF)).2
  obtain ⟨W, hWN, hW, hqW, h2⟩ := exists_forall_mem_iff u.continuous_toFun
    (F := {p | 1 / 2 ≤ D.label t u k p}) (A := {p | 1 / 2 < D.label t u k p})
    (isClosed_le continuous_const hf) (isOpen_lt continuous_const hf) (fun p hp =>
      show 1 / 2 ≤ D.label t u k p from le_of_lt hp)
    (show 1 / 2 < D.label t u k q by rw [hkq]; norm_num) (hi.mono hsub)
    (N := interior (N ∩ N')) isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem hN hN'))
  have hWN' {x} (hx : x ∈ W) := interior_subset (hWN hx)
  refine ⟨W, fun x hx => (hWN' hx).1, hW, hqW, hi.mono fun p hp => hsub ((h2 p
    (connectedComponentIn_subset (u.toFun ⁻¹' W) q hp)).1 hp), n, D, hD, ⟨k, fun p hp => ?_⟩,
      hDN.mono fun q hq k p hp => key (hq p (hWN' hp).2) k⟩
  have h3 := h2 p hp
  obtain h4 | h4 := key (h1 p (hWN' hp).2) k
  · rw [h4, indicator_of_notMem]
    rw [h3, mem_ofPred_eq, h4]
    norm_num
  · rw [h4, indicator_of_mem]
    · rfl
    · rw [h3, mem_ofPred_eq, h4]
      norm_num

end BareCurves
