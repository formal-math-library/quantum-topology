import Canon.Lemmas.DiscEmbedding.Grope.PairTube.Band
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Frame
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.SocketMotion

/-!
# A stage model in a thin neighbourhood of a stage

In a frame of a stage a planar map and the crosses of the sockets give an embedding of the handle
less its open children into any neighbourhood of the stage.  The attaching region is carried to
the collar of the rim and those of the children to the sockets, pushed out by the thickness, and
nothing else crosses these levels.  The middle of the model goes onto the planar map and the
crosses, and the middle of the crosses onto the rays of the sockets up to the thickness.

## Main results

* `DiscEmbedding.StageEmbedding.exists_stageMap`: the embedding.
-/

open Set Metric Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace DiscEmbedding.StageEmbedding

open SaddleBlock StageHandle

/-- Homeomorphisms supported in disjoint sets act together. -/
theorem exists_homeomorph_combine {X ι : Type*} [TopologicalSpace X] [Fintype ι] {A : ι → Set X}
    (hA : Pairwise fun i k => Disjoint (A i) (A k)) (f : ι → X ≃ₜ X)
    (hf : ∀ i y, y ∉ A i → f i y = y) :
    ∃ W : X ≃ₜ X, (∀ y, (∀ i, y ∉ A i) → W y = y) ∧ ∀ i, ∀ y ∈ A i, W y = f i y := by
  classical
  have hmem : ∀ i, ∀ y ∈ A i, f i y ∈ A i := fun i y hy => by
    by_contra h
    exact h (by rw [(f i).injective (hf i _ h)]; exact hy)
  have key : ∀ s : Finset ι, ∃ W : X ≃ₜ X, (∀ y, (∀ i ∈ s, y ∉ A i) → W y = y) ∧
      ∀ i ∈ s, ∀ y ∈ A i, W y = f i y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl X, fun y _ => rfl, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨W, hW, hW'⟩ := ih
      refine ⟨W.trans (f i), fun y hy => ?_, fun k hk y hy => ?_⟩
      · show f i (W y) = y
        rw [hW y fun k hk => hy k (Finset.mem_insert_of_mem hk),
          hf i y (hy i (Finset.mem_insert_self i s))]
      · show f i (W y) = _
        rcases Finset.mem_insert.1 hk with rfl | hk
        · rw [hW y fun l hl => disjoint_left.1 (hA fun h : k = l => hi (h ▸ hl)) hy]
        · rw [hW' k hk y hy, hf i _ (disjoint_left.1 (hA fun h : k = i => hi (h ▸ hk))
            (hmem k y hy))]
  obtain ⟨W, hW, hW'⟩ := key Finset.univ
  exact ⟨W, fun y hy => hW y fun i _ => hy i, fun i => hW' i (Finset.mem_univ i)⟩

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {n : ℕ} {D : ℂ × ℂ → M} {e : ℝ} {C : Fin n → Bool → ℂ × ℂ → M} {c : Bool → ℝ}
  {φ : Bool → ℝ → ℝ} {S : Set M} {N : M × ℂ → M} {κ η σ : ℝ}
  {β : Fin n → ℝ × ℝ × ℝ → M} {θ : ℂ → M} {L : Bool → ℝ → ℝ} {μ : ℝ}

/-- Thin images lie in a given neighbourhood of the stage. -/
theorem exists_thinImage [T2Space M] [IsManifold J ∞ M] (hF : IsStageFrame J D e C c φ S N κ)
    {U : Set M}
    (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ δ > 0, (∀ x ∈ S, ∀ v : ℂ, ‖v‖ ≤ δ → ‖v‖ ≤ κ → N (x, v) ∈ U) ∧
      ∀ j ε p, |(p : ℂ × ℂ).1.im| ≤ δ → ‖p.2‖ ≤ δ → C j ε p ∈ U := by
  set K := S ×ˢ closedBall (0 : ℂ) κ
  have hK : IsCompact K := hF.isCompact.prod (isCompact_closedBall _ _)
  have hB : IsCompact (K ∩ N ⁻¹' Uᶜ) := hK.of_isClosed_subset
    (hF.continuousOn.preimage_isClosed_of_isClosed hK.isClosed hU.isClosed_compl) inter_subset_left
  have hN : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ S, ∀ v : ℂ, ‖v‖ ≤ δ → ‖v‖ ≤ κ → N (x, v) ∈ U := by
    rcases (K ∩ N ⁻¹' Uᶜ).eq_empty_or_nonempty with he | hne
    · refine .of_forall fun δ x hx v _ hv => by_contra fun h => ?_
      exact (Set.eq_empty_iff_forall_notMem.1 he) (x, v) ⟨⟨hx, mem_closedBall_zero_iff.2 hv⟩, h⟩
    obtain ⟨⟨x₀, v₀⟩, hm, hmin⟩ := hB.exists_isMinOn hne continuous_snd.norm.continuousOn
    have hpos : 0 < ‖v₀‖ := norm_pos_iff.2 fun h => by
      obtain ⟨⟨hx, -⟩, hU'⟩ := hm
      rw [h, mem_preimage, hF.apply_zero x₀ hx] at hU'
      exact hU' (hSU hx)
    filter_upwards [(eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds]
      with δ hδ x hx v hv hv' using by_contra fun h =>
        absurd (hmin (show (x, v) ∈ K ∩ N ⁻¹' Uᶜ from ⟨⟨hx, mem_closedBall_zero_iff.2 hv'⟩, h⟩))
          (not_le.2 (hv.trans_lt hδ))
  have hC : ∀ j ε, ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ p : ℂ × ℂ, |p.1.im| ≤ δ → ‖p.2‖ ≤ δ → C j ε p ∈ U := by
    intro j ε
    have hc := ((hF.crossing j).isTube ε).contMDiff.continuous
    obtain ⟨η, hη, hsub⟩ := PairTube.exists_band_subset (a := 0) (b := 0) (hU.preimage hc)
      (fun p hp m hm => by
        show C j ε (p.1 + m, p.2) ∈ U
        rw [((hF.crossing j).isTube ε).apply_add hm]
        exact hp)
      (fun z hz => hSU (hF.socket_mem j ε z (by
        rw [le_antisymm hz.2 hz.1, abs_zero]; exact hF.pos.le))) le_rfl
    filter_upwards [(eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds] with δ hδ p h1 h2
    exact hsub ⟨⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, by linarith⟩
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ :=
    ((hN.and (eventually_all.2 fun j => eventually_all.2 (hC j))).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, h1, h2⟩

theorem norm_smul_blendFibre_le (hμ : |μ| = 1) (hη : 0 < η) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1)
    {b : ℂ} (hb : ‖b‖ ≤ 1) :
    ‖η • blendFibre μ l b‖ ≤ 2 * η ∧ |(η • blendFibre μ l b).re| ≤ η := by
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hη.le]
    nlinarith [norm_blendFibre_le hμ hl b]
  · simp [abs_mul, abs_of_pos hη]
    nlinarith [(abs_blendFibre_le hμ hl b).1]

/-- The stage model before the sockets are straightened. -/
theorem exists_glued [T2Space M] (hF : IsStageFrame J D e C c φ S N κ)
    (hβc : ∀ j, ContinuousOn (β j) surface) (hβi : ∀ j, InjOn (β j) surface)
    (hβS : ∀ j, MapsTo (β j) surface S)
    (hβd : ∀ i j, i ≠ j → ∀ p ∈ surface, ∀ q ∈ surface, β i p ≠ β j q)
    (hθ : IsPlanarMap D S κ σ β θ) (hμ : |μ| = 1) (hη : 0 < η) (hηκ : 2 * η ≤ κ) :
    ∃ G : ℂ × ℂ → M, ContinuousOn G (stageRoom n) ∧ InjOn G (stageRoom n) ∧
      (∀ a ∈ planarDisc n, ∀ b, ‖b‖ ≤ 1 →
        G (a, b) = N (θ a, η • blendFibre μ (roundness n a) b)) ∧
      ∀ j, ∀ z ∈ stageDomain, G (stage n j z) = N (β j z.1, η • blendFibre μ 0 z.2) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let f : ℂ × ℂ → (ℂ × ℂ) × M := fun w =>
    (w, N (θ w.1, η • blendFibre μ (roundness n w.1) w.2))
  let g : Fin n → (ℝ × ℝ × ℝ) × ℂ → (ℂ × ℂ) × M := fun j z =>
    (stage n j z, N (β j z.1, η • blendFibre μ 0 z.2))
  have hNdom : ∀ {x : M} {l : ℝ} {b : ℂ}, x ∈ S → l ∈ Icc (0 : ℝ) 1 → ‖b‖ ≤ 1 →
      (x, η • blendFibre μ l b) ∈ S ×ˢ closedBall (0 : ℂ) κ := fun hx hl hb =>
    ⟨hx, mem_closedBall_zero_iff.2 ((norm_smul_blendFibre_le hμ hη hl hb).1.trans hηκ)⟩
  have hblend : Continuous fun q : ℝ × ℂ => η • blendFibre μ q.1 q.2 :=
    (continuous_blendFibre μ).const_smul η
  have hf : ContinuousOn f (planar n) := by
    refine continuousOn_id.prodMk (hF.continuousOn.comp ?_ fun w hw => ?_)
    · rw [planar_eq]
      exact (hθ.continuousOn.comp continuousOn_fst fun w hw => hw.1).prodMk
        (hblend.comp (((continuous_roundness n).comp continuous_fst).prodMk
          continuous_snd)).continuousOn
    · rw [planar_eq] at hw
      exact hNdom (hθ.mapsTo hw.1) (roundness_mem n _) (mem_closedBall_zero_iff.1 hw.2)
  have hg : ∀ j, ContinuousOn (g j) stageDomain := fun j => by
    refine (continuous_stage j).continuousOn.prodMk (hF.continuousOn.comp ?_ fun z hz =>
      hNdom (hβS j hz.1) h01 hz.2.1)
    exact ((hβc j).comp continuousOn_fst fun z hz => hz.1).prodMk
      (hblend.comp (continuous_const.prodMk continuous_snd)).continuousOn
  set R : Set ((ℂ × ℂ) × M) := f '' planar n ∪ ⋃ j, g j '' stageDomain
  have hR : IsCompact R := by
    refine IsCompact.union ?_ (isCompact_iUnion fun j => isCompact_stageDomain.image_of_continuousOn
      (hg j))
    rw [planar_eq] at hf ⊢
    exact ((isCompact_planarDisc n).prod (isCompact_closedBall _ _)).image_of_continuousOn hf
  have hinjN : ∀ {x x' : M} {l l' : ℝ} {b b' : ℂ}, x ∈ S → x' ∈ S → l ∈ Icc (0 : ℝ) 1 →
      l' ∈ Icc (0 : ℝ) 1 → ‖b‖ ≤ 1 → ‖b'‖ ≤ 1 →
      N (x, η • blendFibre μ l b) = N (x', η • blendFibre μ l' b') →
      x = x' ∧ (l = l' → b = b') := fun hx hx' hl hl' hb hb' he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hF.injOn (hNdom hx hl hb) (hNdom hx' hl' hb') he)
    exact ⟨h1, fun hll => blendFibre_injective hμ hl'
      (smul_right_injective ℂ hη.ne' (hll ▸ h2))⟩
  -- the planar part meets a stage in a parallel circle
  have hkey : ∀ w ∈ planar n, ∀ j, ∀ z ∈ stageDomain,
      ((f w).1 = (g j z).1 ↔ (f w).2 = (g j z).2) := by
    intro w hw j z hz
    rw [planar_eq] at hw
    obtain ⟨ha, hb⟩ := hw
    rw [mem_closedBall_zero_iff] at hb
    constructor
    · intro (he : w = stage n j z)
      -- such a point is over the boundary curve
      have hm := mem_closedBall_zero_iff.1 (levels_mem mapsTo_stageCore hz)
      have h1 : ‖(levels stageCore z).1‖ = 1 := by
        refine le_antisymm ((norm_fst_le _).trans hm) (le_of_not_gt fun hlt => ?_)
        exact ha.2 j ⟨_, mem_ball_zero_iff.2 hlt, (congrArg Prod.fst he).symm⟩
      obtain ⟨p, hp, hpe⟩ := bijOn_edgeMap.surjOn (mem_sphere_zero_iff_norm.2 h1)
      obtain ⟨hdom, hst⟩ := stage_edge (n := n) j hp hb
      have hw' : w = stage n j (p, w.2) := by
        rw [hst, hpe]
        exact Prod.ext ((congrArg Prod.fst he).trans rfl) rfl
      have hz' : z = (p, w.2) := injOn_stage j hz hdom (he.symm.trans hw')
      show N (θ w.1, _) = N (β j z.1, _)
      rw [hz']
      have hw1 : w.1 = parallelDisc n j (edgeMap p) := by rw [hw', hst]
      rw [hw1, hθ.seam j p hp,
        roundness_parallelDisc j (mem_sphere_zero_iff_norm.1 (bijOn_edgeMap.mapsTo hp)).le]
    · intro he
      obtain ⟨h1, h2⟩ := hinjN (hθ.mapsTo ha) (hβS j hz.1) (roundness_mem n _) h01 hb hz.2.1 he
      obtain ⟨x, hx, hxa⟩ := hθ.meet j _ ha _ hz.1 h1
      obtain ⟨p, hp, rfl⟩ := bijOn_edgeMap.surjOn hx
      have hzp : z.1 = p := hβi j hz.1 (edge_subset_surface hp) (by
        rw [← h1, ← hxa, hθ.seam j p hp])
      have hb' : w.2 = z.2 := h2 (by
        rw [← hxa, roundness_parallelDisc j (mem_sphere_zero_iff_norm.1 hx).le])
      show w = stage n j z
      rw [show z = (p, w.2) from Prod.ext hzp hb'.symm, (stage_edge (n := n) j hp hb).2]
      exact Prod.ext hxa.symm rfl
  have hall : ∀ x ∈ R, ∀ y ∈ R, (x.1 = y.1 ↔ x.2 = y.2) := by
    rintro _ (⟨w, hw, rfl⟩ | hx) _ (⟨w', hw', rfl⟩ | hy)
    · constructor
      · intro (he : w = w')
        show N _ = N _
        rw [he]
      · intro he
        rw [planar_eq] at hw hw'
        obtain ⟨h1, h2⟩ := hinjN (hθ.mapsTo hw.1) (hθ.mapsTo hw'.1) (roundness_mem n _)
          (roundness_mem n _) (mem_closedBall_zero_iff.1 hw.2) (mem_closedBall_zero_iff.1 hw'.2) he
        have := hθ.injOn hw.1 hw'.1 h1
        exact Prod.ext this (h2 (by rw [this]))
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hy
      exact hkey w hw j z hz
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
      exact ⟨fun h => ((hkey w' hw' j z hz).1 h.symm).symm,
        fun h => ((hkey w' hw' j z hz).2 h.symm).symm⟩
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j', z', hz', rfl⟩ := mem_iUnion.1 hy
      constructor
      · intro (he : stage n j z = stage n j' z')
        have hjj : j = j' := by_contra fun hj => disjoint_left.1 (disjoint_parallelHandle hj)
          ⟨_, levels_mem mapsTo_stageCore hz, rfl⟩
          ⟨_, levels_mem mapsTo_stageCore hz', he.symm⟩
        subst hjj
        show N _ = N _
        rw [injOn_stage j hz hz' he]
      · intro he
        obtain ⟨h1, h2⟩ := hinjN (hβS j hz.1) (hβS j' hz'.1) h01 h01 hz.2.1 hz'.2.1 he
        have hjj : j = j' := by_contra fun hj => hβd j j' hj _ hz.1 _ hz'.1 h1
        subst hjj
        show stage n j z = stage n j z'
        rw [show z = z' from Prod.ext (hβi j hz.1 hz'.1 h1) (h2 rfl)]
  have : Nonempty M := ⟨θ 1⟩
  obtain ⟨G, hGc, hGb, hGv⟩ := exists_bijOn_of_graph hR
    (fun x hx y hy he => Prod.ext he ((hall x hx y hy).1 he))
    (fun x hx y hy he => Prod.ext ((hall x hx y hy).2 he) he)
  have hfst : Prod.fst '' R = stageRoom n := by
    simp only [R, f, g, stageRoom, image_union, image_iUnion, image_image, image_id']
  rw [hfst] at hGc hGb
  refine ⟨G, hGc, hGb.injOn, fun a ha b hb => ?_, fun j z hz => ?_⟩
  · exact hGv _ (Or.inl ⟨(a, b), by rw [planar_eq]; exact ⟨ha, mem_closedBall_zero_iff.2 hb⟩, rfl⟩)
  · exact hGv _ (Or.inr (mem_iUnion.2 ⟨j, z, hz, rfl⟩))

/-- **The stage model in a thin neighbourhood of its stage.** -/
theorem exists_stageMap [T2Space M] [IsManifold J ∞ M] (hF : IsStageFrame J D e C c φ S N κ)
    {U : Set M} (hU : IsOpen U) (hSU : S ⊆ U) (hμ : |μ| = 1) :
    ∃ η₀ > 0, η₀ ≤ κ ∧ ∀ η, 0 < η → η ≤ η₀ → ∀ (L : Bool → ℝ → ℝ) (β : Fin n → ℝ × ℝ × ℝ → M)
      (θ : ℂ → M) (σ : ℝ), (∀ ε, IsTurn (c ε) (φ ε) η (L ε)) →
      (∀ j, ContinuousOn (β j) surface ∧ InjOn (β j) surface ∧ ∀ ε t y, |y| ≤ 1 →
        β j (bandPoint L ε t y) = C j ε (⟨t, holeLevel ε * (η * y)⟩, 0)) →
      0 ≤ σ → σ ≤ κ → IsPlanarMap D S κ σ β θ →
      ∃ Φ : ℂ × ℂ → M, ContinuousOn Φ (stageRoom n) ∧ InjOn Φ (stageRoom n) ∧
        MapsTo Φ (stageRoom n) U ∧
        (∀ a b : ℂ, ‖a‖ = 1 → ‖b‖ ≤ 1 →
          Φ (a, b) = D ((1 - σ : ℝ) • a, η • stageFibre (e * μ) b)) ∧
        (∀ j ε s b, ‖b‖ ≤ 1 → Φ (child n (j, ε) (circlePoint s, b)) =
          C j ε (⟨s, η * (stageFibre (-μ) b).re⟩, ⟨η, η * (stageFibre (-μ) b).im⟩)) ∧
        (∀ j ε, ∀ p : ℂ × ℂ, |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → C j ε p ∈ Φ '' stageRoom n →
          p.2.re ≤ η) ∧
        (∀ x v : ℂ, |‖x‖ - 1| ≤ κ → ‖v‖ ≤ κ → ∀ w ∈ stageRoom n, Φ w = D (x, v) →
          ‖x‖ ≤ 1 - σ ∧ (‖x‖ = 1 - σ → ‖w.1‖ = 1)) ∧
        (∀ a ∈ planarDisc n, Φ (a, 0) = θ a) ∧
        (∀ j, ∀ p ∈ surface, Φ (stage n j (p, 0)) = β j p) ∧
        ∀ j ε (t : ℝ), ∀ R ∈ Icc 0 η, ∃ z ∈ stageDomain, ‖z.2‖ ≤ 1 / 2 ∧
          Φ (stage n j z) = C j ε ((t : ℂ), (R : ℂ)) := by
  obtain ⟨δ, hδ, hNU, hCU⟩ := exists_thinImage hF hU hSU
  refine ⟨min κ δ / 8, div_pos (lt_min hF.pos hδ) (by norm_num), ?_,
    fun η hη hη₀ L β θ σ hL hβ hσ hσκ hθ => ?_⟩
  · linarith [min_le_left κ δ, hF.pos]
  have hηκ : 8 * η ≤ κ := by linarith [min_le_left κ δ]
  have hηδ : 8 * η ≤ δ := by linarith [min_le_right κ δ]
  have hlev : ∀ ε, |holeLevel ε| = 1 := fun ε => by cases ε <;> simp [holeLevel]
  have hband : ∀ ε (y : ℝ), |y| ≤ 1 → |holeLevel ε * (η * y)| ≤ κ := fun ε y hy => by
    rw [abs_mul, abs_mul, hlev, one_mul, abs_of_pos hη]
    nlinarith [abs_nonneg y, hF.pos]
  have hβS : ∀ j, MapsTo (β j) surface S := fun j p hp => by
    obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL hp
    rw [(hβ j).2.2 ε t y hy]
    exact hF.socket_mem j ε _ (hband ε y hy)
  -- a point of a cross on the band of a socket is the point of the surface over it
  have hβC : ∀ i, ∀ p ∈ surface, ∀ j ε (z : ℂ), |z.im| ≤ κ → β i p = C j ε (z, 0) → i = j := by
    intro i p hp j ε z hz he
    by_contra hij
    obtain ⟨ε', t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL hp
    rw [(hβ i).2.2 ε' t y hy] at he
    exact hF.disjoint i j hij ε' ε _ z (hband ε' y hy) hz he
  have hβd : ∀ i j, i ≠ j → ∀ p ∈ surface, ∀ q ∈ surface, β i p ≠ β j q := by
    intro i j hij p hp q hq he
    obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL hq
    rw [(hβ j).2.2 ε t y hy] at he
    exact hij (hβC i p hp j ε _ (hband ε y hy) he)
  obtain ⟨G, hGc, hGi, hGp, hGs⟩ :=
    exists_glued hF (fun j => (hβ j).1) (fun j => (hβ j).2.1) hβS hβd hθ hμ hη (by linarith)
  have hG : ∀ w ∈ stageRoom n, ∃ x ∈ S, ∃ v : ℂ, ‖v‖ ≤ 2 * η ∧ |v.re| ≤ η ∧ G w = N (x, v) := by
    rintro w (hw | hw)
    · rw [planar_eq] at hw
      have hb := mem_closedBall_zero_iff.1 hw.2
      obtain ⟨h1, h2⟩ := norm_smul_blendFibre_le (μ := μ) hμ hη (roundness_mem n w.1) hb
      exact ⟨_, hθ.mapsTo hw.1, _, h1, h2, hGp _ hw.1 _ hb⟩
    · obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨h1, h2⟩ := norm_smul_blendFibre_le (μ := μ) hμ hη
        (left_mem_Icc.2 zero_le_one) hz.2.1
      exact ⟨_, hβS j hz.1, _, h1, h2, hGs j z hz⟩
  -- the motions at the sockets
  have hbox : ∀ p ∈ socketBox η, |p.1.im| ≤ 2 * η ∧ ‖p.2‖ ≤ 4 * η := fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hp
    exact ⟨h3.le, by linarith [Complex.norm_le_abs_re_add_abs_im p.2, abs_of_pos h1]⟩
  have hCN : ∀ j ε (p : ℂ × ℂ), |p.1.im| ≤ κ → ‖p.2‖ ≤ κ →
      C j ε p = N (C j ε (p.1, 0), socketFibre ε p.2) := fun j ε p h1 h2 => by
    rw [hF.socket_eq j ε p.1 _ h1 (by rwa [norm_socketFibre]), socketFibre_socketFibre]
  have hsame : ∀ i ε j ε' (p q : ℂ × ℂ), |p.1.im| ≤ κ → ‖p.2‖ ≤ κ → |q.1.im| ≤ κ → ‖q.2‖ ≤ κ →
      C i ε p = C j ε' q → i = j ∧ (ε = ε' → p.2 = q.2) ∧ (ε ≠ ε' → p.2.re = -q.2.re) := by
    intro i ε j ε' p q hp1 hp2 hq1 hq2 he
    rw [hCN i ε p hp1 hp2, hCN j ε' q hq1 hq2] at he
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hF.injOn
      ⟨hF.socket_mem i ε _ hp1, mem_closedBall_zero_iff.2 (by rwa [norm_socketFibre])⟩
      ⟨hF.socket_mem j ε' _ hq1, mem_closedBall_zero_iff.2 (by rwa [norm_socketFibre])⟩ he)
    refine ⟨by_contra fun hij => hF.disjoint i j hij ε ε' _ _ hp1 hq1 h1, fun hεε => ?_,
      fun hεε => ?_⟩
    · subst hεε
      simpa [socketFibre_socketFibre] using congrArg (socketFibre ε) h2
    · have h3 := congrArg Complex.re h2
      cases ε <;> cases ε' <;> simp [socketFibre, holeLevel] at h3 hεε ⊢ <;> linarith
  choose f hffix hfface hfmove hfray using fun i : Fin n × Bool =>
    exists_socketMotion ((hF.crossing i.1).isTube i.2) (hL i.2).continuous (hL i.2).strictMono
      (hL i.2).add_one hη (α := holeLevel i.2) (β := -(holeLevel i.2) * μ) (hlev i.2)
      (by rw [abs_mul, abs_neg, hlev, hμ, one_mul])
  set A : Fin n × Bool → Set M := fun i => C i.1 i.2 '' socketBox η
  have hA : Pairwise fun i k => Disjoint (A i) (A k) := by
    intro i k hik
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, he⟩
    obtain ⟨hij, h2, h3⟩ := hsame k.1 k.2 i.1 i.2 q p (by linarith [(hbox q hq).1])
      (by linarith [(hbox q hq).2]) (by linarith [(hbox p hp).1]) (by linarith [(hbox p hp).2]) he
    by_cases hε : k.2 = i.2
    · exact hik (Prod.ext hij.symm hε.symm)
    · linarith [h3 hε, hp.1, hq.1]
  obtain ⟨W, hWfix, hWbox⟩ := exists_homeomorph_combine hA f hffix
  have hWG : ∀ w ∈ stageRoom n, ((∀ i, G w ∉ A i) ∧ W (G w) = G w) ∨
      ∃ i : Fin n × Bool, ∃ p ∈ socketBox η, ∃ q ∈ socketBox η, C i.1 i.2 p = G w ∧
        W (G w) = C i.1 i.2 q ∧
        (p.2.re ≤ η → (η ≤ |p.1.im| ∨ p.2.re ≤ max (η / 2) |p.2.im|) → q.2.re ≤ η) := fun w _ => by
    by_cases h : ∃ i, G w ∈ A i
    · obtain ⟨i, p, hp, he⟩ := h
      obtain ⟨q, hq, hfq, hle⟩ := hfmove i p hp
      refine Or.inr ⟨i, p, hp, q, hq, he, ?_, hle⟩
      rw [hWbox i _ ⟨p, hp, he⟩, ← he]
      exact hfq
    · push Not at h
      exact Or.inl ⟨h, hWfix _ h⟩
  have hWS : ∀ x ∈ S, W x = x := fun x hx => hWfix x fun i hi => by
    obtain ⟨p, hp, hpe⟩ := hi
    obtain ⟨hp1, hp2⟩ := hbox p hp
    rw [hCN i.1 i.2 p (by linarith) (by linarith), ← hF.apply_zero x hx] at hpe
    obtain ⟨-, h0⟩ := Prod.ext_iff.1 (hF.injOn
      ⟨hF.socket_mem i.1 i.2 p.1 (by linarith),
        mem_closedBall_zero_iff.2 (by rw [norm_socketFibre]; linarith)⟩
      ⟨hx, mem_closedBall_zero_iff.2 (by simpa using hF.pos.le)⟩ hpe)
    have h1 : ‖p.2‖ = 0 := by
      rw [← norm_socketFibre i.2, show socketFibre i.2 p.2 = 0 from h0, norm_zero]
    linarith [hp.1, abs_re_le_norm p.2, le_abs_self p.2.re]
  have hblend : ∀ l, η • blendFibre μ l (0 : ℂ) = 0 := fun l => by
    rw [blendFibre_eq_smul]
    simp [stageFibre, Complex.ext_iff]
  have hdom : ∀ p ∈ surface, ∀ b : ℂ, ‖b‖ ≤ 1 / 2 → (p, b) ∈ stageDomain := fun p hp b hb =>
    ⟨hp, hb.trans (by norm_num), fun h => absurd h (not_lt.2 hb)⟩
  refine ⟨W ∘ G, W.continuous.comp_continuousOn hGc, W.injective.comp_injOn hGi,
    fun w hw => ?_, fun a b ha hb => ?_, fun j ε s b hb => ?_, fun j ε p hp1 hp2 hm => ?_,
    fun x v hx hv w hw he => ?_, fun a ha => ?_, fun j p hp => ?_, fun j ε t R hR => ?_⟩
  · show W (G w) ∈ U
    rcases hWG w hw with ⟨-, he⟩ | ⟨i, -, -, q, hq, -, he, -⟩
    · obtain ⟨x, hxS, v, hv, -, hxv⟩ := hG w hw
      rw [he, hxv]
      exact hNU x hxS v (by linarith) (by linarith)
    · rw [he]
      exact hCU i.1 i.2 q (by linarith [(hbox q hq).1]) (by linarith [(hbox q hq).2])
  · -- the rim
    have ha' : a ∈ planarDisc n := ⟨mem_closedBall_zero_iff.2 ha.le, fun j ⟨x, hx, he⟩ => by
      exact (norm_parallelDisc_lt j (mem_ball_zero_iff.1 hx).le).ne (he ▸ ha)⟩
    have hn : ‖(1 - σ : ℝ) • a‖ = 1 - σ := by
      rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_nonneg]
      by_contra! h
      have := (hθ.rim_le a ha' ((1 - σ : ℝ) • a) (by
        rw [norm_smul, ha, mul_one, Real.norm_eq_abs, abs_of_neg h, abs_le]
        constructor <;> linarith) (hθ.rim a ha)).1
      linarith [norm_nonneg ((1 - σ : ℝ) • a)]
    obtain ⟨hS, hN⟩ := hF.rim_eq ((1 - σ : ℝ) • a) (by linarith) (by linarith)
    obtain ⟨hv, -⟩ := norm_smul_blendFibre_le (μ := μ) hμ hη (roundness_mem n a) hb
    have hGab : G (a, b) = D ((1 - σ : ℝ) • a, η • stageFibre (e * μ) b) := by
      rw [hGp a ha' b hb, hθ.rim a ha, hN _ (by linarith), roundness_of_norm_eq_one ha,
        blendFibre_one_left]
      refine congrArg (fun v => D ((1 - σ : ℝ) • a, v)) (Complex.ext ?_ ?_) <;>
        simp [stageFibre]
      ring
    show W (G (a, b)) = _
    rw [hWfix _ fun i => ?_, hGab]
    rintro ⟨p, hp, hpe⟩
    obtain ⟨hp1, hp2⟩ := hbox p hp
    rw [hGab, hCN i.1 i.2 p (by linarith) (by linarith)] at hpe
    obtain ⟨-, h2⟩ := hF.rim_unique _ (hF.socket_mem i.1 i.2 p.1 (by linarith)) _ _
      (socketFibre i.2 p.2) (by rw [hn, abs_le]; constructor <;> linarith)
      (by
        have hv' := (norm_smul_blendFibre_le (μ := e * μ)
          (by rw [abs_mul, hF.abs_sign, hμ, mul_one])
          hη (right_mem_Icc.2 zero_le_one) hb).1
        rw [blendFibre_one_left] at hv'
        linarith) (by rw [norm_socketFibre]; linarith) hpe
    exact hF.rim_socket i.1 i.2 p.1 _ (by linarith)
      (by rw [hn, abs_le]; constructor <;> linarith) h2
  · -- the children
    obtain ⟨hY, hU'⟩ := abs_faceCoord_le ε hb
    set Y := (faceCoord ε b).1 with hYdef
    set V := (faceCoord ε b).2 with hVdef
    have hr : max (1 / 2) (max |Y| |V|) = levelRadius b := max_abs_faceCoord ε b
    have hr2 : 1 / 2 ≤ levelRadius b := le_max_left _ _
    have hr1 : levelRadius b ≤ 1 := max_le (by norm_num) hb
    have hy1 : |Y / levelRadius b| ≤ 1 := by
      rw [abs_div, abs_of_pos (levelRadius_pos b), div_le_one (levelRadius_pos b), ← hr]
      exact (le_max_left _ _).trans (le_max_right _ _)
    obtain ⟨t, ht⟩ := (hL ε).surjective s
    obtain ⟨hdom, hst⟩ := stage_attach (n := n) j ε (norm_circlePoint s) hb
    have hGw : G (child n (j, ε) (circlePoint s, b)) =
        C j ε (⟨t, holeLevel ε * (η * (Y / max (1 / 2) (max |Y| |V|)))⟩,
          ⟨η * max (1 / 2) (max |Y| |V|), -holeLevel ε * μ * (η * V)⟩) := by
      rw [← hst, hGs j _ hdom, hr]
      have hp : sheet ε (rimPoint (circlePoint s) (Y / levelRadius b)) =
          bandPoint L ε t (Y / levelRadius b) := by rw [bandPoint, ht]
      simp only [← hYdef, ← hVdef]
      rw [hp, (hβ j).2.2 ε t _ hy1, hF.socket_eq j ε _ _ (hband ε _ hy1) ?_]
      · refine congrArg (fun w => C j ε (_, w)) (Complex.ext ?_ ?_) <;>
          simp [blendFibre_zero_left, socketFibre, square_round]
        · cases ε <;> simp [holeLevel]
        · cases ε <;> simp [holeLevel] <;> ring
      · refine (norm_smul_blendFibre_le hμ hη (left_mem_Icc.2 zero_le_one) ?_).1.trans (by linarith)
        exact hdom.2.1
    have hA' : G (child n (j, ε) (circlePoint s, b)) ∈ A (j, ε) := by
      refine ⟨_, ⟨?_, ?_, ?_, ?_⟩, hGw.symm⟩
      · show 0 < η * max (1 / 2) (max |Y| |V|)
        positivity
      · show η * max (1 / 2) (max |Y| |V|) < 2 * η
        rw [hr]; nlinarith
      · show |holeLevel ε * (η * (Y / max (1 / 2) (max |Y| |V|)))| < 2 * η
        rw [hr, abs_mul, abs_mul, hlev, one_mul, abs_of_pos hη]
        nlinarith
      · show |-holeLevel ε * μ * (η * V)| < 2 * η
        rw [abs_mul, abs_mul, abs_mul, abs_neg, hlev, hμ, abs_of_pos hη]
        nlinarith
    show W (G _) = _
    rw [hWbox (j, ε) _ hA', hGw, hfface (j, ε) t Y V hY hU']
    have hround : round (Y, V) = turn ε b := round_square _
    rw [hround, ht]
    refine congrArg (C j ε) (Prod.ext (Complex.ext rfl ?_) (Complex.ext rfl ?_)) <;>
      cases ε <;> simp [stageFibre, turn, holeLevel] <;> ring
  · -- nothing crosses the sockets
    obtain ⟨w, hw, he⟩ := hm
    replace he : W (G w) = C j ε p := he
    obtain ⟨x, hxS, v, hv, hvre, hxv⟩ := hG w hw
    rcases hWG w hw with ⟨-, hfix⟩ | ⟨i, p₀, hp₀, q, hq, hp₀e, hqe, hle⟩
    · rw [hfix, hxv, hCN j ε p hp1 hp2] at he
      obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (hF.injOn ⟨hxS, mem_closedBall_zero_iff.2 (by linarith)⟩
        ⟨hF.socket_mem j ε _ hp1, mem_closedBall_zero_iff.2 (by rwa [norm_socketFibre])⟩ he)
      rw [abs_re_socketFibre] at hvre
      linarith [le_abs_self p.2.re]
    obtain ⟨hp01, hp02⟩ := hbox p₀ hp₀
    obtain ⟨hij, h2, h3⟩ := hsame i.1 i.2 j ε q p (by linarith [(hbox q hq).1])
      (by linarith [(hbox q hq).2]) hp1 hp2 (hqe.symm.trans he)
    by_cases hiε : i.2 = ε
    swap
    · linarith [h3 hiε, hq.1]
    obtain ⟨ij, iε⟩ := i
    obtain rfl : ij = j := hij
    obtain rfl : iε = ε := hiε
    rw [← h2 rfl]
    -- the point before the motion
    have hN0 := hp₀e.trans hxv
    simp only at hN0
    rw [hCN ij iε p₀ (by linarith) (by linarith)] at hN0
    obtain ⟨hbase, hfib⟩ := Prod.ext_iff.1 (hF.injOn
      ⟨hF.socket_mem ij iε _ (by linarith : |p₀.1.im| ≤ κ),
        mem_closedBall_zero_iff.2 (by rw [norm_socketFibre]; linarith)⟩
      ⟨hxS, mem_closedBall_zero_iff.2 (by linarith)⟩ hN0)
    simp only at hfib
    refine hle (by
      rw [← hfib, abs_re_socketFibre] at hvre
      linarith [le_abs_self p₀.2.re]) ?_
    by_cases hch : η ≤ |p₀.1.im|
    · exact Or.inl hch
    right
    set y := holeLevel iε * (p₀.1.im / η)
    have hy : |y| < 1 := by
      rw [abs_mul, hlev, one_mul, abs_div, abs_of_pos hη, div_lt_one hη]
      linarith [not_le.1 hch]
    have hβy : β ij (bandPoint L iε p₀.1.re y) = C ij iε (p₀.1, 0) := by
      rw [(hβ ij).2.2 iε _ _ hy.le]
      refine congrArg (fun z => C ij iε (z, 0)) (Complex.ext rfl ?_)
      show holeLevel iε * (η * (holeLevel iε * (p₀.1.im / η))) = p₀.1.im
      cases iε <;> simp [holeLevel] <;> field_simp
    set P := bandPoint L iε p₀.1.re y
    have hP : P ∈ surface := bandPoint_mem L iε _ hy.le
    -- the preimage is a point of the stage over that band
    obtain ⟨b, hbdom, hwb⟩ : ∃ b, (P, b) ∈ stageDomain ∧ w = stage n ij (P, b) := by
      have hz0 : |p₀.1.im| ≤ κ := by linarith
      rcases hw with hw | hw
      · rw [planar_eq] at hw
        obtain ⟨ha, hb⟩ := hw
        rw [mem_closedBall_zero_iff] at hb
        have heq := (hGp _ ha _ hb).symm.trans (hp₀e.symm.trans (hCN ij iε p₀ hz0 (by linarith)))
        obtain ⟨h1, -⟩ := Prod.ext_iff.1 (hF.injOn
          ⟨hθ.mapsTo ha, mem_closedBall_zero_iff.2
            ((norm_smul_blendFibre_le hμ hη (roundness_mem n _) hb).1.trans (by linarith))⟩
          ⟨hF.socket_mem ij iε _ hz0,
            mem_closedBall_zero_iff.2 (by rw [norm_socketFibre]; linarith)⟩ heq)
        obtain ⟨u, hu, hua⟩ := hθ.meet ij _ ha P hP (h1.trans hβy.symm)
        obtain ⟨p', hp', rfl⟩ := bijOn_edgeMap.surjOn hu
        replace h1 : θ w.1 = C ij iε (p₀.1, 0) := h1
        have hpP : p' = P := (hβ ij).2.1 (edge_subset_surface hp') hP (by
          rw [← hθ.seam ij p' hp', hua, h1, hβy])
        subst hpP
        obtain ⟨hd, hst⟩ := stage_edge (n := n) ij hp' hb
        exact ⟨w.2, hd, by rw [hst]; exact Prod.ext hua.symm rfl⟩
      · obtain ⟨k, ⟨z, b⟩, hz, rfl⟩ := mem_iUnion.1 hw
        have heq := (hGs k _ hz).symm.trans (hp₀e.symm.trans (hCN ij iε p₀ hz0 (by linarith)))
        obtain ⟨h1, -⟩ := Prod.ext_iff.1 (hF.injOn
          ⟨hβS k hz.1, mem_closedBall_zero_iff.2
            ((norm_smul_blendFibre_le hμ hη (left_mem_Icc.2 zero_le_one) hz.2.1).1.trans
              (by linarith))⟩
          ⟨hF.socket_mem ij iε _ hz0,
            mem_closedBall_zero_iff.2 (by rw [norm_socketFibre]; linarith)⟩ heq)
        obtain rfl : k = ij := hβC k z hz.1 ij iε _ hz0 h1
        obtain rfl : z = P := (hβ k).2.1 hz.1 hP (h1.trans hβy.symm)
        exact ⟨b, hz, rfl⟩
    have hsheet : sheet iε P = rimPoint (circlePoint (L iε p₀.1.re)) y := sheet_sheet _ _
    have hlevel := level_le_of_mem_stageDomain iε hbdom
      (hsheet ▸ rimPoint_mem (norm_circlePoint _) hy.le) (by rw [hsheet]; exact hy)
    have heq : N (β ij P, η • blendFibre μ 0 b) = N (x, v) := by
      rw [← hGs ij _ hbdom, ← hwb, hxv]
    obtain ⟨-, hvb⟩ := Prod.ext_iff.1 (hF.injOn
      ⟨hβS ij hP, mem_closedBall_zero_iff.2
        ((norm_smul_blendFibre_le hμ hη (left_mem_Icc.2 zero_le_one) hbdom.2.1).1.trans
          (by linarith))⟩
      ⟨hxS, mem_closedBall_zero_iff.2 (by linarith)⟩ heq)
    simp only at hvb
    have hp2' : p₀.2 = socketFibre iε (η • blendFibre μ 0 b) := by
      rw [hvb, ← hfib, socketFibre_socketFibre]
    have e1 : p₀.2.re = η * (holeLevel iε * (square b).1) := by
      simp [hp2', socketFibre, blendFibre_zero_left]
      ring
    have e2 : |p₀.2.im| = η * |(square b).2| := by
      simp [hp2', socketFibre, blendFibre_zero_left, abs_mul, hlev, hμ, abs_of_pos hη]
    rw [e1, e2, show η / 2 = η * (1 / 2) by ring, ← mul_max_of_nonneg _ _ hη.le]
    exact mul_le_mul_of_nonneg_left hlevel hη.le
  · -- nothing crosses the rim
    replace he : W (G w) = D (x, v) := he
    obtain ⟨s, hsS, v', hv', -, hsv⟩ := hG w hw
    rcases hWG w hw with ⟨-, hfix⟩ | ⟨i, -, -, q, hq, -, hqe, -⟩
    swap
    · obtain ⟨hq1, hq2⟩ := hbox q hq
      rw [hqe, hCN i.1 i.2 q (by linarith) (by linarith)] at he
      obtain ⟨-, h2⟩ := hF.rim_unique _ (hF.socket_mem i.1 i.2 q.1 (by linarith)) x v
        (socketFibre i.2 q.2) hx hv (by rw [norm_socketFibre]; linarith) he
      exact absurd h2 (hF.rim_socket i.1 i.2 q.1 x (by linarith) hx)
    rw [hfix, hsv] at he
    obtain ⟨-, rfl⟩ := hF.rim_unique s hsS x v v' hx hv (by linarith) he
    rcases hw with hw | hw
    · rw [planar_eq] at hw
      have hb := mem_closedBall_zero_iff.1 hw.2
      obtain ⟨h1, -⟩ := Prod.ext_iff.1 (hF.injOn ⟨hθ.mapsTo hw.1, mem_closedBall_zero_iff.2
        ((norm_smul_blendFibre_le hμ hη (roundness_mem n _) hb).1.trans (by linarith))⟩
        ⟨hsS, mem_closedBall_zero_iff.2 (by linarith)⟩ ((hGp _ hw.1 _ hb).symm.trans hsv))
      exact hθ.rim_le _ hw.1 x hx h1
    · obtain ⟨k, ⟨z, b⟩, hz, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨h1, -⟩ := Prod.ext_iff.1 (hF.injOn ⟨hβS k hz.1, mem_closedBall_zero_iff.2
        ((norm_smul_blendFibre_le hμ hη (left_mem_Icc.2 zero_le_one) hz.2.1).1.trans (by linarith))⟩
        ⟨hsS, mem_closedBall_zero_iff.2 (by linarith)⟩ ((hGs k _ hz).symm.trans hsv))
      obtain ⟨ε, t, y, -, hy, rfl⟩ := exists_bandPoint_eq hL hz.1
      rw [(hβ k).2.2 ε t y hy] at h1
      exact absurd h1 (hF.rim_socket k ε _ x (hband ε y hy) hx)
  · show W (G (a, 0)) = θ a
    rw [hGp a ha 0 (by simp), hblend, hF.apply_zero _ (hθ.mapsTo ha), hWS _ (hθ.mapsTo ha)]
  · show W (G (stage n j (p, 0))) = β j p
    rw [hGs j _ (hdom p hp 0 (by simp)), hblend, hF.apply_zero _ (hβS j hp), hWS _ (hβS j hp)]
  · obtain ⟨t', ht'⟩ := hfray (j, ε) t R hR
    simp only at ht'
    obtain ⟨hR0, hR1⟩ := hR
    have hr : |holeLevel ε * (R / 2 / η)| ≤ 1 / 2 := by
      rw [abs_mul, hlev, one_mul, abs_of_nonneg (by positivity), div_le_iff₀ hη]
      linarith
    set b := round (holeLevel ε * (R / 2 / η), (0 : ℝ))
    have hb : ‖b‖ ≤ 1 / 2 := by
      rw [norm_round, Prod.norm_def, Real.norm_eq_abs, norm_zero]
      exact max_le hr (by norm_num)
    have hP := bandPoint_mem L ε t' (show |(0 : ℝ)| ≤ 1 by simp)
    refine ⟨(bandPoint L ε t' 0, b), hdom _ hP b hb, hb, ?_⟩
    have hGw : G (stage n j (bandPoint L ε t' 0, b)) = C j ε ((t' : ℂ), ((R / 2 : ℝ) : ℂ)) := by
      rw [hGs j _ (hdom _ hP b hb), (hβ j).2.2 ε t' 0 (by simp), hF.socket_eq j ε _ _
        (by simpa using hF.pos.le) ((norm_smul_blendFibre_le hμ hη (left_mem_Icc.2 zero_le_one)
          (hb.trans (by norm_num))).1.trans (by linarith)), mul_zero, mul_zero]
      refine congrArg (C j ε) (Prod.ext rfl (Complex.ext ?_ ?_))
      · simp [blendFibre_zero_left, socketFibre, b, square_round]
        cases ε <;> simp [holeLevel] <;> field_simp
      · simp [blendFibre_zero_left, socketFibre, b, square_round]
    show W (G _) = _
    rw [hGw]
    by_cases hA' : C j ε ((t' : ℂ), ((R / 2 : ℝ) : ℂ)) ∈ A (j, ε)
    · rw [hWbox (j, ε) _ hA', ht']
    · have hRz : R = 0 := by
        by_contra hne
        refine hA' ⟨_, ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;>
          simp <;> linarith [lt_of_le_of_ne hR0 (Ne.symm hne)]
      subst hRz
      have hm : C j ε ((t' : ℂ), ((0 / 2 : ℝ) : ℂ)) ∈ S := by
        rw [zero_div, ofReal_zero]
        exact hF.socket_mem j ε _ (by simpa using hF.pos.le)
      rw [hWS _ hm, ← ht', hffix (j, ε) _ hA']

end DiscEmbedding.StageEmbedding
