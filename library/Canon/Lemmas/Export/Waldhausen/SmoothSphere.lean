/-
Smooth spheres as regular zero sets, and chart balls as handlebodies.
-/
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.Manifold3.RoundSphere
import Canon.Lemmas.Manifold3.SphereBicollar
import Canon.Manifold3.WeakReducibility
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Smooth spheres and smooth balls

A smooth surface homeomorphic to the 2-sphere is the regular zero set of a smooth function on an
open set: the side of an open collar fixes the signs of the third coordinates of finitely many
slice charts, and these, cut off by bumps, are added up.  The unit ball of a smooth chart onto
`ℝ³` is a smooth handlebody of genus zero.

## Main results

* `Export.exists_openCollar_of_isSmoothSurface`
* `Export.exists_regularFunction_of_isSmoothSurface`
* `Export.isSmoothHandlebody_closedBall_of_chart`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Export

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]
  {S : Set N}

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- In a slice chart of a surface the surface is where the third coordinate vanishes. -/
theorem mem_iff_coord_two {Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞}
    (h : Φ '' (Φ.source ∩ S) = Φ.target ∩ TopManifold.coordPlane 3 2) {y : N} (hy : y ∈ Φ.source) :
    y ∈ S ↔ Φ y 2 = 0 := by
  constructor
  · intro hS
    exact (h.subset ⟨y, ⟨hy, hS⟩, rfl⟩).2 2 le_rfl
  · intro h0
    obtain ⟨z, ⟨hz, hzS⟩, hzy⟩ := h.superset ⟨Φ.map_source hy, fun i hi => by
      obtain rfl : i = 2 := Fin.ext (show (i : ℕ) = 2 by omega)
      exact h0⟩
    exact Φ.toPartialEquiv.injOn hz hy hzy ▸ hzS

omit [IsManifold (𝓡 3) ∞ N] in
/-- A smooth sphere has an open collar. -/
theorem exists_openCollar_of_isSmoothSurface (hS : Manifold3.IsSmoothSurface S) (e : S ≃ₜ S2) :
    ∃ c : S2 × ℝ → N, IsOpenEmbedding c ∧ ∀ v, c (v, 0) = e.symm v := by
  have hsc : SimplyConnectedSpace S2 := Metric.simplyConnectedSpace_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have : LocallyPathConnectedSpace S2 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  have : SimplyConnectedSpace S := e.toHomotopyEquiv.simplyConnectedSpace
  have : CompactSpace S := e.symm.compactSpace
  have : LocallyPathConnectedSpace S := e.isOpenEmbedding.locallyPathConnectedSpace
  choose Φ hxΦ himg using fun x : S => hS x x.2
  obtain ⟨C, hC, hC0⟩ := Manifold3.exists_bicollar_of_sliced (f := (Subtype.val : S → N))
    IsEmbedding.subtypeVal (fun x => (Φ x).toOpenPartialHomeomorph) hxΦ
    (fun x y hy => by rw [Subtype.range_coe]; exact mem_iff_coord_two (himg x) hy)
    (fun i j x hi hj => by
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Φ i).symm (Φ i x) :=
        (Φ i).contMDiffOn_invFun.contMDiffAt ((Φ i).open_target.mem_nhds ((Φ i).map_source hi))
      have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Φ j) ((Φ i).symm (Φ i x)) := by
        rw [show (Φ i).symm (Φ i x) = x from (Φ i).left_inv hi]
        exact (Φ j).contMDiffOn_toFun.contMDiffAt ((Φ j).open_source.mem_nhds hj)
      exact (contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)).of_le (by exact_mod_cast le_top))
  let φ : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨(Homeomorph.unitBall t : ℝ),
    abs_le.1 (mem_ball_zero_iff.1 (Homeomorph.unitBall t).2).le⟩
  let c : S2 × ℝ → N := fun p => C (e.symm p.1, φ p.2)
  have hc : Continuous c := by fun_prop
  have hci : Injective c := by
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hC.injective h)
    exact Prod.ext (e.symm.injective h1)
      (Homeomorph.unitBall.injective (Subtype.ext (congrArg Subtype.val h2 :)))
  obtain ⟨r, hr, -, -⟩ := Manifold3.RoundSphere.exists_isOpenEmbedding_radial E3
  have : Nonempty (S2 × ℝ) := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  have hco : IsOpenMap c := Brouwer.isOpenMap_of_continuous_of_injective rfl
    (continuous_id (X := E3)) injective_id (fun p => ⟨hr.toOpenPartialHomeomorph, by simp⟩)
    (fun q => ⟨chartAt E3 q, mem_chart_source E3 q⟩) hc hci
  refine ⟨c, .of_continuous_injective_isOpenMap hc hci hco, fun v => ?_⟩
  rw [← hC0 (e.symm v)]
  exact congrArg (fun s => C (e.symm v, s)) (Subtype.ext (by simp [φ]))

omit [IsManifold (𝓡 3) ∞ N] in
/-- A smooth sphere is the regular zero set of a smooth function on an open set. -/
theorem exists_regularFunction_of_isSmoothSurface (hS : Manifold3.IsSmoothSurface S)
    (e : S ≃ₜ S2) :
    ∃ (U : Set N) (f : N → ℝ), IsOpen U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U ∧
      (∀ x ∈ U, f x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) ∧ S = {x | x ∈ U ∧ f x = 0} := by
  classical
  obtain ⟨c, hc, hc0⟩ := exists_openCollar_of_isSmoothSurface hS e
  have : Nonempty (S2 × ℝ) := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  let s : N → ℝ := fun y => (invFun c y).2
  have hinv : ∀ p, invFun c (c p) = p := leftInverse_invFun hc.injective
  have hs : ∀ p, ContinuousAt s (c p) := fun p => by
    refine continuous_snd.continuousAt.comp ?_
    rw [← hc.continuousAt_iff, show invFun c ∘ c = id from funext hinv]
    exact continuousAt_id
  have hScoll : ∀ y ∈ range c, y ∈ S ↔ s y = 0 := by
    rintro _ ⟨⟨v, t⟩, rfl⟩
    rw [show s (c (v, t)) = t from congrArg Prod.snd (hinv _)]
    refine ⟨fun h => ?_, fun h => h ▸ hc0 v ▸ (e.symm v).2⟩
    have : c (v, t) = c (e ⟨_, h⟩, 0) := by rw [hc0, e.symm_apply_apply]
    exact congrArg Prod.snd (hc.injective this)
  have hSsub : S ⊆ range c := fun y hy => ⟨(e ⟨y, hy⟩, 0), by rw [hc0, e.symm_apply_apply]⟩
  -- at each point a slice chart, a ball in it and the sign of its third coordinate
  have hloc : ∀ x : S, ∃ (Φ : PartialDiffeomorph (𝓡 3) (𝓡 3) N E3 ∞) (r ε : ℝ),
      0 < r ∧ (ε = 1 ∨ ε = -1) ∧ (x : N) ∈ Φ.source ∧ closedBall (Φ x) r ⊆ Φ.target ∧
      ∀ y ∈ Φ.source, Φ y ∈ closedBall (Φ x) r → y ∈ range c ∧
        (0 < ε * Φ y 2 ↔ 0 < s y) ∧ (ε * Φ y 2 = 0 ↔ y ∈ S) := by
    intro x
    obtain ⟨Φ, hx, himg⟩ := hS x x.2
    let φ := Φ.toOpenPartialHomeomorph
    obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.isOpen_iff.1
      (φ.isOpen_inter_preimage_symm hc.isOpen_range) (Φ x)
      ⟨φ.map_source hx, show φ.symm (φ x) ∈ range c by rw [φ.left_inv hx]; exact hSsub x.2⟩
    set B := ball (Φ x) r₀
    have hB : ∀ v ∈ B, v ∈ φ.target ∧ φ.symm v ∈ range c := fun v hv => hr₀' hv
    have hsB : ContinuousOn (fun v => s (φ.symm v)) B := by
      intro v hv
      obtain ⟨p, hp⟩ := (hB v hv).2
      exact ((hp ▸ hs p : ContinuousAt s (φ.symm v)).comp
        (φ.continuousAt_symm (hB v hv).1)).continuousWithinAt
    have hzero : ∀ v ∈ B, s (φ.symm v) = 0 ↔ v 2 = 0 := fun v hv => by
      rw [← hScoll _ (hB v hv).2, mem_iff_coord_two himg (φ.map_target (hB v hv).1),
        show Φ (φ.symm v) = v from φ.right_inv (hB v hv).1]
    -- on each half of the ball the side is constant
    have hhalf : ∀ δ : ℝ, (∀ v ∈ {v ∈ B | 0 < δ * v 2}, 0 < s (φ.symm v)) ∨
        ∀ v ∈ {v ∈ B | 0 < δ * v 2}, s (φ.symm v) < 0 := by
      intro δ
      have hconv : Convex ℝ {v ∈ B | 0 < δ * v 2} :=
        (convex_ball _ _).inter (convex_halfSpace_gt (𝕜 := ℝ) (f := fun v : E3 => δ * v 2)
          ⟨fun a b => by simp [mul_add], fun a b => by simp; ring⟩ 0)
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨v, hv, hv0⟩, w, hw, hw0⟩ := hcon
      obtain ⟨z, hz, hz0⟩ := hconv.isPreconnected.intermediate_value hv hw
        (hsB.mono fun _ h => h.1) ⟨hv0, hw0⟩
      rw [hzero z hz.1] at hz0
      have := hz.2
      rw [hz0] at this
      simp at this
    -- both sides of the collar come near the point
    have hboth : ∀ σ : ℝ, σ ≠ 0 → ∃ v ∈ B, 0 < σ * s (φ.symm v) := by
      intro σ hσ
      set p := e x
      have hp : c (p, 0) = x := by rw [hc0, e.symm_apply_apply]
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), c (p, t) ∈ φ.source ∧ φ (c (p, t)) ∈ B := by
        have hct : ContinuousAt (fun t => c (p, t)) 0 :=
          (hc.continuous.comp (Continuous.prodMk_right p)).continuousAt
        have h1 : (fun t => c (p, t)) 0 ∈ φ.source := by show c (p, 0) ∈ _; rw [hp]; exact hx
        refine (hct.eventually (φ.open_source.eventually_mem h1)).and ?_
        refine (ContinuousAt.comp (f := fun t => c (p, t)) (x := 0) (φ.continuousAt h1)
          hct).eventually (isOpen_ball.eventually_mem ?_)
        show φ (c (p, 0)) ∈ B
        rw [hp]
        exact mem_ball_self hr₀
      have hline : Tendsto (fun τ : ℝ => σ * τ) (𝓝[>] 0) (𝓝 0) :=
        ((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero σ)).mono_left
          nhdsWithin_le_nhds
      obtain ⟨τ, ⟨h1, h2⟩, hτ⟩ := ((hline.eventually hev).and self_mem_nhdsWithin).exists
      refine ⟨_, h2, ?_⟩
      rw [φ.left_inv h1, show s (c (p, σ * τ)) = σ * τ from congrArg Prod.snd (hinv _), ← mul_assoc]
      exact mul_pos (mul_self_pos.2 hσ) hτ
    obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ v ∈ B, 0 < ε * v 2 ↔ 0 < s (φ.symm v) := by
      have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → (∀ v ∈ {v ∈ B | 0 < ε * v 2}, 0 < s (φ.symm v)) →
          (∀ v ∈ {v ∈ B | 0 < -ε * v 2}, s (φ.symm v) < 0) →
          ∀ v ∈ B, 0 < ε * v 2 ↔ 0 < s (φ.symm v) := by
        intro ε hε hpos hneg v hv
        refine ⟨fun h => hpos v ⟨hv, h⟩, fun h => ?_⟩
        rcases lt_trichotomy (ε * v 2) 0 with h' | h' | h'
        · exact absurd h (hneg v ⟨hv, by linarith⟩).not_gt
        · rw [(hzero v hv).2 (by rcases hε with rfl | rfl <;> simpa using h')] at h
          exact absurd h (lt_irrefl _)
        · exact h'
      have split : ∀ σ : ℝ, σ ≠ 0 → ∀ δ₁ δ₂ : ℝ, δ₁ = 1 → δ₂ = -1 →
          (∀ v ∈ {v ∈ B | 0 < δ₁ * v 2}, σ * s (φ.symm v) < 0) →
          (∀ v ∈ {v ∈ B | 0 < δ₂ * v 2}, σ * s (φ.symm v) < 0) → False := by
        intro σ hσ δ₁ δ₂ h₁ h₂ hp hn
        obtain ⟨v, hv, hv0⟩ := hboth σ hσ
        rcases lt_trichotomy (v 2) 0 with h | h | h
        · exact lt_asymm hv0 (hn v ⟨hv, by subst h₂; linarith⟩)
        · rw [(hzero v hv).2 h] at hv0
          simp at hv0
        · exact lt_asymm hv0 (hp v ⟨hv, by subst h₁; linarith⟩)
      rcases hhalf 1 with hp | hp <;> rcases hhalf (-1) with hn | hn
      · exact (split (-1) (by norm_num) 1 (-1) rfl rfl (fun v hv => by linarith [hp v hv])
          fun v hv => by linarith [hn v hv]).elim
      · exact ⟨1, Or.inl rfl, key 1 (Or.inl rfl) hp hn⟩
      · exact ⟨-1, Or.inr rfl, key (-1) (Or.inr rfl) hn (by simpa using hp)⟩
      · exact (split 1 one_ne_zero 1 (-1) rfl rfl (fun v hv => by linarith [hp v hv])
          fun v hv => by linarith [hn v hv]).elim
    refine ⟨Φ, r₀ / 2, ε, by linarith, hε, hx,
      fun v hv => (hB v (closedBall_subset_ball (by linarith) hv)).1, fun y hy hy' => ?_⟩
    have hyB : φ y ∈ B := closedBall_subset_ball (by linarith) hy'
    have hr := (hB _ hyB).2
    rw [φ.left_inv hy] at hr
    refine ⟨hr, ?_, ?_⟩
    · have := hεs _ hyB
      rwa [φ.left_inv hy] at this
    · rw [mem_iff_coord_two himg hy]
      rcases hε with rfl | rfl <;> simp
  choose Φ r ε hr hε hx hball hsign using hloc
  let β : ∀ x : S, ContDiffBump (Φ x x) := fun x =>
    ⟨r x / 2, r x, half_pos (hr x), half_lt_self (hr x)⟩
  let h : S → N → ℝ := fun x y =>
    if y ∈ (Φ x).source then β x (Φ x y) * (ε x * Φ x y 2) else 0
  have hh : ∀ x, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (h x) := by
    intro x y
    by_cases hy : y ∈ (Φ x).source
    · have hc' : ContDiff ℝ ∞ fun v : E3 => β x v * (ε x * v 2) :=
        (β x).contDiff.mul (contDiff_const.mul
          (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).contDiff)
      refine ((hc'.contMDiff.contMDiffAt).comp y
        ((Φ x).contMDiffOn_toFun.contMDiffAt
          ((Φ x).open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [(Φ x).open_source.mem_nhds hy] with z hz
      exact if_pos hz
    · set φ := (Φ x).toOpenPartialHomeomorph
      have hK : IsClosed (φ.symm '' closedBall (Φ x x) (r x)) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (φ.continuousOn_symm.mono (hball x))).isClosed
      refine contMDiffAt_const.congr_of_eventuallyEq
        (f := fun _ => (0 : ℝ))
        (Filter.mem_of_superset (hK.isOpen_compl.mem_nhds ?_) fun z hz => ?_)
      · rintro ⟨v, hv, rfl⟩
        exact hy (φ.map_target (hball x hv))
      · show h x z = 0
        unfold h
        split_ifs with hzs
        · rw [(β x).zero_of_le_dist (le_of_not_gt fun hd => hz ⟨Φ x z, mem_closedBall.2 hd.le,
            φ.left_inv hzs⟩), zero_mul]
        · rfl
  let V : S → Set N := fun x => (Φ x).source ∩ Φ x ⁻¹' ball (Φ x x) (r x)
  have hV : ∀ x, IsOpen (V x) := fun x =>
    (Φ x).toOpenPartialHomeomorph.isOpen_inter_preimage isOpen_ball
  have hScpt : IsCompact S := by
    have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    exact isCompact_iff_compactSpace.2 e.symm.compactSpace
  obtain ⟨t, ht⟩ := hScpt.elim_finite_subcover V hV fun y hy =>
    mem_iUnion.2 ⟨⟨y, hy⟩, hx ⟨y, hy⟩, mem_ball_self (hr _)⟩
  let f : N → ℝ := fun y => ∑ x ∈ t, h x y
  -- the signs of the terms
  have hpos : ∀ x y, 0 < s y → 0 ≤ h x y := fun x y hy => by
    unfold h
    split_ifs with hys
    · rcases lt_or_ge (dist (Φ x y) (Φ x x)) (r x) with hd | hd
      · exact mul_nonneg (β x).nonneg ((hsign x y hys (mem_closedBall.2 hd.le)).2.1.2 hy).le
      · rw [(β x).zero_of_le_dist hd, zero_mul]
    · exact le_rfl
  have hneg : ∀ x y, s y < 0 → h x y ≤ 0 := fun x y hy => by
    unfold h
    split_ifs with hys
    · rcases lt_or_ge (dist (Φ x y) (Φ x x)) (r x) with hd | hd
      · refine mul_nonpos_of_nonneg_of_nonpos (β x).nonneg (le_of_not_gt fun hlt => ?_)
        exact hy.not_gt ((hsign x y hys (mem_closedBall.2 hd.le)).2.1.1 hlt)
      · rw [(β x).zero_of_le_dist hd, zero_mul]
    · exact le_rfl
  have hne : ∀ x y, y ∈ V x → y ∉ S → h x y ≠ 0 := fun x y hy hyS => by
    unfold h
    rw [if_pos hy.1]
    refine mul_ne_zero ((β x).pos_of_mem_ball hy.2).ne' fun h0 => hyS ?_
    exact (hsign x y hy.1 (ball_subset_closedBall hy.2)).2.2.1 h0
  have hzeroS : ∀ y ∈ S, ∀ x, h x y = 0 := fun y hy x => by
    unfold h
    split_ifs with hys
    · rcases lt_or_ge (dist (Φ x y) (Φ x x)) (r x) with hd | hd
      · rw [(hsign x y hys (mem_closedBall.2 hd.le)).2.2.2 hy, mul_zero]
      · rw [(β x).zero_of_le_dist hd, zero_mul]
    · rfl
  refine ⟨⋃ x ∈ t, V x, f, isOpen_biUnion fun x _ => hV x,
    (contMDiff_finsetSum fun x _ => hh x).contMDiffOn, ?_, ?_⟩
  swap
  · refine Subset.antisymm (fun y hy => ⟨ht hy, Finset.sum_eq_zero fun x _ => hzeroS y hy x⟩) ?_
    rintro y ⟨hyU, hy0⟩
    by_contra hyS
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 hyU
    have hyr : y ∈ range c := (hsign x y hyx.1 (ball_subset_closedBall hyx.2)).1
    rcases lt_trichotomy (s y) 0 with hsy | hsy | hsy
    · exact hne x y hyx hyS
        ((Finset.sum_eq_zero_iff_of_nonpos fun z _ => hneg z y hsy).1 hy0 x hxt)
    · exact hyS ((hScoll y hyr).2 hsy)
    · exact hne x y hyx hyS
        ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => hpos z y hsy).1 hy0 x hxt)
  -- the derivative across the sphere is positive
  intro y hyU hy0 hd
  obtain ⟨j, hjt, hyj⟩ := mem_iUnion₂.1 hyU
  have hyS : y ∈ S := by
    by_contra hyS
    have hyr : y ∈ range c := (hsign j y hyj.1 (ball_subset_closedBall hyj.2)).1
    rcases lt_trichotomy (s y) 0 with hsy | hsy | hsy
    · exact hne j y hyj hyS
        ((Finset.sum_eq_zero_iff_of_nonpos fun z _ => hneg z y hsy).1 hy0 j hjt)
    · exact hyS ((hScoll y hyr).2 hsy)
    · exact hne j y hyj hyS
        ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => hpos z y hsy).1 hy0 j hjt)
  set φ := (Φ j).toOpenPartialHomeomorph
  set a := Φ j y
  let γ : ℝ → E3 := fun τ => a + (τ * ε j) • EuclideanSpace.single (2 : Fin 3) 1
  have hγ : Continuous γ := by fun_prop
  have hγ0 : γ 0 = a := by simp [γ]
  have ha2 : a 2 = 0 := by
    have := (hsign j y hyj.1 (ball_subset_closedBall hyj.2)).2.2.2 hyS
    rcases hε j with h1 | h1 <;> simpa [h1] using this
  have hsymm : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm (γ 0) := by
    rw [hγ0]
    exact (Φ j).contMDiffOn_invFun.contMDiffAt ((Φ j).open_target.mem_nhds (φ.map_source hyj.1))
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 := by
    refine DifferentiableAt.mdifferentiableAt ?_
    fun_prop
  have hfy : φ.symm (γ 0) = y := by rw [hγ0]; exact φ.left_inv hyj.1
  have hinner : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun τ => φ.symm (γ τ)) 0 :=
    (hsymm.mdifferentiableAt (by simp)).comp 0 hγd
  have hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f (φ.symm (γ 0)) :=
    ((contMDiff_finsetSum fun x _ => hh x) _).mdifferentiableAt (by simp)
  have hG : HasDerivAt (fun τ => f (φ.symm (γ τ))) 0 0 := by
    have h1 := hf.hasMFDerivAt.comp 0 hinner.hasMFDerivAt
    rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f ((fun τ => φ.symm (γ τ)) 0) = 0 by
      show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (φ.symm (γ 0)) = 0
      rw [hfy]; exact hd] at h1
    have h2 : HasFDerivAt (fun τ => f (φ.symm (γ τ))) (0 : ℝ →L[ℝ] ℝ) 0 :=
      h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.zero_comp _)
    simpa using h2.hasDerivAt
  have hlim := hG.tendsto_slope_zero_right
  have hbelow : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      β j (γ τ) ≤ τ⁻¹ • (f (φ.symm (γ (0 + τ))) - f (φ.symm (γ 0))) := by
    have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), γ τ ∈ φ.target ∧ γ τ ∈ ball (Φ j j) (r j) :=
      (hγ.continuousAt.eventually (φ.open_target.eventually_mem
        (hγ0 ▸ φ.map_source hyj.1))).and
        (hγ.continuousAt.eventually (isOpen_ball.eventually_mem (hγ0 ▸ hyj.2)))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with τ hτ hτ0
    have hsrc := φ.map_target hτ.1
    have hval : Φ j (φ.symm (γ τ)) = γ τ := φ.right_inv hτ.1
    have hcoord : ε j * γ τ 2 = τ := by
      rcases hε j with h1 | h1 <;> simp [γ, ha2, h1]
    have hsy : 0 < s (φ.symm (γ τ)) :=
      (hsign j _ hsrc (by rw [hval]; exact ball_subset_closedBall hτ.2)).2.1.1
        (by rw [hval, hcoord]; exact hτ0)
    have hterm : β j (γ τ) * τ = h j (φ.symm (γ τ)) := by
      unfold h
      rw [if_pos (show _ ∈ (Φ j).source from hsrc), hval, hcoord]
    have hf0 : f (φ.symm (γ 0)) = 0 := by rw [hfy]; exact hy0
    rw [hf0, sub_zero, zero_add, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hτ0, hterm]
    exact Finset.single_le_sum (f := fun x => h x (φ.symm (γ τ))) (fun x _ => hpos x _ hsy) hjt
  have hle : β j (γ 0) ≤ 0 :=
    le_of_tendsto_of_tendsto (((β j).continuous.comp hγ).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) hlim hbelow
  rw [hγ0] at hle
  exact ((β j).pos_of_mem_ball hyj.2).not_ge hle

/-- The closed unit ball of a smooth chart onto `ℝ³` is a smooth handlebody of genus zero whose
frontier is the unit sphere of the chart. -/
theorem isSmoothHandlebody_closedBall_of_chart
    (Φ : OpenPartialHomeomorph N E3) (h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source)
    (h2 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target) (ht : Φ.target = univ) :
    Manifold3.IsSmoothHandlebody 0 (Φ.symm '' closedBall 0 1) ∧
      frontier (Φ.symm '' closedBall 0 1) = Φ.symm '' sphere 0 1 := by
  have hmem : ∀ q, q ∈ Φ.symm.source := fun q => by
    rw [Φ.symm_source, ht]
    exact mem_univ q
  let P : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 N ∞ :=
    ⟨Φ.symm.toPartialEquiv, Φ.symm.open_source, Φ.symm.open_target, h2, h1⟩
  have hdiff : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ.symm := fun q => ⟨P, hmem q, fun _ _ => rfl⟩
  refine ⟨⟨Φ.symm, fun q => hdiff q, Φ.symm.injOn.mono fun q _ => hmem q,
    by rw [Manifold3.smoothHandlebody_zero]⟩, ?_⟩
  have hopen : IsOpenEmbedding Φ.symm :=
    Φ.symm.isOpenEmbedding (eq_univ_of_forall hmem)
  have hcl : IsClosed (Φ.symm '' closedBall (0 : E3) 1) :=
    ((isCompact_closedBall _ _).image hopen.continuous).isClosed
  have hint : interior (Φ.symm '' closedBall (0 : E3) 1) = Φ.symm '' ball (0 : E3) 1 := by
    refine Subset.antisymm (fun y hy => ?_) (interior_maximal (image_mono ball_subset_closedBall)
      (hopen.isOpenMap _ isOpen_ball))
    obtain ⟨q, -, rfl⟩ := interior_subset hy
    refine mem_image_of_mem _ ?_
    rw [← interior_closedBall (0 : E3) one_ne_zero, mem_interior]
    exact ⟨Φ.symm ⁻¹' interior (Φ.symm '' closedBall (0 : E3) 1),
      fun p hp => hopen.injective.mem_set_image.1 (interior_subset hp),
      isOpen_interior.preimage hopen.continuous, hy⟩
  rw [hcl.frontier_eq, hint, ← image_sdiff hopen.injective, closedBall_sdiff_ball]

end Export
