/-
The points and the components of the model of a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.Stab.Model
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Points and components of the model of a stabilised surface

The two pieces of the model cover it and agree on the neck, where the coordinates are inverse to
each other.  When closed sets avoid the two coordinate discs, and what is left of the torus is
connected, the components of the model without them are those of the old surface, the torus
joining the component of the point of the connected sum.

## Main results

* `FloerAnalysis.Stab.coord_of_oldMap_eq_newMap`, `FloerAnalysis.Stab.oldMap_eq_newMap`: the
  gluing rule.
* `FloerAnalysis.Stab.isPreconnected_sdiff_disc`: a connected open set stays connected without a
  coordinate disc inside it.
* `FloerAnalysis.Stab.existsUnique_mem_component`: components of the model hold one point each
  when those of the old surface do.
-/

open Set Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Stab

open BoundaryCoordinates HeegaardFloer

/-- An annulus about the origin is connected. -/
theorem isPreconnected_annulus_of_nonneg {r R : ℝ} (hr : 0 ≤ r) :
    IsPreconnected (ball (0 : ℂ) R \ closedBall 0 r) := by
  have h : ball (0 : ℂ) R \ closedBall 0 r =
      (fun x : ℝ × ℝ => (x.1 : ℂ) * Complex.exp (x.2 * Complex.I)) '' (Ioo r R ×ˢ univ) := by
    ext z
    simp only [mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod,
      mem_Ioo, mem_univ, and_true, Prod.exists]
    constructor
    · rintro ⟨hR, hr⟩
      exact ⟨‖z‖, Complex.arg z, ⟨hr, hR⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨s, θ, ⟨hs, hs'⟩, rfl⟩
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.trans hs.le)]
      exact ⟨hs', hs⟩
  rw [h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-- An open connected set stays connected without a coordinate disc inside it. -/
theorem isPreconnected_sdiff_disc {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    (e : OpenPartialHomeomorph Z ℂ) {R r : ℝ} (ht : e.target = ball 0 R) (hr : 0 ≤ r)
    (hrR : r < R) {O : Set Z} (hO : IsOpen O) (hOc : IsPreconnected O) (he : e.source ⊆ O) :
    IsPreconnected (O \ e.symm '' closedBall 0 r) := by
  set K := e.symm '' closedBall 0 r with hKdef
  have hsub : closedBall (0 : ℂ) r ⊆ e.target := ht ▸ closedBall_subset_ball hrR
  have hK : IsClosed K :=
    ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
      (e.continuousOn_symm.mono hsub)).isClosed
  have hKe : K ⊆ e.source := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := hx
    exact e.map_target (hsub hw)
  have hann : IsPreconnected (e.source \ K) := by
    have h : e.source \ K = e.symm '' (ball 0 R \ closedBall 0 r) := by
      ext x
      constructor
      · rintro ⟨hx, hxK⟩
        refine ⟨e x, ⟨ht ▸ e.map_source hx, fun h => hxK ⟨e x, h, e.left_inv hx⟩⟩,
          e.left_inv hx⟩
      · rintro ⟨w, ⟨hw, hwr⟩, rfl⟩
        refine ⟨e.map_target (ht ▸ hw), ?_⟩
        rintro ⟨v, hv, hvw⟩
        exact hwr (e.symm.injOn (hsub hv) (show w ∈ e.target by rw [ht]; exact hw) hvw ▸ hv)
    rw [h]
    exact (isPreconnected_annulus_of_nonneg hr).image _
      (e.continuousOn_symm.mono (by rw [ht]; exact sdiff_subset))
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv hsuv huv
  -- the annulus lies on one side; that side takes the disc
  have key : ∀ u v, IsOpen u → IsOpen v → O \ K ⊆ u ∪ v → (O \ K) ∩ (u ∩ v) = ∅ →
      e.source \ K ⊆ u → O \ K ⊆ u := by
    intro u v hu hv hsuv huv hanu
    have hu' : IsOpen ((u ∩ (O \ K)) ∪ e.source) :=
      (hu.inter (hO.sdiff hK)).union e.open_source
    have hcov : O ⊆ ((u ∩ (O \ K)) ∪ e.source) ∪ (v ∩ (O \ K)) := fun x hx => by
      by_cases hxK : x ∈ K
      · exact Or.inl (Or.inr (hKe hxK))
      · rcases hsuv ⟨hx, hxK⟩ with h | h
        · exact Or.inl (Or.inl ⟨h, hx, hxK⟩)
        · exact Or.inr ⟨h, hx, hxK⟩
    have hdis : O ∩ (((u ∩ (O \ K)) ∪ e.source) ∩ (v ∩ (O \ K))) = ∅ := by
      rw [eq_empty_iff_forall_notMem] at huv ⊢
      rintro x ⟨-, h1 | h1, h2⟩
      · exact huv x ⟨h2.2, h1.1, h2.1⟩
      · exact huv x ⟨h2.2, hanu ⟨h1, h2.2.2⟩, h2.1⟩
    have hne : e.symm 0 ∈ K := ⟨0, mem_closedBall_self hr, rfl⟩
    rcases (isPreconnected_iff_subset_of_disjoint.1 hOc) _ _ hu' (hv.inter (hO.sdiff hK)) hcov
      hdis with h | h
    · intro x hx
      rcases h hx.1 with h' | h'
      · exact h'.1
      · exact hanu ⟨h', hx.2⟩
    · exact absurd hne (h (he (hKe hne))).2.2
  rcases (isPreconnected_iff_subset_of_disjoint.1 hann) u v hu hv
      (fun x hx => hsuv ⟨he hx.1, hx.2⟩)
      (by
        rw [eq_empty_iff_forall_notMem] at huv ⊢
        exact fun x hx => huv x ⟨⟨he hx.1.1, hx.1.2⟩, hx.2⟩) with h | h
  · exact Or.inl (key u v hu hv hsuv huv h)
  · exact Or.inr (key v u hv hu (union_comm u v ▸ hsuv) (inter_comm u v ▸ huv) h)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  (c : BoundaryCoordinates X 1)

/-- The two pieces cover the model. -/
theorem mem_oldMap_target_or (z : ModelSurface c) :
    z ∈ (oldMap c).target ∨ z ∈ (newMap c).target := by
  have h : z ∈ (univ : Set (ModelSurface c)) := mem_univ z
  rw [← ConformalSewing.toLeft_source_union_toRight_source (c := c) (i := 0)
    (d := torusCoordinates) (j := 0)] at h
  exact h

/-- Where the two pieces agree, the coordinates are inverse to each other. -/
theorem coord_of_oldMap_eq_newMap {x : X} {y : AngleTorus} (hx : x ∈ (oldMap c).source)
    (hy : y ∈ (newMap c).source) (h : oldMap c x = newMap c y) :
    x ∈ (c.coord 0).source ∧ c.coord 0 x ≠ 0 ∧ y ∈ (torusCoordinates.coord 0).source ∧
      torusCoordinates.coord 0 y = (c.coord 0 x)⁻¹ := by
  obtain ⟨h1, h2, h3, h4⟩ := ConformalSewing.toRight_eq_symm_inv_coord (z := oldMap c x)
    ⟨(oldMap c).map_source hx, by rw [h]; exact (newMap c).map_source hy⟩
  change (oldMap c).symm (oldMap c x) ∈ _ at h1
  change c.coord 0 ((oldMap c).symm (oldMap c x)) ≠ 0 at h2
  change sewingRule (c.coord 0 ((oldMap c).symm (oldMap c x))) ∈ _ at h3
  change (newMap c).symm (oldMap c x) =
    (torusCoordinates.coord 0).symm (sewingRule (c.coord 0 ((oldMap c).symm (oldMap c x)))) at h4
  rw [(oldMap c).left_inv hx] at h1 h2 h3 h4
  rw [h, (newMap c).left_inv hy] at h4
  exact ⟨h1, h2, h4 ▸ (torusCoordinates.coord 0).map_target h3,
    h4 ▸ (torusCoordinates.coord 0).right_inv h3⟩

/-- A point of the old piece near the puncture is a point of the torus piece. -/
theorem oldMap_mem_newMap_target {x : X} (hx : x ∈ (oldMap c).source)
    (hxc : x ∈ (c.coord 0).source) : oldMap c x ∈ (newMap c).target := by
  by_contra h
  obtain ⟨x', he, hx'⟩ := ConformalSewing.exists_eq_inl_of_notMem_toRight_source
    (c := c) (i := 0) (d := torusCoordinates) (j := 0) (z := oldMap c x) h
  refine hx' ?_
  have h1 : (oldMap c).symm (oldMap c x) = x'.1 := by rw [he]; rfl
  rw [(oldMap c).left_inv hx] at h1
  exact h1 ▸ hxc

/-- The gluing rule. -/
theorem oldMap_eq_newMap {x : X} (hx : x ∈ (oldMap c).source) (hxc : x ∈ (c.coord 0).source) :
    oldMap c x = newMap c ((torusCoordinates.coord 0).symm (c.coord 0 x)⁻¹) := by
  have h := oldMap_mem_newMap_target c hx hxc
  obtain ⟨-, -, hy, hy'⟩ := coord_of_oldMap_eq_newMap c hx ((newMap c).map_target h)
    ((newMap c).right_inv h).symm
  rw [← hy', (torusCoordinates.coord 0).left_inv hy, (newMap c).right_inv h]

/-- A point of the torus outside the chart at the puncture is not a point of the old piece. -/
theorem newMap_notMem_oldMap_target {y : AngleTorus} (hy : y ∈ (newMap c).source)
    (hyT : y ∉ (torusCoordinates.coord 0).source) : newMap c y ∉ (oldMap c).target := fun h =>
  hyT (coord_of_oldMap_eq_newMap c ((oldMap c).map_target h) hy ((oldMap c).right_inv h)).2.2.1

/-- A point of the old piece is a point of the new piece only near the puncture. -/
theorem mem_coord_source_of_mem_newMap_target {x : X} (hx : x ∈ (oldMap c).source)
    (h : oldMap c x ∈ (newMap c).target) : x ∈ (c.coord 0).source :=
  (coord_of_oldMap_eq_newMap c hx ((newMap c).map_target h) ((newMap c).right_inv h).symm).1

/-- The image of a set of the old piece misses the torus outside the chart at the puncture. -/
theorem oldMap_notMem_newMap_image {x : X} (hx : x ∈ (oldMap c).source) {T : Set AngleTorus}
    (hT : Disjoint (torusCoordinates.coord 0).source T) (hc : (c.coord 0).target = ball 0 4) :
    oldMap c x ∉ newMap c '' T := by
  rintro ⟨y, hy, he⟩
  have hyT : y ∉ (torusCoordinates.coord 0).source := fun h => Set.disjoint_left.1 hT h hy
  have hys : y ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates hyT
  exact newMap_notMem_oldMap_target c hys hyT (he ▸ (oldMap c).map_source hx)

/-- **Components of the model.**  Let closed sets `A` of `X` and `T` of the torus avoid the
coordinate discs, with the torus connected without `T`.  If every component of `X` without `A`
holds exactly one of the points `w`, all outside the disc, then so does every component of the
model without the images of `A` and `T`. -/
theorem existsUnique_mem_component [CompactSpace X] {ι : Type*} {w : ι → X} {A : Set X} {T : Set AngleTorus}
    (hc : (c.coord 0).target = ball 0 4) (hA : IsClosed A)
    (hAs : Disjoint (c.coord 0).source A) (hw : ∀ m, w m ∉ (c.coord 0).source) (hT : IsClosed T)
    (hTs : Disjoint (torusCoordinates.coord 0).source T) (hTc : IsPreconnected Tᶜ)
    (hone : ∀ p ∉ A, ∃! m, w m ∈ connectedComponentIn Aᶜ p) {p : ModelSurface c}
    (hp : p ∉ oldMap c '' A ∪ newMap c '' T) :
    ∃! m, oldMap c (w m) ∈ connectedComponentIn (oldMap c '' A ∪ newMap c '' T)ᶜ p := by
  classical
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  set U : Set (ModelSurface c) := (oldMap c '' A ∪ newMap c '' T)ᶜ with hU
  set s := c.point 0
  set R := connectedComponentIn Aᶜ s with hR
  have hsA : s ∉ A := fun h => Set.disjoint_left.1 hAs (c.point_mem 0) h
  have hAopen : IsOpen Aᶜ := hA.isOpen_compl
  have hcR : (c.coord 0).source ⊆ R := by
    refine IsPreconnected.subset_connectedComponentIn ?_ (c.point_mem 0)
      fun x hx h => Set.disjoint_left.1 hAs hx h
    rw [← (c.coord 0).symm_image_target_eq_source, hc]
    exact (convex_ball _ _).isPreconnected.image _ (by rw [← hc]; exact (c.coord 0).continuousOn_symm)
  have hAsrc : A ⊆ (oldMap c).source := fun x hx => by
    rw [oldMap_source]
    exact notMem_small_disc c fun h => Set.disjoint_left.1 hAs h hx
  have hTsrc : T ⊆ (newMap c).source := fun y hy => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates fun h => Set.disjoint_left.1 hTs h hy
  have hmemU : ∀ x ∈ (oldMap c).source, oldMap c x ∈ U ↔ x ∉ A := by
    intro x hx
    refine ⟨fun h hxA => h (Or.inl (mem_image_of_mem _ hxA)), fun hxA => ?_⟩
    rintro (⟨x', hx', he⟩ | h)
    · exact hxA ((oldMap c).injOn (hAsrc hx') hx he ▸ hx')
    · exact oldMap_notMem_newMap_image c hx hTs hc h
  -- the component of the old surface under a point of `U`
  set G : ModelSurface c → Set X := fun q =>
    if q ∈ (oldMap c).target then connectedComponentIn Aᶜ ((oldMap c).symm q) else R with hG
  have hGnew : ∀ q ∈ (newMap c).target, G q = R := by
    intro q hq
    by_cases h : q ∈ (oldMap c).target
    · have hx := mem_coord_source_of_mem_newMap_target c ((oldMap c).map_target h)
        (by rwa [(oldMap c).right_inv h])
      rw [hG]
      simp only [if_pos h]
      exact (connectedComponentIn_eq (hcR hx)).symm
    · rw [hG]
      simp only [if_neg h]
  have hloc : ∀ q ∈ U, ∀ᶠ q' in 𝓝 q, G q' = G q := by
    intro q hq
    by_cases hn : q ∈ (newMap c).target
    · filter_upwards [(newMap c).open_target.mem_nhds hn] with q' hq'
      rw [hGnew q hn, hGnew q' hq']
    · have ho := (mem_oldMap_target_or c q).resolve_right hn
      have hxA : (oldMap c).symm q ∈ Aᶜ :=
        (hmemU _ ((oldMap c).map_target ho)).1 (by rwa [(oldMap c).right_inv ho])
      filter_upwards [(oldMap c).open_target.mem_nhds ho,
        ((oldMap c).continuousAt_symm ho).preimage_mem_nhds
          (hAopen.connectedComponentIn.mem_nhds (mem_connectedComponentIn hxA))] with q' hq' hmem
      simp only [hG, if_pos hq', if_pos ho]
      exact (connectedComponentIn_eq hmem).symm
  have hUo : IsOpen U := by
    refine ((IsClosed.union ?_ ?_)).isOpen_compl
    · exact ((hA.isCompact).image_of_continuousOn ((oldMap c).continuousOn.mono hAsrc)).isClosed
    · exact (hT.isCompact.image_of_continuousOn ((newMap c).continuousOn.mono hTsrc)).isClosed
  set C := G p with hC
  have hsame : connectedComponentIn U p ⊆ {q | G q = C} := by
    have hop : ∀ P : Set X → Prop, IsOpen {q | q ∈ U ∧ P (G q)} := fun P => by
      refine isOpen_iff_mem_nhds.2 fun q hq => ?_
      filter_upwards [hUo.mem_nhds hq.1, hloc q hq.1] with q' hq' he
      exact ⟨hq', he ▸ hq.2⟩
    have h := (isPreconnected_connectedComponentIn (x := p) (F := U)).subset_left_of_subset_union
      (hop (· = C)) (hop (· ≠ C))
      (Set.disjoint_left.2 fun q h1 h2 => h2.2 h1.2)
      (fun q hq => by
        by_cases h : G q = C
        exacts [Or.inl ⟨connectedComponentIn_subset _ _ hq, h⟩,
          Or.inr ⟨connectedComponentIn_subset _ _ hq, h⟩])
      ⟨p, mem_connectedComponentIn hp, hp, rfl⟩
    exact h.trans fun q hq => hq.2
  -- the component `C` has a point `x₀` and is reached from `p` inside `U`
  have hold : ∀ x₀ ∉ A, ∀ x ∈ connectedComponentIn Aᶜ x₀, x ∈ (oldMap c).source →
      ∀ x' ∈ connectedComponentIn Aᶜ x₀, x' ∈ (oldMap c).source →
        ∃ P : Set (ModelSurface c), IsPreconnected P ∧ P ⊆ U ∧ oldMap c x ∈ P ∧
          oldMap c x' ∈ P := by
    intro x₀ hx₀ x hx hxs x' hx' hxs'
    refine ⟨oldMap c '' (connectedComponentIn Aᶜ x₀ \ (c.coord 0).symm '' closedBall 0 (1 / 4)),
      ?_, ?_, ⟨x, ⟨hx, by rw [oldMap_source] at hxs; exact hxs⟩, rfl⟩,
      ⟨x', ⟨hx', by rw [oldMap_source] at hxs'; exact hxs'⟩, rfl⟩⟩
    · refine IsPreconnected.image ?_ _
        ((oldMap c).continuousOn.mono fun y hy => by rw [oldMap_source]; exact hy.2)
      by_cases hR' : s ∈ connectedComponentIn Aᶜ x₀
      · exact isPreconnected_sdiff_disc (c.coord 0) hc (by norm_num) (by norm_num)
          hAopen.connectedComponentIn isPreconnected_connectedComponentIn
          (by rw [connectedComponentIn_eq hR']; exact hcR)
      · rw [sdiff_eq_left.2 (Set.disjoint_left.2 fun y hy hy' => hR' ?_)]
        · exact isPreconnected_connectedComponentIn
        · obtain ⟨v, hv, rfl⟩ := hy'
          have hyR := hcR ((c.coord 0).map_target (hc ▸ closedBall_subset_ball (by norm_num) hv))
          rw [connectedComponentIn_eq hy, ← connectedComponentIn_eq hyR]
          exact mem_connectedComponentIn hsA
    · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
      exact (hmemU y (by rw [oldMap_source]; exact hys)).2 (connectedComponentIn_subset _ _ hy)
  obtain ⟨x₀, hx₀, hCx, hreach⟩ : ∃ x₀, x₀ ∉ A ∧ C = connectedComponentIn Aᶜ x₀ ∧
      ∀ x ∈ C, x ∈ (oldMap c).source → oldMap c x ∈ connectedComponentIn U p := by
    by_cases hn : p ∈ (newMap c).target
    · refine ⟨s, hsA, hGnew p hn, fun x hx hxs => ?_⟩
      have hCR : C = R := hGnew p hn
      -- a point of the neck joins the torus to `C`
      have h1 : (1 : ℂ) ∈ (c.coord 0).target := by rw [hc]; simp
      have hns : (c.coord 0).symm 1 ∈ (c.coord 0).source := (c.coord 0).map_target h1
      have hno : (c.coord 0).symm 1 ∈ (oldMap c).source := by
        rw [oldMap_source]
        rintro ⟨v, hv, he⟩
        rw [← (c.coord 0).symm.injOn h1
          (show v ∈ (c.coord 0).target by rw [hc]; exact closedBall_subset_ball (by norm_num) hv)
          he.symm, mem_closedBall_zero_iff] at hv
        norm_num at hv
      obtain ⟨P, hPc, hPU, hP1, hPx⟩ := hold s hsA _ (hcR hns) hno x (show x ∈ connectedComponentIn Aᶜ s by rw [← hR, ← hCR]; exact hx) hxs
      set Q := newMap c '' (Tᶜ \ (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4)) with hQ
      have hsrcT : ∀ y ∈ Tᶜ \ (torusCoordinates.coord 0).symm '' closedBall 0 (1 / 4),
          y ∈ (newMap c).source := fun y hy => by rw [newMap_source c hc]; exact hy.2
      have hQc : IsPreconnected Q :=
        (isPreconnected_sdiff_disc (torusCoordinates.coord 0) torusCoordinates_target
          (by norm_num) (by norm_num) hT.isOpen_compl hTc
          fun y hy h => Set.disjoint_left.1 hTs hy h).image _ ((newMap c).continuousOn.mono hsrcT)
      have hQU : Q ⊆ U := by
        rintro _ ⟨y, hy, rfl⟩ (⟨x', hx', he⟩ | ⟨y', hy', he⟩)
        · exact Set.disjoint_left.1 hAs
            (coord_of_oldMap_eq_newMap c (hAsrc hx') (hsrcT y hy) he).1 hx'
        · exact hy.1 ((newMap c).injOn (hTsrc hy') (hsrcT y hy) he ▸ hy')
      have hnew : ∀ y ∈ (newMap c).source, newMap c y ∈ U → newMap c y ∈ Q := fun y hy hyU =>
        ⟨y, ⟨fun h => hyU (Or.inr (mem_image_of_mem _ h)),
          by rw [newMap_source c hc] at hy; exact hy⟩, rfl⟩
      have hnt := oldMap_mem_newMap_target c hno hns
      have hcommon : oldMap c ((c.coord 0).symm 1) ∈ Q := by
        have := hnew _ ((newMap c).map_target hnt) (by rw [(newMap c).right_inv hnt]; exact hPU hP1)
        rwa [(newMap c).right_inv hnt] at this
      have hpQ : p ∈ Q := by
        have := hnew _ ((newMap c).map_target hn) (by rw [(newMap c).right_inv hn]; exact hp)
        rwa [(newMap c).right_inv hn] at this
      exact (IsPreconnected.union _ hcommon hP1 hQc hPc).subset_connectedComponentIn
        (Or.inl hpQ) (union_subset hQU hPU) (Or.inr hPx)
    · have ho := (mem_oldMap_target_or c p).resolve_right hn
      have hxs := (oldMap c).map_target ho
      have hxA : (oldMap c).symm p ∉ A := (hmemU _ hxs).1 (by rwa [(oldMap c).right_inv ho])
      have hCp : C = connectedComponentIn Aᶜ ((oldMap c).symm p) := by
        simp only [hC, hG, if_pos ho]
      refine ⟨_, hxA, hCp, fun x hx hxs' => ?_⟩
      obtain ⟨P, hPc, hPU, hPp, hPx⟩ :=
        hold _ hxA _ (mem_connectedComponentIn hxA) hxs x (hCp ▸ hx) hxs'
      rw [(oldMap c).right_inv ho] at hPp
      exact hPc.subset_connectedComponentIn hPp hPU hPx
  obtain ⟨m, hm, huniq⟩ := hone x₀ hx₀
  have hwsrc : ∀ m, w m ∈ (oldMap c).source := fun m => by
    rw [oldMap_source]; exact notMem_small_disc c (hw m)
  refine ⟨m, hreach _ (hCx ▸ hm) (hwsrc m), fun m' hm' => huniq m' ?_⟩
  have hG' : G (oldMap c (w m')) = C := hsame hm'
  simp only [hG, if_pos ((oldMap c).map_source (hwsrc m')), (oldMap c).left_inv (hwsrc m')] at hG'
  rw [← hCx, ← hG']
  exact mem_connectedComponentIn ((hmemU _ (hwsrc m')).1 (connectedComponentIn_subset _ _ hm'))

end FloerAnalysis.Stab
