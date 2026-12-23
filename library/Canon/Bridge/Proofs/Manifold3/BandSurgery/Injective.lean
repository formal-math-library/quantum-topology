/-
Compressing a surface of a map to the circle to a cut surface that is no more complex.
-/
import Canon.Bridge.Proofs.Surface.CompressedComponent
import Canon.Manifold3.Hierarchy.Proofs.Bounded.ComponentCut

/-!
# From a surface of a map to a cut surface

A map to the circle with a lift off a surface has one off the compressed surface too: in the
chart of the compression the lift is shifted by one constant inside the band and one outside.
Compressing the component that carries a map without lift on the boundary until it is injective
gives a cut surface, no component having gained in `-χ`, and on which every map with a lift on
the given surface keeps one.

## Main results

* `Canon.IsCompressionChart.exists_lift_compressed`
* `Canon.IsCompressionChart.exists_lift_on_compressed`
* `NormalSurfaces.Haken.Hierarchy.exists_isCutSurface_neg_eulerChar_le`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

namespace Canon.IsCompressionChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M]
  {S : Set M} {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2) × ℝ) M}

/-- A map to the circle with a lift off a surface has a lift off the compressed surface. -/
theorem exists_lift_compressed (he : IsCompressionChart S e) (hS : IsClosed S) (f : C(M, Circle))
    {θ : M → ℝ}
    (hθ : ContinuousOn θ Sᶜ) (hθf : ∀ x ∉ S, Circle.exp (θ x) = f x) :
    ∃ θ' : M → ℝ, ContinuousOn θ' (compressed S e)ᶜ ∧
      ∀ x ∉ compressed S e, Circle.exp (θ' x) = f x := by
  classical
  let E2 := EuclideanSpace ℝ (Fin 2)
  -- a lift on the source
  have : ContractibleSpace e.source :=
    he.isConvex_source.contractibleSpace ⟨(0, 0), he.mem_source (by simp) (by simp)⟩
  have : LocallyPathConnectedSpace e.source := e.open_source.locallyPathConnectedSpace
  obtain ⟨Λ, hΛ⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨fun p : e.source => e p, e.continuousOn.domRestrict⟩)
    ⟨(0, 0), he.mem_source (by simp) (by simp)⟩ _ (Circle.exp_arg _) |>.exists
  let L : E2 × ℝ → ℝ := extend Subtype.val Λ 0
  have hL : ContinuousOn L e.source := continuousOn_iff_continuous_domRestrict.2
    (Λ.continuous.congr fun p => (Subtype.val_injective.extend_apply Λ 0 p).symm)
  have hLf : ∀ p ∈ e.source, Circle.exp (L p) = f (e p) := fun p hp =>
    (congrArg Circle.exp (Subtype.val_injective.extend_apply Λ 0 ⟨p, hp⟩)).trans
      (congrFun hΛ.2 ⟨p, hp⟩)
  -- the two sides of the band
  let inner : Set (E2 × ℝ) := ball 0 1 ×ˢ Ioo (-1) 1
  let outer : Set (E2 × ℝ) := {q | ‖q.1‖ ∈ Ioo 1 2 ∧ q.2 ∈ Ioo (-1 : ℝ) 1}
  have hin : ∀ p ∈ inner, p ∈ e.source ∧ e p ∉ S := fun p hp => by
    have h1 : ‖p.1‖ < 1 := mem_ball_zero_iff.1 hp.1
    have hs := he.mem_source (h1.trans one_lt_two) (abs_lt.2 hp.2)
    exact ⟨hs, fun h => h1.ne ((he.mem_iff p hs).1 h)⟩
  have hout : ∀ p ∈ outer, p ∈ e.source ∧ e p ∉ S := fun p hp => by
    have hs := he.mem_source hp.1.2 (abs_lt.2 hp.2)
    exact ⟨hs, fun h => hp.1.1.ne' ((he.mem_iff p hs).1 h)⟩
  have hconst : ∀ A : Set (E2 × ℝ), IsPreconnected A → (∀ p ∈ A, p ∈ e.source ∧ e p ∉ S) →
      ∃ c, Circle.exp c = 1 ∧ ∀ p ∈ A, θ (e p) = L p + c := fun A hA hAS => by
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, Circle.exp_zero, fun p hp => hp.elim⟩
    refine ⟨θ (e a) - L a, by
      rw [Circle.exp_sub, hθf _ (hAS a ha).2, hLf a (hAS a ha).1, div_self'], fun p hp => ?_⟩
    have := NormalSurfaces.Haken.Hierarchy.sub_eq_sub_of_circleExp_eqOn hA
      (θ := fun q => θ (e q)) (η := L)
      (hθ.comp (e.continuousOn.mono fun q hq => (hAS q hq).1) fun q hq => (hAS q hq).2)
      (hL.mono fun q hq => (hAS q hq).1)
      (fun q hq => (hθf _ (hAS q hq).2).trans (hLf q (hAS q hq).1).symm) ha hp
    linarith
  obtain ⟨cin, hcin, hθin⟩ := hconst inner ((convex_ball _ _).prod (convex_Ioo _ _)).isPreconnected
    hin
  obtain ⟨cout, hcout, hθout⟩ := hconst outer (isPathConnected_shell zero_le_one one_lt_two
    ((convex_Ioo (-1 : ℝ) 1).isPathConnected (nonempty_Ioo.mpr (by norm_num)))
    ).isConnected.isPreconnected hout
  let g : E2 × ℝ → ℝ := fun p => ‖p.1‖ ^ 2 - compressionProfile p.2
  let K : Set M := e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4))
  let θ' : M → ℝ := fun x =>
    if x ∈ e.target then L (e.symm x) + if g (e.symm x) < 0 then cin else cout else θ x
  -- off the core the new lift is the old one
  have hold : ∀ x ∉ K, x ∉ S → θ' x = θ x := fun x hxK hxS => by
    by_cases hxt : x ∈ e.target
    swap
    · exact if_neg hxt
    have hp := e.map_target hxt
    obtain ⟨hp2, hpt⟩ := he.norm_lt_of_mem_source hp
    have h1 : ‖(e.symm x).1‖ ≠ 1 := fun h =>
      hxS (e.right_inv hxt ▸ (he.mem_iff _ hp).2 h)
    simp only [θ', if_pos hxt]
    conv_rhs => rw [← e.right_inv hxt]
    rcases h1.lt_or_gt with h | h
    · have h34 : 3 / 4 < |(e.symm x).2| := not_le.1 fun hle =>
        hxK ⟨_, ⟨mem_closedBall_zero_iff.2 h.le, abs_le.1 hle⟩, e.right_inv hxt⟩
      rw [if_pos (show g (e.symm x) < 0 by
        simp only [g, compressionProfile.eq_one h34.le]
        nlinarith [norm_nonneg (e.symm x).1]), hθin _ ⟨mem_ball_zero_iff.2 h, abs_lt.1 hpt⟩]
    · rw [if_neg (show ¬ g (e.symm x) < 0 by
        simp only [g, not_lt]
        nlinarith [compressionProfile.le_one (e.symm x).2]),
        hθout _ ⟨⟨h, hp2⟩, abs_lt.1 hpt⟩]
  refine ⟨θ', fun x hx => ContinuousAt.continuousWithinAt ?_, fun x hx => ?_⟩
  · by_cases hxt : x ∈ e.target
    · have hne : g (e.symm x) ≠ 0 := by
        rw [← e.right_inv hxt, mem_compl_iff, mem_compressed_iff (e.map_target hxt)] at hx
        exact sub_ne_zero.2 hx
      have hg : ContinuousAt (fun y => g (e.symm y)) x :=
        ((continuous_fst.norm.pow 2).sub (compressionProfile.contDiff.continuous.comp
          continuous_snd)).continuousAt.comp (e.continuousAt_symm hxt)
      have hLs : ContinuousAt (fun y => L (e.symm y)) x :=
        (hL.continuousAt (e.open_source.mem_nhds (e.map_target hxt))).comp
          (e.continuousAt_symm hxt)
      have hev : ∀ᶠ y in 𝓝 x, (g (e.symm y) < 0 ↔ g (e.symm x) < 0) := by
        rcases hne.lt_or_gt with h | h
        · exact (hg.eventually_lt continuousAt_const h).mono fun y hy => iff_of_true hy h
        · exact (continuousAt_const.eventually_lt hg h).mono fun y hy =>
            iff_of_false hy.not_gt h.not_gt
      refine (hLs.add (continuousAt_const
        (y := if g (e.symm x) < 0 then cin else cout))).congr ?_
      filter_upwards [e.open_target.mem_nhds hxt, hev] with y hy hiff
      simp only [θ', if_pos hy, Pi.add_apply, hiff]
    · have hxK : x ∉ K := fun h => hxt (he.image_core_subset h)
      have hxS : x ∈ Sᶜ := fun h => hx ((he.mem_compressed_iff_of_notMem_core hxK).2 h)
      refine (hθ.continuousAt (hS.isOpen_compl.mem_nhds hxS)).congr ?_
      filter_upwards [hS.isOpen_compl.mem_nhds hxS,
        he.isClosed_image_core.isOpen_compl.mem_nhds hxK] with y hyS hyK
        using (hold y hyK hyS).symm
  · by_cases hxt : x ∈ e.target
    · show Circle.exp (θ' x) = f x
      simp only [θ', if_pos hxt, Circle.exp_add, hLf _ (e.map_target hxt), e.right_inv hxt]
      split_ifs <;> simp [hcin, hcout]
    · simp only [θ', if_neg hxt]
      exact hθf x fun h => hx ((mem_compressed_iff_of_notMem hxt).2 h)

/-- A map to the circle with a lift on a surface has a lift on the compressed surface. -/
theorem exists_lift_on_compressed (he : IsCompressionChart S e) (f : C(M, Circle)) {L : M → ℝ}
    (hL : ContinuousOn L S) (hLf : ∀ x ∈ S, Circle.exp (L x) = f x) :
    ∃ L' : M → ℝ, ContinuousOn L' (compressed S e) ∧
      ∀ x ∈ compressed S e, Circle.exp (L' x) = f x := by
  classical
  let E2 := EuclideanSpace ℝ (Fin 2)
  have : ContractibleSpace e.source :=
    he.isConvex_source.contractibleSpace ⟨(0, 0), he.mem_source (by simp) (by simp)⟩
  have : LocallyPathConnectedSpace e.source := e.open_source.locallyPathConnectedSpace
  obtain ⟨Λ, hΛ⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (f.comp ⟨fun p : e.source => e p, e.continuousOn.domRestrict⟩)
    ⟨(0, 0), he.mem_source (by simp) (by simp)⟩ _ (Circle.exp_arg _) |>.exists
  let l : E2 × ℝ → ℝ := extend Subtype.val Λ 0
  have hl : ContinuousOn l e.source := continuousOn_iff_continuous_domRestrict.2
    (Λ.continuous.congr fun p => (Subtype.val_injective.extend_apply Λ 0 p).symm)
  have hlf : ∀ p ∈ e.source, Circle.exp (l p) = f (e p) := fun p hp =>
    (congrArg Circle.exp (Subtype.val_injective.extend_apply Λ 0 ⟨p, hp⟩)).trans
      (congrFun hΛ.2 ⟨p, hp⟩)
  -- the band of the surface in the chart
  let A : Set (E2 × ℝ) := sphere 0 1 ×ˢ Ioo (-1) 1
  have hAS : ∀ p ∈ A, p ∈ e.source ∧ e p ∈ S := fun p hp => by
    have h1 : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.1 hp.1
    have hs := he.mem_source (by rw [h1]; exact one_lt_two) (abs_lt.2 hp.2)
    exact ⟨hs, (he.mem_iff p hs).2 h1⟩
  have hA : IsPreconnected A := (((isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (0 : E2)
      zero_le_one).prod
      ((convex_Ioo (-1 : ℝ) 1).isPathConnected (nonempty_Ioo.mpr (by norm_num))))
        ).isConnected.isPreconnected
  have hA0 : ((EuclideanSpace.single (0 : Fin 2) 1 : E2), (0 : ℝ)) ∈ A :=
    ⟨mem_sphere_zero_iff_norm.2 (by simp [E2]), by norm_num⟩
  obtain ⟨c, hc, hLc⟩ : ∃ c, Circle.exp c = 1 ∧ ∀ p ∈ A, L (e p) = l p + c := by
    refine ⟨L (e (EuclideanSpace.single (0 : Fin 2) 1, 0)) -
      l (EuclideanSpace.single (0 : Fin 2) 1, 0), by
      rw [Circle.exp_sub, hLf _ (hAS _ hA0).2, hlf _ (hAS _ hA0).1, div_self'], fun p hp => ?_⟩
    have := NormalSurfaces.Haken.Hierarchy.sub_eq_sub_of_circleExp_eqOn hA
      (θ := fun q => L (e q)) (η := l)
      (hL.comp (e.continuousOn.mono fun q hq => (hAS q hq).1) fun q hq => (hAS q hq).2)
      (hl.mono fun q hq => (hAS q hq).1)
      (fun q hq => (hLf _ (hAS q hq).2).trans (hlf q (hAS q hq).1).symm) hA0 hp
    linarith
  let L' : M → ℝ := fun x => if x ∈ e.target then l (e.symm x) + c else L x
  have hold : ∀ y ∈ S, L' y = L y := fun y hy => by
    by_cases hyt : y ∈ e.target
    · have hp := e.map_target hyt
      simp only [L', if_pos hyt]
      conv_rhs => rw [← e.right_inv hyt]
      refine (hLc _ ⟨mem_sphere_zero_iff_norm.2 ((he.mem_iff _ hp).1 ?_),
        abs_lt.1 (he.norm_lt_of_mem_source hp).2⟩).symm
      rwa [e.right_inv hyt]
    · exact if_neg hyt
  refine ⟨L', fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxt : x ∈ e.target
    · refine (ContinuousAt.congr (((hl.continuousAt (e.open_source.mem_nhds
        (e.map_target hxt))).comp (e.continuousAt_symm hxt)).add (continuousAt_const (y := c)))
        ?_).continuousWithinAt
      filter_upwards [e.open_target.mem_nhds hxt] with y hy
      simp only [L', if_pos hy, Pi.add_apply, comp_apply]
    · have hxK : x ∉ e '' (closedBall 0 1 ×ˢ Icc (-(3 / 4)) (3 / 4)) := fun h =>
        hxt (he.image_core_subset h)
      have hxS := (he.mem_compressed_iff_of_notMem_core hxK).1 hx
      have hev : ∀ᶠ y in 𝓝[compressed S e] x, y ∈ S :=
        eventually_nhdsWithin_iff.2 ((he.isClosed_image_core.isOpen_compl.eventually_mem hxK).mono
          fun y hy hyc => (he.mem_compressed_iff_of_notMem_core hy).1 hyc)
      have h : Tendsto L (𝓝[compressed S e] x) (𝓝 (L x)) :=
        (hL x hxS).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨nhdsWithin_le_nhds, hev⟩)
      show Tendsto L' _ (𝓝 (L' x))
      rw [hold x hxS]
      exact h.congr' (hev.mono fun y hy => (hold y hy).symm)
  · by_cases hxt : x ∈ e.target
    · simp only [L', if_pos hxt, Circle.exp_add, hc, mul_one, hlf _ (e.map_target hxt),
        e.right_inv hxt]
    · simp only [L', if_neg hxt]
      exact hLf x ((mem_compressed_iff_of_notMem hxt).1 hx)

end Canon.IsCompressionChart

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A surface with a map to the circle that lifts off it and not on the boundary, whose components
have `-χ` at most `c`, gives a cut surface with `-χ` at most `c`, on which the maps with a lift
on the surface keep one. -/
theorem exists_isCutSurface_neg_eulerChar_le (o : Manifold.Orientation (𝓡∂ 3) M) {T : Set M}
    (hT : IsSmoothTwoSidedSurface T) (f : C(M, Circle)) {θ : M → ℝ} (hθ : ContinuousOn θ Tᶜ)
    (hθf : ∀ x ∉ T, Circle.exp (θ x) = f x)
    (hno : ¬ ∃ L : M → ℝ, ContinuousOn L (manifoldBoundary 3 M) ∧
      ∀ x ∈ manifoldBoundary 3 M, Circle.exp (L x) = f x)
    {c : ℤ} (hc : ∀ x ∈ T, ∀ a : ℤ, HasEulerChar (connectedComponentIn T x) a → -a ≤ c) :
    ∃ U : Set M, IsCutSurface U ∧ (∃ a : ℤ, HasEulerChar U a ∧ -a ≤ c) ∧
      ∀ g : C(M, Circle), (∃ L : M → ℝ, ContinuousOn L T ∧ ∀ x ∈ T, Circle.exp (L x) = g x) →
        ∃ L : M → ℝ, ContinuousOn L U ∧ ∀ x ∈ U, Circle.exp (L x) = g x := by
  classical
  induction hm : surfaceMeasure T using WellFoundedLT.induction generalizing T f θ with
  | _ m ih =>
    let 𝒞 : Finset (Set M) := hT.finite_components.toFinset
    have h𝒞 : ∀ C ∈ 𝒞, ∃ x ∈ T, connectedComponentIn T x = C := fun C hC =>
      hT.finite_components.mem_toFinset.1 hC
    have hunion : ⋃₀ (𝒞 : Set (Set M)) = T := by
      ext x
      rw [Finite.coe_toFinset]
      constructor
      · rintro ⟨_, ⟨y, -, rfl⟩, hxC⟩
        exact connectedComponentIn_subset _ _ hxC
      · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
    obtain ⟨C, hC, f', θ', hθ', hθ'f, hno'⟩ := exists_lift_off_one 𝒞
      (fun C hC => by
        obtain ⟨x, -, rfl⟩ := h𝒞 C hC
        exact (hT.isClosed_component x).1)
      (by
        intro C hC C' hC' hne
        obtain ⟨x, -, rfl⟩ := h𝒞 C hC
        obtain ⟨y, -, rfl⟩ := h𝒞 C' hC'
        exact disjoint_left.2 fun z hz hz' => hne
          ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm))
      (K := manifoldBoundary 3 M) f (θ := θ) (by rw [hunion]; exact hθ)
      (by rw [hunion]; exact hθf) hno
    obtain ⟨x, hx, rfl⟩ := h𝒞 C hC
    set C := connectedComponentIn T x
    have hCs : IsSmoothTwoSidedSurface C := hT.component x
    have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hx
    have hCb : (C ∩ manifoldBoundary 3 M).Nonempty := nonempty_iff_ne_empty.2 fun he =>
      hno' ⟨θ', hθ'.mono fun y hy hyC => he.le ⟨hyC, hy⟩,
        fun y hy => hθ'f y fun hyC => he.le ⟨hyC, hy⟩⟩
    obtain ⟨a, ha, -⟩ := hCs.exists_hasEulerChar o hCc
    by_cases hinj : IsPi1Injective C
    · exact ⟨C, ⟨hCs, hinj, hCc, hCb, f', ⟨θ', hθ', hθ'f⟩, hno'⟩, ⟨a, ha, hc x hx a ha⟩,
        fun g ⟨L, hL, hLg⟩ => ⟨L, hL.mono (connectedComponentIn_subset T x),
          fun y hy => hLg y (connectedComponentIn_subset T x hy)⟩⟩
    have hle : surfaceMeasure C ≤ surfaceMeasure T := by
      by_cases he : T ⊆ C
      · exact le_of_eq (congrArg surfaceMeasure
          (Subset.antisymm (connectedComponentIn_subset T x) he))
      · obtain ⟨z, hzT, hzC⟩ := not_subset.1 he
        have h := (hT.surfaceMeasure_diff_lt_of_isClosed (D := T \ C) (hT.isClosed_component x).2
          (by rw [Set.sdiff_sdiff_right_self]; exact hT.1.inter (hT.isClosed_component x).1)
          ⟨z, hzT, hzT, hzC⟩).2.le
        rwa [Set.sdiff_sdiff_right_self,
          inter_eq_right.2 (connectedComponentIn_subset T x)] at h
    obtain ⟨e, he, hC', hlt⟩ := hCs.exists_compressionChart_of_not_isPi1Injective hinj
    obtain ⟨θ'', hθ'', hθ''f⟩ := he.exists_lift_compressed hCs.1 f' hθ' hθ'f
    obtain ⟨U, hU, hUa, hUl⟩ := ih _ (hm ▸ hlt.trans_le hle) hC' f' hθ'' hθ''f hno'
      (fun y hy b hb => (he.neg_eulerChar_component_le o hCs hCc hC' ha hy hb).trans (hc x hx a ha))
      rfl
    exact ⟨U, hU, hUa, fun g ⟨L, hL, hLg⟩ => hUl g (he.exists_lift_on_compressed g
      (hL.mono (connectedComponentIn_subset T x))
      fun y hy => hLg y (connectedComponentIn_subset T x hy))⟩

end NormalSurfaces.Haken.Hierarchy

end
