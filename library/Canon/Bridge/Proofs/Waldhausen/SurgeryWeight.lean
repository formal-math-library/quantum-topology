import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCap
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapNonseparating
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.InnermostDisc

/-!
# Cutting a closed surface along a circle that bounds a disc

If the collared circle bounds a disc in a closed surface, then the surface cut along it and capped
is a sphere, made of the disc and one new point, beside a copy of the old surface.  So the weight
does not change; in particular cutting and capping never raises it.

* `WaldhausenSphere.IsCutAndCap.surfaceWeight_eq_of_boundsDiscIn`
* `WaldhausenSphere.IsCutAndCap.surfaceWeight_le`
-/

open Set Metric Filter Function Topology Canon

noncomputable section

namespace WaldhausenSphere

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [CompactSpace Y]
  {e : C(Circle × ℝ, X)} {he : IsOpenEmbedding e} {j : C(Collar.rest e, Y)} {p q : Y}

omit [CompactSpace X] in
/-- The interior of an embedded disc with rim the middle circle contains exactly one of the two
sides of the collar. -/
theorem side_dichotomy (hX : IsTopologicalManifoldWithBoundary 2 X)
    (hXb : manifoldBoundary 2 X = ∅) (he : IsOpenEmbedding e) {d : planeDisc → X}
    (hd : IsEmbedding d) (hrim : d '' {v | ‖v.1‖ = 1} = e '' (univ ×ˢ {0})) :
    (∀ u s, 0 < s → e (u, s) ∈ d '' {v | ‖v.1‖ < 1}) ∧
        (∀ u s, s < 0 → e (u, s) ∉ range d) ∨
      (∀ u s, s < 0 → e (u, s) ∈ d '' {v | ‖v.1‖ < 1}) ∧
        (∀ u s, 0 < s → e (u, s) ∉ range d) := by
  have := hX.t2Space
  set U : Set X := d '' {v | ‖v.1‖ < 1} with hU
  have hUo : IsOpen U := (isOpen_image_openDisc hX hd.continuous hd.injective).1
  have hcpt : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hDc : IsClosed (range d) := (isCompact_range hd.continuous).isClosed
  have hcov : range d ⊆ U ∪ e '' (univ ×ˢ {0}) := by
    rintro _ ⟨v, rfl⟩
    rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv | hv
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr (hrim.subset ⟨v, hv, rfl⟩)
  have : PreconnectedSpace Circle :=
    (Circle.exp_surjective.connectedSpace Circle.exp.continuous).toPreconnectedSpace
  have hside : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
      (∀ u s, s ∈ J → e (u, s) ∈ U) ∨ (∀ u s, s ∈ J → e (u, s) ∉ range d) := by
    intro J hJ h0
    by_contra hn
    push Not at hn
    obtain ⟨⟨u, s, hs, hus⟩, u', s', hs', hus'⟩ := hn
    have hsw : ∀ z ∈ (univ : Set Circle) ×ˢ J, e z ∉ e '' (univ ×ˢ {0}) := by
      rintro ⟨v, t⟩ ht ⟨z, hz, hze⟩
      obtain rfl := he.injective hze
      exact h0 ((show t = 0 from hz.2) ▸ ht.2)
    have hpc : IsPreconnected (e '' (univ ×ˢ J)) :=
      (isPreconnected_univ.prod hJ).image _ e.continuous.continuousOn
    refine hus ?_
    refine (hpc.subset_left_of_subset_union hUo hDc.isOpen_compl ?_ ?_ ?_
      (mem_image_of_mem e ⟨mem_univ u, hs⟩))
    · exact disjoint_compl_right.mono_left (image_subset_range _ _)
    · rintro _ ⟨z, hz, rfl⟩
      exact (em (e z ∈ range d)).imp (fun hzd => (hcov hzd).resolve_right (hsw z hz)) id
    · exact ⟨_, mem_image_of_mem e ⟨mem_univ u', hs'⟩,
        (hcov hus').resolve_right (hsw _ ⟨mem_univ u', hs'⟩)⟩
  rcases hside (Ioi 0) isPreconnected_Ioi (by simp) with hp | hp <;>
    rcases hside (Iio 0) isPreconnected_Iio (by simp) with hm | hm
  · exfalso
    have hrange : range d = U ∪ range e := by
      refine hcov.trans (union_subset_union_right _ (image_subset_range _ _)) |>.antisymm
        (union_subset (image_subset_range _ _) ?_)
      rintro _ ⟨⟨u, s⟩, rfl⟩
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · exact image_subset_range _ _ (hm u s hs)
      · exact image_subset_range _ _ (hrim.superset ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩)
      · exact image_subset_range _ _ (hp u s hs)
    have hDo : IsOpen (range d) := hrange ▸ hUo.union he.isOpen_range
    let v₀ : planeDisc := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hv₀ : v₀ ∈ manifoldBoundary 2 planeDisc :=
      mem_manifoldBoundary_closedBall_iff.2 (by simp [v₀])
    have := (mem_manifoldBoundary_iff_of_isOpenEmbedding
      (show IsOpenEmbedding d from ⟨hd, hDo⟩) v₀).2 hv₀
    exact hXb.subset this
  · exact Or.inl ⟨hp, hm⟩
  · exact Or.inr ⟨hm, hp⟩
  · exfalso
    let v₀ : planeDisc := ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨z, ⟨-, hz : z.2 = 0⟩, hze⟩ :=
      hrim.subset ⟨v₀, (by simp [v₀] : ‖v₀.1‖ = 1), rfl⟩
    -- the open disc comes arbitrarily close to its rim
    obtain ⟨O, hOo, hOR⟩ := hd.isInducing.isOpen_iff.1
      ((hd.continuous.isOpen_preimage _ he.isOpen_range))
    have hv : v₀ ∈ d ⁻¹' range e := ⟨z, hze⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (he.isOpen_range.preimage hd.continuous) v₀ hv
    set t : ℝ := max 0 (1 - r / 2)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t < 1 := max_lt one_pos (by linarith)
    let v : planeDisc := ⟨t • v₀.1, mem_closedBall_zero_iff.2 (by
      simp [norm_smul, v₀, abs_of_nonneg ht0, ht1.le])⟩
    have hvU : d v ∈ U := ⟨v, by simp [v, norm_smul, v₀, abs_of_nonneg ht0, ht1], rfl⟩
    obtain ⟨⟨u, s⟩, hus⟩ := hball (show dist v v₀ < r by
      rw [Subtype.dist_eq, dist_eq_norm, show v.1 - v₀.1 = (t - 1) • v₀.1 by
        simp [v, sub_smul], norm_smul, Real.norm_of_nonpos (by linarith),
        show ‖v₀.1‖ = 1 by simp [v₀]]
      linarith [le_max_right 0 (1 - r / 2)])
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · exact hm u s hs ⟨v, hus.symm⟩
    · obtain ⟨w, hw, hwe⟩ := hrim.superset ⟨(u, (0 : ℝ)), ⟨mem_univ _, rfl⟩, rfl⟩
      obtain ⟨v', hv', hv'e⟩ := hvU
      have := hd.injective (hv'e.trans (hus.symm.trans hwe.symm))
      exact (this ▸ hv' : ‖w.1‖ < 1).ne hw
    · exact hp u s hs ⟨v, hus.symm⟩

namespace IsCutAndCap

open Canon.IsCutAndCap

omit [CompactSpace X] [CompactSpace Y] in
/-- Turning the collar over exchanges the two new points. -/
theorem exists_flip (h : IsCutAndCap he j p q) :
    ∃ (e' : C(Circle × ℝ, X)) (he' : IsOpenEmbedding e') (j' : C(Collar.rest e', Y)),
      IsCutAndCap he' j' q p ∧ (∀ u s, e' (u, s) = e (u, -s)) ∧
      e' '' (univ ×ˢ {0}) = e '' (univ ×ˢ {0}) := by
  let ν : Circle × ℝ ≃ₜ Circle × ℝ := (Homeomorph.refl Circle).prodCongr (Homeomorph.neg ℝ)
  let e' : C(Circle × ℝ, X) := e.comp (ν : C(Circle × ℝ, Circle × ℝ))
  have hwall : e' '' (univ ×ˢ {0}) = e '' (univ ×ˢ {0}) := by
    rw [show ⇑e' = ⇑e ∘ ⇑ν from rfl, image_comp]
    congr 1
    ext ⟨u, s⟩
    simp [ν, Prod.ext_iff, eq_comm]
  let k : Collar.rest e' ≃ₜ Collar.rest e := Homeomorph.setCongr (by rw [Collar.rest, hwall])
  let j' : C(Collar.rest e', Y) := j.comp (k : C(Collar.rest e', Collar.rest e))
  have he' : IsOpenEmbedding e' := he.comp ν.isOpenEmbedding
  have hswap : ∀ {J J' : Set ℝ}, (∀ s, s ∈ J → -s ∈ J') →
      ∃ φ : Circle × J → Circle × J', Tendsto φ (towardWall J) (towardWall J') ∧
        ∀ z, (φ z).1 = z.1 ∧ ((φ z).2 : ℝ) = -(z.2 : ℝ) := fun {J J'} hJ => by
    refine ⟨fun z => (z.1, ⟨-(z.2 : ℝ), hJ _ z.2.2⟩), ?_, fun z => ⟨rfl, rfl⟩⟩
    refine tendsto_comap_iff.2 ?_
    simpa [Function.comp_def, towardWall] using
      (tendsto_comap (f := fun z : Circle × J => (z.2 : ℝ)) (x := 𝓝 (0 : ℝ))).neg
  refine ⟨e', he', j', ⟨h.isOpenEmbedding.comp k.isOpenEmbedding, h.ne.symm,
    h.mem_interior_right, h.mem_interior_left, ?_, ?_, ?_⟩, fun u s => rfl, hwall⟩
  · show range (j ∘ k) = _
    rw [range_comp, k.surjective.range_eq, image_univ, h.range_eq, Set.pair_comm]
  · obtain ⟨φ, hφ, hφ'⟩ := hswap (J := Ioi 0) (J' := Iio 0)
      (fun s hs => neg_neg_of_pos (show (0 : ℝ) < s from hs))
    refine (h.tendsto_right.comp hφ).congr fun z => congrArg j (Subtype.ext ?_)
    show e ((φ z).1, ((φ z).2 : ℝ)) = e (z.1, -(z.2 : ℝ))
    rw [(hφ' z).1, (hφ' z).2]
  · obtain ⟨φ, hφ, hφ'⟩ := hswap (J := Iio 0) (J' := Ioi 0)
      (fun s hs => neg_pos.2 (show s < (0 : ℝ) from hs))
    refine (h.tendsto_left.comp hφ).congr fun z => congrArg j (Subtype.ext ?_)
    show e ((φ z).1, ((φ z).2 : ℝ)) = e (z.1, -(z.2 : ℝ))
    rw [(hφ' z).1, (hφ' z).2]

/-- A circle bounding a disc on its positive side cuts a sphere of weight zero off a copy of the
surface. -/
theorem surfaceWeight_eq_of_disc_left (h : IsCutAndCap he j p q)
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hYb : manifoldBoundary 2 Y = ∅) {d : planeDisc → X}
    (hd : IsEmbedding d) (hrim : d '' {v | ‖v.1‖ = 1} = e '' (univ ×ˢ {0}))
    (hpos : ∀ u s, 0 < s → e (u, s) ∈ d '' {v | ‖v.1‖ < 1})
    (hneg : ∀ u s, s < 0 → e (u, s) ∉ range d) : surfaceWeight Y = surfaceWeight X := by
  classical
  have := hX.t2Space
  have := hY.t2Space
  have hcpt : CompactSpace planeDisc := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hUo := (isOpen_image_openDisc hX hd.continuous hd.injective).1
  have hinr : ∀ v : planeDisc, ‖v.1‖ < 1 → d v ∈ Collar.rest e := fun v hv hw => by
    obtain ⟨w, hw1, hwv⟩ := hrim.superset hw
    exact hv.ne (hd.injective hwv ▸ hw1)
  have hp_notMem : p ∉ range j := by rw [h.range_eq]; simp
  have hq_notMem : q ∉ range j := by rw [h.range_eq]; simp
  -- the parametrisation of the rim
  have hsph : ∀ v : planeDisc, ‖v.1‖ = 1 → ∃ u : Circle, e (u, 0) = d v := fun v hv => by
    obtain ⟨⟨u, s⟩, ⟨-, hs : s = 0⟩, hus⟩ := hrim.subset ⟨v, hv, rfl⟩
    exact ⟨u, hs ▸ hus⟩
  -- the disc with the point `p`
  let φ : planeDisc → Y := fun v => if hv : ‖v.1‖ < 1 then j ⟨d v, hinr v hv⟩ else p
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun v => by
    by_cases hv : ‖v.1‖ < 1
    · have hO : IsOpen {w : planeDisc | ‖w.1‖ < 1} := isOpen_lt (by fun_prop) continuous_const
      refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hv)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (j.continuous.comp ((hd.continuous.comp continuous_subtype_val).subtype_mk
        fun w => hinr w.1 w.2)).congr fun w => ?_
      simp only [comp_apply, domRestrict_apply, φ]
      rw [dif_pos (show ‖w.1.1‖ < 1 from w.2)]
    · intro V hV
      rw [show φ v = p from dif_neg hv] at hV
      obtain ⟨u₀, hu₀⟩ := hsph v ((mem_closedBall_zero_iff.1 v.2).antisymm (not_lt.1 hv))
      obtain ⟨ε, hε, hεV⟩ := h.exists_eps_left hV
      have hO : d ⁻¹' (e '' (univ ×ˢ Ioo (-ε) ε)) ∈ 𝓝 v :=
        hd.continuous.continuousAt.preimage_mem_nhds
          ((he.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)).mem_nhds
            ⟨(u₀, 0), ⟨mem_univ _, by simpa using hε⟩, hu₀⟩)
      refine Filter.mem_map.2 (mem_of_superset hO fun w hw => ?_)
      show φ w ∈ V
      by_cases hw1 : ‖w.1‖ < 1
      · obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := hw
        rw [show φ w = j ⟨d w, hinr w hw1⟩ from dif_pos hw1]
        rcases lt_trichotomy s 0 with hs0 | rfl | hs0
        · exact absurd ⟨w, hus.symm⟩ (hneg u s hs0)
        · exact absurd ⟨(u, 0), ⟨mem_univ _, rfl⟩, hus⟩ (hinr w hw1)
        · rw [show (⟨d w, hinr w hw1⟩ : Collar.rest e) =
            ⟨e (u, s), Collar.apply_mem_rest he u hs0.ne'⟩ from Subtype.ext hus.symm]
          exact hεV u s hs0 hs.2
      · rw [show φ w = p from dif_neg hw1]
        exact mem_of_mem_nhds hV
  set S : Set Y := range φ with hSdef
  have hS_mem : ∀ y, y ∈ S ↔ y = p ∨ ∃ x : Collar.rest e, (x : X) ∈ range d ∧ j x = y := fun y => by
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : ‖v.1‖ < 1
      · refine Or.inr ⟨⟨d v, hinr v hv⟩, mem_range_self v, ?_⟩
        simp only [φ, dif_pos hv]
      · exact Or.inl (dif_neg hv)
    · rintro (rfl | ⟨x, ⟨v, hv⟩, rfl⟩)
      · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, dif_neg (by simp)⟩
      · rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv1 | hv1
        · exact ⟨v, (dif_pos hv1).trans (congrArg j (Subtype.ext hv))⟩
        · obtain ⟨u, hu⟩ := hsph v hv1
          exact absurd ⟨(u, 0), ⟨mem_univ _, rfl⟩, hu.trans hv⟩ x.2
  have hSc : IsClosed S := (isCompact_range hφc).isClosed
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun y hy => by
    rcases (hS_mem y).1 hy with hyp | ⟨x, ⟨v, hv⟩, rfl⟩
    · rw [hyp]
      obtain ⟨U₀, hU₀, hU₀'⟩ := h.exists_nhds_side_left
      refine mem_of_superset (inter_mem hU₀ (isOpen_compl_singleton.mem_nhds h.ne)) ?_
      rintro z ⟨hz, hzq⟩
      by_cases hzp : z = p
      · exact hzp ▸ (hS_mem p).2 (Or.inl rfl)
      · obtain ⟨x, rfl⟩ : z ∈ range j := by
          rw [h.range_eq]
          exact fun hz' => hz'.elim hzp hzq
        obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := hU₀' x hz
        exact (hS_mem _).2 (Or.inr ⟨x, hus ▸ image_subset_range _ _ (hpos u s hs), rfl⟩)
    · refine mem_of_superset ((h.isOpenEmbedding.isOpenMap _
        (hUo.preimage continuous_subtype_val)).mem_nhds (mem_image_of_mem j ?_)) ?_
      · rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv1 | hv1
        · exact ⟨v, hv1, hv⟩
        · obtain ⟨u, hu⟩ := hsph v hv1
          exact absurd ⟨(u, 0), ⟨mem_univ _, rfl⟩, hu.trans hv⟩ x.2
      · rintro _ ⟨z, hz, rfl⟩
        exact (hS_mem _).2 (Or.inr ⟨z, image_subset_range _ _ hz, rfl⟩)
  have hSclopen : IsClopen S := ⟨hSc, hSo⟩
  have hpS : p ∈ S := (hS_mem p).2 (Or.inl rfl)
  have hqS : q ∉ S := fun hq => by
    rcases (hS_mem q).1 hq with hq | ⟨x, -, hx⟩
    exacts [h.ne hq.symm, hq_notMem ⟨x, hx⟩]
  have hjS : ∀ x : Collar.rest e, j x ∈ S → (x : X) ∈ range d := fun x hx => by
    rcases (hS_mem _).1 hx with hx | ⟨z, hz, hzx⟩
    exacts [absurd ⟨x, hx⟩ hp_notMem, h.isOpenEmbedding.injective hzx ▸ hz]
  -- the sphere has weight zero
  have hwS : surfaceWeight S = 0 := by
    have hSm := hY.of_isOpenEmbedding hSo.isOpenEmbedding_subtypeVal
    have := isCompact_iff_compactSpace.1 hSc.isCompact
    have : PathConnectedSpace planeDisc := isPathConnected_iff_pathConnectedSpace.1
      ((convex_closedBall _ _).isPathConnected (nonempty_closedBall.2 zero_le_one))
    have : PathConnectedSpace S :=
      (rangeFactorization_surjective (f := φ)).pathConnectedSpace (hφc.subtype_mk _)
    have : LocallyPathConnectedSpace S := hSm.locallyPathConnectedSpace
    have hSb : manifoldBoundary 2 S = ∅ := eq_empty_of_forall_notMem fun y hy =>
      hYb.subset ((mem_manifoldBoundary_subtype_iff hSo y).1 hy)
    let pS : S := ⟨p, hpS⟩
    have hpi : pS ∈ manifoldInterior 2 S :=
      (compl_empty_iff.1 hSb).symm ▸ mem_univ pS
    obtain ⟨hpc, hsurj⟩ := isPathConnected_compl_point_and_surjective hpi
    have := isPathConnected_iff_pathConnectedSpace.1 hpc
    -- the sphere less its point is the open disc
    let i : C(ball (0 : EuclideanSpace ℝ (Fin 2)) 1, ({pS}ᶜ : Set S)) :=
      ⟨fun v => ⟨⟨φ ⟨v, ball_subset_closedBall v.2⟩, mem_range_self _⟩, fun hv => by
        have hv' : φ ⟨v, ball_subset_closedBall v.2⟩ = p := congrArg Subtype.val hv
        rw [show φ ⟨v, ball_subset_closedBall v.2⟩ =
          j ⟨_, hinr ⟨v, ball_subset_closedBall v.2⟩ (mem_ball_zero_iff.1 v.2)⟩ from
            dif_pos (mem_ball_zero_iff.1 v.2)] at hv'
        exact hp_notMem ⟨_, hv'⟩⟩,
        ((hφc.comp ((continuous_subtype_val).subtype_mk _)).subtype_mk _).subtype_mk _⟩
    have hiv : ∀ v, ((i v : S) : Y) =
        j ⟨_, hinr ⟨v.1, ball_subset_closedBall v.2⟩ (mem_ball_zero_iff.1 v.2)⟩ :=
      fun v => dif_pos (mem_ball_zero_iff.1 v.2)
    have hemb : IsOpenEmbedding i := by
      refine .of_continuous_injective_isOpenMap i.continuous (fun v w hvw => ?_) fun O hO => ?_
      · have h1 : ((i v : S) : Y) = ((i w : S) : Y) := by rw [hvw]
        rw [hiv, hiv] at h1
        exact Subtype.ext (congrArg (fun a : planeDisc => a.1)
          (hd.injective (congrArg Subtype.val (h.isOpenEmbedding.injective h1))))
      · have hO' : IsOpen (d '' {v : planeDisc | ∃ hv : v.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
            (⟨v.1, hv⟩ : ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∈ O}) := by
          obtain ⟨O', hO', hO'eq⟩ := isOpen_induced_iff.1 hO
          obtain ⟨G, hG, hGeq⟩ := hd.isInducing.isOpen_iff.1
            (hO'.preimage (continuous_subtype_val (p := (· ∈ planeDisc))))
          convert hUo.inter hG using 1
          ext x
          constructor
          · rintro ⟨v, ⟨hv, hvO⟩, rfl⟩
            refine ⟨⟨v, mem_ball_zero_iff.1 hv, rfl⟩, hGeq.superset ?_⟩
            rw [← hO'eq] at hvO
            exact hvO
          · rintro ⟨⟨v, hv, rfl⟩, hvG⟩
            refine ⟨v, ⟨mem_ball_zero_iff.2 hv, ?_⟩, rfl⟩
            rw [← hO'eq]
            exact hGeq.subset hvG
        have h3 := h.isOpenEmbedding.isOpenMap _ (hO'.preimage continuous_subtype_val)
        convert ((h3.preimage continuous_subtype_val).preimage
          (continuous_subtype_val : Continuous (Subtype.val : ({pS}ᶜ : Set S) → S))) using 1
        ext y
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨_, ⟨⟨v.1, ball_subset_closedBall v.2⟩, ⟨v.2, hv⟩, rfl⟩, (hiv v).symm⟩
        · rintro ⟨x, ⟨v, ⟨hv, hvO⟩, hvx⟩, hxy⟩
          refine ⟨⟨v.1, hv⟩, hvO, Subtype.ext (Subtype.ext ((hiv _).trans ?_))⟩
          exact (congrArg j (Subtype.ext hvx)).trans hxy
    have hsur : Surjective i := fun y => by
      obtain ⟨x, ⟨v, hv⟩, hxy⟩ := ((hS_mem _).1 y.1.2).resolve_left
        fun hy => y.2 (Subtype.ext hy)
      rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv1 | hv1
      · exact ⟨⟨v.1, mem_ball_zero_iff.2 hv1⟩, Subtype.ext (Subtype.ext
          ((hiv _).trans ((congrArg j (Subtype.ext hv)).trans hxy)))⟩
      · obtain ⟨u, hu⟩ := hsph v hv1
        exact absurd ⟨(u, 0), ⟨mem_univ _, rfl⟩, hu.trans hv⟩ x.2
    have hball : ContractibleSpace (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_ball _ _).contractibleSpace (nonempty_ball.2 one_pos)
    have : SimplyConnectedSpace ({pS}ᶜ : Set S) :=
      (hemb.toHomeomorphOfSurjective hsur).symm.toHomotopyEquiv.simplyConnectedSpace
    obtain ⟨y⟩ : Nonempty ({pS}ᶜ : Set S) := PathConnectedSpace.nonempty
    have h1 : homTwoCard S = 1 := by
      rw [homTwoCard_eq (y : S)]
      have : Subsingleton (FundamentalGroup S (y : S)) :=
        (hsurj y).subsingleton
      exact Nat.card_unique
    rw [surfaceWeight_of_connectedSpace, surfaceComplexity, h1, hSb]
    simp only [Nat.log_one_right, zero_add, pow_eq_zero_iff two_ne_zero]
    have : IsEmpty (ConnectedComponents (∅ : Set S)) :=
      ⟨fun c => c.exists_rep.elim fun x _ => x.2⟩
    exact Nat.card_of_isEmpty
  -- the rest is a copy of the surface
  let A₁ : Set X := range d
  let A₂ : Set X := e '' (univ ×ˢ Icc (-1) 0)
  let A₃ : Set X := (d '' {v | ‖v.1‖ < 1} ∪ e '' (univ ×ˢ Ioo (-1 : ℝ) 1))ᶜ
  have hA₁ : IsClosed A₁ := (isCompact_range hd.continuous).isClosed
  have hA₂ : IsClosed A₂ := ((isCompact_univ.prod isCompact_Icc).image e.continuous).isClosed
  have hA₃ : IsClosed A₃ := (hUo.union (he.isOpenMap _ (isOpen_univ.prod
    isOpen_Ioo))).isClosed_compl
  have hcover : A₁ ∪ A₂ ∪ A₃ = univ := eq_univ_of_forall fun x => by
    by_cases hx : x ∈ A₃
    · exact Or.inr hx
    · rcases not_not.1 hx with hx | ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩
      · exact Or.inl (Or.inl (image_subset_range _ _ hx))
      · rcases lt_trichotomy s 0 with hs0 | rfl | hs0
        · exact Or.inl (Or.inr ⟨(u, s), ⟨mem_univ _, hs.1.le, hs0.le⟩, rfl⟩)
        · exact Or.inl (Or.inl (image_subset_range _ _
            (hrim.superset ⟨(u, 0), ⟨mem_univ _, rfl⟩, rfl⟩)))
        · exact Or.inl (Or.inl (image_subset_range _ _ (hpos u s hs0)))
  -- the rim in the collar
  have hwmem : ∀ v : {v : planeDisc // ‖v.1‖ = 1}, d v ∈ range e := fun v =>
    ⟨_, (hsph v v.2).choose_spec⟩
  let κ : {v : planeDisc // ‖v.1‖ = 1} → Circle :=
    fun v => (he.isEmbedding.toHomeomorph.symm ⟨d v, hwmem v⟩).1
  have hκc : Continuous κ := continuous_fst.comp (he.isEmbedding.toHomeomorph.symm.continuous.comp
    ((hd.continuous.comp continuous_subtype_val).subtype_mk hwmem))
  have hκ : ∀ v, e (κ v, 0) = d v := fun v => by
    obtain ⟨u, hu⟩ := hsph v v.2
    have h1 := congrArg Subtype.val
      (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨d v, hwmem v⟩)
    have h2 : he.isEmbedding.toHomeomorph.symm ⟨d v, hwmem v⟩ = (u, 0) :=
      he.injective (h1.trans hu.symm)
    simp only [κ, h2, hu]
  -- the cone on the rim
  let dir : planeDisc → planeDisc := fun v => ⟨‖v.1‖⁻¹ • v.1, mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one)⟩
  have hdir : ∀ v : planeDisc, v.1 ≠ 0 → ‖(dir v).1‖ = 1 := fun v hv => by
    simp [dir, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
  let cone : planeDisc → Y := fun v => if hv : v.1 = 0 then q else
    j ⟨e (κ ⟨dir v, hdir v hv⟩, -‖v.1‖ / 2),
      Collar.apply_mem_rest he _ (by simp [hv])⟩
  have hcone : Continuous cone := continuous_iff_continuousAt.2 fun v => by
    by_cases hv : v.1 = 0
    · intro V hV
      rw [show cone v = q from dif_pos hv] at hV
      obtain ⟨ε, hε, hεV⟩ := h.exists_eps_right hV
      refine Filter.mem_map.2 (mem_of_superset ((isOpen_lt (f := fun w : planeDisc => ‖w.1‖)
        (g := fun _ => ε) (by fun_prop) continuous_const).mem_nhds
        (show ‖v.1‖ < ε by simpa [hv] using hε)) fun w hw => ?_)
      show cone w ∈ V
      by_cases hw0 : w.1 = 0
      · rw [show cone w = q from dif_pos hw0]
        exact mem_of_mem_nhds hV
      · rw [show cone w = _ from dif_neg hw0]
        have : 0 < ‖w.1‖ := norm_pos_iff.2 hw0
        exact hεV _ _ (by linarith) (by
          have : ‖w.1‖ < ε := hw
          linarith)
    · have hO : IsOpen {w : planeDisc | w.1 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
      refine ContinuousOn.continuousAt ?_ (hO.mem_nhds hv)
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ?_ fun w => (dif_neg (show w.1.1 ≠ 0 from w.2)).symm
      refine j.continuous.comp (Continuous.subtype_mk ?_ _)
      refine e.continuous.comp ((hκc.comp (Continuous.subtype_mk ?_ _)).prodMk (by fun_prop))
      exact (((continuous_subtype_val.comp continuous_subtype_val).norm.inv₀
        fun w => norm_ne_zero_iff.2 w.2).smul
          (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
  let half : Circle × ℝ → Y := fun z =>
    if hz : (-1 + z.2) / 2 = 0 then q else j ⟨e (z.1, (-1 + z.2) / 2), Collar.apply_mem_rest he _
      hz⟩
  have hA₁inv : ∀ x ∈ A₁, ∃ v, d v = x := fun x hx => hx
  let F : X → Y := fun x =>
    if hx : x ∈ A₁ then cone (hA₁inv x hx).choose else
      if x ∈ A₂ then half (Function.invFunOn e (univ ×ˢ Icc (-1) 0) x) else
        if hr : x ∈ Collar.rest e then j ⟨x, hr⟩ else q
  have hF₁ : ∀ v, F (d v) = cone v := fun v => by
    show (if hx : d v ∈ A₁ then _ else _) = _
    rw [dif_pos (mem_range_self v : d v ∈ A₁)]
    exact congrArg cone (hd.injective (hA₁inv _ (mem_range_self v)).choose_spec)
  have hnot₁ : ∀ u s, s < 0 → e (u, s) ∉ A₁ := hneg
  have hhalf : ∀ u s (hs : s ∈ Icc (-1 : ℝ) 0), F (e (u, s)) =
      j ⟨e (u, (-1 + s) / 2), Collar.apply_mem_rest he u (by linarith [hs.2] : (-1 + s) / 2 ≠ 0)⟩
        := by
    intro u s hs
    rcases hs.2.lt_or_eq with hs0 | rfl
    · have hmem : e (u, s) ∈ A₂ := ⟨(u, s), ⟨mem_univ _, hs⟩, rfl⟩
      have hinv : Function.invFunOn e (univ ×ˢ Icc (-1) 0) (e (u, s)) = (u, s) :=
        he.injective.injOn.leftInvOn_invFunOn (show (u, s) ∈ univ ×ˢ Icc (-1 : ℝ) 0 from
          ⟨mem_univ _, hs⟩)
      simp only [F, dif_neg (hnot₁ u s hs0), if_pos hmem, hinv, half,
        dif_neg (show ¬(-1 + s) / 2 = 0 by intro h0; linarith)]
    · obtain ⟨v, hv, hvu⟩ := hrim.superset ⟨(u, (0 : ℝ)), ⟨mem_univ _, rfl⟩, rfl⟩
      have hv' : ‖v.1‖ = 1 := hv
      have hv0 : v.1 ≠ 0 := norm_ne_zero_iff.1 (hv' ▸ one_ne_zero)
      rw [← hvu, hF₁, show cone v = _ from dif_neg hv0]
      refine congrArg j (Subtype.ext (congrArg e (Prod.ext ?_ (by simp [hv']))))
      change κ ⟨dir v, hdir v hv0⟩ = u
      refine (congrArg Prod.fst (he.injective (a₁ := (κ ⟨dir v, hdir v hv0⟩, 0)) (a₂ := (u, 0)) ?_))
      rw [hκ, ← hvu]
      exact congrArg d (Subtype.ext (by simp [dir, hv']))
  have hF₂ : ContinuousOn F A₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hq' : IsQuotientMap fun z : (univ ×ˢ Icc (-1 : ℝ) 0 : Set (Circle × ℝ)) =>
        (⟨e z, mem_image_of_mem e z.2⟩ : A₂) := by
      have := isCompact_iff_compactSpace.1 ((isCompact_univ (X := Circle)).prod
        (isCompact_Icc (a := (-1 : ℝ)) (b := 0)))
      refine IsClosedMap.isQuotientMap ?_ (by fun_prop) ?_
      · exact Continuous.isClosedMap (by fun_prop)
      · rintro ⟨_, z, hz, rfl⟩
        exact ⟨⟨z, hz⟩, rfl⟩
    refine hq'.continuous_iff.2 (Continuous.congr ?_ fun z => (hhalf z.1.1 z.1.2 z.2.2).symm)
    exact j.continuous.comp ((e.continuous.comp (by fun_prop)).subtype_mk _)
  have hA₃rest : ∀ x ∈ A₃, x ∈ Collar.rest e := fun x hx ⟨z, hz, hzx⟩ =>
    hx (Or.inr ⟨z, ⟨mem_univ _, by rw [hz.2]; norm_num⟩, hzx⟩)
  have hF₃ : ∀ x (hx : x ∈ A₃), F x = j ⟨x, hA₃rest x hx⟩ := fun x hx => by
    by_cases h₂ : x ∈ A₂
    · obtain ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩ := h₂
      obtain rfl : s = -1 := le_antisymm (not_lt.1 fun h1 => hx (Or.inr ⟨(u, s),
        ⟨mem_univ _, h1, hs.2.trans_lt one_pos⟩, rfl⟩)) hs.1
      rw [hhalf u _ hs]
      exact congrArg j (Subtype.ext (congrArg e (Prod.ext rfl (by norm_num))))
    · have h₁ : x ∉ A₁ := fun hx₁ => by
        obtain ⟨v, rfl⟩ := hx₁
        rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv | hv
        · exact hx (Or.inl ⟨v, hv, rfl⟩)
        · exact hA₃rest _ hx (hrim.subset ⟨v, hv, rfl⟩)
      simp only [F, dif_neg h₁, if_neg h₂, dif_pos (hA₃rest x hx)]
  have hFc : Continuous F := by
    rw [← continuousOn_univ, ← hcover]
    refine (ContinuousOn.union_of_isClosed ?_ hF₂ hA₁ hA₂).union_of_isClosed ?_ (hA₁.union hA₂) hA₃
    · rw [continuousOn_iff_continuous_domRestrict]
      have hq' : IsQuotientMap fun v : planeDisc => (⟨d v, mem_range_self v⟩ : A₁) :=
        (hd.toHomeomorph.isQuotientMap)
      exact hq'.continuous_iff.2 (hcone.congr fun v => (hF₁ v).symm)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (j.continuous.comp (continuous_subtype_val.subtype_mk fun x : A₃ => hA₃rest x
        x.2)).congr
        fun x => (hF₃ x x.2).symm
  -- its values
  have hj_notS : ∀ x : Collar.rest e, (x : X) ∉ range d → j x ∉ S := fun x hx hS => hx (hjS x hS)
  have hF_notS : ∀ x, F x ∉ S := fun x => by
    rcases hcover.superset (mem_univ x) with (⟨v, rfl⟩ | ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩) | hx
    · rw [hF₁]
      by_cases hv : v.1 = 0
      · rw [show cone v = q from dif_pos hv]
        exact hqS
      · rw [show cone v = _ from dif_neg hv]
        exact hj_notS _ (hneg _ _ (by have := norm_pos_iff.2 hv; linarith))
    · rw [hhalf u s hs]
      exact hj_notS _ (hneg _ _ (by linarith [hs.2]))
    · rw [hF₃ x hx]
      refine hj_notS _ fun ⟨v, hv⟩ => ?_
      rcases (mem_closedBall_zero_iff.1 v.2).lt_or_eq with hv1 | hv1
      · exact hx (Or.inl ⟨v, hv1, hv⟩)
      · exact hA₃rest x hx (hrim.subset ⟨v, hv1, hv⟩)
  -- the points of the rim
  have hrimpt : ∀ u, ∃ v : planeDisc, ‖v.1‖ = 1 ∧ d v = e (u, 0) := fun u =>
    hrim.superset ⟨(u, (0 : ℝ)), ⟨mem_univ _, rfl⟩, rfl⟩
  choose θ hθ₁ hθ₂ using hrimpt
  have hθκ : ∀ v (hv : v.1 ≠ 0), θ (κ ⟨dir v, hdir v hv⟩) = dir v := fun v hv =>
    hd.injective ((hθ₂ _).trans (hκ _))
  have hscale : ∀ u {c : ℝ}, c ∈ Ioc (0 : ℝ) 1 → c • (θ u).1 ∈ planeDisc := fun u c hc =>
    mem_closedBall_zero_iff.2 (by rw [norm_smul, hθ₁, mul_one, Real.norm_of_nonneg hc.1.le]; exact
      hc.2)
  have hcone_scale : ∀ u {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1),
      F (d ⟨c • (θ u).1, hscale u hc⟩) =
        j ⟨e (u, -c / 2), Collar.apply_mem_rest he u (by linarith [hc.1] : -c / 2 ≠ 0)⟩ := by
    intro u c hc
    set v : planeDisc := ⟨c • (θ u).1, hscale u hc⟩ with hvdef
    have hn : ‖v.1‖ = c := by rw [norm_smul, hθ₁, mul_one, Real.norm_of_nonneg hc.1.le]
    have hv0 : v.1 ≠ 0 := norm_ne_zero_iff.1 (hn ▸ hc.1.ne')
    rw [hF₁, show cone v = _ from dif_neg hv0]
    refine congrArg j (Subtype.ext (congrArg e (Prod.ext ?_ (by rw [hn]))))
    change κ ⟨dir v, hdir v hv0⟩ = u
    refine congrArg Prod.fst
      (he.injective (a₁ := (κ ⟨dir v, hdir v hv0⟩, 0)) (a₂ := (u, 0)) ?_)
    rw [hκ, ← hθ₂ u]
    refine congrArg d (Subtype.ext ?_)
    show ‖v.1‖⁻¹ • v.1 = (θ u).1
    rw [hn, hvdef, inv_smul_smul₀ hc.1.ne']
  -- every point is of one of three kinds
  have hkind : ∀ x, x = d ⟨0, by simp⟩ ∧ F x = q ∨
      (∃ (u : Circle) (s : ℝ) (hs : s ∈ Ioo (-1 : ℝ) 0),
        F x = j ⟨e (u, s), Collar.apply_mem_rest he u hs.2.ne⟩ ∧
        (∀ hc : -(2 * s) ∈ Ioc (0 : ℝ) 1, x = d ⟨-(2 * s) • (θ u).1, hscale u hc⟩) ∧
        (¬ -(2 * s) ∈ Ioc (0 : ℝ) 1 → x = e (u, 2 * s + 1))) ∨
      ∃ hx : x ∈ A₃, F x = j ⟨x, hA₃rest x hx⟩ := fun x => by
    rcases hcover.superset (mem_univ x) with (⟨v, rfl⟩ | ⟨⟨u, s⟩, ⟨-, hs⟩, rfl⟩) | hx
    · by_cases hv : v.1 = 0
      · exact Or.inl ⟨congrArg d (Subtype.ext hv), (hF₁ v).trans (dif_pos hv)⟩
      · have hn := norm_pos_iff.2 hv
        have hn1 := mem_closedBall_zero_iff.1 v.2
        refine Or.inr (Or.inl ⟨κ ⟨dir v, hdir v hv⟩, -‖v.1‖ / 2, ⟨by linarith, by linarith⟩,
          (hF₁ v).trans (dif_neg hv), fun hc => congrArg d (Subtype.ext ?_), fun hc => ?_⟩)
        · show v.1 = -(2 * (-‖v.1‖ / 2)) • (θ (κ ⟨dir v, hdir v hv⟩)).1
          rw [hθκ v hv, show -(2 * (-‖v.1‖ / 2)) = ‖v.1‖ by ring]
          exact (smul_inv_smul₀ hn.ne' v.1).symm
        · exact absurd ⟨by linarith, by linarith⟩ hc
    · rcases hs.1.eq_or_lt with rfl | hs1
      · refine Or.inr (Or.inr ⟨?_, (hhalf u _ hs).trans (congrArg j (Subtype.ext
          (congrArg e (Prod.ext rfl (by norm_num)))))⟩)
        rintro (⟨v, hv, hve⟩ | ⟨⟨u', s'⟩, ⟨-, hs'⟩, hse⟩)
        · exact hneg u (-1) (by norm_num) ⟨v, hve⟩
        · have := congrArg Prod.snd (he.injective hse)
          exact hs'.1.ne' this
      · refine Or.inr (Or.inl ⟨u, (-1 + s) / 2, ⟨by linarith, by linarith [hs.2]⟩,
          hhalf u s hs, fun hc => ?_, fun _ => congrArg e (Prod.ext rfl (by ring))⟩)
        obtain rfl : s = 0 := le_antisymm hs.2 (by linarith [hc.2])
        exact ((congrArg d (Subtype.ext (by norm_num))).trans (hθ₂ u)).symm
    · exact Or.inr (Or.inr ⟨hx, hF₃ x hx⟩)
  have hFinj : Injective F := by
    have hband : ∀ (u : Circle) (s : ℝ), s ∈ Ioo (-1 : ℝ) 0 → e (u, s) ∉ A₃ := fun u s hs hA =>
      hA (Or.inr ⟨(u, s), ⟨mem_univ _, hs.1, hs.2.trans one_pos⟩, rfl⟩)
    intro x y hxy
    rcases hkind x with ⟨rfl, hx⟩ | ⟨u, s, hs, hx, hx₁, hx₂⟩ | ⟨hx₃, hx⟩ <;>
      rcases hkind y with ⟨rfl, hy⟩ | ⟨u', s', hs', hy, hy₁, hy₂⟩ | ⟨hy₃, hy⟩
    · rfl
    all_goals first
      | exact absurd (by rw [← hy, ← hxy, hx]; exact mem_range_self _) hq_notMem
      | exact absurd (by rw [← hx, hxy, hy]; exact mem_range_self _) hq_notMem
      | skip
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (he.injective
        (congrArg Subtype.val (h.isOpenEmbedding.injective (hx.symm.trans (hxy.trans hy)))))
      by_cases hc : -(2 * s) ∈ Ioc (0 : ℝ) 1
      · rw [hx₁ hc, hy₁ hc]
      · rw [hx₂ hc, hy₂ hc]
    · have := congrArg Subtype.val (h.isOpenEmbedding.injective (hx.symm.trans (hxy.trans hy)))
      exact absurd (show e (u, s) ∈ A₃ by rw [show e (u, s) = y from this]; exact hy₃) (hband u s
        hs)
    · have := congrArg Subtype.val (h.isOpenEmbedding.injective (hy.symm.trans (hxy.symm.trans hx)))
      exact absurd (show e (u', s') ∈ A₃ by rw [show e (u', s') = x from this]; exact hx₃)
        (hband u' s' hs')
    · exact congrArg Subtype.val (h.isOpenEmbedding.injective (hx.symm.trans (hxy.trans hy)))
  let Φ : X ≃ₜ (Sᶜ : Set Y) := by
    refine Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
      (fun x => (⟨F x, hF_notS x⟩ : (Sᶜ : Set Y))) ⟨fun x y hxy =>
        hFinj (congrArg Subtype.val hxy), fun y => ?_⟩) (hFc.subtype_mk _)
    by_cases hyq : y.1 = q
    · exact ⟨d ⟨0, by simp⟩, Subtype.ext ((hF₁ _).trans ((dif_pos rfl).trans hyq.symm))⟩
    obtain ⟨z, hz⟩ : (y : Y) ∈ range j := by
      rw [h.range_eq]
      exact fun hy => hy.elim (fun hy => y.2 (hy ▸ hpS)) hyq
    have hzd : (z : X) ∉ range d := fun hzd => y.2 ((hS_mem _).2 (Or.inr ⟨z, hzd, hz⟩))
    by_cases hzc : (z : X) ∈ e '' (univ ×ˢ Ioo (-1 : ℝ) 1)
    · obtain ⟨⟨u, s⟩, ⟨-, hs⟩, hus⟩ := hzc
      have hs0 : s < 0 := not_le.1 fun h0 => by
        rcases h0.eq_or_lt with rfl | h0
        · exact z.2 ⟨(u, 0), ⟨mem_univ _, rfl⟩, hus⟩
        · exact hzd (hus ▸ image_subset_range _ _ (hpos u s h0))
      by_cases hhi : -(1 / 2 : ℝ) ≤ s
      · refine ⟨_, Subtype.ext ((hcone_scale u (c := -(2 * s)) ⟨by linarith, by linarith⟩).trans
          (Eq.trans (congrArg j (Subtype.ext ?_)) hz))⟩
        show e (u, -(-(2 * s)) / 2) = z
        rw [← hus]
        exact congrArg e (Prod.ext rfl (by ring))
      · refine ⟨e (u, 2 * s + 1), Subtype.ext ((hhalf u _ ⟨by linarith [hs.1], by
          linarith [not_le.1 hhi]⟩).trans (Eq.trans (congrArg j (Subtype.ext ?_)) hz))⟩
        show e (u, (-1 + (2 * s + 1)) / 2) = z
        rw [← hus]
        exact congrArg e (Prod.ext rfl (by ring))
    · have hz₃ : (z : X) ∈ A₃ := by
        rintro (hzU | hzc')
        exacts [hzd (image_subset_range _ _ hzU), hzc hzc']
      exact ⟨z, Subtype.ext ((hF₃ _ hz₃).trans hz)⟩
  rw [surfaceWeight_eq_add_of_isClopen hY hSclopen, hwS, zero_add]
  exact (surfaceWeight_congr Φ).symm

/-- Cutting and capping along a circle that bounds a disc keeps the weight. -/
theorem surfaceWeight_eq_of_boundsDiscIn (h : IsCutAndCap he j p q)
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hXb : manifoldBoundary 2 X = ∅) (hYb : manifoldBoundary 2 Y = ∅)
    (hd : BoundsDiscIn univ (e '' (univ ×ˢ {0}))) : surfaceWeight Y = surfaceWeight X := by
  obtain ⟨d, hd, -, hrim⟩ := hd
  rcases side_dichotomy hX hXb he hd hrim with ⟨hp, hn⟩ | ⟨hn, hp⟩
  · exact surfaceWeight_eq_of_disc_left h hX hY hYb hd hrim hp hn
  · obtain ⟨e', he', j', h', hee, hwall⟩ := exists_flip h
    refine surfaceWeight_eq_of_disc_left h' hX hY hYb hd (hrim.trans hwall.symm)
      (fun u s hs => ?_) fun u s hs => ?_
    · rw [hee]
      exact hn u _ (neg_neg_of_pos hs)
    · rw [hee]
      exact hp u _ (neg_pos.2 hs)

/-- Cutting and capping never raises the weight. -/
theorem surfaceWeight_le (h : IsCutAndCap he j p q)
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hY : IsTopologicalManifoldWithBoundary 2 Y)
    (hXb : manifoldBoundary 2 X = ∅) (hYb : manifoldBoundary 2 Y = ∅)
    (hsphere : ∀ y : Y, manifoldBoundary 2 (connectedComponent y) = ∅ →
      homTwoCard (connectedComponent y) = 1 →
        Nonempty (connectedComponent y ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    surfaceWeight Y ≤ surfaceWeight X := by
  by_cases hd : BoundsDiscIn univ (e '' (univ ×ˢ {0}))
  · exact (surfaceWeight_eq_of_boundsDiscIn h hX hY hXb hYb hd).le
  · exact (h.surfaceWeight_lt hX hY hd hsphere).le

end IsCutAndCap

end WaldhausenSphere
