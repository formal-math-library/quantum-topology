/-
The change of a surface by a band or a hole at a node.
-/
import Canon.Lemmas.BareCurves.ComponentChange
import Canon.Lemmas.BareCurves.Node.Gluing

/-!
# Bands and holes as changes of the surface

The domain of a curve with a band, or with a hole, is made of the domain of the nodal curve by a
change near the node.  A band joins boundary points, so that it changes no component without
boundary; a hole may open in such a component.

## Main results

* `BareCurves.Band.isChange`, `BareCurves.Hole.isChange`: the changes.
* `BareCurves.Band.image_map_eq`: the components with boundary after the first change.
* `BareCurves.Hole.mem_closedPart_iff`: the components without boundary after the second change.
-/

open Manifold Metric Set SkeinCount

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {i : M → X} {J : ℝ → EndoField E X} {t₀ : ℝ}
  {u : BareMap (range i)} {r : ℝ}

namespace Band

variable (B : Band J i t₀ u)

/-- The part of the surface that a band removes. -/
def removed (r : ℝ) : Set u.carrier :=
  B.left '' (halfDisc B.radius ∩ {a | ‖a‖ ^ 2 < r}) ∪
    B.right '' (halfDisc B.radius ∩ {a | ‖a‖ ^ 2 < r})

/-- The points near the two ends of a band. -/
def ends : Set u.carrier :=
  B.left '' halfDisc B.radius ∪ B.right '' halfDisc B.radius

/-- The rest of the surface is a part of the surface with the band. -/
theorem compl_removed_subset (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    (B.removed r)ᶜ ⊆ offDiscs B.radius r B.left B.right := by
  intro x hx a ha har
  have h1 : ‖a‖ ^ 2 < r := by
    by_contra h
    nlinarith [hr.1, hr.2, norm_nonneg a, mul_nonneg B.radius_pos.le (norm_nonneg a),
      sq_nonneg B.radius]
  exact ⟨fun h => hx (.inl ⟨a, ⟨ha, h1⟩, h.symm⟩), fun h => hx (.inr ⟨a, ⟨ha, h1⟩, h.symm⟩)⟩

/-- **A band** changes the surface near its two ends. -/
theorem isChange (hr : r ∈ Ioo 0 (B.radius ^ 2)) : IsChange (B.removed r) B.ends (B.map r) := by
  have hN : B.removed r ⊆ B.ends := union_subset_union (image_mono inter_subset_left)
    (image_mono inter_subset_left)
  -- the domain of the map
  have hD := B.compl_removed_subset hr
  have hleft (a : ℂ) (ha : a ∈ halfDisc B.radius) (har : r ≤ ‖a‖ ^ 2) : B.left a ∉ B.removed r := by
    rintro (⟨a', ⟨ha', har'⟩, h⟩ | ⟨a', ⟨ha', -⟩, h⟩)
    · exact not_lt.2 har (B.isEdgeDisc_left.injOn ha' ha h ▸ har')
    · exact disjoint_left.1 B.disjoint ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
  have hright (a : ℂ) (ha : a ∈ halfDisc B.radius) (har : r ≤ ‖a‖ ^ 2) :
      B.right a ∉ B.removed r := by
    rintro (⟨a', ⟨ha', -⟩, h⟩ | ⟨a', ⟨ha', har'⟩, h⟩)
    · exact disjoint_left.1 B.disjoint ⟨a', ha', rfl⟩ ⟨a, ha, h.symm⟩
    · exact not_lt.2 har (B.isEdgeDisc_right.injOn ha' ha h ▸ har')
  have hO : IsOpen {a : ℂ | ‖a‖ ^ 2 < r} := isOpen_lt (by fun_prop) continuous_const
  refine ⟨?_, ?_, ?_, (B.contMDiffOn_map r hr).continuousOn.mono hD, ?_, ?_, fun p hp =>
    B.map_mem_boundary_iff r hr p (hD fun h => hp (hN h)), fun p hp q hq h => ?_⟩
  · exact (B.isEdgeDisc_left.isOpen_image hO).union (B.isEdgeDisc_right.isOpen_image hO)
  · have h1 {f : ℂ → u.carrier} (hf : IsEdgeDisc B.radius f) : IsOpen (f '' halfDisc B.radius) := by
      rw [← inter_univ (halfDisc _)]
      exact hf.isOpen_image isOpen_univ
    exact (h1 B.isEdgeDisc_left).union (h1 B.isEdgeDisc_right)
  · have h1 {f : ℂ → u.carrier} (hf : IsEdgeDisc B.radius f) :
        closure (f '' (halfDisc B.radius ∩ {a | ‖a‖ ^ 2 < r})) ⊆ f '' halfDisc B.radius := by
      have h2 : {a : ℂ | 0 ≤ a.im} ∩ {a | ‖a‖ ^ 2 ≤ r} ⊆ halfDisc B.radius := fun a ha =>
        ⟨ha.1, lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (lt_of_le_of_lt ha.2 hr.2)⟩
      have h3 : halfDisc B.radius ∩ {a | ‖a‖ ^ 2 < r} ⊆ {a : ℂ | 0 ≤ a.im} ∩ {a | ‖a‖ ^ 2 ≤ r} :=
        fun a ha => ⟨ha.1.1, show ‖a‖ ^ 2 ≤ r from le_of_lt ha.2⟩
      refine (closure_minimal (image_mono h3)
        (((isCompact_closedBall (0 : ℂ) B.radius).of_isClosed_subset ?_ fun a ha => ?_)
          |>.image_of_continuousOn (hf.contMDiffOn.continuousOn.mono h2)).isClosed).trans
            (image_mono h2)
      · exact (isClosed_le continuous_const Complex.continuous_im).inter
          (isClosed_le (by fun_prop) continuous_const)
      · exact mem_closedBall_zero_iff.2 (h2 ha).2.le
    rw [removed, closure_union]
    exact union_subset_union (h1 B.isEdgeDisc_left) (h1 B.isEdgeDisc_right)
  · have h1 {a b : ℂ} (h : ‖a‖ * ‖b‖ = r) (ha : ‖a‖ ^ 2 < r) : r ≤ ‖b‖ ^ 2 := by
      by_contra h'
      have h2 := mul_lt_mul'' ha (not_le.1 h') (sq_nonneg _) (sq_nonneg _)
      rw [← mul_pow, h, sq] at h2
      exact lt_irrefl _ h2
    intro y _
    obtain ⟨x, hx, rfl⟩ := B.surjOn_map r hr (mem_univ y)
    by_cases hxD : x ∈ B.removed r
    · rcases hxD with ⟨a, ⟨ha, har⟩, rfl⟩ | ⟨b, ⟨hb, hbr⟩, rfl⟩
      · obtain ⟨b, hb, hab, -, h2⟩ := B.exists_map_left_eq hr ha
          ((left_mem_offDiscs_iff B.isEdgeDisc_left B.disjoint ha).1 hx)
        exact ⟨_, hright b hb (h1 hab har), h2.symm⟩
      · obtain ⟨a, ha, hab, -, h2⟩ := B.exists_map_right_eq hr hb
          ((left_mem_offDiscs_iff B.isEdgeDisc_right B.disjoint.symm hb).1 (offDiscs_swap ▸ hx))
        exact ⟨_, hleft a ha (h1 ((mul_comm _ _).trans hab) hbr), h2.symm⟩
    · exact ⟨x, hxD, rfl⟩
  · have key {f : ℂ → u.carrier} (hf : IsEdgeDisc B.radius f) (hfr : ∀ a ∈ halfDisc B.radius,
        r ≤ ‖a‖ ^ 2 → f a ∉ B.removed r) {a : ℂ} (ha : a ∈ halfDisc B.radius) (har : r ≤ ‖a‖ ^ 2) :
        B.map r (f a) ∈ openPart (B.curve r).carrier := by
      let c : ℝ → ℂ := fun t => ‖a‖ * Complex.exp ((t * a.arg : ℝ) * Complex.I)
      have hc0 (t : ℝ) : ‖c t‖ = ‖a‖ := by
        simp only [c, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          norm_norm]
      have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ halfDisc B.radius := by
        refine ⟨?_, (hc0 t).trans_lt ha.2⟩
        have h1 := Complex.arg_nonneg_iff.2 ha.1
        simp only [c, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
        exact mul_nonneg (norm_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ht.1 h1)
          ((mul_le_of_le_one_left h1 ht.2).trans (Complex.arg_le_pi a)))
      have h6 : IsPreconnected ((fun t : ℝ => B.map r (f (c t))) '' Icc 0 1) :=
        isPreconnected_Icc.image _ (((B.contMDiffOn_map r hr).continuousOn.mono hD).comp
          (hf.contMDiffOn.continuousOn.comp (by fun_prop) hc) fun t ht =>
            hfr _ (hc t ht) (by rwa [hc0]))
      refine ⟨_, h6.subset_connectedComponent ⟨1, right_mem_Icc.2 zero_le_one, ?_⟩
        ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩, ?_⟩
      · simp [c, Complex.norm_mul_exp_arg_mul_I]
      · have h0 := hc 0 (left_mem_Icc.2 zero_le_one)
        exact (B.map_mem_boundary_iff r hr _ (hD (hfr _ h0 (by rwa [hc0])))).2
          ((hf.mem_boundary_iff _ h0).2 (by simp [c]))
    rintro _ ⟨⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hp⟩
    · exact key B.isEdgeDisc_left hleft ha (not_lt.1 fun h => hp (.inl ⟨a, ⟨ha, h⟩, rfl⟩))
    · exact key B.isEdgeDisc_right hright ha (not_lt.1 fun h => hp (.inr ⟨a, ⟨ha, h⟩, rfl⟩))
  · rcases (B.map_eq_map_iff r hr p (hD fun h => hp (hN h)) q (hD hq)).1 h with
      h | ⟨a, ha, b, hb, -, h⟩
    · exact h
    · rcases Sym2.eq_iff.1 h with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact absurd (.inl ⟨a, ha, rfl⟩) hp
      · exact absurd (.inr ⟨b, hb, rfl⟩) hp

/-- The ends of a band lie in components with boundary. -/
theorem closedPart_ends : closedPart B.ends = closedPart ∅ := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have key {f : ℂ → u.carrier} (hf : IsEdgeDisc B.radius f) {x : u.carrier}
      (hx : x ∈ f '' halfDisc B.radius) :
      (connectedComponent x ∩ (𝓡∂ 2).boundary u.carrier).Nonempty := by
    have h0 : (0 : ℂ) ∈ halfDisc B.radius := ⟨le_rfl, norm_zero.trans_lt B.radius_pos⟩
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨f 0, (hf.mem_iff ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩ ha h0).1
      mem_connectedComponent, (hf.mem_boundary_iff 0 h0).2 rfl⟩
  ext p
  refine ⟨fun h => h.mono_right (union_subset_union_right _ (empty_subset _)), fun h => ?_⟩
  refine disjoint_left.2 fun q hq hq' => ?_
  rcases hq' with hq' | hq' | hq'
  · exact disjoint_left.1 h hq (.inl hq')
  all_goals
    obtain ⟨y, hy, hy'⟩ := key (by first | exact B.isEdgeDisc_left | exact B.isEdgeDisc_right) hq'
    exact disjoint_left.1 h (connectedComponent_eq hq ▸ hy) (.inl hy')

/-- The components with boundary of the curves with a band. -/
theorem image_map_eq (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    B.map r '' ((closedPart B.ends)ᶜ ∩ offDiscs B.radius r B.left B.right) =
      openPart (B.curve r).carrier := by
  have h := B.isChange hr
  have hN : ∀ p ∈ closedPart B.ends, p ∉ B.ends := fun p hp hp' =>
    disjoint_left.1 (disjoint_closedPart _) hp (.inr hp')
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, ⟨hp, hpD⟩, rfl⟩
    by_contra hp'
    obtain ⟨q, hq, hqp⟩ := h.compl_openPart.subset hp'
    have hqD := B.compl_removed_subset hr fun hq' => hN q hq (h.subset hq')
    rcases (B.map_eq_map_iff r hr q hqD p hpD).1 hqp with rfl | ⟨a, ha, b, hb, -, h1⟩
    · exact hp hq
    · rcases Sym2.eq_iff.1 h1 with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact hN _ hq (.inl ⟨a, ha, rfl⟩)
      · exact hN _ hq (.inr ⟨b, hb, rfl⟩)
  · rw [h.openPart_eq]
    exact image_mono fun p hp => ⟨hp.1, B.compl_removed_subset hr hp.2⟩

end Band

namespace Hole

variable (B : Hole J i t₀ u)

/-- **A hole** changes the surface near its centre. -/
theorem isChange (hr : r ∈ Ioo 0 (B.radius ^ 2)) :
    IsChange (B.disc '' {a | ‖a‖ ^ 2 < r}) (B.disc '' ball 0 B.radius) (B.map r) := by
  have h1 : {a : ℂ | ‖a‖ ^ 2 ≤ r} ⊆ ball 0 B.radius := fun a ha => mem_ball_zero_iff.2
    (lt_of_pow_lt_pow_left₀ 2 B.radius_pos.le (lt_of_le_of_lt ha hr.2))
  have h2 : {a : ℂ | ‖a‖ ^ 2 < r} ⊆ {a | ‖a‖ ^ 2 ≤ r} := fun a ha =>
    show ‖a‖ ^ 2 ≤ r from le_of_lt ha
  have hinj : InjOn B.disc (ball 0 B.radius) :=
    injOn_iff_injective.2 B.isOpenEmbedding_disc.injective
  have ho {O : Set ℂ} (hO : IsOpen O) : IsOpen (B.disc '' (ball 0 B.radius ∩ O)) := by
    rw [← Subtype.image_preimage_coe, image_image]
    exact B.isOpenEmbedding_disc.isOpenMap _ (hO.preimage continuous_subtype_val)
  refine ⟨?_, ?_, ?_, (B.contMDiffOn_map r hr).continuousOn, (B.bijOn_map r hr).surjOn, ?_, ?_, ?_⟩
  · rw [← inter_eq_right.2 (h2.trans h1)]
    exact ho (isOpen_lt (by fun_prop) continuous_const)
  · rw [← inter_univ (ball _ _)]
    exact ho isOpen_univ
  · have h3 : IsCompact {a : ℂ | ‖a‖ ^ 2 ≤ r} := (isCompact_closedBall (0 : ℂ) B.radius)
      |>.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
        (h1.trans ball_subset_closedBall)
    exact (closure_minimal (image_mono h2) (h3.image_of_continuousOn
      (B.contMDiffOn_disc.continuousOn.mono h1)).isClosed).trans (image_mono h1)
  · rintro _ ⟨⟨a, ha, rfl⟩, hD⟩
    have har : r ≤ ‖a‖ ^ 2 := not_lt.1 fun h => hD ⟨a, h, rfl⟩
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h => by simp [h] at har; linarith [hr.1]
    have hr0 : 0 < √r := Real.sqrt_pos.2 hr.1
    have h3 : √r / ‖a‖ ≤ 1 := (div_le_one ha0).2 ((Real.sqrt_le_left ha0.le).2 har)
    have h4 : ∀ t ∈ Icc (√r / ‖a‖) 1, √r ≤ ‖t • a‖ ∧ t • a ∈ ball 0 B.radius := fun t ht => by
      rw [mem_ball_zero_iff] at ha ⊢
      rw [norm_smul, Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ √r / ‖a‖).trans ht.1)]
      exact ⟨(div_le_iff₀ ha0).1 ht.1, (mul_le_of_le_one_left ha0.le ht.2).trans_lt ha⟩
    have h5 : ∀ t ∈ Icc (√r / ‖a‖) 1, B.disc (t • a) ∈ (B.disc '' {a | ‖a‖ ^ 2 < r})ᶜ := by
      rintro t ht ⟨b, hb, hbt⟩
      rw [hinj (h1 (h2 hb)) (h4 t ht).2 hbt] at hb
      exact not_le.2 (show ‖t • a‖ ^ 2 < r from hb)
        ((Real.sqrt_le_left (norm_nonneg _)).1 (h4 t ht).1)
    have h6 : IsPreconnected ((fun t : ℝ => B.map r (B.disc (t • a))) '' Icc (√r / ‖a‖) 1) :=
      isPreconnected_Icc.image _ ((B.contMDiffOn_map r hr).continuousOn.comp
        (B.contMDiffOn_disc.continuousOn.comp (by fun_prop) fun t ht => (h4 t ht).2) h5)
    refine ⟨_, h6.subset_connectedComponent ⟨1, right_mem_Icc.2 h3, by simp⟩
      ⟨√r / ‖a‖, left_mem_Icc.2 h3, rfl⟩, ?_⟩
    refine (B.map_mem_boundary_iff r hr _ (h5 _ (left_mem_Icc.2 h3))).2 (.inr ⟨_, ?_, rfl⟩)
    show ‖(√r / ‖a‖) • a‖ ^ 2 = r
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg hr0.le, div_mul_cancel₀ _ ha0.ne',
      Real.sq_sqrt hr.1.le]
  · intro p hp
    rw [B.map_mem_boundary_iff r hr p fun h => hp (image_mono (h2.trans h1) h)]
    exact or_iff_left fun h => hp (image_mono (fun a ha => h1 (le_of_eq ha)) h)
  · exact fun p hp q hq =>
      (B.bijOn_map r hr).injOn (fun h => hp (image_mono (h2.trans h1) h)) hq

/-- The components without boundary that do not meet the disc of a hole. -/
theorem mem_closedPart_iff {p : u.carrier} : p ∈ closedPart (B.disc '' ball 0 B.radius) ↔
    p ∈ closedPart ∅ ∧ B.disc 0 ∉ connectedComponent p := by
  have h0 : (0 : ℂ) ∈ ball 0 B.radius := by simpa using B.radius_pos
  refine ⟨fun h => ⟨h.mono_right (union_subset_union_right _ (empty_subset _)), fun hp =>
    disjoint_left.1 h hp (.inr ⟨0, h0, rfl⟩)⟩, fun h => disjoint_left.2 fun q hq hq' => ?_⟩
  rcases hq' with hq' | hq'
  · exact disjoint_left.1 h.1 hq (.inl hq')
  · refine h.2 (connectedComponent_eq hq ▸ ((convex_ball (0 : ℂ) B.radius).isPreconnected.image _
      B.contMDiffOn_disc.continuousOn).subset_connectedComponent hq' ⟨0, h0, rfl⟩)

end Hole

end BareCurves
