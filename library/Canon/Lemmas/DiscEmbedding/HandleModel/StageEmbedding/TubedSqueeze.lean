import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.Assembly
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubeSqueeze
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.TubedFrame

/-!
# The frame of a stage of tubed discs

The tori of tubed discs are parallels of the first sheets up to the tubes only.  With thinner
tubes the stage has a frame, and the thinner tubes are squeezed onto the tubes by a homeomorphism
fixing the sockets and the rim.

## Main results

* `DiscEmbedding.StageEmbedding.exists_stageFrame`: the frame.
-/

open Set Metric Filter Complex Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.StageEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {ι : Type*} {n : ℕ} {T : TubedDiscs J M ι}

/-- A point of the square away from `0` is away from the lattice. -/
theorem mem_puncturedPlane_of_square {c : ℝ} (hc : c ≤ 1 / 4) {z : ℂ} (h1 : |z.re| ≤ 1 / 2)
    (h2 : |z.im| ≤ 1 / 2) (h : c ≤ ‖z‖) : z ∈ puncturedPlane c := by
  refine mem_puncturedPlane hc h ?_
  have h3 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [abs_le.1 h1, abs_le.1 h2, norm_nonneg z]

theorem annulus_subset_kept {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {R : ℝ}
    (hR : R < T.radius) : annulus pq.1.2 T.tubeRadius R ⊆ T.kept pq.1.1 := fun x ⟨h1, h2⟩ => by
  refine ⟨?_, fun pq' h' hi => ?_⟩
  · linarith [norm_le_norm_add_norm_sub' x pq.1.2, norm_sub_rev x pq.1.2, (T.norm_pairs pq h).1]
  · by_contra hlt
    obtain rfl := PlumbedDiscs.eq_of_norm_sub_lt h' h hi (x := x)
      ((not_le.1 hlt).trans T.tubeRadius_lt_radius) (h2.trans_lt hR)
    exact hlt h1

/-- A point of a solid tube is no rim point and meets no torus away from its point `0`. -/
theorem solidTube_ne {pq : (ι × ℂ) × (ι × ℂ)} (h : pq ∈ T.pairs) {a : ℂ}
    (ha : ‖a‖ ≤ T.tubeRadius) {t : ℝ} (ht : t ∈ Icc 0 T.height) :
    (∀ i, ∀ x : ℂ, ‖x‖ = 1 → T.toFun i (x, 0) ≠ T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ))) ∧
      ∀ pq' ∈ T.pairs, ∀ z : ℂ, T.torus pq' (z, 0) = T.toFun pq.1.1 (pq.1.2 + a, (t : ℂ)) →
        pq' = pq ∧ ∃ l ∈ gaussLattice, ‖z - l‖ ≤ T.tubeRadius := by
  refine ⟨fun i x hx he => ?_, fun pq' h' z he => ?_⟩
  · have hat := ha.trans_lt T.tubeRadius_lt_radius
    have htr := T.norm_ofReal_lt_radius ht
    obtain ⟨-, hxa, -⟩ | ⟨pq', h', ⟨-, -, hy, -⟩ | ⟨-, -, -, hy⟩⟩ :=
      PlumbedDiscs.eq_cases (mem_closedBall_zero_iff.2 hx.le)
        (PlumbedDiscs.add_mem_closedBall_fst h hat) (v := 0) (by simpa using T.radius_pos) htr he
    · rw [hxa] at hx
      linarith [norm_add_le pq.1.2 a, (T.norm_pairs pq h).1]
    all_goals
      rw [hy] at hx
      have hn := hx.symm.trans_le (norm_add_le _ _)
      rw [PlumbedDiscs.norm_sheetFlip] at hn
      linarith [(T.norm_pairs pq' h').1, (T.norm_pairs pq' h').2]
  · obtain ⟨rfl, -, l, hl, hzl⟩ := T.torus_mem_tube pq' h' pq h z a t ht ha he
    exact ⟨rfl, l, hl, by rwa [hzl]⟩

/-- **The squeeze of a stage.** The stage with thinner tubes is moved onto the stage, fixing a
neighbourhood of the sockets and of the rim. -/
theorem exists_stageSqueeze [T2Space M] [IsManifold J ∞ M] {k : ι}
    {q : Fin n → {pq // pq ∈ T.pairs}} (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    (hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 T.tubeRadius) :
    ∃ (H : M ≃ₜ M) (V : Set M), IsOpen V ∧ (∀ y ∈ V, H y = y) ∧
      (∀ j s (z : ℂ), T.socket s (q j) (z, 0) ∈ V) ∧
      (∀ x : ℂ, ‖x‖ = 1 → T.toFun k (x, 0) ∈ V) ∧ H '' (T.narrow hρ).stage k = T.stage k := by
  classical
  have hr := T.tubeRadius_pos
  set A : Set ℂ := puncturedPlane (1 / 4) ∩ {z | |(z - 0).re| ≤ 1 / 2 ∧ |(z - 0).im| ≤ 1 / 2}
  have hAc : IsCompact A := by
    have : A = T.squareAbout 0 ∩ puncturedPlane (1 / 4) := by
      refine Subset.antisymm (fun z hz => ⟨⟨fun l hl => ?_, hz.2⟩, hz.1⟩)
        fun z hz => ⟨hz.2, hz.1.2⟩
      exact hr.2.2.le.trans (hz.1 l hl)
    rw [this]
    refine (T.isCompact_squareAbout 0).inter_right ?_
    simp only [puncturedPlane, ofPred_forall]
    exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le continuous_const
      (by fun_prop)
  set S₀ : Set M := (fun x => T.toFun k (x, 0)) '' sphere 0 1 ∪
    ⋃ j, (fun z => T.torus (q j).1 (z, 0)) '' A with hS₀
  have hS₀c : IsCompact S₀ := by
    refine ((isCompact_sphere 0 1).image_of_continuousOn ((T.continuousOn_toFun k).comp
      (by fun_prop) fun x hx => ?_)).union (isCompact_iUnion fun j => hAc.image ?_)
    · exact T.mk_mem_domain (sphere_subset_closedBall hx) (by simpa using T.radius_pos)
    · exact (T.isTube_torus _ (q j).2).contMDiff.continuous.comp (by fun_prop)
  set Y : Fin n → Set M := fun j =>
    (fun w : ℂ × ℝ => T.toFun k ((q j).1.1.2 + w.1, (w.2 : ℂ))) ''
      (closedBall 0 T.tubeRadius ×ˢ Icc 0 T.height)
  have hYc : ∀ j, IsCompact (Y j) := fun j =>
    ((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      ((T.continuousOn_toFun k).comp (by fun_prop) fun w hw => T.mk_mem_domain
        (PlumbedDiscs.add_mem_closedBall_fst (q j).2
          ((mem_closedBall_zero_iff.1 hw.1).trans_lt T.tubeRadius_lt_radius))
        (T.norm_ofReal_lt_radius hw.2))
  have hYS : ∀ j, Disjoint S₀ (Y j) := fun j => disjoint_left.2 fun y hy hy' => by
    obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := hy'
    obtain ⟨h1, h2⟩ := solidTube_ne (q j).2 (mem_closedBall_zero_iff.1 ha) ht
    rw [hq j] at h1 h2
    rcases hy with ⟨x, hx, he⟩ | hy
    · exact h1 k x (mem_sphere_zero_iff_norm.1 hx) he
    · obtain ⟨i, z, hz, he⟩ := mem_iUnion.1 hy
      obtain ⟨-, l, hl, hzl⟩ := h2 _ (q i).2 z he
      linarith [hz.1 l hl]
  choose V U hV hU hSV hYU hVU using fun j =>
    SeparatedNhds.of_isCompact_isCompact hS₀c (hYc j) (hYS j)
  set Z : Fin n → Set M := fun j =>
    (U j)ᶜ ∪ ⋃ i, ⋃ (_ : i ≠ j), (T.narrow hρ).punctured (q i).1
  have hZ : ∀ j, IsClosed (Z j) := fun j => (hU j).isClosed_compl.union
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
      ((T.narrow hρ).isCompact_punctured (q i).2).isClosed)
  have hZY : ∀ j, ∀ a : ℂ, ∀ t ∈ Icc 0 T.height, ‖a‖ ≤ T.tubeRadius →
      T.toFun (q j).1.1.1 ((q j).1.1.2 + a, (t : ℂ)) ∉ Z j := fun j a t ht ha => by
    rintro (h | h)
    · exact h (hYU j ⟨(a, t), ⟨mem_closedBall_zero_iff.2 ha, ht⟩, by rw [hq j]⟩)
    · obtain ⟨i, hij, z, -, he⟩ := mem_iUnion₂.1 h
      exact hij (hqi (Subtype.ext ((solidTube_ne (q j).2 ha ht).2 _ (q i).2 z he).1))
  choose g R hrR hRr hR4 hgfix hgdisc hgann hgtube hgtor hgsq using fun j =>
    exists_squeeze (q j).2 hρ (hZ j) (hZY j)
  simp only [hq] at hgfix hgdisc hgann
  set box : Fin n → Set M := fun j =>
    T.toFun k '' (ball (q j).1.1.2 T.radius ×ˢ ball 0 T.radius)
  have hbox : ∀ i j, i ≠ j → Disjoint (box i) (box j) := fun i j hij => disjoint_left.2 <| by
    rintro _ ⟨⟨x, b⟩, ⟨hx, hb⟩, rfl⟩ ⟨⟨x', b'⟩, ⟨hx', hb'⟩, he⟩
    rw [mem_ball, dist_eq_norm] at hx hx'
    rw [mem_ball_zero_iff] at hb hb'
    refine PlumbedDiscs.box_ne_box (q i).2 (q j).2 (fun h => hij (hqi (Subtype.ext h))) hx hb hx'
      hb' ?_
    rw [hq i, hq j, add_sub_cancel, add_sub_cancel]
    exact he.symm
  obtain ⟨H, hH, hH'⟩ := exists_homeomorph_combine (A := fun j => box j \ Z j)
    (fun i j hij => (hbox i j hij).mono sdiff_subset sdiff_subset) g fun i y hy =>
      hgfix i y (imp_iff_not_or.1 fun hb => by_contra fun hz => hy ⟨hb, hz⟩)
  have hHg : ∀ j y, (∀ i, i ≠ j → y ∈ Z i ∨ y ∉ box i) → H y = g j y := fun j y hy => by
    by_cases h : y ∈ box j \ Z j
    · exact hH' j y h
    · rw [hH y fun i hi => ?_, hgfix j y
        (imp_iff_not_or.1 fun hb => by_contra fun hz => h ⟨hb, hz⟩)]
      rcases eq_or_ne i j with rfl | hij
      · exact h hi
      · exact (hy i hij).elim hi.2 fun h' => h' hi.1
  have hHfix : ∀ y, (∀ i, g i y = y) → H y = y := fun y hy => by
    by_cases h : ∃ i, y ∈ box i \ Z i
    · obtain ⟨i, hi⟩ := h
      rw [hH' i y hi, hy i]
    · exact hH y (not_exists.1 h)
  -- the pieces at each tube
  have hboxmem : ∀ j (x : ℂ), ‖x - (q j).1.1.2‖ < T.radius → T.toFun k (x, 0) ∈ box j :=
    fun j x hx => ⟨(x, 0), ⟨mem_ball.2 (by rwa [dist_eq_norm]),
      mem_ball_self T.radius_pos⟩, rfl⟩
  have hann : ∀ j, H '' ((fun x => T.toFun k (x, 0)) '' annulus (q j).1.1.2 ρ (R j)) =
      (fun x => T.toFun k (x, 0)) '' annulus (q j).1.1.2 T.tubeRadius (R j) := fun j => by
    rw [← hgann j]
    refine image_congr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hHg j _ fun i hij => Or.inr
      (disjoint_left.1 (hbox j i hij.symm) (hboxmem j x (hx.2.trans_lt (hRr j))))
  have htube : ∀ j, H '' (T.narrow hρ).tube (q j).1 = T.tube (q j).1 := fun j => by
    rw [← hgtube j]
    refine image_congr ?_
    rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    refine hHg j _ fun i hij => Or.inr (disjoint_left.1 (hbox j i hij.symm)
      ⟨((q j).1.1.2 + a, (t : ℂ)), ⟨?_, mem_ball_zero_iff.2 (T.norm_ofReal_lt_radius ht)⟩,
        by rw [← hq j]; rfl⟩)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left,
      show ‖a‖ = ρ from mem_sphere_zero_iff_norm.1 ha]
    exact hρ.2.trans T.tubeRadius_lt_radius
  have hpunct : ∀ j z, z ∈ puncturedPlane ρ → H (T.torus (q j).1 (z, 0)) =
      g j (T.torus (q j).1 (z, 0)) := fun j z hz =>
    hHg j _ fun i hij => Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hij.symm, z, hz, rfl⟩))
  have htor : ∀ j, H '' ((fun z => T.torus (q j).1 (z, 0)) '' annulus 0 ρ (R j)) =
      (fun z => T.torus (q j).1 (z, 0)) '' annulus 0 T.tubeRadius (R j) := fun j => by
    rw [← hgtor j]
    refine image_congr ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hz1, hz2⟩ : ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R j := by simpa [annulus] using hz
    exact hpunct j z (mem_puncturedPlane (hρ.2.le.trans hr.2.2.le) hz1 (by linarith [hR4 j]))
  have hfar : ∀ x ∈ closedBall (0 : ℂ) 1, (∀ j, R j ≤ ‖x - (q j).1.1.2‖) →
      H (T.toFun k (x, 0)) = T.toFun k (x, 0) := fun x hx hxR =>
    hHfix _ fun i => hgdisc i x hx (hxR i)
  have hsq : ∀ j (z : ℂ), |z.re| ≤ 1 / 2 → |z.im| ≤ 1 / 2 → R j ≤ ‖z‖ →
      H (T.torus (q j).1 (z, 0)) = T.torus (q j).1 (z, 0) := fun j z h1 h2 h3 => by
    rw [hpunct j z (mem_puncturedPlane_of_square (hρ.2.le.trans hr.2.2.le) h1 h2
      ((hρ.2.trans (hrR j)).le.trans h3)), hgsq j z h1 h2 h3]
  refine ⟨H, ⋂ j, V j, isOpen_iInter_of_finite hV, fun y hy => hH y fun i hi =>
    hi.2 (Or.inl (disjoint_left.1 (hVU i) (mem_iInter.1 hy i))), fun j s z => ?_, fun x hx => ?_,
    Subset.antisymm ?_ ?_⟩
  · refine mem_iInter.2 fun i => hSV i (Or.inr (mem_iUnion.2 ⟨j, ?_⟩))
    set b := socketBase s z with hb
    set l : ℂ := (_root_.round b.re : ℂ) + (_root_.round b.im : ℂ) * I
    have hl : l ∈ gaussLattice :=
      mem_gaussLattice.2 ⟨⟨_root_.round b.re, by simp [l]⟩, _root_.round b.im, by simp [l]⟩
    refine ⟨b - l, ⟨fun m hm => ?_, ?_, ?_⟩, ?_⟩
    · rw [sub_sub]
      exact (quarter_lt_norm_socketBase_sub s z (add_mem hl hm)).le
    · simpa [l] using abs_sub_round b.re
    · simpa [l] using abs_sub_round b.im
    · rw [T.socket_apply, mul_zero]
      show T.torus _ (b - l, 0) = T.torus _ (socketBase s z, 0)
      conv_rhs => rw [← hb, ← sub_add_cancel b l, (T.isTube_torus _ (q j).2).apply_add hl]
  · exact mem_iInter.2 fun i => hSV i (Or.inl ⟨x, mem_sphere_zero_iff_norm.2 hx, rfl⟩)
  · rintro _ ⟨y, hy, rfl⟩
    rw [T.mem_stage_iff]
    rcases (T.narrow hρ).mem_stage_iff.1 hy with ⟨x, hx, rfl⟩ | ⟨pq, h, hk, hy⟩
    · by_cases hfarx : ∀ j, R j ≤ ‖x - (q j).1.1.2‖
      · refine Or.inl ⟨x, ⟨hx.1, fun pq h hk => ?_⟩,
          (hfar x (mem_closedBall_zero_iff.2 hx.1) hfarx).symm⟩
        obtain ⟨j, rfl⟩ := hall pq h hk
        exact (hrR j).le.trans (hfarx j)
      · push Not at hfarx
        obtain ⟨j, hj⟩ := hfarx
        have hm : H (T.toFun k (x, 0)) ∈ _ :=
          (hann j).subset ⟨_, ⟨x, ⟨hx.2 _ (q j).2 (hq j), hj.le⟩, rfl⟩, rfl⟩
        obtain ⟨x', hx', he⟩ := hm
        exact Or.inl ⟨x', hq j ▸ annulus_subset_kept (q j).2 (hRr j) hx', he⟩
    · obtain ⟨j, rfl⟩ := hall pq h hk
      refine Or.inr ⟨_, (q j).2, hk, ?_⟩
      rcases hy with hy | hy
      · exact Or.inl ((htube j).subset ⟨y, hy, rfl⟩)
      · right
        rw [(T.narrow hρ).punctured_eq (q j).2 0] at hy
        obtain ⟨z, ⟨hz, hz1, hz2⟩, rfl⟩ := hy
        rw [sub_zero] at hz1 hz2
        rcases le_or_gt (R j) ‖z‖ with h3 | h3
        · refine ⟨z, mem_puncturedPlane_of_square hr.2.2.le hz1 hz2 ((hrR j).le.trans h3), ?_⟩
          exact (hsq j z hz1 hz2 h3).symm
        · have hm : H (T.torus (q j).1 (z, 0)) ∈ _ := (htor j).subset ⟨_, ⟨z,
            ⟨by simpa using hz 0 (zero_mem _), by rw [sub_zero]; exact h3.le⟩, rfl⟩, rfl⟩
          obtain ⟨z', hz', he⟩ := hm
          obtain ⟨h4, h5⟩ : T.tubeRadius ≤ ‖z'‖ ∧ ‖z'‖ ≤ R j := by simpa [annulus] using hz'
          exact ⟨z', mem_puncturedPlane hr.2.2.le h4 (by linarith [hR4 j]), he⟩
  · intro y hy
    rcases T.mem_stage_iff.1 hy with ⟨x, hx, rfl⟩ | ⟨pq, h, hk, hy⟩
    · by_cases hfarx : ∀ j, R j ≤ ‖x - (q j).1.1.2‖
      · exact ⟨_, (T.narrow hρ).mem_stage_iff.2 (Or.inl ⟨x, ⟨hx.1, fun pq h hk =>
          hρ.2.le.trans (hx.2 pq h hk)⟩, rfl⟩), hfar x (mem_closedBall_zero_iff.2 hx.1) hfarx⟩
      · push Not at hfarx
        obtain ⟨j, hj⟩ := hfarx
        obtain ⟨_, ⟨x', hx', rfl⟩, he⟩ :=
          (hann j).superset ⟨x, ⟨hx.2 _ (q j).2 (hq j), hj.le⟩, rfl⟩
        refine ⟨_, (T.narrow hρ).mem_stage_iff.2 (Or.inl ⟨x', hq j ▸ ?_, rfl⟩), he⟩
        exact annulus_subset_kept (T := T.narrow hρ) (q j).2 (hRr j) hx'
    · obtain ⟨j, rfl⟩ := hall pq h hk
      have hup : ∀ {y : M}, y ∈ (T.narrow hρ).tube (q j).1 ∨
          y ∈ (T.narrow hρ).punctured (q j).1 → y ∈ (T.narrow hρ).stage k := fun hy =>
        (T.narrow hρ).mem_stage_iff.2 (Or.inr ⟨_, (q j).2, hk, hy⟩)
      rcases hy with hy | hy
      · obtain ⟨y', hy', he⟩ := (htube j).superset hy
        exact ⟨y', hup (Or.inl hy'), he⟩
      · rw [T.punctured_eq (q j).2 0] at hy
        obtain ⟨z, ⟨hz, hz1, hz2⟩, rfl⟩ := hy
        rw [sub_zero] at hz1 hz2
        rcases le_or_gt (R j) ‖z‖ with h3 | h3
        · exact ⟨_, hup (Or.inr ⟨z, fun l hl => hρ.2.le.trans (hz l hl), rfl⟩),
            hsq j z hz1 hz2 h3⟩
        · obtain ⟨_, ⟨z', hz', rfl⟩, he⟩ := (htor j).superset ⟨z,
            ⟨by simpa using hz 0 (zero_mem _), by rw [sub_zero]; exact h3.le⟩, rfl⟩
          obtain ⟨h4, h5⟩ : ρ ≤ ‖z'‖ ∧ ‖z'‖ ≤ R j := by simpa [annulus] using hz'
          exact ⟨_, hup (Or.inr ⟨z', mem_puncturedPlane (hρ.2.le.trans hr.2.2.le) h4
            (by linarith [hR4 j]), rfl⟩), he⟩

/-- **The frame of a stage of tubed discs.** -/
theorem exists_stageFrame [T2Space M] [IsManifold J ∞ M] {k : ι}
    {q : Fin n → {pq // pq ∈ T.pairs}} (hq : ∀ j, (q j).1.1.1 = k) (hqi : Injective q)
    (hall : ∀ pq ∈ T.pairs, pq.1.1 = k → ∃ j, (q j).1 = pq) :
    ∃ (N : M × ℂ → M) (κ : ℝ), IsStageFrame J (T.toFun k) 1 (fun j ε => T.socket (!ε) (q j))
      (fun _ => 0) (fun _ => OpenPartialHomeomorph.univBall (0 : ℝ) (1 / 4)) (T.stage k) N κ := by
  have hρ : T.tubeRadius / 2 ∈ Ioo 0 T.tubeRadius :=
    ⟨half_pos T.tubeRadius_pos.1, half_lt_self T.tubeRadius_pos.1⟩
  obtain ⟨H, V, hV, hfix, hsock, hrim, hH⟩ := exists_stageSqueeze hq hqi hall hρ
  obtain ⟨N, κ, hF⟩ := exists_tubedFrame (T.narrow hρ) k q hq hqi hall
    (ρ := T.tubeRadius) hρ.2 fun j a b ha hb => by
      have := T.torus_eq _ (q j).2 a b ha hb
      rw [hq j] at this
      exact this
  -- thin boxes at the sockets and at the rim lie in the fixed part
  have hC : ∀ j ε, ∃ δ > (0 : ℝ), ∀ p : ℂ × ℂ, |p.1.im| ≤ δ → ‖p.2‖ ≤ δ →
      T.socket (!ε) (q j) p ∈ V := fun j ε => by
    obtain ⟨δ, hδ, hin⟩ := (T.isTube_socket (!ε) (q j)).exists_circle_mem hV
      fun s => hsock j (!ε) s
    exact ⟨δ / 2, half_pos hδ, fun p h1 h2 => hin p.1 p.2 (by linarith) (by linarith)⟩
  choose δC hδC hδCmem using hC
  obtain ⟨δR, hδR, hRmem⟩ : ∃ δ > (0 : ℝ), ∀ x v : ℂ, |‖x‖ - 1| ≤ δ → ‖v‖ ≤ δ →
      T.toFun k (x, v) ∈ V := by
    have hK : IsCompact (sphere (0 : ℂ) 1 ×ˢ {(0 : ℂ)}) :=
      (isCompact_sphere 0 1).prod isCompact_singleton
    obtain ⟨δ, hδ, hδV⟩ := hK.exists_cthickening_subset_open
      ((T.continuousOn_toFun k).isOpen_inter_preimage (isOpen_ball.prod isOpen_ball) hV) (by
        rintro ⟨x, v⟩ ⟨hx, rfl : v = 0⟩
        exact ⟨T.mk_mem_domain (sphere_subset_closedBall hx) (by simpa using T.radius_pos),
          hrim x (mem_sphere_zero_iff_norm.1 hx)⟩)
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), fun x v hx hv => ?_⟩
    have hx0 : x ≠ 0 := fun h => by
      rw [h, norm_zero] at hx
      norm_num at hx
    refine (hδV (mem_cthickening_of_dist_le (x, v) ((‖x‖⁻¹ : ℝ) • x, 0) δ _
      ⟨mem_sphere_zero_iff_norm.2 (by simp [hx0]), rfl⟩ ?_)).2
    rw [Prod.dist_eq, max_le_iff, dist_eq_norm, dist_zero_right]
    refine ⟨?_, hv.trans (min_le_left _ _)⟩
    rw [show x - (‖x‖⁻¹ : ℝ) • x = (1 - ‖x‖⁻¹) • x by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_norm x, ← abs_mul, abs_norm, sub_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hx0), one_mul]
    exact hx.trans (min_le_left _ _)
  obtain ⟨κ', ⟨hκκ, hκR, hκC⟩, hκ'⟩ := ((((eventually_le_nhds hF.pos).and
    ((eventually_le_nhds hδR).and (eventually_all.2 fun j : Fin n => eventually_all.2 fun ε =>
      eventually_le_nhds (hδC j ε)))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (α := ℝ) (a := 0) (s := Ioi 0))).exists
  replace hκ' : 0 < κ' := hκ'
  have hle : closedBall (0 : ℂ) κ' ⊆ closedBall 0 κ := closedBall_subset_closedBall hκκ
  have hfix' : ∀ y ∈ V, H.symm y = y := fun y hy => by
    conv_lhs => rw [← hfix y hy]
    exact H.symm_apply_apply y
  have hback : ∀ s ∈ T.stage k, H.symm s ∈ (T.narrow hρ).stage k := fun s hs => by
    obtain ⟨y, hy, rfl⟩ := hH.superset hs
    rwa [H.symm_apply_apply]
  refine ⟨fun w => H (N (H.symm w.1, w.2)), κ', ⟨hκ', hF.abs_sign,
    fun j => isCrossing_socket T (q j) hκ', fun i j hij ε ε' z z' h1 h2 =>
      hF.disjoint i j hij ε ε' z z' (h1.trans hκκ) (h2.trans hκκ), T.isCompact_stage k,
    H.continuous.comp_continuousOn (hF.continuousOn.comp
      ((H.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun w hw => ⟨hback _ hw.1, hle hw.2⟩),
    H.injective.comp_injOn (hF.injOn.comp (f := fun w : M × ℂ => (H.symm w.1, w.2))
      (fun a _ b _ h => Prod.ext (H.symm.injective (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
      fun w hw => ⟨hback _ hw.1, hle hw.2⟩),
    fun s hs => by show H (N (H.symm s, 0)) = s; rw [hF.apply_zero _ (hback s hs),
      H.apply_symm_apply],
    fun j ε z hz => ?_, fun j ε z v hz hv => ?_, fun x hx hx1 => ?_,
    fun s hs x v w hx hv hw he => ?_, fun j ε z x hz hx =>
      hF.rim_socket j ε z x (hz.trans hκκ) (hx.trans hκκ)⟩⟩
  · rw [← hfix _ (hsock j (!ε) z), ← hH]
    exact mem_image_of_mem H (hF.socket_mem j ε z (hz.trans hκκ))
  · show H (N (H.symm (T.socket (!ε) (q j) (z, 0)), v)) = _
    rw [hfix' _ (hsock j (!ε) z)]
    have h1 : N (T.socket (!ε) (q j) (z, 0), v) = T.socket (!ε) (q j) (z, socketFibre ε v) :=
      hF.socket_eq j ε z v (hz.trans hκκ) (hv.trans hκκ)
    rw [h1, hfix _ (hδCmem j ε _ (hz.trans (hκC j ε))
      (by rw [norm_socketFibre]; exact hv.trans (hκC j ε)))]
  · obtain ⟨hxS, hN⟩ := hF.rim_eq x (by linarith) hx1
    have hxd : |‖x‖ - 1| ≤ δR := by rw [abs_le]; constructor <;> linarith
    have hxV : T.toFun k (x, 0) ∈ V := hRmem x 0 hxd (by simpa using hδR.le)
    refine ⟨?_, fun v hv => ?_⟩
    · rw [← hfix _ hxV, ← hH]
      exact mem_image_of_mem H hxS
    · show H (N (H.symm (T.toFun k (x, 0)), v)) = _
      rw [hfix' _ hxV]
      have h1 : N (T.toFun k (x, 0), v) = T.toFun k (x, ⟨v.re, 1 * v.im⟩) :=
        hN v (hv.trans hκκ)
      rw [h1, hfix _ (hRmem x _ hxd (by simpa using hv.trans hκR))]
  · have hxv := hRmem x v (hx.trans hκR) (hv.trans hκR)
    replace he : H (N (H.symm s, w)) = T.toFun k (x, v) := he
    rw [← hfix _ hxv] at he
    obtain ⟨h1, h2⟩ := hF.rim_unique _ (hback s hs) x v w (hx.trans hκκ) (hv.trans hκκ)
      (hw.trans hκκ) (H.injective he)
    refine ⟨h1, ?_⟩
    have h3 : H.symm s = T.toFun k (x, 0) := h2
    rw [← H.apply_symm_apply s, h3, hfix _ (hRmem x 0 (hx.trans hκR) (by simpa using hδR.le))]

end DiscEmbedding.StageEmbedding
