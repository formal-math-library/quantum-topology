/-
The crossings of the diagram of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripDiagram

/-!
# The crossings of the diagram

Where a lower and an upper circle meet, the plane curves under them are two lines or two rays out
of a common end, so the circles have a crossing chart there.  Every circle meets one of the other
family: in the stub before the crossing on the under strand, on a leg, at a level, or at the end
of a long upper arc.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_stripDiagram`: the diagram of a layout.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel Filter

noncomputable section

namespace FloerAnalysis.BDC.StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- A disc about the origin, small enough for an eventual property, as the whole plane. -/
theorem exists_shrink {P : ℂ → Prop} (hP : ∀ᶠ v in 𝓝 0, P v) :
    ∃ (u : ℂ → ℂ) (k : ℂ → ℝ), IsEmbedding u ∧ u 0 = 0 ∧ (∀ v, u v = k v • v ∧ 0 < k v) ∧
      ∀ v, P (u v) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hP
  refine ⟨fun v => r • (Homeomorph.unitBall v : ℂ), fun v => r * (√(1 + ‖v‖ ^ 2))⁻¹,
    (Homeomorph.smulOfNeZero r hr.ne').isEmbedding.comp
      (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding), by simp,
    fun v => ⟨by rw [mul_smul]; rfl, mul_pos hr (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))⟩,
    fun v => hball _ ?_⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 (Homeomorph.unitBall v).2)

/-- Near a point of a strip no other point lies. -/
theorem eventually_dir_notMem_points (x : X) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, w ≠ z → dir (L.place x w) ∉ L.data.points := by
  have hfin : ((fun w => dir (L.place x w)) ⁻¹' L.data.points \ {z}).Finite :=
    ((finite_range _).preimage (dir_injective.comp (L.place x).injective).injOn).sdiff
  filter_upwards [hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with w hw hne h
  exact hw ⟨h, hne⟩

omit [T2Space Y] in
/-- Lines crossing in a strip give a crossing chart upstairs. -/
theorem exists_chart_of_crossesAt (hπ : IsDoubleBranchedCover π L.data.carrier) {x : X} {z : ℂ}
    {A' B' Ca Cb : Set ℂ} (h : CrossesAt A' B' z) (hpts : dir (L.place x z) ∉ L.data.points)
    (hCa : ∀ᶠ w in 𝓝 z, L.place x w ∈ Ca ↔ w ∈ A') (hCb : ∀ᶠ w in 𝓝 z, L.place x w ∈ Cb ↔ w ∈ B')
    {y : Y} (hy : π y = L.stripPoint x z) {A B : Set Y}
    (hA : ∀ᶠ w in 𝓝 y, w ∈ A ↔ π w ∈ equatorPoint '' Ca)
    (hB : ∀ᶠ w in 𝓝 y, w ∈ B ↔ π w ∈ equatorPoint '' Cb) :
    ∃ cc, IsCrossingChart (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) A B y cc := by
  obtain ⟨a, b, c, d, ha, hb, hne⟩ := h
  have hD : a * d - b * c ≠ 0 := sub_ne_zero.2 hne
  let T : ℂ → ℂ := fun v => z + ⟨(d * v.im - b * v.re) / (a * d - b * c),
    (a * v.re - c * v.im) / (a * d - b * c)⟩
  have hTc : Continuous T := continuous_const.add
    (Complex.equivRealProdCLM.symm.continuous.comp (f := fun v : ℂ =>
      ((d * v.im - b * v.re) / (a * d - b * c), (a * v.re - c * v.im) / (a * d - b * c)))
      (by fun_prop))
  have hTim : ∀ v, a * (T v).re + b * (T v).im = a * z.re + b * z.im + v.im := fun v => by
    simp only [T, Complex.add_re, Complex.add_im]
    field_simp
    ring
  have hTre : ∀ v, c * (T v).re + d * (T v).im = c * z.re + d * z.im + v.re := fun v => by
    have key : c * ((d * v.im - b * v.re) / (a * d - b * c)) +
        d * ((a * v.re - c * v.im) / (a * d - b * c)) = v.re := by
      rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hD]
      ring
    simp only [T, Complex.add_re, Complex.add_im]
    linarith
  have hT0 : T 0 = z := by
    apply Complex.ext <;> simp [T]
  have hTe : IsEmbedding T := by
    refine Function.LeftInverse.isEmbedding
      (f := fun w : ℂ => (⟨c * w.re + d * w.im - (c * z.re + d * z.im),
        a * w.re + b * w.im - (a * z.re + b * z.im)⟩ : ℂ))
      (fun v => Complex.ext ?_ ?_) ?_ hTc
    · show c * (T v).re + d * (T v).im - _ = v.re
      rw [hTre]; ring
    · show a * (T v).re + b * (T v).im - _ = v.im
      rw [hTim]; ring
    · exact Complex.equivRealProdCLM.symm.continuous.comp (f := fun w : ℂ =>
        (c * w.re + d * w.im - (c * z.re + d * z.im),
          a * w.re + b * w.im - (a * z.re + b * z.im))) (by fun_prop)
  have hgood : ∀ᶠ v in 𝓝 0, dir (L.place x (T v)) ∉ L.data.points ∧
      (L.place x (T v) ∈ Ca ↔ v.im = 0) ∧ (L.place x (T v) ∈ Cb ↔ v.re = 0) := by
    have ht : Tendsto T (𝓝 0) (𝓝 z) := hT0 ▸ hTc.continuousAt
    filter_upwards [ht.eventually (L.eventually_dir_notMem_points x z), ht.eventually hCa,
      ht.eventually hCb, ht.eventually ha, ht.eventually hb] with v h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_⟩
    · by_cases hv : T v = z
      · rw [hv]; exact hpts
      · exact h1 hv
    · rw [h2, h4, hTim]; constructor <;> intro h <;> linarith
    · rw [h3, h5, hTre]; constructor <;> intro h <;> linarith
  obtain ⟨u, k, hu, hu0, huk, hP⟩ := exists_shrink hgood
  refine L.data.exists_isCrossingChart_of_chart hπ (c := fun v => L.place x (T (u v)))
    ((L.place x).isEmbedding.comp (hTe.comp hu)) (fun v => (hP v).1)
    (Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    (by rw [hy, hu0, hT0]; rfl) hA hB
  · rw [(hP v).2.1, (huk v).1, Complex.smul_im, smul_eq_mul, mul_eq_zero,
      or_iff_right (huk v).2.ne']
  · rw [(hP v).2.2, (huk v).1, Complex.smul_re, smul_eq_mul, mul_eq_zero,
      or_iff_right (huk v).2.ne']

/-- Rays out of a common end in opposite directions give a crossing chart upstairs. -/
theorem exists_chart_of_leavesAt (hπ : IsDoubleBranchedCover π L.data.carrier) {x : X} {z d : ℂ}
    {A' B' Ca Cb : Set ℂ} (hd : d ≠ 0) (hA' : LeavesAt A' z d) (hB' : LeavesAt B' z (-d))
    (hpts : dir (L.place x z) ∈ L.data.points)
    (hCa : ∀ᶠ w in 𝓝 z, L.place x w ∈ Ca ↔ w ∈ A') (hCb : ∀ᶠ w in 𝓝 z, L.place x w ∈ Cb ↔ w ∈ B')
    {y : Y} (hy : π y = L.stripPoint x z) {A B : Set Y}
    (hA : ∀ᶠ w in 𝓝 y, w ∈ A ↔ π w ∈ equatorPoint '' Ca)
    (hB : ∀ᶠ w in 𝓝 y, w ∈ B ↔ π w ∈ equatorPoint '' Cb) :
    ∃ cc, IsCrossingChart (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
      π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) A B y cc := by
  let T : ℂ → ℂ := fun v => z + d * v
  have hTc : Continuous T := by fun_prop
  have hTe : IsEmbedding T :=
    ((Homeomorph.mulLeft₀ d hd).trans (Homeomorph.addLeft z)).isEmbedding
  have hgood : ∀ᶠ v in 𝓝 0, (v ≠ 0 → dir (L.place x (T v)) ∉ L.data.points) ∧
      (L.place x (T v) ∈ Ca ↔ v.im = 0 ∧ 0 ≤ v.re) ∧
      (L.place x (T v) ∈ Cb ↔ v.im = 0 ∧ v.re ≤ 0) := by
    have ht : Tendsto T (𝓝 0) (𝓝 z) := by simpa [T] using hTc.tendsto 0
    filter_upwards [ht.eventually (L.eventually_dir_notMem_points x z), ht.eventually hCa,
      ht.eventually hCb, ht.eventually hA', ht.eventually hB'] with v h1 h2 h3 h4 h5
    refine ⟨fun hv => h1 (by simp [T, hd, hv]), ?_, ?_⟩
    · rw [h2, h4]; simp [T, hd]
    · rw [h3, h5, show (T v - z) / -d = -v by simp [T, div_neg, hd]]
      simp
  obtain ⟨u, k, hu, hu0, huk, hP⟩ := exists_shrink hgood
  have hTu0 : T (u 0) = z := by simp [T, hu0]
  refine L.data.exists_isCrossingChart_of_end hπ (c := fun v => L.place x (T (u v)))
    ((L.place x).isEmbedding.comp (hTe.comp hu)) (by rw [hTu0]; exact hpts)
    (fun v hv => (hP v).1 (by rw [(huk v).1]; exact smul_ne_zero (huk v).2.ne' hv))
    (Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    (by rw [hy, hTu0]; rfl) hA hB
  · rw [(hP v).2.1, (huk v).1, Complex.smul_im, Complex.smul_re, smul_eq_mul, smul_eq_mul,
      mul_eq_zero, or_iff_right (huk v).2.ne', mul_nonneg_iff_of_pos_left (huk v).2]
  · rw [(hP v).2.2, (huk v).1, Complex.smul_im, Complex.smul_re, smul_eq_mul, smul_eq_mul,
      mul_eq_zero, or_iff_right (huk v).2.ne']
    exact and_congr_right fun _ => ⟨fun h => nonpos_of_mul_nonpos_right h (huk v).2,
      fun h => mul_nonpos_of_nonneg_of_nonpos (huk v).2.le h⟩

variable (root : X)

theorem curve_subset_strip {x : X} {C : Set ℂ} (hC : L.IsLowerCurve root x C) {z : ℂ} (hz : z ∈ C) :
    z ∈ strip (L.turn x) (L.num x) ∧ strip (L.turn x) (L.num x) ∈ 𝓝 z := by
  have hn : (0 : ℝ) ≤ (L.num x : ℝ) := Nat.cast_nonneg _
  have key : ∀ {u v : ℝ}, |z.re| ≤ u → |z.im| ≤ v → u + v < 10 →
      z ∈ strip (L.turn x) (L.num x) ∧ strip (L.turn x) (L.num x) ∈ 𝓝 z := fun {u v} hu hv huv => by
    have hmem := mem_strip_of_small (e := L.turn x) (n := L.num x) (z := z) (by linarith)
    refine ⟨hmem, ?_⟩
    obtain ⟨a1, a2⟩ := abs_le.1 hu
    obtain ⟨a3, a4⟩ := abs_le.1 hv
    rcases across_along_cases (L.turn x) z with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
      exact strip_mem_nhds (by rw [e1, abs_lt]; constructor <;> linarith) (by rw [e2]; linarith)
  rcases hC with rfl | ⟨r, -, -, rfl⟩
  · obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := mem_gapRim.1 hz
    exact key (u := 83 / 10) (v := 6 / 5) (abs_le.2 ⟨by linarith, h2⟩)
      (abs_le.2 ⟨h3, by linarith⟩) (by norm_num)
  · cases r with
    | cross =>
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_cross.1 hz
      exact key (u := 0) (v := 1) (by rw [h0, abs_zero]) (abs_le.2 ⟨h1, by linarith⟩) (by norm_num)
    | gap =>
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_gap.1 hz
      exact key (u := 1) (v := 0) (abs_le.2 ⟨h1, by linarith⟩) (by rw [h0, abs_zero]) (by norm_num)
    | leg i =>
      have h := mem_lowerArc_leg.1 hz
      match i with
      | 0 | 2 =>
        obtain ⟨h0, h1, h2⟩ := h
        exact key (u := 8) (v := 0) (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h0, abs_zero])
          (by norm_num)
      | 1 | 3 =>
        obtain ⟨h0, h1, h2⟩ := h
        exact key (u := 0) (v := 8) (by rw [h0, abs_zero]) (abs_le.2 ⟨by linarith, by linarith⟩)
          (by norm_num)
    | hit j side =>
      obtain ⟨h0, h1, h2⟩ := mem_lowerArc_hit.1 hz
      refine ⟨lowerArc_subset_strip _ hz, strip_mem_nhds (abs_lt.2 ?_)
        (by rw [h0]; linarith [le_level (j : ℕ)])⟩
      cases side <;> simp only [sideSign, cond_false, cond_true, neg_mul, one_mul] at h1 h2 <;>
        constructor <;> linarith

variable {s : Fin 2 → C(L.data.upperOff, Y)}

/-- **The diagram of a layout.**  The circles form a Heegaard diagram with a crossing chart at
every common point, and every circle meets one of the other family. -/
theorem exists_stripDiagram (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i x, π (s i x) = (x : sphere _ _)) (hne : ∀ x, s 0 x ≠ s 1 x)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) :
    ∃ α β : Fin g → Circle → Y, L.IsStripCircles π root s α β ∧
      IsHeegaardDiagram g (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)))
        (π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1)) α β ∧
      (∀ y ∈ (⋃ a, range (α a)) ∩ ⋃ b, range (β b), ∃ cc, IsCrossingChart
        (π ⁻¹' range (ClosedBall.hemisphere (n := 3) (-1)) ∩
          π ⁻¹' range (ClosedBall.hemisphere (n := 3) 1))
        (⋃ a, range (α a)) (⋃ b, range (β b)) y cc) ∧
      (∀ a, (range (α a) ∩ ⋃ b, range (β b)).Nonempty) ∧
      (∀ b, (range (β b) ∩ ⋃ a, range (α a)).Nonempty) ∧ L.IsOverLayout π root α β := by
  obtain ⟨α, β, hS, hD, hα, hβ, hover⟩ := L.exists_circles root hπ hs hne hall
  refine ⟨α, β, hS, hD, ?_, ?_, ?_, hover⟩
  · rintro y ⟨hya, hyb⟩
    obtain ⟨x, C, z, hC, hz, hyz, hA⟩ := hα.local_eq y hya
    obtain ⟨hstrip, hnhd⟩ := L.curve_subset_strip root hC hz
    have hCa : ∀ᶠ w in 𝓝 z, L.place x w ∈ L.place x '' C ↔ w ∈ C :=
      Eventually.of_forall fun w => (L.place x).injective.mem_set_image
    have hnpts : z ∉ upperSet (L.turn x) (L.num x) → dir (L.place x z) ∉ L.data.points :=
      fun hn h => by
        obtain ⟨r, b, rfl⟩ := L.exists_lowerEnd_of_mem_points hstrip h
        exact hn (lowerEnd_mem_upperSet r b)
    rcases hβ.local_eq y hyb with ⟨i, hi, hyi, hB⟩ | ⟨x', r, z', hr, hz', hyz', hB⟩
    · rw [hyz] at hyi
      have hzi := equatorPoint_injective.mem_set_image.1 hyi
      have hpiece : z ∈ upperArc (L.turn x) (n := L.num x) .south ∨
          ∃ r' : OuterRole (L.num x), z ∈ stem (L.turn x) r' := by
        rcases L.upper_cases hstrip hzi with ⟨r, hir, hr⟩ | ⟨r, -, hr⟩
        · by_cases hrs : r = .south
          · exact Or.inl (hrs ▸ hr)
          · exact absurd hir (hi.2 x r hrs)
        · exact Or.inr ⟨r, hr⟩
      have hCb : ∀ᶠ w in 𝓝 z, L.place x w ∈ L.data.upper i ↔
          w ∈ upperSet (L.turn x) (L.num x) := by
        filter_upwards [hnhd, (L.place x).continuous.continuousAt.eventually
          (eventually_mem_iUnion_iff (fun j => (L.data.isArc_upper j).isCompact.isClosed)
            L.data.disjoint_upper hzi)] with w hw hw'
        rw [← hw', L.mem_upper_iff_upperSet hw]
      rcases hC with rfl | ⟨r, hr, -, rfl⟩
      · refine L.exists_chart_of_crossesAt hπ (crossesAt_gapRim_upperSet hz hpiece) (fun h => ?_)
          hCa hCb hyz hA hB
        obtain ⟨r, b, rfl⟩ := L.exists_lowerEnd_of_mem_points hstrip h
        refine disjoint_left.1 (disjoint_lowerArc_gapRim (e := L.turn x) r) ?_ hz
        cases b
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      · obtain ⟨⟨b, rfl⟩, d, hd, hla, hlb⟩ := leavesAt_lowerArc_upperSet hr hz hpiece
        exact L.exists_chart_of_leavesAt hπ hd hla hlb (L.dir_place_lowerEnd_mem_points x r b)
          hCa hCb hyz hA hB
    · obtain ⟨rfl, rfl⟩ := L.rim_eq_of_stripPoint (upperDisc_subset_strip r hz'.1) hstrip
        (hyz'.symm.trans hyz)
      have hCb : ∀ᶠ w in 𝓝 z', L.place x' w ∈ L.place x' '' upperRim (L.turn x') r ↔
          w ∈ upperRim (L.turn x') r :=
        Eventually.of_forall fun w => (L.place x').injective.mem_set_image
      have hoff := hnpts (notMem_upperSet_of_mem_upperRim hz')
      rcases hC with rfl | ⟨r', hr', -, rfl⟩
      · exact L.exists_chart_of_crossesAt hπ (crossesAt_gapRim_upperRim hz hz') hoff hCa hCb hyz
          hA hB
      · exact L.exists_chart_of_crossesAt hπ (crossesAt_lowerArc_upperRim hr' hz hz') hoff hCa hCb
          hyz hA hB
  · intro a
    rcases hα.circle a with ⟨x, hx⟩ | ⟨x, r, hr, hr', he⟩
    · -- the stub before the crossing on the under strand
      have hz : (⟨0, -(6 / 5)⟩ : ℂ) ∈ gapRim := mem_gapRim.2 (by norm_num)
      obtain ⟨y, hy, hyz⟩ := hx _ hz
      have hi : L.upperIdx ⟨x, .south⟩ ≠ L.rootUpper root ∧ ∀ x' r', r' ≠ UpperRole.south →
          L.upperIdx ⟨x, .south⟩ ≠ L.upperIdx ⟨x', r'⟩ := by
        refine ⟨fun h => L.rootUpper_notMem root ⟨_, h⟩, fun x' r' hr' h => ?_⟩
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.upperIdx.injective h)
        exact hr' (eq_of_heq h').symm
      refine ⟨y, hy, hS.beta_arc _ hi.1 hi.2 y ?_⟩
      rw [hyz, L.upper_eq]
      exact mem_image_of_mem _ (mem_image_of_mem _ (mem_upperArc_south.2 (by norm_num)))
    · have hfull : ∀ (z : ℂ) (y : Y), z ∈ lowerArc (L.turn x) r → π y = L.stripPoint x z →
          y ∈ range (α a) := fun z y hz hy =>
        he.ge (by rw [mem_preimage, hy]; exact mem_image_of_mem _ (mem_image_of_mem _ hz))
      have hrim : ∀ (r' : UpperRole (L.num x)) (z : ℂ), r' ≠ .south → z ∈ lowerArc (L.turn x) r →
          z ∈ upperRim (L.turn x) r' → (range (α a) ∩ ⋃ b, range (β b)).Nonempty := by
        intro r' z hr'' hz hz'
        have hoff : L.stripPoint x z ∈ L.data.upperOff :=
          (L.stripPoint_mem_upperOff_iff (lowerArc_subset_strip r hz)).2
            (notMem_upperSet_of_mem_upperRim hz')
        exact ⟨s (upperSheet r') ⟨_, hoff⟩, hfull z _ hz (hs _ _),
          (hS.beta_rim x r' hr'' z hz' hoff _ (hs _ _)).2 rfl⟩
      cases r with
      | gap => exact absurd rfl hr
      | cross =>
        exact hrim .east ⟨0, -(2 / 5)⟩ (by simp) (mem_lowerArc_cross.2 (by norm_num))
          (mem_upperRim.2 (by norm_num [discMap, discSides]))
      | leg i =>
        refine hrim .west ((12 / 5 : ℂ) * Complex.I ^ (i : ℕ)) (by simp) (mem_lowerArc_leg.2 ?_)
          (mem_upperRim.2 ?_)
        · fin_cases i <;> simp [pow_succ] <;> norm_num
        · fin_cases i <;> simp [discMap, discSides, pow_succ] <;> norm_num
      | hit j side =>
        obtain ⟨w1, w2⟩ := boxWidth_mem_Ico j.2
        have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have := le_level (j : ℕ)
        refine hrim (.mid j) (point (L.turn x) (sideSign side * boxWidth (L.num x) j) (level j))
          (by simp) (mem_lowerArc_hit.2 ?_) (mem_upperRim.2 ?_)
        · cases side <;> simp [sideSign] <;> constructor <;> linarith
        · simp only [discMap, discSides, stripMap_re, stripMap_im, across_point, along_point,
            mem_Icc]
          cases side <;> simp [sideSign] <;> (repeat' constructor) <;> linarith
  · intro b
    rcases hβ.circle b with ⟨x, r, hr, hx⟩ | ⟨i, hi, he⟩
    · have harc : ∀ (r' : LowerRole (L.num x)) (z : ℂ), r' ≠ .gap →
          L.lowerIdx ⟨x, r'⟩ ≠ L.rootLower root → z ∈ lowerArc (L.turn x) r' →
          z ∈ upperRim (L.turn x) r → (range (β b) ∩ ⋃ a, range (α a)).Nonempty := by
        intro r' z hr' hroot hz hz'
        obtain ⟨y, hy, hyz⟩ := hx z hz'
        refine ⟨y, hy, hS.alpha_arc _ hroot (fun x' h => ?_) y ?_⟩
        · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
          exact hr' (eq_of_heq h')
        · rw [hyz, L.lower_eq]
          exact mem_image_of_mem _ (mem_image_of_mem _ hz)
      have hroot : ∀ r' : LowerRole (L.num x), (∀ h : x = root, r' ≠ .leg 3) →
          L.lowerIdx ⟨x, r'⟩ ≠ L.rootLower root := fun r' h e => by
        obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective e)
        exact h rfl (eq_of_heq h')
      cases r with
      | south => exact absurd rfl hr
      | east =>
        exact harc .cross ⟨0, -(2 / 5)⟩ (by simp) (hroot _ fun _ => by simp)
          (mem_lowerArc_cross.2 (by norm_num))
          (mem_upperRim.2 (by norm_num [discMap, discSides]))
      | west =>
        exact harc (.leg 0) ⟨12 / 5, 0⟩ (by simp) (hroot _ fun _ => by simp)
          (mem_lowerArc_leg.2 (show _ ∧ _ by norm_num))
          (mem_upperRim.2 (by norm_num [discMap, discSides]))
      | north =>
        refine harc .cross ⟨0, -(9 / 20)⟩ (by simp) (hroot _ fun _ => by simp)
          (mem_lowerArc_cross.2 (by norm_num)) ⟨mem_upperDisc_north.2 ?_, fun h => ?_⟩
        · obtain ⟨e1, e2⟩ := bend_of_le (y := (-(9 / 20) : ℝ)) (by norm_num)
          show (0 : ℝ) ∈ Icc _ _ ∧ _
          simp only [e1, e2]
          norm_num
        · exact lt_irrefl _ (mem_upperInside_north.1 h).2.1
      | mid j =>
        obtain ⟨w1, w2⟩ := boxWidth_mem_Ico j.2
        have hj : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
        have := le_level (j : ℕ)
        refine harc (.hit j true) (point (L.turn x) (boxWidth (L.num x) j) (level j)) (by simp)
          (hroot _ fun _ => by simp) (mem_lowerArc_hit.2 ?_) (mem_upperRim.2 ?_)
        · simp [sideSign]; constructor <;> linarith
        · simp only [discMap, discSides, stripMap_re, stripMap_im, across_point, along_point,
            mem_Icc]
          simp; (repeat' constructor) <;> linarith
    · by_cases hshort : ∃ x, i = L.upperIdx ⟨x, .south⟩
      · -- the stub before the crossing on the under strand
        obtain ⟨x, rfl⟩ := hshort
        obtain ⟨y, hy⟩ := surjective_of_isDoubleBranchedCover hπ (L.stripPoint x ⟨0, -1⟩)
        refine ⟨y, he.ge ?_, hS.alpha_arc (L.lowerIdx ⟨x, .cross⟩) (fun h => ?_) (fun x' h => ?_)
          y ?_⟩
        · rw [mem_preimage, hy, L.upper_eq]
          exact mem_image_of_mem _ (mem_image_of_mem _ (mem_upperArc_south.2 (by norm_num)))
        · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
          simp at h'
        · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
          simp at h'
        · rw [hy, L.lower_eq]
          exact mem_image_of_mem _ (mem_image_of_mem _ (mem_lowerArc_cross.2 (by norm_num)))
      -- an end of a long arc
      obtain ⟨e, he'⟩ := L.data.ends_eq.le ⟨(i, false), rfl⟩
      obtain ⟨x, r, c, -, hxr⟩ := L.exists_lowerEnd_eq e.1 e.2
      set z := lowerEnd (L.turn x) (n := L.num x) r c
      have hz : z ∈ lowerArc (L.turn x) r := by
        cases c
        exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
      have hzi : L.place x z ∈ L.data.upper i := by
        rw [← hxr, show L.data.lowerEnd e.1 e.2 = L.data.upperEnd i false from he']
        exact (L.data.isArc_upper i).left_mem
      obtain ⟨y, hy⟩ := surjective_of_isDoubleBranchedCover hπ (L.stripPoint x z)
      refine ⟨y, he.ge (by rw [mem_preimage, hy]; exact mem_image_of_mem _ hzi), ?_⟩
      have hyl : π y ∈ equatorPoint '' L.data.lower (L.lowerIdx ⟨x, r⟩) := by
        rw [hy, L.lower_eq]
        exact mem_image_of_mem _ (mem_image_of_mem _ hz)
      rcases L.upper_cases (lowerArc_subset_strip r hz) hzi with ⟨t, hit, -⟩ | ⟨t, hit, ht⟩
      · by_cases ht : t = .south
        · exact absurd ⟨x, ht ▸ hit⟩ hshort
        · exact absurd hit (hi.2 x t ht)
      obtain ⟨rfl, -⟩ := eq_stemEnd_of_mem hz ht
      refine hS.alpha_arc _ (fun h => ?_) (fun x' h => ?_) y hyl
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
        refine hi.1 (hit.trans ?_)
        cases t with
        | leg k =>
          obtain rfl : k = 3 := by simpa [OuterRole.lowerRole] using eq_of_heq h'
          rfl
        | hit j side => simp [OuterRole.lowerRole] at h'
      · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (L.lowerIdx.injective h)
        cases t <;> simp [OuterRole.lowerRole] at h'

end FloerAnalysis.BDC.StripLayout
