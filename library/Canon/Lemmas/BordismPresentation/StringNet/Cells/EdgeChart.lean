import Canon.Lemmas.BordismPresentation.StringNet.Cells.EdgeSide
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ

/-!
# A point inside an edge of a decomposition

Read in a positive chart, a point inside an edge has a neighbourhood made of the forward and the
backward segment of the edge and the two sectors between them, which lie in the open polygons on
the left of the two darts of the edge.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- Points of the rim close to one of them come from times close to its time. -/
theorem exists_rim_near {τ η : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hη : 0 < η) :
    ∃ ε > 0, ∀ z ∈ Metric.ball (rim τ) ε, z ∈ unitSquare \ openUnitSquare →
      ∃ x ∈ Ioo (τ - η) (τ + η), z = rim x := by
  have hK : IsCompact (rim '' (Icc (0 : ℝ) 1 \ Ioo (τ - η) (τ + η))) :=
    (isCompact_Icc.diff isOpen_Ioo).image continuous_rim
  have hp : rim τ ∉ rim '' (Icc (0 : ℝ) 1 \ Ioo (τ - η) (τ + η)) := by
    rintro ⟨x, ⟨⟨hx0, hx1⟩, hx⟩, he⟩
    rcases hx1.lt_or_eq with hx1 | hx1
    · exact hx (rim_injOn ⟨hx0, hx1⟩ ⟨hτ.1.le, hτ.2⟩ he ▸ ⟨by linarith, by linarith⟩)
    · have h0 : rim 0 = rim x := by rw [hx1]; norm_num [rim]
      exact hτ.1.ne (rim_injOn ⟨le_rfl, one_pos⟩ ⟨hτ.1.le, hτ.2⟩ (h0.trans he))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl _ hp
  refine ⟨ε, hε, fun z hz hz' => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_rim_eq hz'
  refine ⟨x, ?_, rfl⟩
  by_contra hc
  exact hball hz ⟨x, ⟨⟨hx.1, hx.2.le⟩, hc⟩, rfl⟩

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- Read in a positive chart, an edge leaves an inner point in two different directions. -/
theorem exists_edge_germs (Δ : CellDecomposition σ M base) (d : D) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts)
    (hte : Δ.arc d t ∈ e.source) :
    ∃ δ > 0, δ ≤ t ∧ t + δ ≤ 1 ∧ ∃ u w : ℂ, u ≠ 0 ∧ w ≠ 0 ∧ ¬ SameRay ℝ u w ∧
      (∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d (t + s) ∈ e.source ∧
        e (Δ.arc d (t + s)) = e (Δ.arc d t) + s • u) ∧
      ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d (t - s) ∈ e.source ∧
        e (Δ.arc d (t - s)) = e (Δ.arc d t) + s • w := by
  obtain ⟨δ₁, hδ₁, h1, u, hu⟩ := exists_segment_germ (Δ.isPLPath d) (σ.subset_maximalAtlas he)
    (Ioo_subset_Ico_self ht) hte
  obtain ⟨δ₂, hδ₂, h2, w, hw⟩ := exists_segment_germ_left (Δ.isPLPath d)
    (σ.subset_maximalAtlas he) (Ioo_subset_Ioc_self ht) hte
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hle1 : δ ≤ δ₁ := min_le_left _ _
  have hle2 : δ ≤ δ₂ := min_le_right _ _
  -- two readings are equal only for equal times
  have key : ∀ a b : ℝ, a ∈ Ioo (0 : ℝ) 1 → b ∈ Ioo (0 : ℝ) 1 → Δ.arc d a ∈ e.source →
      Δ.arc d b ∈ e.source → e (Δ.arc d a) = e (Δ.arc d b) → a = b :=
    fun a b ha hb hsa hsb h => Δ.arc_injOn d ha hb (e.injOn hsa hsb h)
  have hm : ∀ s ∈ Ico (0 : ℝ) δ, t + s ∈ Ioo (0 : ℝ) 1 ∧ t - s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
    ⟨⟨by linarith [ht.1, hs.1], by linarith [hs.2]⟩,
      ⟨by linarith [hs.2], by linarith [ht.2, hs.1]⟩⟩
  have hu0 : u ≠ 0 := by
    rintro rfl
    obtain ⟨hs, he'⟩ := hu (δ / 2) ⟨by linarith, by linarith⟩
    rw [smul_zero, add_zero] at he'
    have := key _ _ (hm _ ⟨by linarith, by linarith⟩).1 ht hs hte he'
    linarith
  have hw0 : w ≠ 0 := by
    rintro rfl
    obtain ⟨hs, he'⟩ := hw (δ / 2) ⟨by linarith, by linarith⟩
    rw [smul_zero, add_zero] at he'
    have := key _ _ (hm _ ⟨by linarith, by linarith⟩).2 ht hs hte he'
    linarith
  refine ⟨δ, hδ, by linarith, by linarith, u, w, hu0, hw0, fun hs => ?_,
    fun s hs => hu s ⟨hs.1, hs.2.trans hle1⟩, fun s hs => hw s ⟨hs.1, hs.2.trans hle2⟩⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hs.exists_pos hu0 hw0
  -- a small common multiple
  set c := δ / (2 * max a b) with hcdef
  have hm0 : 0 < max a b := lt_max_of_lt_left ha
  have hc : 0 < c := by positivity
  have hca : c * a < δ ∧ c * b < δ := by
    have h3 : c * max a b = δ / 2 := by rw [hcdef]; field_simp
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_left a b) hc.le]
    · nlinarith [mul_le_mul_of_nonneg_left (le_max_right a b) hc.le]
  obtain ⟨hs1, he1⟩ := hu (c * a) ⟨by positivity, by linarith⟩
  obtain ⟨hs2, he2⟩ := hw (c * b) ⟨by positivity, by linarith⟩
  have := key _ _ (hm _ ⟨by positivity, hca.1⟩).1 (hm _ ⟨by positivity, hca.2⟩).2 hs1 hs2
    (by rw [he1, he2, mul_smul, mul_smul, hab])
  linarith [mul_pos hc ha, mul_pos hc hb]

/-- The sectors at an inner point of an edge are covered by the polygons on the two sides. -/
theorem exists_edge_neighbourhood [T2Space S] (Δ : CellDecomposition σ M base) {d : D}
    {f g : F} (j : Fin (_root_.StringNet.walk M (base.1 f)).length)
    (hj : (_root_.StringNet.walk M (base.1 f)).get j = d)
    (j' : Fin (_root_.StringNet.walk M (base.1 g)).length)
    (hj' : (_root_.StringNet.walk M (base.1 g)).get j' = M.flip d)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) {t δ : ℝ} (hδ : 0 < δ) (hδ0 : δ ≤ t)
    (hδ1 : t + δ ≤ 1) {u w : ℂ} (hu : u ≠ 0) (hw : w ≠ 0) (huw : ¬ SameRay ℝ u w)
    (hfwd : ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d (t + s) ∈ e.source ∧
      e (Δ.arc d (t + s)) = e (Δ.arc d t) + s • u)
    (hbwd : ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d (t - s) ∈ e.source ∧
      e (Δ.arc d (t - s)) = e (Δ.arc d t) + s • w)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, Metric.ball (e (Δ.arc d t)) r ⊆ e.target ∧ ∀ v : ℂ, ‖v‖ < r →
      (CcwVec u v w → e.symm (e (Δ.arc d t) + v) ∈ Δ.cell f ''
        (Metric.ball (rim ((j + t) / (_root_.StringNet.walk M (base.1 f)).length)) ε ∩
          openUnitSquare)) ∧
      (CcwVec w v u → e.symm (e (Δ.arc d t) + v) ∈ Δ.cell g ''
        (Metric.ball (rim ((j' + (1 - t)) /
            (_root_.StringNet.walk M (base.1 g)).length)) ε ∩
          openUnitSquare)) := by
  set n : ℝ := ((_root_.StringNet.walk M (base.1 f)).length : ℝ) with hn
  set n' : ℝ := ((_root_.StringNet.walk M (base.1 g)).length : ℝ) with hn'
  set p := rim ((j + t) / n)
  set p' := rim ((j' + (1 - t)) / n')
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast length_walk_pos (base := base) f
  have hn0' : 0 < n' := by rw [hn']; exact_mod_cast length_walk_pos (base := base) g
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hte : Δ.arc d t ∈ e.source := by simpa using (hfwd 0 ⟨le_rfl, hδ.le⟩).1
  set y := e (Δ.arc d t)
  -- the germs of the other dart
  have hflip : ∀ s ∈ Icc (0 : ℝ) 1, Δ.arc (M.flip d) s = Δ.arc d (1 - s) := Δ.arc_flip d
  have hy' : Δ.arc (M.flip d) (1 - t) = Δ.arc d t := by
    rw [hflip _ ⟨by linarith, by linarith⟩, sub_sub_cancel]
  have hfwd' : ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc (M.flip d) (1 - t + s) ∈ e.source ∧
      e (Δ.arc (M.flip d) (1 - t + s)) = e (Δ.arc (M.flip d) (1 - t)) + s • w := fun s hs => by
    rw [hy', hflip _ ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      show 1 - (1 - t + s) = t - s by ring]
    exact hbwd s hs
  have hbwd' : ∀ s ∈ Icc (0 : ℝ) δ, Δ.arc (M.flip d) (1 - t - s) ∈ e.source ∧
      e (Δ.arc (M.flip d) (1 - t - s)) = e (Δ.arc (M.flip d) (1 - t)) + s • u := fun s hs => by
    rw [hy', hflip _ ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      show 1 - (1 - t - s) = t + s by ring]
    exact hfwd s hs
  obtain ⟨ε₁, hε₁, hside⟩ := exists_cell_side Δ j hj he hδ hδ0 hδ1 hu hw huw hfwd hbwd
  obtain ⟨ε₂, hε₂, hside'⟩ := exists_cell_side Δ j' hj' he hδ (by linarith) (by linarith) hw hu
    (fun h => huw h.symm) hfwd' hbwd'
  -- the rim near the two points runs along the two segments
  have hrim : ∀ (h : F) (i : Fin (_root_.StringNet.walk M (base.1 h)).length) (d' : D) (t' : ℝ)
      (u' w' : ℂ), (_root_.StringNet.walk M (base.1 h)).get i = d' → δ ≤ t' → t' + δ ≤ 1 →
      (∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d' (t' + s) ∈ e.source ∧ e (Δ.arc d' (t' + s)) = y + s • u') →
      (∀ s ∈ Icc (0 : ℝ) δ, Δ.arc d' (t' - s) ∈ e.source ∧ e (Δ.arc d' (t' - s)) = y + s • w') →
      ∃ ε' > 0, ∀ z ∈ Metric.ball (rim ((i + t') /
          (_root_.StringNet.walk M (base.1 h)).length)) ε', z ∈ unitSquare \ openUnitSquare →
        ∃ s ≥ (0 : ℝ), e (Δ.cell h z) = y + s • u' ∨ e (Δ.cell h z) = y + s • w' := by
    intro h i d' t' u' w' hi h0 h1 hf hb
    set m : ℝ := ((_root_.StringNet.walk M (base.1 h)).length : ℝ) with hm
    have hm0 : 0 < m := by rw [hm]; exact_mod_cast length_walk_pos (base := base) h
    have him : (i : ℝ) + 1 ≤ m := by rw [hm]; exact_mod_cast i.2
    have hτ : ((i : ℝ) + t') / m ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith [(Nat.cast_nonneg (α := ℝ) i.1)]) hm0,
        (div_lt_one hm0).2 (by linarith)⟩
    obtain ⟨ε', hε', hnear⟩ := exists_rim_near hτ (div_pos hδ hm0)
    refine ⟨ε', hε', fun z hz hzr => ?_⟩
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hnear z hz hzr
    rw [← sub_div, div_lt_iff₀ hm0] at hx1
    rw [← add_div, lt_div_iff₀ hm0] at hx2
    have hxs : x = ((i : ℝ) + (x * m - i)) / m := by field_simp; ring
    rw [hxs, hm, Δ.cell_rim h i (x * m - i) ⟨by linarith, by linarith⟩, hi]
    rcases le_total t' (x * m - i) with hc | hc
    · refine ⟨x * m - i - t', by linarith, .inl ?_⟩
      have := (hf (x * m - i - t') ⟨by linarith, by linarith⟩).2
      rwa [show t' + (x * m - i - t') = x * m - i by ring] at this
    · refine ⟨t' - (x * m - i), by linarith, .inr ?_⟩
      have := (hb (t' - (x * m - i)) ⟨by linarith, by linarith⟩).2
      rwa [show t' - (t' - (x * m - i)) = x * m - i by ring] at this
  obtain ⟨ε₃, hε₃, hseg⟩ := hrim f j d t u w hj hδ0 hδ1 hfwd hbwd
  obtain ⟨ε₄, hε₄, hseg'⟩ := hrim g j' (M.flip d) (1 - t) w u hj' (by linarith) (by linarith)
    (fun s hs => by have := hfwd' s hs; rwa [hy'] at this)
    (fun s hs => by have := hbwd' s hs; rwa [hy'] at this)
  set η := min ε (min (min ε₁ ε₂) (min ε₃ ε₄)) with hη
  have hη0 : 0 < η := lt_min hε (lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄))
  have hnhds := iUnion_cell_image_mem_nhds Δ (x := Δ.arc d t)
    (fun h => {z | (h = f ∧ z ∈ Metric.ball p η) ∨ (h = g ∧ z ∈ Metric.ball p' η)}) ?_
  swap
  · intro h z hz hcz
    obtain ⟨i, x, rfl, hcase⟩ :=
      eq_side_of_cell_eq_arc Δ hz ⟨by linarith, by linarith⟩ hcz
    rcases hcase with ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · obtain rfl : h = f := by rw [← face_side h i, hi, ← hj, face_side]
      obtain rfl : i = j := side_injective _ (hi.trans hj.symm)
      exact mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (Metric.ball_mem_nhds _ hη0) fun z hz => .inl ⟨rfl, hz⟩)
    · obtain rfl : h = g := by rw [← face_side h i, hi, ← hj', face_side]
      obtain rfl : i = j' := side_injective _ (hi.trans hj'.symm)
      exact mem_nhdsWithin_of_mem_nhds
        (mem_of_superset (Metric.ball_mem_nhds _ hη0) fun z hz => .inr ⟨rfl, hz⟩)
  have hyt : y ∈ e.target := e.map_source hte
  have hsymm : Tendsto e.symm (𝓝 y) (𝓝 (Δ.arc d t)) := by
    simpa [y, e.left_inv hte] using (e.symm.continuousAt hyt).tendsto
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (hsymm hnhds) (e.open_target.mem_nhds hyt))
  refine ⟨r, hr, fun z hz => (hball hz).2, fun v hv => ?_⟩
  obtain ⟨hvU, hvt⟩ := hball (show y + v ∈ Metric.ball y r by simpa using hv)
  obtain ⟨h, z, ⟨hzW, hzs⟩, hzx⟩ : ∃ h z,
      z ∈ {z | (h = f ∧ z ∈ Metric.ball p η) ∨ (h = g ∧ z ∈ Metric.ball p' η)} ∩ unitSquare ∧
        Δ.cell h z = e.symm (y + v) := mem_iUnion.1 hvU
  have hev : e (Δ.cell h z) = y + v := by rw [hzx, e.right_inv hvt]
  have hle : ∀ {q : ℂ} {ε' : ℝ}, z ∈ Metric.ball q η → η ≤ ε' → z ∈ Metric.ball q ε' :=
    fun h h' => Metric.ball_subset_ball h' h
  have hη1 : η ≤ ε := min_le_left _ _
  have hη2 : η ≤ ε₁ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη3 : η ≤ ε₂ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hη4 : η ≤ ε₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη5 : η ≤ ε₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hray : ∀ {s : ℝ} {x : ℂ}, 0 ≤ s → y + v = y + s • x → SameRay ℝ x v := fun hs h => by
    rw [add_left_cancel h]
    exact SameRay.sameRay_nonneg_smul_right _ hs
  rcases hzW with ⟨rfl, hzb⟩ | ⟨rfl, hzb⟩ <;> by_cases hzo : z ∈ openUnitSquare
  · have hc := (hside z ⟨hle hzb hη2, hzo⟩).2
    rw [hev, add_sub_cancel_left] at hc
    exact ⟨fun _ => ⟨z, ⟨hle hzb hη1, hzo⟩, hzx⟩, fun h' => absurd h'.rotate.rotate hc.asymm⟩
  · obtain ⟨s, hs, hc⟩ := hseg z (hle hzb hη4) ⟨hzs, hzo⟩
    rw [hev] at hc
    rcases hc with hc | hc
    · exact ⟨fun h' => absurd (hray hs hc) h'.ne,
        fun h' => absurd (hray hs hc).symm h'.rotate.ne⟩
    · exact ⟨fun h' => absurd (hray hs hc).symm h'.rotate.ne,
        fun h' => absurd (hray hs hc) h'.ne⟩
  · have hc := (hside' z ⟨hle hzb hη3, hzo⟩).2
    rw [hy', hev, add_sub_cancel_left] at hc
    exact ⟨fun h' => absurd h'.rotate.rotate hc.asymm, fun _ => ⟨z, ⟨hle hzb hη1, hzo⟩, hzx⟩⟩
  · obtain ⟨s, hs, hc⟩ := hseg' z (hle hzb hη5) ⟨hzs, hzo⟩
    rw [hev] at hc
    rcases hc with hc | hc
    · exact ⟨fun h' => absurd (hray hs hc).symm h'.rotate.ne,
        fun h' => absurd (hray hs hc) h'.ne⟩
    · exact ⟨fun h' => absurd (hray hs hc) h'.ne,
        fun h' => absurd (hray hs hc).symm h'.rotate.ne⟩

end BordismPresentation.StringNets
