/-
A staircase product at an end as a collar with product walls.
-/
import Canon.Lemmas.DefectTQFT.Bord.Union
import Canon.Lemmas.FieldTheoryResults.RTDefect.PrismSides
import Canon.Lemmas.FieldTheoryResults.RTDefect.WallSides

/-!
# A staircase product at an end as a collar

A complex that contains the staircase product of `M` with an interval, and near one of its ends
nothing else, contains that half of the product as an open collar.  In it the strata and the
front sides of the walls are the products of those of `M`.

## Main definitions and results

* `FieldTheoryResults.RTDefect.prismSpace`, `FieldTheoryResults.RTDefect.prismMap`: the product and its map.
* `FieldTheoryResults.RTDefect.isOpen_image_prismMap`: near the end it is open.
* `FieldTheoryResults.RTDefect.eventually_mem_frontSet_prismMap`: the front side is the product.
-/

open Set Topology Filter DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

section

variable {n : ℕ} {D : DefectData.{u} n} {M : StratifiedComplex D.Label 1}
  {P : StratifiedComplex D.Label 0} {r : ℕ → ℕ}

/-- The coordinates of a point of the prism in the product. -/
def prismPair (z : (prism M).Space) : M.Space × Icc (0 : ℝ) 2 :=
  have h := ((isProduct_prism (M := M) two_pos).range_eq.subset (mem_range_self z))
  (⟨_, h.1⟩, ⟨_, h.2⟩)

/-- **The prism is the product with an interval**, as spaces. -/
def prismSpace (M : StratifiedComplex D.Label 1) : (prism M).Space ≃ₜ M.Space × Icc (0 : ℝ) 2 :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective prismPair
    ⟨fun z z' h => (isProduct_prism two_pos).injective (Prod.ext
      (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => p.1.1) h)
      (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) h)),
    fun p => by
      obtain ⟨z, hz⟩ := (isProduct_prism (M := M) two_pos).range_eq.symm.subset
        (mk_mem_prod p.1.2 p.2.2)
      exact ⟨z, Prod.ext (Subtype.ext (congrArg Prod.fst hz))
        (Subtype.ext (congrArg Prod.snd hz))⟩⟩) (by
      have h : Continuous fun z : (prism M).Space => evalAt (prism M) (prismPlace 0 2) z :=
        continuous_finsetSum _ fun p _ =>
          ((continuous_apply p).comp continuous_subtype_val).smul continuous_const
      exact ((continuous_fst.comp h).subtype_mk _).prodMk ((continuous_snd.comp h).subtype_mk _))

/-- The strata of the prism are those of the projection. -/
theorem labelAt_prismSpace_symm (q : M.Space × Icc (0 : ℝ) 2) :
    (prism M).labelAt ((prismSpace M).symm q) = M.labelAt q.1 :=
  (isProduct_prism two_pos).labelAt_eq _ _
    (congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => p.1.1) ((prismSpace M).apply_symm_apply q))

/-- The simplex of a point of the prism lies over that of its projection. -/
theorem image_support_prismSpace_symm (q : M.Space × Icc (0 : ℝ) 2) :
    ((prism M).support ((prismSpace M).symm q).1).image (· / 3) = M.support q.1.1 := by
  set z := (prismSpace M).symm q
  have hz : (evalAt (prism M) (prismPlace 0 2) z).1 = q.1.1 :=
    congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => p.1.1) ((prismSpace M).apply_symm_apply q)
  obtain ⟨t, ht, hs⟩ := exists_subset_layer z.2.2.2.1
  rw [evalAt_layer 0 2 ht z hs] at hz
  ext v
  rw [← ne_zero_iff_mem_support q.1, ← congrFun hz v, Finset.mem_image]
  refine ⟨fun ⟨p, hp, hpv⟩ => ?_, fun h => ?_⟩
  · have h0 := (z.2.1 p).lt_of_ne' ((ne_zero_iff_mem_support z p).2 hp)
    have h1 := z.2.1 (3 * v + t)
    have h2 := z.2.1 (3 * v + (t + 1))
    rcases Finset.mem_union.1 (hs hp) with h | h <;> obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 h <;>
      obtain rfl : u = v := by omega
    · exact (by linarith : 0 < z.1 (3 * u + t) + z.1 (3 * u + (t + 1))).ne'
    · exact (by linarith : 0 < z.1 (3 * u + t) + z.1 (3 * u + (t + 1))).ne'
  · by_cases h1 : z.1 (3 * v + t) = 0
    · exact ⟨3 * v + (t + 1), (ne_zero_iff_mem_support z _).1 (by simpa [h1] using h), by omega⟩
    · exact ⟨3 * v + t, (ne_zero_iff_mem_support z _).1 h1, by omega⟩

/-- A point of the prism nearer to an end than to the middle has a vertex in that end. -/
theorem exists_end_vertex {e : ℕ} (he : e = 0 ∨ e = 2) (q : M.Space × Icc (0 : ℝ) 2)
    (hq : |(q.2 : ℝ) - e| < 1) :
    ∃ v ∈ M.vertices, 0 < ((prismSpace M).symm q).1 (3 * v + e) := by
  set z := (prismSpace M).symm q
  have hz : (evalAt (prism M) (prismPlace 0 2) z).2 = q.2 :=
    congrArg (fun p : M.Space × Icc (0 : ℝ) 2 => (p.2 : ℝ)) ((prismSpace M).apply_symm_apply q)
  rw [IsProduct.snd_evalAt] at hz
  by_contra hno
  push Not at hno
  have h0 : ∀ p ∈ (prism M).vertexFinset, p % 3 = e → z.1 p = 0 := fun p hp hpe =>
    le_antisymm (by
      have := hno (p / 3) (mem_vertices_prism.1 (mem_vertexFinset.1 hp))
      rwa [show 3 * (p / 3) + e = p by omega] at this) (z.2.1 p)
  have hb := abs_lt.1 hq
  rcases he with rfl | rfl
  · have : (1 : ℝ) ≤ q.2 := by
      rw [← hz, ← z.2.2.2.2]
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases hp0 : p % 3 = 0
      · simp [h0 p hp hp0]
      · have : (1 : ℝ) ≤ (p % 3 : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hp0
        simp only [prismPlace, sub_zero, zero_add]
        exact le_mul_of_one_le_right (z.2.1 p) (by linarith)
    norm_num at hb
    linarith
  · have : (q.2 : ℝ) ≤ 1 := by
      rw [← hz, ← z.2.2.2.2]
      refine Finset.sum_le_sum fun p hp => ?_
      by_cases hp0 : p % 3 = 2
      · simp [h0 p hp hp0]
      · have : ((p % 3 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : p % 3 ≤ 1)
        simp only [prismPlace, sub_zero, zero_add]
        exact mul_le_of_le_one_right (z.2.1 p) (by linarith)
    norm_num at hb
    linarith

variable (hr : StrictMono r) (hsub : Sub ((prism M).map r) P)

/-- The product in the complex. -/
def prismMap (q : M.Space × Icc (0 : ℝ) 2) : P.Space :=
  hsub.point (pushPoint hr.injective.injOn ((prismSpace M).symm q))

/-- The product in the complex is a closed embedding. -/
theorem isClosedEmbedding_prismMap : IsClosedEmbedding (prismMap hr hsub) := by
  have hp : Continuous (pushPoint (P := prism M) (f := r) hr.injective.injOn) :=
    Continuous.subtype_mk (continuous_pi fun _ => continuous_finsetSum _ fun v _ =>
      (continuous_apply v).comp continuous_subtype_val) _
  refine Continuous.isClosedEmbedding
    (hsub.continuous_point.comp (hp.comp (prismSpace M).symm.continuous))
    fun q q' h => (prismSpace M).symm.injective (Subtype.ext ?_)
  funext v
  have h' := congrFun (congrArg Subtype.val (hsub.injective_point h)) (r v)
  by_cases hv : v ∈ (prism M).vertexFinset
  · exact (markPoint_apply hr.injective.injOn hv _).symm.trans
      (h'.trans (markPoint_apply hr.injective.injOn hv _))
  · rw [((prismSpace M).symm q).2.2.1 v hv, ((prismSpace M).symm q').2.2.1 v hv]

/-- The strata in the product are those of the projection. -/
theorem labelAt_prismMap (q : M.Space × Icc (0 : ℝ) 2) :
    P.labelAt (prismMap hr hsub q) = M.labelAt q.1 := by
  rw [prismMap, Sub.labelAt_point, labelAt_pushPoint, labelAt_prismSpace_symm]

/-- The simplex of a point of the product. -/
theorem support_prismMap (q : M.Space × Icc (0 : ℝ) 2) :
    P.support (prismMap hr hsub q).1 =
      ((prism M).support ((prismSpace M).symm q).1).image r :=
  (hsub.support_point _).trans (support_markPoint hr.injective.injOn _)

/-- **The half of the product at the end is open** when near the end nothing else is. -/
theorem isOpen_image_prismMap {e : ℕ} (he : e = 0 ∨ e = 2)
    (hstar : ∀ s ∈ P.faces, ∀ v ∈ M.vertices, r (3 * v + e) ∈ s →
      s ∈ ((prism M).map r).faces)
    {U : Set (M.Space × Icc (0 : ℝ) 2)} (hU : IsOpen U) (hUe : ∀ q ∈ U, |(q.2 : ℝ) - e| < 1) :
    IsOpen (prismMap hr hsub '' U) := by
  set O : Set P.Space := ⋃ v ∈ M.vertices, {x | 0 < x.1 (r (3 * v + e))}
  have hO : IsOpen O := isOpen_biUnion fun v _ =>
    isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)
  have hOr : O ⊆ range (prismMap hr hsub) := fun x hx => by
    obtain ⟨v, hv, hxv⟩ := Set.mem_iUnion₂.1 hx
    have hs := hstar _ x.2.2.2.1 v hv ((ne_zero_iff_mem_support x _).1 (ne_of_gt hxv))
    obtain ⟨z, hz⟩ := pushPoint_surjective hr.injective.injOn
      ⟨x.1, hsub.mem_points_of_support x hs subset_rfl⟩
    refine ⟨prismSpace M z, ?_⟩
    rw [prismMap, Homeomorph.symm_apply_apply, hz]
    rfl
  obtain ⟨V, hV, rfl⟩ := (isClosedEmbedding_prismMap hr hsub).isInducing.isOpen_iff.1 hU
  have : prismMap hr hsub '' (prismMap hr hsub ⁻¹' V) = O ∩ V := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨v, hv, hpos⟩ := exists_end_vertex he q (hUe q hq)
      refine ⟨Set.mem_iUnion₂.2 ⟨v, hv, ?_⟩, hq⟩
      show 0 < markPoint r (prism M).vertexFinset _ (r (3 * v + e))
      rwa [markPoint_apply hr.injective.injOn (mem_vertexFinset.2 (mem_vertices_prism.2
        (by rwa [show (3 * v + e) / 3 = v by omega])))]
    · obtain ⟨q, rfl⟩ := hOr hx.1
      exact ⟨q, hx.2, rfl⟩
  rw [this]
  exact hO.inter hV

end

variable {D : DefectData.{u} 3} {M : StratifiedComplex D.Label 1}
  {P : StratifiedComplex D.Label 0} {r : ℕ → ℕ} (hr : StrictMono r) (hsub : Sub ((prism M).map r) P)

/-- **The front side in the product is that of the projection times the interval**, at points
with wall vertices. -/
theorem eventually_mem_frontSet_prismMap {e : ℕ} (he : e = 0 ∨ e = 2)
    (hstar : ∀ s ∈ P.faces, ∀ v ∈ M.vertices, r (3 * v + e) ∈ s →
      s ∈ ((prism M).map r).faces)
    {y : D.Label 2} {q₀ : M.Space × Icc (0 : ℝ) 2} (hq₀ : |(q₀.2 : ℝ) - e| < 1)
    (hy : M.labelAt q₀.1 = some ⟨2, y⟩) (hP : ∃ u, 0 < (prismMap hr hsub q₀).1 u ∧ IsWallVertex P u)
    (hM : ∃ a, 0 < q₀.1.1 a ∧ IsWallVertex M a) :
    ∀ᶠ q in 𝓝 q₀, prismMap hr hsub q ∈ frontSet P ↔ q.1 ∈ frontSet M := by
  classical
  obtain ⟨u, hu, y₁, la, lb, ⟨M₁⟩⟩ := hP
  obtain ⟨a, ha, y₂, la', lb', ⟨M₂⟩⟩ := hM
  set κ := prismMap hr hsub
  have hx : P.labelAt (κ q₀) = some ⟨2, y⟩ := (labelAt_prismMap hr hsub q₀).trans hy
  obtain rfl : y₁ = y := by
    rcases M₁.labelAt_coord _ hu with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hx] at h <;> simp at h
    exact h.symm
  obtain rfl : y₂ = y₁ := by
    rcases M₂.labelAt_coord _ ha with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hy] at h <;> simp at h
    exact h.symm
  have hκ := isClosedEmbedding_prismMap hr hsub
  have : Nonempty (M.Space × Icc (0 : ℝ) 2) := ⟨q₀⟩
  set U : Set (M.Space × Icc (0 : ℝ) 2) :=
    {q | |(q.2 : ℝ) - e| < 1 ∧ 0 < q.1.1 a ∧ 0 < (κ q).1 u}
  have hU : IsOpen U :=
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).sub continuous_const).abs
      continuous_const).inter (((isOpen_star a).preimage continuous_fst).inter
        ((isOpen_star u).preimage hκ.continuous))
  have hVo : IsOpen (κ '' U) := isOpen_image_prismMap hr hsub he hstar hU fun q hq => hq.1
  have hinv : ∀ q, Function.invFun κ (κ q) = q := Function.leftInverse_invFun hκ.injective
  set f : P.Space → ℝ := fun w => M₂.height (Function.invFun κ w).1
  have hfκ : ∀ q, f (κ q) = M₂.height q.1 := fun q => by
    simp only [f, hinv q]
  have hfc : ContinuousOn f (κ '' U) := by
    refine M₂.continuousOn_height.comp ?_ (Set.forall_mem_image.2 fun q hq => by
      simpa [hinv q] using hq.2.1)
    refine continuous_fst.comp_continuousOn ?_
    refine ContinuousOn.mono ?_ (image_subset_range κ U)
    rw [continuousOn_iff_continuous_domRestrict]
    refine hκ.isInducing.continuous_iff.2 ?_
    refine continuous_subtype_val.congr fun w => ?_
    obtain ⟨q, hq⟩ := w.2
    simp only [Function.comp_apply, Set.domRestrict_apply, ← hq, hinv q]
    rfl
  have hagree : Agree f M₁.height (κ q₀) := by
    obtain ⟨φ, hsrc, hφ⟩ := M₁.exists_chart (half_pos hu)
    have hV : κ '' U ∈ 𝓝 (κ q₀) := hVo.mem_nhds ⟨q₀, ⟨hq₀, ha, hu⟩, rfl⟩
    refine Agree.of_frequently (φ := φ) (g := M₁.height) (fun w _ => by rw [hφ]; rfl)
      (by rw [hsrc]; exact half_lt_self hu) hV hfc ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩ hne h0
      rw [hfκ] at h0
      exact hne ((M₁.height_eq_zero_iff hq.2.2).2
        ((labelAt_prismMap hr hsub q).trans ((M₂.height_eq_zero_iff hq.2.1).1 h0)))
    rw [frequently_iff]
    intro s hs
    obtain ⟨p, ⟨hps, q, hq, rfl⟩, hpu, -, hpy, hpc, -⟩ := M₁.exists_top_near (R := P)
      (Homeomorph.refl _) (fun _ => rfl) hu hx (inter_mem hs hV)
    refine ⟨_, hps, (M₁.height_eq_zero_iff hpu).2 hpy, ?_⟩
    set r' := (prism M).support ((prismSpace M).symm q).1
    have hrP : P.support (κ q).1 = r'.image r := support_prismMap hr hsub q
    have hr'y : (prism M).label r' = some ⟨2, y₂⟩ :=
      ((labelAt_prismSpace_symm q).trans (labelAt_prismMap hr hsub q).symm).trans hpy
    have hr'c : r'.card = 3 := by
      rwa [hrP, Finset.card_image_of_injective _ hr.injective, add_zero] at hpc
    have hr₀ : r'.image (· / 3) = M.support q.1.1 := image_support_prismSpace_symm q
    have hur : u ∈ P.support (κ q).1 := (ne_zero_iff_mem_support _ u).1 hpu.ne'
    have har : a ∈ M.support q.1.1 := (ne_zero_iff_mem_support _ a).1 hq.2.1.ne'
    filter_upwards [eventually_support_subset (κ q),
      hVo.mem_nhds (mem_image_of_mem κ hq)] with w hw hwU hne
    obtain ⟨q', hq', rfl⟩ := hwU
    obtain ⟨z, hz⟩ : ∃ z, P.labelAt (κ q') = some ⟨3, z⟩ := by
      rcases M₁.labelAt_coord _ hq'.2.2 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h hne
      · exact ⟨_, h⟩
      · exact ⟨_, h⟩
    have hsub' : r' ⊆ (prism M).support ((prismSpace M).symm q').1 := by
      rw [hrP, support_prismMap hr hsub q'] at hw
      exact (Finset.image_subset_image_iff hr.injective).1 hw
    have hzp : (prism M).labelAt ((prismSpace M).symm q') = some ⟨3, z⟩ := by
      rw [labelAt_prismSpace_symm, ← labelAt_prismMap hr hsub, hz]
    obtain ⟨d, hd, hwd⟩ := WallModel.exists_eq_insert (R := prism M) hr'y
      (by simpa using hr'c) hsub' hzp
    have hT : (prism M).label (insert d r') = some ⟨3, z⟩ := hwd ▸ hzp
    obtain ⟨hc2, hd₀, hy₀, hz₀, hside⟩ := sideSign_prism hr'y hr'c hd hT
    have hwP : P.support (κ q').1 = insert (r d) (r'.image r) := by
      rw [support_prismMap hr hsub q', hwd, Finset.image_insert]
    have hlT : P.label (insert (r d) (r'.image r)) = some ⟨3, z⟩ := hwP ▸ hz
    have hlr : P.label (r'.image r) = some ⟨2, y₂⟩ := hrP ▸ hpy
    have hdP : r d ∉ r'.image r := fun h => by
      obtain ⟨b, hb, hbd⟩ := Finset.mem_image.1 h
      exact hd (hr.injective hbd ▸ hb)
    have hcP : (r'.image r).card + 0 = 3 := by
      rw [Finset.card_image_of_injective _ hr.injective, hr'c]
    have k1 := M₁.coord_pos_iff (hrP ▸ hur) hlr hcP zero_le_one hdP hlT hwP
    have hwM : M.support q'.1.1 = insert (d / 3) (r'.image (· / 3)) := by
      rw [← image_support_prismSpace_symm q', hwd, Finset.image_insert]
    have k2 := M₂.coord_pos_iff (hr₀ ▸ har) hy₀ (by omega) le_rfl hd₀ hz₀ hwM
    have horient : ∀ {t : Finset ℕ} {x : Σ i, D.Label i}, (prism M).label t = some x →
        t.card + 0 = x.1 + 1 → P.orient (t.image r) = (prism M).orient t := fun {t x} ht hc => by
      have hV' := subset_vertexFinset (mem_faces.2 (by rw [ht]; rfl) : t ∈ (prism M).faces)
      have htop : ((prism M).map r).IsTop (t.image r) := ⟨x, (label_map_image hr.injective.injOn
        hV').trans ht, by rw [Finset.card_image_of_injective _ hr.injective, hc]⟩
      obtain ⟨s', -, -, himg, -, ho⟩ := exists_of_isTop_map hr.injective.injOn htop
      obtain rfl : s' = t := Finset.image_injective hr.injective himg
      rw [hsub.orient_eq _ htop, ho, relabelSign,
        Finset.filter_eq_empty_iff.2 fun p _ h => absurd (hr h.1) (not_lt.2 h.2.le)]
      simp
    have hs : sideSign P (r'.image r) (r d) = sideSign (prism M) r' d := by
      rw [sideSign_eq, sideSign_eq, ← Finset.image_insert, horient hr'y (by simp [hr'c]),
        horient hT (show (insert d r').card + 0 = _ by
          rw [Finset.card_insert_of_notMem hd, hr'c]; rfl),
        ← Finset.image_singleton r d, shuffleSign_image_of_strictMono hr]
    rw [hfκ]
    show 0 < M₂.coord q'.1 0 ↔ 0 < M₁.coord (κ q') 0
    rw [k1, k2, hs, hside, pow_zero, pow_one, neg_eq_iff_eq_neg]
  filter_upwards [hκ.continuous.continuousAt.eventually hagree,
    hκ.continuous.continuousAt.eventually (M₁.eventually_mem_frontSet_iff zero_le_one hu hx),
    continuous_fst.continuousAt.eventually (M₂.eventually_mem_frontSet_iff le_rfl ha hy),
    hU.mem_nhds (show q₀ ∈ U from ⟨hq₀, ha, hu⟩)] with q h1 h2 h3 hq
  rw [h2, h3]
  change 0 < M₁.height (κ q) ↔ _
  by_cases h0 : M₁.height (κ q) = 0
  · have : M₂.height q.1 = 0 := (M₂.height_eq_zero_iff hq.2.1).2
      ((labelAt_prismMap hr hsub q).symm.trans ((M₁.height_eq_zero_iff hq.2.2).1 h0))
    simp [h0, this]
  · rw [← hfκ]
    exact (h1 h0).symm

end FieldTheoryResults.RTDefect
