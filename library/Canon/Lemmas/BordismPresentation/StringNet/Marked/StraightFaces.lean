import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualGraph

/-!
# A marked dual graph in polygons with moved centres

In slightly shrunk polygons whose centres are moved below the diagonal the edge from the marked
point leaves through the first side, before the strands across the sides.  So the value of the graph
there is the colour of its vertex, on the legs listed along the rim.

## Main results

* `BordismPresentation.StringNets.eventually_rayTime`: where the rays leave.
* `BordismPresentation.StringNets.IsRecentred.eventually_isFaceValue`: the reading of the polygons.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s v u t

/-- Points of the rim near one of its points have near times. -/
theorem exists_nhds_rim {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ 𝓝 (rim τ), ∀ t ∈ Icc (0 : ℝ) 1, rim t ∈ N → |t - τ| < ε := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {t | ε ≤ |t - τ|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))
  refine ⟨_, (hK.image continuous_rim).isClosed.isOpen_compl.mem_nhds ?_,
    fun t ht h => not_le.1 fun h' => h ⟨t, ⟨ht, h'⟩, rfl⟩⟩
  rintro ⟨t, ⟨ht, h⟩, e⟩
  rcases ht.2.eq_or_lt with rfl | h1
  · have h0 : rim 1 = rim 0 := by norm_num [rim]
    exact hτ.1.ne (rim_injOn ⟨le_rfl, one_pos⟩ ⟨hτ.1.le, hτ.2⟩ (h0.symm.trans e))
  · obtain rfl := rim_injOn ⟨ht.1, h1⟩ ⟨hτ.1.le, hτ.2⟩ e
    simp only [sub_self, abs_zero, mem_ofPred_eq] at h
    exact h.not_gt hε

/-- A point of the rim near the first corner and below the diagonal is on the first side. -/
theorem exists_rim_eq_of_corner {ε : ℝ} {q : ℂ} (hq : q ∈ frontier unitSquare) (h1 : q.re < 1)
    (hε : q.re < 4 * ε) (hlt : q.im < q.re) : ∃ t ∈ Ico (0 : ℝ) 1, rim t = q ∧ |t| < ε := by
  obtain ⟨⟨⟨a, b⟩, c, d⟩, ho⟩ := frontier_unitSquare_subset hq
  have h0 : q.im = 0 :=
    le_antisymm (not_lt.1 fun h => ho ⟨⟨c.trans_lt hlt, h1⟩, h, hlt.trans h1⟩) c
  refine ⟨q.re / 4, ⟨by positivity, by linarith⟩, ?_, by
    rw [abs_of_nonneg (by positivity)]
    linarith⟩
  rw [rim, if_pos (by linarith), mul_div_cancel₀ _ four_ne_zero, ← h0]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The time on the rim at which the ray of a half-edge at a centre ends. -/
noncomputable def rayTime (base : {b : F → D // ∀ f, M.face (b f) = f}) : Option D → ℝ
  | none => 0
  | some d =>
    ((sideIndex base d : ℝ) + 1 / 2) / (_root_.StringNet.walk M (base.1 (M.face d))).length

/-- **The rays leave a slightly shrunk square near their ends**; that of the edge from the marked
point leaves through the first side, if the centre is below the diagonal. -/
theorem eventually_rayTime {a : ℂ} (ha : a ∈ openUnitSquare) (hlow : a.im < a.re) (y : Option D)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ q ∈ frontier unitSquare, ∀ r ∈ Ioo (0 : ℝ) 1,
      shrink η q = (1 - r) • a + r • rayEnd base y →
        ∃ t ∈ Ico (0 : ℝ) 1, rim t = q ∧ |t - rayTime base y| < ε := by
  rcases y with _ | d
  · have hN : {z : ℂ | z.re < min 1 (4 * ε)} ∈ 𝓝 (0 : ℂ) :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by simp [hε])
    filter_upwards [nhdsWithin_le_nhds (eventually_rayExit_mem ha zero_mem_rim hN),
      Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with η h hη q hq r hr e
    have hq' := lt_min_iff.1 (h q hq r (Ioo_subset_Icc_self hr) e)
    rw [rayTime]
    simp only [sub_zero]
    refine exists_rim_eq_of_corner hq hq'.1 hq'.2 ?_
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, rayEnd, smul_zero, add_zero,
      Complex.add_re, Complex.smul_re, Complex.sub_re, Complex.add_im, Complex.smul_im,
      Complex.sub_im, smul_eq_mul, squareCentre] at hre him
    have h1 := mul_lt_mul_of_pos_left hlow (sub_pos.2 hr.2)
    have h2 : 0 < 1 - 2 * η := by linarith [hη.2]
    exact lt_of_mul_lt_mul_left (by linarith) h2.le
  · have hτ := (centralPlaces M).sideTime_mem (base := base) d
    have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 (M.face d))).length := by
      exact_mod_cast length_walk_pos (base := base) (M.face d)
    have hτ0 : 0 < rayTime base (some d) := div_pos (by positivity) hn
    obtain ⟨N, hN, hNt⟩ := exists_nhds_rim (τ := rayTime base (some d)) ⟨hτ0, hτ.2⟩ hε
    filter_upwards [nhdsWithin_le_nhds (eventually_rayExit_mem ha (rayEnd_mem (some d)) hN)]
      with η h q hq r hr e
    obtain ⟨t, ht, rfl⟩ := exists_rim_eq (frontier_unitSquare_subset hq)
    exact ⟨t, ht, rfl, hNt t (Ico_subset_Icc_self ht) (h _ hq r (Ioo_subset_Icc_self hr) e)⟩

variable {C : Type u} {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Φ : Set F} {A : E → C} {Y : Φ → C}

/-- Legs in points that follow each other as the rays do are listed along the rim. -/
theorem isRimList_rayLegs {p : Option D → ℂ}
    (hp : ∀ y y', rayTime base y < rayTime base y' → RimBefore (p y) (p y')) (f : F) :
    IsRimList (rayLegs base o A Y p f) := by
  have hn : (0 : ℝ) < (_root_.StringNet.walk M (base.1 f)).length := by
    exact_mod_cast length_walk_pos (base := base) f
  have ht : ∀ (i : ℕ) (hi : i < (_root_.StringNet.walk M (base.1 f)).length),
      rayTime base (some (_root_.StringNet.walk M (base.1 f))[i]) =
        ((i : ℝ) + 1 / 2) / (_root_.StringNet.walk M (base.1 f)).length := fun i hi => by
    obtain ⟨h1, h2⟩ := sideStart_get (base := base) (f := f) ⟨i, hi⟩ rfl
    have e : ∀ d, rayTime base (some d) = sideStart base d + sideDuration base d * (1 / 2) :=
      fun d => by rw [rayTime, sideStart, sideDuration]; ring
    rw [e]
    refine (congrArg₂ (fun x y : ℝ => x + y * (1 / 2)) h1 h2).trans ?_
    ring
  refine List.pairwise_append.2 ⟨?_, ?_, fun x hx y hy => ?_⟩
  · rw [markEnds]
    split_ifs
    · exact List.pairwise_singleton _ _
    · exact .nil
  · refine List.pairwise_map.2 (List.pairwise_iff_getElem.2 fun i j hi hj hij => hp _ _ ?_)
    rw [ht i hi, ht j hj]
    have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    exact div_lt_div_of_pos_right (by linarith) hn
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    exact hp _ _ (by rw [ht i hi, rayTime]; positivity)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [PivotalCategoryB C] {Δ Δ' : CellDecomposition σ M base} {a : ℂ}

/-- **The reading of the polygons with moved centres**: in slightly shrunk polygons the value of the
dual graph is the colour of its vertex. -/
theorem IsRecentred.eventually_isFaceValue (h : IsRecentred Δ Δ' a) (ha : a ∈ openUnitSquare)
    (hlow : a.im < a.re) (ψ : ∀ f, 𝟙_ C ⟶ lineObj (faceEnds base o Y A f)) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ f, IsFaceValue (markedDualData Δ o A Y ψ) (faceDisc Δ' η f)
      (faceEnds base o Y A f) (ψ f) := by
  have hall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ y y' : Option D, ∀ q ∈ frontier unitSquare,
      ∀ r ∈ Ioo (0 : ℝ) 1, shrink η q = (1 - r) • a + r • rayEnd base y →
        rayTime base y ≠ rayTime base y' → ∃ t ∈ Ico (0 : ℝ) 1, rim t = q ∧
          |t - rayTime base y| < |rayTime base y - rayTime base y'| / 2 := by
    refine eventually_all.2 fun y => eventually_all.2 fun y' => ?_
    by_cases hne : rayTime base y = rayTime base y'
    · exact Eventually.of_forall fun η q _ r _ _ h => absurd hne h
    · exact (eventually_rayTime ha hlow y (half_pos (abs_pos.2 (sub_ne_zero.2 hne)))).mono
        fun η h q hq r hr e _ => h q hq r hr e
  have hin : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (1 / 2) ∧
      a ∈ shrink η '' openUnitSquare := by
    have hd : 0 < min (min (min a.re (1 - a.re)) (min a.im (1 - a.im))) (1 / 2) := by
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ha
      simp only [lt_min_iff]
      exact ⟨⟨⟨a1, by linarith⟩, a3, by linarith⟩, by norm_num⟩
    filter_upwards [Ioo_mem_nhdsGT hd] with η hη
    simp only [mem_Ioo, lt_min_iff] at hη
    exact ⟨⟨hη.1, hη.2.2⟩, (mem_shrunk_iff ⟨hη.1, hη.2.2⟩).2
      ⟨⟨hη.2.1.1.1, by linarith [hη.2.1.1.2]⟩, hη.2.1.2.1, by linarith [hη.2.1.2.2]⟩⟩
  filter_upwards [hall, hin] with η hη ⟨hη2, m, hm, hma⟩ f
  subst hma
  choose p hpf r hr hpr using fun y => exists_rayExit hη2 hm (rayEnd_mem (base := base) y)
  have hL : IsRimList (rayLegs base o A Y p f) := by
    refine isRimList_rayLegs (fun y y' hlt => ?_) f
    obtain ⟨t, ht, e, h1⟩ := hη y y' _ (hpf y) _ (hr y) (hpr y) hlt.ne
    obtain ⟨t', ht', e', h2⟩ := hη y' y _ (hpf y') _ (hr y') (hpr y') hlt.ne'
    rw [abs_sub_comm (rayTime base y) (rayTime base y')] at h1
    rw [abs_of_pos (sub_pos.2 hlt)] at h1 h2
    exact ⟨t, t', ht.1, by linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).1], ht'.2, e, e'⟩
  refine ⟨_, hL, map_colour_rayLegs p f, ?_⟩
  have hv := HasValue.vertex _ m (((markedDualData_ends Δ o A Y ψ (.inl f)).trans
    (map_markedHalfEdges o A Y f)).trans (map_colour_rayLegs p f).symm)
    (h.isStar ψ hη2 hm (fun y => ⟨hpf y, r y, hr y, hpr y⟩) f)
  rw [markedDualData_vertexColour] at hv
  simpa [markedVertexColour, castLine] using hv

end BordismPresentation.StringNets
