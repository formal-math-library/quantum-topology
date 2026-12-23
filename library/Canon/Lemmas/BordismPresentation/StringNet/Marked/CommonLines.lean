import Canon.Lemmas.BordismPresentation.StringNet.Normal.LocalEdge

/-!
# Common lines of graphs that miss first crossings

Graphs with marked points are read in the polygons and trimmed graphs in the bands, where the first
crossings of the lines may be missing.  Graphs that differ in a parallelogram in the kite of an edge
still have common lines and common values on them.

## Main results

* `BordismPresentation.StringNets.exists_common_lines`: the common lines and values.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology Autonomous
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u t

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {Δ : CellDecomposition σ M base} {o : _root_.StringNet.Orientation M} {η : ℝ} {U : Set S}

omit [T2Space S] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The crossings with the line of a dart before a point, counted. -/
theorem IsSideList.ncard_eq {G : ColouredGraph C σ U} (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {d : D}
    {W : List (ℝ × (C × Bool))} (hW : IsSideList Δ G η d W) {A : ℝ} (hA : A ∈ Ioc (0 : ℝ) 1) :
    {u ∈ Ioo (0 : ℝ) 1 | kiteFrame Δ η d ⟨A * u, η⟩ ∈ G.support}.ncard =
      (W.filter fun x => decide (x.1 < kiteAbscissa η A)).length := by
  classical
  obtain ⟨h0, h4⟩ := id hη
  obtain ⟨A0, A1⟩ := hA
  have hd : 0 < 1 - 4 * η := by linarith
  have hdA : 0 < (1 - 4 * η) * A := mul_pos hd A0
  let g : ℝ × (C × Bool) → ℝ := fun x => (x.1 - 2 * η) / ((1 - 4 * η) * A)
  have hg : ∀ x, kiteAbscissa η (A * g x) = x.1 := fun x => by
    simp only [g, kiteAbscissa]
    rw [← mul_assoc, mul_div_cancel₀ _ hdA.ne']
    ring
  have hnd : ((W.filter fun x => decide (x.1 < kiteAbscissa η A)).map g).Nodup :=
    List.pairwise_map.2 ((hW.sorted.filter _).imp fun {x y} hxy =>
      (div_lt_div_of_pos_right (by linarith) hdA).ne)
  rw [← List.length_map (f := g), ← List.toFinset_card_of_nodup hnd, ← ncard_coe_finset]
  congr 1
  ext u
  simp only [List.coe_toFinset, mem_ofPred_eq, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨u0, u1⟩, hu⟩
    obtain ⟨x, hx, e⟩ := hW.cover (kiteAbscissa η (A * u))
      ⟨by simp only [kiteAbscissa]; nlinarith [mul_pos A0 u0], by
        simp only [kiteAbscissa]; nlinarith [mul_pos A0 u0, mul_lt_mul_of_pos_left u1 A0]⟩ hu
    refine ⟨x, ⟨hx, ?_⟩, ?_⟩
    · rw [e]
      simp only [kiteAbscissa]
      nlinarith [mul_lt_mul_of_pos_left u1 A0]
    · simp only [g, e, kiteAbscissa]
      rw [add_sub_cancel_left, ← mul_assoc, mul_div_cancel_left₀ _ hdA.ne']
  · rintro ⟨x, ⟨hx, hxA⟩, rfl⟩
    obtain ⟨x0, x1⟩ := hW.mem x hx
    refine ⟨⟨div_pos (by linarith) hdA, (div_lt_one hdA).2 ?_⟩, ?_⟩
    · simp only [kiteAbscissa] at hxA
      linarith
    · have := mem_support_of_isLegAt (hW.face x hx)
      rwa [faceDisc_sidePoint Δ hη, ← hg x] at this

omit [T2Space S] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- A line that begins with given crossings begins with their colours, and the rest of a first part
of it has the crossings of the line without them. -/
theorem exists_eq_append_of_ncard {G : ColouredGraph C σ U} {H : ColouredGraph C σ (range Δ.point)ᶜ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 4)) {d : D} {m W : List (ℝ × (C × Bool))}
    (hG : IsSideList Δ G η d (m ++ W)) (hH : IsSideList Δ H η d W) {A : ℝ}
    (hA : A ∈ Ioc (0 : ℝ) 1) (hm : ∀ x ∈ m, x.1 < kiteAbscissa η A) {l r : List (C × Bool)}
    (e : m.map Prod.snd ++ W.map Prod.snd = l ++ r)
    (hl : l.length = {u ∈ Ioo (0 : ℝ) 1 | kiteFrame Δ η d ⟨A * u, η⟩ ∈ G.support}.ncard) :
    ∃ l', l = m.map Prod.snd ++ l' ∧ W.map Prod.snd = l' ++ r ∧
      l'.length = {u ∈ Ioo (0 : ℝ) 1 | kiteFrame Δ η d ⟨A * u, η⟩ ∈ H.support}.ncard := by
  rw [hG.ncard_eq hη hA, List.filter_append, List.length_append,
    List.filter_eq_self.2 fun x hx => decide_eq_true (hm x hx), ← hH.ncard_eq hη hA] at hl
  obtain ⟨l', rfl, e'⟩ | ⟨l', h, rfl⟩ := List.append_eq_append_iff.1 e
  · exact ⟨l', rfl, e', by simpa using hl⟩
  · have := congrArg List.length h
    rw [List.length_append, List.length_map] at this
    obtain rfl : l' = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨[], by simpa using h.symm, rfl, by simp only [List.length_nil] at this ⊢; omega⟩


omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The common lines** of graphs with windows at a positive dart: the graphs `G` are read in the
polygons and the graphs `H`, which may miss first crossings `m` of the lines, in the bands. -/
theorem exists_common_lines (hC : IsUnitCentral C) {ι : Type} [Finite ι]
    (G : ι → ColouredGraph C σ U) (H : ι → ColouredGraph C σ (range Δ.point)ᶜ) (i₀ : ι)
    (Gc : ∀ i, IsFaceClearAt Δ (G i).toGraphData η) (Hc : ∀ i, IsClearAt Δ (H i).toGraphData η)
    {m : D → List (ℝ × (C × Bool))} {W : ι → D → List (ℝ × (C × Bool))}
    (hG : ∀ i x, IsSideList Δ (G i) η x (m x ++ W i x))
    (hH : ∀ i x, IsSideList Δ (H i) η x (W i x)) (d : D) (hd : o.1 d = true)
    {A₀ : ℂ →ᵃ[ℝ] ℂ} (hA₀ : 0 < LinearMap.det A₀.linear) {a b h δ : ℝ} (hab : a < b) (hh : η < h)
    (hηδ : η < δ) (hha : h + 3 * δ < a) (hhb : h + 3 * δ < 1 - b)
    (hsub : A₀ '' unitSquare ⊆ Ioo a b ×ℂ Ioo (-h) h) (hm : ∀ x, ∀ y ∈ m x, y.1 < h + 2 * δ)
    {R : Set S} (hR : IsClosed R)
    (hRd : Disjoint (edgeKite Δ d '' (Icc (a - δ) (b + δ) ×ℂ Icc (-(h + δ)) (h + δ))) R)
    (hGH : ∀ i, (G i).toGraphData.AgreeOutside (H i).toGraphData R)
    (haG : ∀ i, (G i₀).toGraphData.AgreeOutside (G i).toGraphData
      ((edgeKite Δ d ∘ A₀) '' unitSquare))
    (haH : ∀ i, (H i₀).toGraphData.AgreeOutside (H i).toGraphData
      ((edgeKite Δ d ∘ A₀) '' unitSquare))
    {L : List (Leg C)} {y : 𝟙_ C ⟶ legsObj L}
    (hy : ∀ i, HasValue (H i).toGraphData (edgeKite Δ d ∘ A₀) unitSquare L y) {pos : E → D}
    (hpos : ∀ e, M.edge (pos e) = e ∧ o.1 (pos e) = true) :
    ∃ (W' : D → List (C × Bool))
      (c' : ∀ e, 𝟙_ C ⟶
        lineObj (oppositeLine (W' (M.flip (pos e))) ++ oppositeLine (W' (pos e))))
      (ν : ∀ f, 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap
        fun x => (m x).map Prod.snd ++ W' x)),
      ∀ i, ∃ (g : ∀ x, lineObj (W' x) ⟶ lineObj ((W i x).map Prod.snd))
        (c : ∀ e, 𝟙_ C ⟶ lineObj (oppositeLine ((W i (M.flip (pos e))).map Prod.snd) ++
          oppositeLine ((W i (pos e)).map Prod.snd)))
        (φ : ∀ f, 𝟙_ C ⟶ lineObj ((_root_.StringNet.walk M (base.1 f)).flatMap
          fun x => (m x).map Prod.snd ++ (W i x).map Prod.snd)),
        (∀ e, IsBandValue (H i).toGraphData (bandDisc Δ η (pos e))
          ((W i (M.flip (pos e))).map Prod.snd) ((W i (pos e)).map Prod.snd) (c e)) ∧
        (∀ e, c' e = (c e ≫ inWord (o := lineLetter) []
            (oppositeLine ((W i (pos e)).map Prod.snd)) rfl rfl
            (linePairing.mate (g (M.flip (pos e))))) ≫
              inWord (o := lineLetter) (oppositeLine (W' (M.flip (pos e)))) []
                (by simp [revFlip, oppositeLine]) (by simp [revFlip, oppositeLine])
                (linePairing.mate (g (pos e)))) ∧
        ∀ f, IsFaceValue (G i).toGraphData (faceDisc Δ η f) _ (φ f) ∧
          φ f = ν f ≫ blockLift (fun x => inWord (o := lineLetter) ((m x).map Prod.snd) []
            (by simp) (by simp) (g x)) (_root_.StringNet.walk M (base.1 f)) := by
  obtain ⟨η0, η4⟩ := (Hc i₀).mem
  have hη := (Hc i₀).mem
  have hbox : Ioo a b ×ℂ Ioo (-h) h ⊆ edgeRhombus := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩
  set K := (edgeKite Δ d ∘ A₀) '' unitSquare with hKdef
  have hK : IsClosed K := (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc
    ((isPlaneChart_edgeKite Δ d).disc A₀ hA₀ (hsub.trans hbox)))).isClosed
  have hKd : K ⊆ edgeKite Δ d '' (Ioo a b ×ℂ Ioo (-h) h) := by
    rw [hKdef, image_comp]
    exact image_mono hsub
  -- bands of the other edges
  have other : ∀ x, x ≠ d → x ≠ M.flip d → Disjoint (bandDisc Δ η x '' unitSquare) K :=
    fun x n₁ n₂ => disjoint_left.2 <| by
      rintro _ ⟨z, hz, rfl⟩ hzK
      obtain ⟨q, hq, e⟩ := hKd hzK
      rcases eq_or_flip_of_edgeKite_eq Δ (hbox hq) (bandAffine_mem hη hz) e with ⟨e', -⟩ | ⟨e', -⟩
      exacts [n₁ e'.symm, n₂ e']
  choose cb Hb using fun i x => (Hc i).exists_bandSquare (hH i) x
  have hband : ∀ i x, IsBandValue (H i).toGraphData (bandDisc Δ η x)
      ((W i (M.flip x)).map Prod.snd) ((W i x).map Prod.snd) (cb i x ≫ castLine (by simp)) :=
    fun i x => (Hb i x).bandValue rfl rfl
  have same : ∀ i x, x ≠ d → x ≠ M.flip d →
      (W i (M.flip x)).map Prod.snd = (W i₀ (M.flip x)).map Prod.snd ∧
        (W i x).map Prod.snd = (W i₀ x).map Prod.snd ∧
        HEq (cb i x ≫ castLine (by simp) :
            𝟙_ C ⟶ lineObj (oppositeLine ((W i (M.flip x)).map Prod.snd) ++
              oppositeLine ((W i x).map Prod.snd)))
          (cb i₀ x ≫ castLine (by simp) :
            𝟙_ C ⟶ lineObj (oppositeLine ((W i₀ (M.flip x)).map Prod.snd) ++
              oppositeLine ((W i₀ x).map Prod.snd))) := fun i x n₁ n₂ =>
    IsBandValue.eq (H i) (valuesUnique hC _) (isEmbeddedDisc_bandDisc Δ hη x) (hband i x)
      ((hband i₀ x).of_agreeOutside (H i) hK (haH i) (other x n₁ n₂))
  let Wc : ι → D → List (C × Bool) := fun i x => (W i x).map Prod.snd
  let mc : D → List (C × Bool) := fun x => (m x).map Prod.snd
  have hWc : ∀ i x, x ≠ d → x ≠ M.flip d → Wc i x = Wc i₀ x := fun i x n₁ n₂ =>
    (same i x n₁ n₂).2.1
  -- windows
  obtain ⟨w, ⟨hw₁, hw₂⟩, w', ⟨hw₁', hw₂'⟩, P, P', hP, hP', Hwin⟩ :
      HasWindows Δ η (fun i => (G i).toGraphData) (fun i x => mc x ++ Wc i x) d a b h δ := by
    simp only [mc, Wc, ← List.map_append]
    by_cases hf : M.face d = M.face (M.flip d)
    · exact hasWindows_of_face_eq G hC i₀ Gc hG d hf hK haG hab hh hηδ hha hhb hKd
    · exact hasWindows_of_face_ne hC G i₀ Gc hG d (Ne.symm hf) hK haG hab hh hηδ hha hhb hKd
  have hbw := exists_band_step hC H i₀ Hc hH d hA₀ (hsub.trans hbox) haH hy (w := w) (w' := w')
    (by linarith) (by linarith)
  have hQ : ∀ᶠ B in cofinite, ∀ᶠ A in cofinite, P' (1 - B) (1 - A) := by
    have t := (sub_right_injective (b := (1 : ℝ))).tendsto_cofinite
    exact (t.eventually hP').mono fun B hB => t.eventually hB
  have hden : 0 < 1 - 4 * η := by linarith
  have hiv : ∀ {u v x : ℝ}, x ∈ Ioo ((u - 2 * η) / (1 - 4 * η)) ((v - 2 * η) / (1 - 4 * η)) →
      kiteAbscissa η x ∈ Ioo u v := fun {u v x} hx => by
    obtain ⟨l, r⟩ := hx
    rw [div_lt_iff₀ hden] at l
    rw [lt_div_iff₀ hden] at r
    simp only [kiteAbscissa, mem_Ioo]
    constructor <;> nlinarith
  have hδ : 0 < δ := η0.trans hηδ
  obtain ⟨A, hA, B, hB, ⟨hPA, hbA⟩, hPB⟩ := exists_pair_mem
    (a := (a - δ - 2 * η) / (1 - 4 * η)) (a' := (a - 2 * η) / (1 - 4 * η))
    (b := (b - 2 * η) / (1 - 4 * η)) (b' := (b + δ - 2 * η) / (1 - 4 * η))
    (div_lt_div_of_pos_right (by linarith) hden) (div_lt_div_of_pos_right (by linarith) hden)
    ((hP.and hbw).mono fun A hA => hA.1.and hA.2) hQ
  obtain ⟨bl₀, br, X₂, τ, X₁', bl₀', br', Y₂, β, Y₁', T, T', cp, cq, eb₀, eb₀', Hv, Hf⟩ :=
    Hwin A B (hiv hA) (hiv hB) hPA hPB
  obtain ⟨hA₁, hA₂⟩ := hiv hA
  obtain ⟨hB₁, hB₂⟩ := hiv hB
  have hA0 : 0 < A := lt_trans (div_pos (by linarith) hden) hA.1
  have hB1 : B < 1 := lt_of_lt_of_le hB.2 ((div_le_one hden).2 (by linarith))
  have hAB : A < B := lt_trans (lt_trans hA.2 (div_lt_div_of_pos_right (by linarith) hden)) hB.1
  -- the lines without the first crossings
  have hflipB : kiteAbscissa η (1 - B) = 1 - kiteAbscissa η B := by
    simp only [kiteAbscissa]
    ring
  obtain ⟨bl, rfl, -, -⟩ := exists_eq_append_of_ncard hη (hG i₀ d) (hH i₀ d)
    ⟨hA0, by linarith⟩ (fun x hx => (hm d x hx).trans (by linarith)) (eb₀ i₀) (Hv i₀).2.2.1
  obtain ⟨bl', rfl, -, -⟩ := exists_eq_append_of_ncard hη (hG i₀ (M.flip d)) (hH i₀ (M.flip d))
    ⟨by linarith, by linarith⟩ (fun x hx => (hm _ x hx).trans (by rw [hflipB]; linarith))
    (eb₀' i₀) (Hv i₀).2.2.2
  have hbl : ∀ i, Wc i d = bl ++ (oppositeLine (T i) ++ br) ∧
      bl.length = {u ∈ Ioo (0 : ℝ) 1 | kiteFrame Δ η d ⟨A * u, η⟩ ∈ (H i).support}.ncard :=
    fun i => by
    obtain ⟨l, h₁, h₂, h₃⟩ := exists_eq_append_of_ncard hη (hG i d) (hH i d) ⟨hA0, by linarith⟩
      (fun x hx => (hm d x hx).trans (by linarith)) (eb₀ i) (Hv i).2.2.1
    obtain rfl := List.append_cancel_left h₁
    exact ⟨h₂, h₃⟩
  have hbl' : ∀ i, Wc i (M.flip d) = bl' ++ (oppositeLine (T' i) ++ br') ∧
      bl'.length = {u ∈ Ioo (0 : ℝ) 1 |
        kiteFrame Δ η (M.flip d) ⟨(1 - B) * u, η⟩ ∈ (H i).support}.ncard := fun i => by
    obtain ⟨l, h₁, h₂, h₃⟩ := exists_eq_append_of_ncard hη (hG i (M.flip d)) (hH i (M.flip d))
      ⟨by linarith, by linarith⟩ (fun x hx => (hm _ x hx).trans (by rw [hflipB]; linarith))
      (eb₀' i) (Hv i).2.2.2
    obtain rfl := List.append_cancel_left h₁
    exact ⟨h₂, h₃⟩
  have eb := fun i => (hbl i).1
  have eb' := fun i => (hbl' i).1
  -- the windows miss the set where the graphs for the polygons and the bands differ
  have hwin : Disjoint ((kiteFrame Δ η d ∘ rectMap A B η w) '' unitSquare) R :=
    hRd.mono_left <| by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := rectMap_mem hAB.le (by linarith : η ≤ w) hz
      refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [kiteAbscissa] at hA₁ ⊢
        nlinarith
      · simp only [kiteAbscissa] at hB₂ ⊢
        nlinarith
      · exact (by linarith : -(h + δ) ≤ η).trans m3
      · exact m4.trans hw₂.le
  have hwin' : Disjoint ((kiteFrame Δ η (M.flip d) ∘ rectMap (1 - B) (1 - A) η w') '' unitSquare)
      R := hRd.mono_left <| by
    rw [(kiteFrame_flip_rectMap Δ d η0 (by linarith : η ≤ w')).image_eq]
    rintro _ ⟨z, ⟨⟨m1, m2⟩, m3, m4⟩, rfl⟩
    rw [Function.comp_apply, rectMap_apply]
    refine mem_image_of_mem _ ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [kiteAbscissa] at hA₁ ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hAB.le) (sub_nonneg.2 m2)]
    · simp only [kiteAbscissa] at hB₂ ⊢
      nlinarith [mul_nonneg (sub_nonneg.2 hAB.le) m1]
    · show -(h + δ) ≤ -η + (-w' - -η) * z.im
      nlinarith
    · show -η + (-w' - -η) * z.im ≤ h + δ
      nlinarith
  obtain ⟨cd, hcd⟩ := hbA hA0 hAB hB1
    (fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
      exact ⟨by rw [abs_lt]; constructor <;> linarith,
        by rw [abs_lt]; constructor <;> linarith⟩)
    (hsub.trans fun z hz => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := id hz
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩)
    bl br X₂ τ X₁' bl' br' Y₂ β Y₁' T T' cp cq
    (fun i => (Hv i).1.of_agreeOutside (H i) hR (hGH i) hwin)
    (fun i => (Hv i).2.1.of_agreeOutside (H i) hR (hGH i) hwin') eb eb'
    (fun i => (hbl i).2) (fun i => (hbl' i).2)
  -- the common lines
  classical
  have hne : d ≠ M.flip d := (M.flip_ne d).symm
  let W' : D → List (C × Bool) := fun x =>
    if x = d then bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br)
    else if x = M.flip d then bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br')
    else Wc i₀ x
  have W₁ : W' d = bl ++ (oppositeLine (X₂ ++ (τ ++ X₁')) ++ br) := if_pos rfl
  have W₂ : W' (M.flip d) = bl' ++ (oppositeLine (Y₂ ++ (β ++ Y₁')) ++ br') := by
    simp [W', hne.symm]
  have W₃ : ∀ i x, x ≠ d → x ≠ M.flip d → W' x = Wc i x := fun i x n₁ n₂ => by
    simp [W', n₁, n₂, hWc i x n₁ n₂]
  obtain ⟨ν, hν⟩ := Hf (fun x => mc x ++ W' x) (by rw [W₁, List.append_assoc])
    (by rw [W₂, List.append_assoc]) fun i x n₁ n₂ => by rw [W₃ i x n₁ n₂]
  choose g g₁ g₂ g₃ using fun i => exists_step_pair (s := W') (t := Wc i) hne (W₃ i)
    (inWord (o := lineLetter) (L' := Wc i d) bl br rfl (eb i) (windowMate (cp i)))
    (inWord (o := lineLetter) (L' := Wc i (M.flip d)) bl' br' rfl (eb' i) (windowMate (cq i)))
    W₁ rfl W₂ rfl
  have hnest : ∀ {X Y P Q B E : List (C × Bool)} (x : D) {N : List (C × Bool)}
      (eP : P = B ++ (X ++ E)) (eQ : Q = B ++ (Y ++ E))
      {f : lineObj X ⟶ lineObj Y} {f' : lineObj P ⟶ lineObj Q}
      (eN : mc x ++ Q = N) (hf : HEq f' (inWord (o := lineLetter) (L' := Q) B E rfl eQ f)),
      HEq (inWord (o := lineLetter) (L := mc x ++ P) (L' := mc x ++ Q) (mc x) [] (by simp)
        (by simp) f') (inWord (o := lineLetter) (L := (mc x ++ B) ++ (X ++ E)) (L' := N)
          (mc x ++ B) E rfl (by rw [← eN, eQ, List.append_assoc]) f) := by
    intro X Y P Q B E x N eP eQ f f' eN hf
    subst eP eQ eN
    obtain rfl := eq_of_heq hf
    rw [inWord_nest]
    exact inWord_heq _ _ (by simp) rfl rfl (by simp) _ _ _ _ _
  choose φ hφ hφν using fun i => hν i
    (fun x => inWord (o := lineLetter) (mc x) [] (by simp) (by simp) (g i x))
    (fun x n₁ n₂ => by
      obtain ⟨e, he⟩ := g₁ i x n₁ n₂
      exact ⟨by rw [e], by rw [he, inWord_castIso]⟩)
    (hnest d W₁ (eb i) rfl (g₂ i)) (hnest (M.flip d) W₂ (eb' i) rfl (g₃ i))
  choose cB hcB hcB' using hcd
  have hoff : ∀ e, pos e ≠ d → pos e ≠ M.flip d ∧
      M.flip (pos e) ≠ d ∧ M.flip (pos e) ≠ M.flip d := fun e n => by
    have n' : pos e ≠ M.flip d := fun e' => by
      have := (hpos e).2
      rw [e', o.2, hd] at this
      cases this
    exact ⟨n', fun e' => n' (by rw [← e', M.flip_flip]), fun e' => n (M.flip.injective e')⟩
  have hce : ∀ e, ∃ c' : 𝟙_ C ⟶ lineObj
      (oppositeLine (W' (M.flip (pos e))) ++ oppositeLine (W' (pos e))), ∀ i, ∃ c,
        IsBandValue (H i).toGraphData (bandDisc Δ η (pos e)) (Wc i (M.flip (pos e)))
          (Wc i (pos e)) c ∧
        c' = (c ≫ inWord (o := lineLetter) [] (oppositeLine (Wc i (pos e))) rfl rfl
          (linePairing.mate (g i (M.flip (pos e))))) ≫
            inWord (o := lineLetter) (oppositeLine (W' (M.flip (pos e)))) []
              (by simp [revFlip, oppositeLine]) (by simp [revFlip, oppositeLine])
              (linePairing.mate (g i (pos e))) := fun e => by
    rcases eq_or_ne (pos e) d with ep | ep
    · rw [ep]
      refine ⟨cd ≫ castLine (by rw [W₁, W₂]), fun i => ⟨cB i, hcB i, eq_of_heq ?_⟩⟩
      refine (comp_castLine_heq _ _).trans ((heq_of_eq (hcB' i)).trans ?_)
      have key : ∀ {V₁ V₁' U₁ U₁' : List (C × Bool)} (e₁ : V₁ = V₁') (e₂ : U₁ = U₁')
          {f : lineObj V₁ ⟶ lineObj (Wc i (M.flip d))}
          {f' : lineObj V₁' ⟶ lineObj (Wc i (M.flip d))}
          {q : lineObj U₁ ⟶ lineObj (Wc i d)} {q' : lineObj U₁' ⟶ lineObj (Wc i d)},
          HEq f f' → HEq q q' →
          HEq ((cB i ≫ inWord (o := lineLetter) [] (oppositeLine (Wc i d)) rfl
              (show oppositeLine V₁ ++ oppositeLine (Wc i d) =
                [] ++ (oppositeLine V₁ ++ oppositeLine (Wc i d)) from rfl) (linePairing.mate f)) ≫
            inWord (o := lineLetter) (oppositeLine V₁) []
              (show oppositeLine V₁ ++ oppositeLine (Wc i d) =
                oppositeLine V₁ ++ (oppositeLine (Wc i d) ++ []) by simp)
              (show oppositeLine V₁ ++ oppositeLine U₁ =
                oppositeLine V₁ ++ (oppositeLine U₁ ++ []) by simp) (linePairing.mate q))
            ((cB i ≫ inWord (o := lineLetter) [] (oppositeLine (Wc i d)) rfl
              (show oppositeLine V₁' ++ oppositeLine (Wc i d) =
                [] ++ (oppositeLine V₁' ++ oppositeLine (Wc i d)) from rfl) (linePairing.mate f')) ≫
            inWord (o := lineLetter) (oppositeLine V₁') []
              (show oppositeLine V₁' ++ oppositeLine (Wc i d) =
                oppositeLine V₁' ++ (oppositeLine (Wc i d) ++ []) by simp)
              (show oppositeLine V₁' ++ oppositeLine U₁' =
                oppositeLine V₁' ++ (oppositeLine U₁' ++ []) by simp) (linePairing.mate q')) := by
        intro V₁ V₁' U₁ U₁' e₁ e₂ f f' q q' hf hq
        subst e₁ e₂
        obtain rfl := eq_of_heq hf
        obtain rfl := eq_of_heq hq
        rfl
      exact key W₂.symm W₁.symm (g₃ i).symm (g₂ i).symm
    · obtain ⟨n₁, n₂, n₃⟩ := hoff e ep
      refine ⟨(cb i₀ (pos e) ≫ castLine (by simp [Wc]) :
        𝟙_ C ⟶ lineObj (oppositeLine (Wc i₀ (M.flip (pos e))) ++
          oppositeLine (Wc i₀ (pos e)))) ≫ castLine (by rw [W₃ i₀ _ ep n₁, W₃ i₀ _ n₂ n₃]),
        fun i => ⟨_, hband i (pos e), eq_of_heq ?_⟩⟩
      refine (comp_castLine_heq _ _).trans ((same i (pos e) ep n₁).2.2.symm.trans ?_)
      exact (band_unchanged (g₁ i _ n₂ n₃) (g₁ i _ ep n₁) _).symm
  choose c' hc' using hce
  choose c hcv hce' using fun i e => hc' e i
  exact ⟨W', c', ν, fun i => ⟨g i, c i, φ i, hcv i, hce' i, fun f => ⟨hφ i f, hφν i f⟩⟩⟩

end BordismPresentation.StringNets
