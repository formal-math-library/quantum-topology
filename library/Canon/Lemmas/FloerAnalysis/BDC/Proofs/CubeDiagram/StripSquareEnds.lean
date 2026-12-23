/-
The ends of the edges at the named crossings, and the marked quadrants beside the squares.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareSites
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripEdges
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripMarked
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSquareCorners

/-!
# Edges and marked quadrants at the named crossings

A connected piece of a circle between two crossings is in an edge at the first one, so the pieces
between the named crossings give the ends of the edges there.  Beside the square, across the under
strand and across its two rungs, a convex clear set joins the quadrant to a marked point.

## Main results

* `FloerAnalysis.BDC.StripLayout.IsModel.hasEnds_of_pieces`: the ends.
* `FloerAnalysis.BDC.StripLayout.IsModel.marked_beside_first`,
  `FloerAnalysis.BDC.StripLayout.IsModel.marked_beside_last`: the marked quadrants.
-/

open Set Filter Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.CurveFrame

open _root_.Canon.Floer.Heegaard.Examples (E2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) (⊤ : ℕ∞) S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {F : H.CurveFrame o} {a : Bool} {L : Set S} {p q : S}

/-- A piece of a circle off the crossings which comes to a crossing meets an edge there. -/
theorem exists_inter_edgeArc (hsub : L ⊆ H.circleUnion a) (hc : ∀ z ∈ L, z ∉ H.crossings)
    (hp : p ∈ H.crossings) (hcl : p ∈ closure L) :
    ∃ d : H.Dart, (d.1 : S) = p ∧ (L ∩ F.edgeArc a d).Nonempty := by
  set c := dartChart F.isTransverse ⟨p, hp⟩
  have hK := F.isAxesChart_dartChart ⟨p, hp⟩
  obtain ⟨z, hzc, hzL⟩ := mem_closure_iff.1 hcl c.chart.source c.chart.open_source c.mem_source
  have h1 : axisMap a (c.chart z) 1 = 0 := (hK.2.2 z hzc a).1 (hsub hzL)
  have h0 : axisMap a (c.chart z) 0 ≠ 0 := fun h => hc z hzL ((mem_crossings_iff a).2
    ⟨hsub hzL, (hK.2.2 z hzc (!a)).2 (by
      cases a <;> simp only [Bool.not_false, Bool.not_true, axisMap_false_apply] at h ⊢
      · simpa [axisMap] using h
      · simpa [axisMap] using h)⟩)
  have hq : quadrant 2 = -quadrant 0 := by
    ext i
    fin_cases i <;> simp [quadrant]
  have hne := (axisMap_quadrant_ne a 0).1
  have key : ∀ j, 0 < axisMap a (c.chart z) 0 * axisMap a (quadrant j) 0 →
      ∃ d : H.Dart, (d.1 : S) = p ∧ (L ∩ F.edgeArc a d).Nonempty := fun j hj =>
    ⟨(⟨p, hp⟩, j), rfl, z, hzL, image_halfAxis_subset_edgeArc (F := F) (⟨p, hp⟩, j)
      ⟨c.chart z, ⟨h1, hj⟩, c.chart.left_inv hzc⟩⟩
  rcases lt_or_gt_of_ne (mul_ne_zero h0 hne) with h | h
  · refine key 2 ?_
    rw [hq, map_neg, PiLp.neg_apply, mul_neg]
    linarith
  · exact key 0 h

/-- A piece of a circle between two crossings is in an edge from one to the other. -/
theorem exists_edgeStep_fst (hL : IsPreconnected L) (hsub : L ⊆ H.circleUnion a)
    (hc : ∀ z ∈ L, z ∉ H.crossings) (hp : p ∈ H.crossings) (hq : q ∈ H.crossings)
    (hclp : p ∈ closure L) (hclq : q ∈ closure L) (hne : q ≠ p) :
    ∃ d : H.Dart, (d.1 : S) = p ∧ ((F.edgeStep a d).1 : S) = q := by
  obtain ⟨d, hd, hmeet⟩ := exists_inter_edgeArc (F := F) hsub hc hp hclp
  have hq' : q ∈ F.edgeArc a d := closure_minimal
    (subset_edgeArc_of_isPreconnected hL hsub hc hmeet) isClosed_edgeArc hclq
  rcases eq_or_eq_of_mem_edgeArc hq' hq with h | h
  exacts [absurd (h.trans hd) hne, ⟨d, hd, h.symm⟩]

/-- Two edges of one kind from a crossing to different crossings tell the ends of all. -/
theorem edgeStep_cases {d d₁ d₂ : H.Dart} (h₁ : d₁.1 = d.1) (h₂ : d₂.1 = d.1)
    (hne : (F.edgeStep a d₁).1 ≠ (F.edgeStep a d₂).1) :
    ((F.edgeStep a d).1 = (F.edgeStep a d₁).1 ∧
        (F.edgeStep a (H.flipDart (!a) d)).1 = (F.edgeStep a d₂).1) ∨
      ((F.edgeStep a d).1 = (F.edgeStep a d₂).1 ∧
        (F.edgeStep a (H.flipDart (!a) d)).1 = (F.edgeStep a d₁).1) := by
  have hflip : ∀ d' : H.Dart, (F.edgeStep a (H.flipDart a d')).1 = (F.edgeStep a d').1 := fun d' =>
    (congrArg Prod.fst (edgeStep_flipDart (F := F) a d')).trans rfl
  have hj : ∀ (a : Bool) (q j : Fin 4), j = q ∨ j = flipSide a q ∨ j = flipSide (!a) q ∨
      j = flipSide a (flipSide (!a) q) := by decide
  have hcase : ∀ d' : H.Dart, d'.1 = d.1 → (F.edgeStep a d').1 = (F.edgeStep a d).1 ∨
      (F.edgeStep a d').1 = (F.edgeStep a (H.flipDart (!a) d)).1 := by
    rintro ⟨p', j⟩ e
    obtain rfl : p' = d.1 := e
    rcases hj a d.2 j with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (hflip d)
    · exact Or.inr rfl
    · exact Or.inr (hflip (H.flipDart (!a) d))
  rcases hcase d₁ h₁ with e₁ | e₁ <;> rcases hcase d₂ h₂ with e₂ | e₂
  · exact absurd (e₁.trans e₂.symm) hne
  · exact Or.inl ⟨e₁.symm, e₂.symm⟩
  · exact Or.inr ⟨e₂.symm, e₁.symm⟩
  · exact absurd (e₁.trans e₂.symm) hne

end Canon.Floer.Heegaard.CurveSystem.CurveFrame

namespace FloerAnalysis.BDC

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

attribute [local implicit_reducible] CurveFrame.toSquareMap

namespace StripLayout.IsModel

open StripModel

variable {g : ℕ} {X : Type} {L : StripLayout g X} {Y : Type*} [TopologicalSpace Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {ι : H.surface → Y} (hM : L.IsModel π s α β H ι)
include hM

theorem iUnion_range_subset (a : Bool) :
    (⋃ i, range ((bif a then α else β) i)) ⊆ range ι := by
  refine iUnion_subset fun i => ?_
  cases a
  · rw [cond_false, ← hM.beta_eq (Fin.cast hM.card_eq.symm i) i rfl]
    exact image_subset_range _ _
  · rw [cond_true, ← hM.alpha_eq (Fin.cast hM.card_eq.symm i) i rfl]
    exact image_subset_range _ _

variable [T2Space Y]

omit [T2Space Y] in
/-- The named crossings are crossings of the model. -/
theorem exists_sitePoint (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hc : L.IsStripCircles π root s α β)
    (x : X) (i : Fin 8) :
    ∃ u ∈ (ownSystem H H.curves).crossings, ι u = L.sitePoint π s x i := by
  obtain ⟨ha, hb⟩ := L.sitePoint_mem hπ hs hc x i
  obtain ⟨u, hu⟩ := hM.iUnion_range_subset true ha
  exact ⟨u, (hM.mem_crossings_iff u).2 ⟨hu ▸ ha, hu ▸ hb⟩, hu⟩

omit [T2Space Y] in
/-- **The ends of the edges at a named crossing.** -/
theorem hasEnds_of_pieces (hπ : IsDoubleBranchedCover π L.data.carrier)
    (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hc : L.IsStripCircles π root s α β)
    (F : (ownSystem H H.curves).CurveFrame H.orientation) {a : Bool} {x : X} {i j j' : Fin 8}
    (hji : j ≠ i) (hji' : j' ≠ i) (hjj : j ≠ j')
    (hP : ∀ k, k = j ∨ k = j' → ∃ P : Set Y, IsPreconnected P ∧ P.Nonempty ∧
      P ⊆ (⋃ c, range ((bif a then α else β) c)) \ (⋃ c, range ((bif a then β else α) c)) ∧
      L.sitePoint π s x i ∈ closure P ∧ L.sitePoint π s x k ∈ closure P)
    (d : (ownSystem H H.curves).Dart) (hd : ι d.1 = L.sitePoint π s x i) :
    ι (F.edgeStep a d).1 = L.sitePoint π s x j ∧
        ι (F.edgeStep a ((ownSystem H H.curves).flipDart (!a) d)).1 = L.sitePoint π s x j' ∨
      ι (F.edgeStep a d).1 = L.sitePoint π s x j' ∧
        ι (F.edgeStep a ((ownSystem H H.curves).flipDart (!a) d)).1 = L.sitePoint π s x j := by
  have hinj := hM.isEmbedding.injective
  have hsite := fun {k k' : Fin 8} (h : L.sitePoint π s x k = L.sitePoint π s x k') =>
    congrArg Prod.snd (L.sitePoint_injective hπ hs (a₁ := (x, k)) (a₂ := (x, k')) h)
  have key : ∀ k, k = j ∨ k = j' → k ≠ i → ∃ d' : (ownSystem H H.curves).Dart,
      d'.1 = d.1 ∧ ι (F.edgeStep a d').1 = L.sitePoint π s x k := by
    intro k hk hki
    obtain ⟨P, hPc, -, hPsub, hPi, hPk⟩ := hP k hk
    have hPr : P ⊆ range ι := fun y hy => hM.iUnion_range_subset a (hPsub hy).1
    have himg : ι '' (ι ⁻¹' P) = P := image_preimage_eq_of_subset hPr
    have hcl : ∀ u, ι u ∈ closure P → u ∈ closure (ι ⁻¹' P) := fun u hu => by
      rw [hM.isEmbedding.isInducing.closure_eq_preimage_closure_image, himg]
      exact hu
    obtain ⟨u, hu, hue⟩ := hM.exists_sitePoint hπ hs hc x k
    have hcr : ∀ z ∈ ι ⁻¹' P, z ∉ (ownSystem H H.curves).crossings := fun z hz h => by
      obtain ⟨h1, h2⟩ := (hM.mem_crossings_iff z).1 h
      cases a
      · exact (hPsub hz).2 h1
      · exact (hPsub hz).2 h2
    obtain ⟨d', hd', he⟩ := CurveFrame.exists_edgeStep_fst (F := F) (a := a)
      (L := ι ⁻¹' P) (p := (d.1 : H.surface)) (q := u)
      (hM.isEmbedding.isInducing.isPreconnected_image.1 (himg.symm ▸ hPc))
      (fun z hz => (hM.mem_circleUnion_iff a z).2 (hPsub hz).1) hcr d.1.2 hu
      (hcl _ (hd ▸ hPi)) (hcl u (hue ▸ hPk))
      (fun e => hki (hsite (hue.symm.trans ((congrArg ι e).trans hd))))
    exact ⟨d', Subtype.ext hd', by rw [he, hue]⟩
  obtain ⟨d₁, h₁, e₁⟩ := key j (Or.inl rfl) hji
  obtain ⟨d₂, h₂, e₂⟩ := key j' (Or.inr rfl) hji'
  rw [← e₁, ← e₂, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff, Subtype.coe_inj,
    Subtype.coe_inj, Subtype.coe_inj, Subtype.coe_inj]
  exact CurveFrame.edgeStep_cases h₁ h₂ fun e =>
    hjj (hsite (e₁.symm.trans ((congrArg (fun u => ι u.1) e).trans e₂)))

omit [T2Space Y] in
/-- A clear connected set which joins a quadrant to a marked point marks it. -/
theorem marked_of_clear (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _))
    (hne : ∀ y, s 0 y ≠ s 1 y) (hc : L.IsStripCircles π root s α β)
    (F : (ownSystem H H.curves).CurveFrame H.orientation)
    {M : Set Y} (hMc : IsPreconnected M) (hMe : M ⊆ π ⁻¹' equator)
    (hMa : Disjoint M (⋃ a, range (α a))) (hMb : Disjoint M (⋃ a, range (β a)))
    (hpole : s 0 ⟨pole, L.pole_mem_upperOff⟩ ∈ M) {d : (ownSystem H H.curves).Dart} {x : X}
    {i : Fin 2} {Φ : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)} {z : ℂ} (hΦ : Φ z = 0) {q : Fin 4}
    (hquad : ∀ᶠ w in 𝓝 z, Φ w ∈ openQuadrant q → L.onSheet s i x w ∈
      ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d))
    {S : Set ℂ} (hS : IsPreconnected S) (hclear : ∀ w ∈ S, IsClear (L.turn x) (L.num x) i w)
    (hnear : ∀ᶠ w in 𝓝 z, Φ w ∈ openQuadrant q → w ∈ S) {p : ℂ} (hp : p ∈ S)
    (hpM : L.onSheet s i x p ∈ M) : F.toSquareMap.marked d := by
  obtain ⟨w, hq, hw, hwS⟩ :=
    ((frequently_openQuadrant Φ hΦ q).and_eventually (hquad.and hnear)).exists
  obtain ⟨u, hu, hue⟩ := hw hq
  have hoff : S ⊆ L.offSet x := fun y hy =>
    (L.stripPoint_mem_upperOff_iff (hclear y hy).mem).2 (hclear y hy).notMem_upperSet
  have hall' : L.onSheet s i x '' S ⊆ allowed π α β := by
    rintro _ ⟨y, hy, rfl⟩
    rw [L.onSheet_eq s i (hoff hy)]
    exact sheet_mem_allowed hc hs hne (hclear y hy) _
  have himg : ι '' (ι ⁻¹' (L.onSheet s i x '' S)) = L.onSheet s i x '' S :=
    image_preimage_eq_of_subset fun y hy => hM.range_eq.ge (hall' hy).1
  have himgM : ι '' (ι ⁻¹' M) = M :=
    image_preimage_eq_of_subset fun y hy => hM.range_eq.ge (hMe hy)
  have hT : ι ⁻¹' (L.onSheet s i x '' S) ⊆
      (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) := by
    have hc' : IsPreconnected (ι '' (ι ⁻¹' (L.onSheet s i x '' S))) := by
      rw [himg]
      exact hS.image _ ((L.continuousOn_onSheet_offSet i).mono hoff)
    exact subset_regionSet_of_isPreconnected (T := ι ⁻¹' (L.onSheet s i x '' S))
      (hM.isEmbedding.isInducing.isPreconnected_image.1 hc')
      (fun v hv => (hM.mem_complement_iff v).2 (not_or.1 (hall' hv).2))
      (mem_preimage.2 ⟨w, hwS hq, hue.symm⟩) hu
  obtain ⟨v, hv⟩ := hM.range_eq.ge (hMe hpM)
  have hTM := subset_regionSet_of_isPreconnected
    (hM.isEmbedding.isInducing.isPreconnected_image.1 (himgM.symm ▸ hMc))
    (fun y hy => (hM.mem_complement_iff y).2
      ⟨disjoint_left.1 hMa hy, disjoint_left.1 hMb hy⟩)
    (mem_preimage.2 (by rw [hv]; exact hpM) : v ∈ ι ⁻¹' M) (hT ⟨p, hp, hv.symm⟩)
  obtain ⟨l⟩ : Nonempty (Fin H.numBasepoints) := ⟨⟨0, by rw [hM.numBasepoints_eq]; exact one_pos⟩⟩
  refine ⟨Fin.castAdd 0 l, hTM ?_⟩
  simp only [ownSystem, CurveSystem.addBases, CurveSystem.base_triple, Fin.append_left]
  show ι (H.curves.base l) ∈ M
  exact hM.base_eq l ▸ hpole

end StripLayout.IsModel

namespace StripModel

variable {e : ℤˣ} {n : ℕ} {w : ℂ}

open StripLayout (parity)

theorem isClear_besideEast (hw : w ∈ Ioo 0 (1 / 10) ×ℂ Ioo (-(2 / 5)) (-(1 / 10) : ℝ)) :
    IsClear e n (parity n) w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    h1.ne' (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)) (fun h => absurd h (notMem_eastRim_of_mem
        ⟨by linarith, by linarith⟩ ⟨h3, by linarith⟩)) fun _ => parity_succ_ne n

theorem isClear_besideBelow (hw : w ∈ Ioo (-(1 / 10) : ℝ) 0 ×ℂ Ioo (-(9 / 20)) (-(2 / 5) : ℝ)) :
    IsClear e n (parity n) w := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hw
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    h2.ne (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)) (fun h => absurd h (notMem_eastRim_of_lt
        (Or.inr (Or.inl h4)))) fun _ => parity_succ_ne n

/-- Beyond the bend beside the last corner. -/
def besideBend : Set ℂ :=
  Ioo (-(1 / 20)) 0 ×ℂ Iio (11 / 25) ∩ {w | w.re < 40 * (w.im - 67 / 160)}

theorem convex_besideBend : Convex ℝ besideBend := by
  refine Convex.inter (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Iio _).linear_preimage Complex.imLm)) ?_
  rw [show {w : ℂ | w.re < 40 * (w.im - 67 / 160)} =
    {w : ℂ | (Complex.reLm - (40 : ℝ) • Complex.imLm) w < -(67 / 4)} from Set.ext fun w => by
      simp only [mem_ofPred_eq, LinearMap.sub_apply, LinearMap.smul_apply, Complex.reLm_coe,
        Complex.imLm_coe, smul_eq_mul]
      constructor <;> intro h <;> linarith]
  exact convex_halfSpace_lt (LinearMap.isLinear _) _

theorem isClear_besideBend (hw : w ∈ besideBend) : IsClear e n (parity (n + 1)) w := by
  obtain ⟨⟨⟨h1, h2⟩, h4⟩, h5⟩ := hw
  replace h4 : w.im < 11 / 25 := h4
  replace h5 : w.re < 40 * (w.im - 67 / 160) := h5
  refine isClear_near (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)
    h2.ne (by linarith) (fun h => absurd h (notMem_gapRim ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)) (fun _ => (parity_succ_ne n).symm) fun h => ?_
  refine absurd h (notMem_northRim_of_lt (Or.inl ?_))
  rcases le_or_gt w.im (21 / 50) with h6 | h6
  · rw [(bend_of_mid (by linarith) h6).1]
    linarith
  · rw [(bend_of_mem_Icc h6.le h4.le).1]
    linarith

end StripModel

namespace StripLayout.IsModel

open StripModel

variable {g : ℕ} {X : Type} {L : StripLayout g X} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {root : X}
  {s : Fin 2 → C(L.data.upperOff, Y)} {α β : Fin g → Circle → Y} {H : PointedHeegaardDiagram}
  {ι : H.surface → Y} (hM : L.IsModel π s α β H ι)
  (hπ : IsDoubleBranchedCover π L.data.carrier)
  (hs : ∀ i y, π (s i y) = (y : Metric.sphere _ _)) (hne : ∀ y, s 0 y ≠ s 1 y)
  (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ k, s k ⟨π y, hy⟩ = y)
  (hc : L.IsStripCircles π root s α β)
  (F : (ownSystem H H.curves).CurveFrame H.orientation) {x : X}
  {d : (ownSystem H H.curves).Dart}
  (hreg : ι '' (ownSystem H H.curves).regionSet (dartRegion F.isTransverse d) =
    L.squareSet π s x)
include hM hπ hs hne hall hc hreg

/-- **The marked quadrants at the first corner.** -/
theorem marked_beside_first (hd : ι d.1 = L.sitePoint π s x 0) :
    F.toSquareMap.marked ((ownSystem H H.curves).flipDart true d) ∧
      F.toSquareMap.marked ((ownSystem H H.curves).flipDart false d) := by
  obtain ⟨M, hMc, hMe, hMa, hMb, hpole, hpts⟩ := L.exists_marked hπ hc hs hne hall
  obtain ⟨D, -, hflip, hquad, -, huniq⟩ :=
    hM.exists_squareDart hπ hs hne hall hc F x (k := 0) (by norm_num)
  obtain rfl := huniq d hd hreg
  have hz : ∀ᶠ w in 𝓝 (sitePlace ((0 : Fin 6).castLE (by norm_num : (6 : ℕ) ≤ 8))),
      w ∈ Ioo (-(1 / 20)) (1 / 20) ×ℂ Ioo (-(17 / 40)) (-(3 / 8) : ℝ) :=
    (isOpen_Ioo.reProdIm isOpen_Ioo).eventually_mem
      (by simp [sitePlace, Complex.mem_reProdIm]; norm_num)
  have hm : ∀ {p}, (p, parity (L.num x)) ∈ markedPoints (L.num x) →
      L.onSheet s (parity (L.num x)) x p ∈ M := fun {p} hp => by
    obtain ⟨hz', h'⟩ := hpts x _ hp
    exact L.onSheet_eq s _ hz' ▸ h'
  constructor
  · rw [← hflip]
    refine hM.marked_of_clear hs hne hc F hMc hMe hMa hMb hpole
      (cornerMap_sitePlace 0) (hquad (flipSide true (squareQuadrant 0)))
      (((convex_Ioo (0 : ℝ) (1 / 10)).linear_preimage Complex.reLm).inter
        ((convex_Ioo (-(2 / 5) : ℝ) (-(1 / 10))).linear_preimage Complex.imLm)).isPreconnected
      (fun w hw => isClear_besideEast hw) ?_ (p := ⟨1 / 20, -(1 / 5)⟩) ?_
      (hm (by simp [markedPoints]))
    · filter_upwards [hz] with w hw hq
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
      simp [squareQuadrant, flipSide, openQuadrant, quadrant, cornerMap, shearMap] at hq
      exact ⟨⟨show _ < w.re by linarith, show w.re < _ by linarith⟩, show _ < w.im by linarith,
        show w.im < _ by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
  · rw [← hflip]
    refine hM.marked_of_clear hs hne hc F hMc hMe hMa hMb hpole
      (cornerMap_sitePlace 0) (hquad (flipSide false (squareQuadrant 0)))
      (((convex_Ioo (-(1 / 10) : ℝ) 0).linear_preimage Complex.reLm).inter
        ((convex_Ioo (-(9 / 20) : ℝ) (-(2 / 5))).linear_preimage Complex.imLm)).isPreconnected
      (fun w hw => isClear_besideBelow hw) ?_ (p := ⟨-(1 / 20), -(17 / 40)⟩) ?_
      (hm (by simp [markedPoints]))
    · filter_upwards [hz] with w hw hq
      obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
      simp [squareQuadrant, flipSide, openQuadrant, quadrant, cornerMap, shearMap] at hq
      exact ⟨⟨show _ < w.re by linarith, show w.re < _ by linarith⟩, show _ < w.im by linarith,
        show w.im < _ by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩

/-- **The marked quadrant at the last corner.** -/
theorem marked_beside_last (hd : ι d.1 = L.sitePoint π s x 1) :
    F.toSquareMap.marked ((ownSystem H H.curves).flipDart false d) := by
  obtain ⟨M, hMc, hMe, hMa, hMb, hpole, hpts⟩ := L.exists_marked hπ hc hs hne hall
  obtain ⟨D, -, hflip, hquad, -, huniq⟩ :=
    hM.exists_squareDart hπ hs hne hall hc F x (k := 1) (by norm_num)
  obtain rfl := huniq d hd hreg
  obtain ⟨hz', hp⟩ := hpts x (⟨-(1 / 100), 43 / 100⟩, parity (L.num x + 1))
    (by simp [markedPoints])
  rw [← hflip]
  refine hM.marked_of_clear hs hne hc F hMc hMe hMa hMb hpole
    (cornerMap_sitePlace 1) (hquad (flipSide false (squareQuadrant 1)))
    convex_besideBend.isPreconnected (fun w hw => isClear_besideBend hw) ?_
    (p := ⟨-(1 / 100), 43 / 100⟩) ?_ (L.onSheet_eq s _ hz' ▸ hp)
  · have hz : ∀ᶠ w in 𝓝 (sitePlace ((1 : Fin 6).castLE (by norm_num : (6 : ℕ) ≤ 8))),
        w ∈ Ioo (-(1 / 20)) (1 / 20) ×ℂ Ioo (2 / 5) (11 / 25 : ℝ) :=
      (isOpen_Ioo.reProdIm isOpen_Ioo).eventually_mem
        (by simp [sitePlace, Complex.mem_reProdIm]; norm_num)
    filter_upwards [hz] with w hw hq
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hw
    simp [squareQuadrant, flipSide, openQuadrant, quadrant, cornerMap, shearMap] at hq
    exact ⟨⟨⟨show _ < w.re by linarith, show w.re < _ by linarith⟩, a4⟩,
      show w.re < _ by linarith⟩
  · exact ⟨⟨⟨by norm_num, by norm_num⟩, by norm_num⟩, by norm_num⟩

end StripLayout.IsModel

end FloerAnalysis.BDC

end
