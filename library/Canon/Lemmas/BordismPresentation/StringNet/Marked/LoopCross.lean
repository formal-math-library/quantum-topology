import Canon.Lemmas.BordismPresentation.StringNet.Marked.CrossLoop
import Canon.Lemmas.BordismPresentation.StringNet.Marked.LoopPolygon

/-!
# The polygon of a marked point with a small loop round it

A small loop round the marked point of a polygon crosses the edge from the marked point near the
first corner of the polygon.  So in slightly shrunk polygons the vertex of the polygon is read with
this loop round it.

## Main results

* `BordismPresentation.StringNets.IsCrossLoop.eventually_isFaceValue`: the reading of this polygon.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped ComplexConjugate Manifold
open _root_.StringNet (walk boundaryWord discSource)

universe s v u t

section Arcs

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {Δ : CellDecomposition σ M base}

/-- The points of an arc of a loop round a vertex are in the polygon, except for its ends. -/
theorem IsCornerLoop.mem_Ioo {p : V} {h : ℂ → S} {time place span : D → ℝ} {arc : D → ℝ → ℂ}
    (H : IsCornerLoop Δ p h time place span arc) {x : D} (hx : M.vert x = p) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hn : Δ.cell (M.face x) (arc x u) ∉ Δ.skeleton) :
    u ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ y, M.vert y = p → h (rim (time y)) ∈ Δ.skeleton := fun y hy => by
    have hray := H.ray y hy 1 ⟨zero_le_one, one_le_two⟩
    rw [mul_one, AffineMap.lineMap_apply_one] at hray
    obtain ⟨a, b⟩ := H.place_mem y hy
    exact hray ▸ .inr (mem_iUnion.2 ⟨y, _, ⟨a.le, by linarith⟩, rfl⟩)
  rw [H.cell_arc x hx u hu] at hn
  refine ⟨hu.1.lt_of_ne ?_, hu.2.lt_of_ne ?_⟩ <;> rintro rfl
  · rw [zero_mul, add_zero, Int.fract_eq_self.2 (Ioo_subset_Ico_self (H.time_mem_Ioo hx))] at hn
    exact hn (key x hx)
  · rw [one_mul, H.time_rot x hx] at hn
    exact hn (key _ ((CombinatorialMapB.vert_rot_eq M x).trans hx))

/-- The last side of a face is followed by the first one. -/
theorem next_lastSide (f : F) :
    (M.rot⁻¹ * M.flip) (lastSide base f) = base.1 f := by
  rw [lastSide, ← Function.iterate_succ_apply' (⇑(M.rot⁻¹ * M.flip)), Nat.succ_eq_add_one,
    Nat.sub_add_cancel (_root_.StringNet.walk_period_pos M (base.1 f)),
    Function.iterate_minimalPeriod]

end Arcs

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {C : Type u}
  [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C]
  {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {o : _root_.StringNet.Orientation M} {Y : F → Option (Center C)}
  {Δ₀ Δ : CellDecomposition σ M base}

/-- **The reading of the polygon of a marked point** with a small loop round it.  The polygons `Δ`
have their centres at `cornerPoint`, the loop is low in the first corner of the polygon, and the
strands of the dual graph and the other arcs of the loop are high there. -/
theorem IsCrossLoop.eventually_isFaceValue (hC : IsUnitCentral C)
    (hrec : IsRecentred Δ₀ Δ cornerPoint) {X : E → C}
    {ψ : ∀ f, discSource (Y f) ⟶ boundaryWord M o base.1 X f} {f : {f | (Y f).isSome}}
    {y : Center C} (hy : Y f = some y) {ψy : y.1 ⟶ boundaryWord M o base.1 X f}
    (hψ : HEq ψy (ψ f)) {A : C} {h : ℂ → S} {τ r q : ℝ} {time place span : D → ℝ}
    {arc : D → ℝ → ℂ}
    (Hc : IsCornerLoop Δ (M.vert (base.1 f)) (shrunkDisc h r) time place span arc)
    (hτ : τ ∈ Ioo (0 : ℝ) 1) (hq : 0 < q)
    (hleg : ∀ t ∈ Icc (0 : ℝ) 1, Δ.cell f ((q * t) • cornerPoint) =
      shrunkDisc h r (AffineMap.lineMap squareCentre (rim τ) t))
    {G' : ColouredGraph C σ univ}
    (hmark : IsMarkedGraph (range Δ.point) (slantArc Δ) (discColour Y) G'.toGraphData)
    (H : IsCrossLoop h τ r y A (markedDualData Δ₀ o X (discColour Y) (centreColour ψ))
      G'.toGraphData) {G₀ : ColouredGraph C σ (range Δ.point)ᶜ} {vf : F ≃ Fin G₀.numVertices}
    {ve : E ≃ Fin G₀.numEdges} {pl tm ln : D → ℝ} {dr : D → ℂ}
    (HE : IsExitFamily Δ o G₀.toGraphData vf ve pl tm ln dr) (hcol : ∀ e, G₀.colour (ve e) = X e)
    (hgerm : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1, G₀.germ (ve (M.edge d), o.1 d) t =
      (apexPlaces M cornerPoint_mem).crossPath Δ d t)
    (hK : Disjoint G₀.support (shrunkDisc h r '' unitSquare))
    {L : ColouredGraph C σ (range Δ.point)ᶜ}
    (hL : L.toGraphData = loopData G₀.toGraphData (shiftPath (shrunkDisc h r ∘ rim) τ) A)
    (hag : G'.AgreeOutside L.toGraphData (markedRays Δ {f | (Y f).isSome})) {c₁ c₂ : ℝ}
    (hc : c₁ < c₂) (hlow : ∀ u ∈ Icc (0 : ℝ) 1, (arc (base.1 f) u).re + (arc (base.1 f) u).im ≤ c₁)
    (hhigh : ∀ x, M.vert x = M.vert (base.1 f) → M.face x = f → x ≠ base.1 f →
      ∀ u ∈ Icc (0 : ℝ) 1, c₂ ≤ (arc x u).re + (arc x u).im)
    (hG₀ : ∀ z ∈ unitSquare, Δ.cell f z ∈ G₀.support → c₂ ≤ z.re + z.im)
    (hray : ∀ t ∈ Ioc c₁ 1, Δ.cell f (t • cornerPoint) ∉ shrunkDisc h r '' unitSquare) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), IsFaceValue G'.toGraphData (faceDisc Δ η f)
      ((y.1, false) :: (walk M (base.1 f)).flatMap
        (sideWord o (crossLine o (M.vert (base.1 f)) A X) fun e =>
          oppositeLine (crossLine o (M.vert (base.1 f)) A X e)))
      (bendDisc (some y)
        (discCornerValue o base.1 (M.vert (base.1 f)) A X f (some y) ψy)) := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite D
  set b := base.1 f with hb
  set p := M.vert b with hp
  set κ := shrunkDisc h r with hκ
  have hbf : M.face b = f := base.2 f
  obtain ⟨D₂, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩ := L
  dsimp only at hL
  subst hL
  set γ := shiftPath (κ ∘ rim) τ with hγ
  let L : ColouredGraph C σ (range Δ.point)ᶜ :=
    ⟨loopData G₀.toGraphData γ A, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉, l₁₀, l₁₁⟩
  have hτ' : τ ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  have hht : ∀ t : ℝ, (t • cornerPoint).re + (t • cornerPoint).im = t := fun t => by
    simp [cornerPoint]; ring
  -- the strands end high
  have hc2 : c₂ ≤ 1 := by
    have h0 := hgerm b 0 ⟨le_rfl, zero_le_one⟩
    have h1 : (apexPlaces M cornerPoint_mem).crossPath Δ b 0 = Δ.cell f cornerPoint := by
      simp [DualPlaces.crossPath, DualPlaces.halfPath, hbf, apexPlaces]
    have h2 : Δ.cell f cornerPoint ∈ G₀.support := by
      rw [← h1, ← h0]
      refine edge_mem_support _ _ ?_
      cases o.1 b <;> simp
    have := hG₀ _ (openUnitSquare_subset cornerPoint_mem) h2
    rwa [← one_smul ℝ cornerPoint, hht] at this
  have hlegmem : ∀ t ∈ Icc (0 : ℝ) 1, Δ.cell f ((q * t) • cornerPoint) ∈ κ '' unitSquare :=
    fun t ht => ⟨_, isPiece_unitSquare.convex.lineMap_mem (openUnitSquare_subset squareCentre_mem)
      (rim_mem ⟨hτ.1.le, hτ.2.le⟩).1 ht, (hleg t ht).symm⟩
  have hqc : q ≤ c₁ := by
    by_contra hlt
    push Not at hlt
    have ht : 0 < min q 1 := lt_min hq one_pos
    refine hray (min q 1) ⟨lt_min hlt (by linarith), min_le_right _ _⟩ ?_
    have := hlegmem (min q 1 / q) ⟨div_nonneg ht.le hq.le, (div_le_one hq).2 (min_le_left _ _)⟩
    rwa [mul_div_cancel₀ _ hq.ne'] at this
  -- the loop starts on the first corner
  have hX₀ : q • cornerPoint ∈ openUnitSquare :=
    smul_mem_openUnitSquare cornerPoint_mem ⟨hq, by linarith⟩
  have hX₀' : Δ.cell f (q • cornerPoint) = κ (rim τ) := by
    simpa using hleg 1 ⟨zero_le_one, le_rfl⟩
  have harc : ∀ z ∈ unitSquare, Δ.cell f z ∈ κ '' (rim '' Icc (0 : ℝ) 1) →
      (z ∈ arc b '' Icc 0 1 ∧ z.re + z.im ≤ c₁) ∨ c₂ ≤ z.re + z.im := fun z hz hzκ => by
    obtain ⟨x, hx, hxf, u, hu, rfl⟩ := Hc.cover f z hz hzκ
    by_cases hxb : x = b
    · subst hxb
      exact .inl ⟨⟨u, hu, rfl⟩, hlow u hu⟩
    · exact .inr (hhigh x hx hxf hxb u hu)
  have hstart : ∃ t ∈ Ioo (0 : ℝ) (span b), Int.fract (time b + t) = τ := by
    obtain ⟨⟨u, hu, hue⟩, -⟩ | h2 := harc _ (openUnitSquare_subset hX₀)
      ⟨_, ⟨τ, ⟨hτ.1.le, hτ.2.le⟩, rfl⟩, hX₀'.symm⟩
    · have hu' := Hc.mem_Ioo rfl hu (by rw [hue, hbf]; exact Δ.cell_notMem f _ hX₀)
      have hs := (Hc.span_mem b rfl).1
      refine ⟨u * span b, ⟨mul_pos hu'.1 hs, mul_lt_of_lt_one_left hs hu'.2⟩, ?_⟩
      have h3 := Hc.cell_arc b rfl u hu
      rw [hue, hbf, hX₀'] at h3
      have hI : ∀ T : ℝ, Int.fract T ∈ Ico (0 : ℝ) 1 := fun T =>
        ⟨Int.fract_nonneg T, Int.fract_lt_one T⟩
      exact (rim_injOn hτ' (hI _) (Hc.disc.injOn (rim_mem ⟨hτ.1.le, hτ.2.le⟩).1
        (rim_mem (Ico_subset_Icc_self (hI _))).1 h3)).symm
    · linarith [hht q]
  have hother : ∀ x, M.vert x = p → M.face x = f → x ≠ b →
      ∀ t ∈ Ioo (0 : ℝ) (span x), Int.fract (time x + t) ≠ τ := fun x hx hxf hxb t ht e => by
    have hs := (Hc.span_mem x hx).1
    have hu : t / span x ∈ Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hs, (div_lt_one hs).2 ht.2⟩
    have h3 := Hc.cell_arc x hx _ (Ioo_subset_Icc_self hu)
    rw [div_mul_cancel₀ _ hs.ne', e, hxf, ← hX₀'] at h3
    have h4 := Δ.cell_injOn _ (Hc.arc_mem x hx _ hu) hX₀ h3
    have h5 := hhigh x hx hxf hxb _ (Ioo_subset_Icc_self hu)
    rw [h4, hht] at h5
    linarith
  obtain ⟨s, g, e, η₀, hfam, hge, hev⟩ := exists_cornerFamily HE Hc hK hτ' A
  have hs : ∀ d, (L.colour (s d).germ.1, (s d).germ.2) = (A, false) := fun d => by
    rw [(hge d).1]; simp [L]
  have hg : ∀ d, (L.colour (g d).germ.1, (g d).germ.2) = dartLeg o X d := fun d => by
    rw [(hge d).2.1]; simp [L, hcol]
  have he : ∀ d, (L.colour (e d).germ.1, (e d).germ.2) = (A, true) := fun d => by
    rw [(hge d).2.2]; simp [L]
  have hp' : startsAt (M := M) p b = true := decide_eq_true hp.symm
  have hc1 : Δ.cell f cornerPoint ∉ κ '' unitSquare := by
    have := hray 1 ⟨by linarith, le_rfl⟩
    rwa [one_smul] at this
  obtain ⟨v, a₀, a, hv, hhe, hends, hvc, hfoll₀, hfoll⟩ :=
    hrec.exists_markedStar G' H.agree.1 hy hc1
  obtain ⟨p', q', e₀, l, e', hp'v, hq'v, hpq, hhp, hhq, hedge, heq, hcq⟩ := H.exists_loop
  have ha₀ : a₀ = (a₀.1, false) := by
    have : (G'.colour a₀.1, a₀.2) = (y.1, false) := by
      have h1 := hends
      rw [GraphData.ends, hhe, List.map_cons] at h1
      exact (List.cons.inj h1).1
    exact Prod.ext rfl (Prod.ext_iff.1 this).2
  have hone : ∀ w, G'.vertex w ∈ Δ.cell f '' openUnitSquare → w = q' ∨ w = v := fun w hw => by
    obtain ⟨z, hz, hzw⟩ := hw
    by_cases hwκ : G'.vertex w ∈ κ '' unitSquare
    · rcases hpq w hwκ with rfl | rfl
      · refine absurd (.inl ⟨p, ?_⟩) (Δ.cell_notMem f z hz)
        rw [hzw, hp'v, ← Hc.centre]
        simp [hκ]
      · exact .inl rfl
    · refine .inr ?_
      obtain ⟨w', hw', -⟩ := H.agree.2.2 w hwκ
      obtain ⟨f' | f', rfl⟩ := (markedVertexNumber M _).surjective w' <;>
        rw [markedDualData_vertex] at hw'
      · have hc : Δ.cell f' cornerPoint = Δ.cell f z := by
          rw [hzw, ← hw']
          simpa using hrec f' 0 ⟨le_rfl, zero_le_one⟩ 0 zero_mem_rim
        obtain rfl : f' = f := by
          by_contra hne
          exact Δ.cell_disjoint _ _ hne _ cornerPoint_mem _ hz hc
        exact G'.vertex_injective (hzw.symm.trans (hc.symm.trans hv.symm))
      · refine absurd (.inl ⟨M.vert (base.1 f'), ?_⟩) (Δ.cell_notMem f z hz)
        rw [hzw, ← hw', Sum.elim_inr, hrec.markedArc_eq f' ⟨le_rfl, zero_le_one⟩]
        exact (slantArc_zero Δ f').symm
  have hstrip : ∀ w ∈ openUnitSquare, w.re + w.im ∈ Ioo c₁ c₂ → Δ.cell f w ∈ G'.support →
      w = (w.re + w.im) • cornerPoint := fun w hw hwc hws => by
    by_cases hR : Δ.cell f w ∈ markedRays Δ {f | (Y f).isSome}
    · obtain ⟨f', t, ht, e⟩ := mem_iUnion.1 hR
      have ht0 : 0 < t := ht.1.lt_of_ne' fun h0 => by
        rw [h0, slantArc_zero] at e
        exact Δ.cell_notMem f _ hw (.inl ⟨_, e⟩)
      have hto := smul_mem_openUnitSquare cornerPoint_mem ⟨ht0, ht.2⟩
      obtain rfl : f' = f := Subtype.ext (by
        by_contra hne
        exact Δ.cell_disjoint _ _ hne _ hto _ hw e)
      rw [← Δ.cell_injOn _ hto hw e, hht]
    · have := support_sdiff_subset (G' := L.toGraphData) (isClosed_markedRays Δ _) hag.1 ⟨hws, hR⟩
      change _ ∈ (loopData G₀.toGraphData γ A).support at this
      rw [support_loopData] at this
      rcases this with h0 | ⟨t, -, h0⟩
      · linarith [hG₀ w (openUnitSquare_subset hw) h0, hwc.2]
      · rcases harc w (openUnitSquare_subset hw) ⟨_, ⟨_, ⟨Int.fract_nonneg _,
          (Int.fract_lt_one _).le⟩, rfl⟩, h0⟩ with h1 | h1
        · linarith [hwc.1, h1.2]
        · linarith [hwc.2]
  have hT : ∀ t ∈ Icc (0 : ℝ) 1, G'.edge l t = L.edge (Fin.last _) t := fun t ht => by
    rw [(hedge t ht).2]
    simp [L, hγ, hκ, shiftPath, add_comm]
  have hmiss : ∀ d, ∀ t ∈ Icc (0 : ℝ) 1,
      (apexPlaces M cornerPoint_mem).crossPath Δ d t ∈ G₀.support := fun d t ht => by
    rw [← hgerm d t ht]
    refine edge_mem_support _ _ ?_
    cases o.1 d
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
    · exact ht
  have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ d, ∀ c ∈ (cornerExits (M := M) p s g e d).toFinset,
      η / c.dir.im < c.len :=
    eventually_all.2 fun d => (Finset.eventually_all _).2 fun c hc =>
      nhdsWithin_le_nhds ((show Continuous fun η : ℝ => η / c.dir.im by fun_prop).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds (by
          simpa using (hfam.exit d c (List.mem_toFinset.1 hc)).pos)))
  have hW : ∀ d ∈ walk M b, M.face d = f := fun d hd => by
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 hd
    exact face_side f.1 j
  filter_upwards [hmark.eventually_hasLegs (G := L) hfam hag,
    IsRimFamily.eventually_hasLegs (G := L) hfam, hev, hsmall,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num), Ioo_mem_nhdsGT (show 0 < q / 8 by linarith)]
    with η hlegs hpts hin hlen hη hηq
  have hr0 : 0 < 1 - 2 * η := by linarith [hη.2]
  have htime : ∀ {d : D} {c}, c ∈ cornerExits (M := M) p s g e d →
      c.time - η / c.dir.im ∈ Icc (0 : ℝ) 1 := fun {d c} hc => by
    have h1 := hfam.exit d c hc
    exact ⟨by linarith [hlen d c (List.mem_toFinset.2 hc), h1.le_time],
      by linarith [h1.time_le, div_pos hη.1 h1.im_pos]⟩
  -- the strip between the loop and the vertex
  set c := (2 * c₁ + c₂) / 3 with hcdef
  set c' := (c₁ + 2 * c₂) / 3 with hcdef'
  set n : ℂ := ⟨1, 1⟩ with hn
  have hn' : ∀ z : ℂ, (conj n * z).re = z.re + z.im := fun z => by simp [hn]
  have hsh : ∀ z : ℂ, (shrink η z).re + (shrink η z).im =
      1 + (1 - 2 * η) * (z.re + z.im - 1) := fun z => by
    simp [AffineMap.homothety_apply, squareCentre]
    ring
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ, ∀ c, c = 1 + (1 - 2 * η) * (β c - 1) :=
    ⟨fun c => 1 + (c - 1) / (1 - 2 * η), fun c => by field_simp; ring⟩
  have hle : ∀ {z : ℂ} {c : ℝ}, (shrink η z).re + (shrink η z).im ≤ c ↔
      (conj n * z).re ≤ β c := fun {z c} =>
    (iff_of_eq (congrArg₂ (· ≤ ·) (hsh z) (hβ c))).trans (by
      rw [hn', add_le_add_iff_left, mul_le_mul_iff_right₀ hr0, sub_le_sub_iff_right])
  have hge' : ∀ {z : ℂ} {c : ℝ}, c ≤ (shrink η z).re + (shrink η z).im ↔
      β c ≤ (conj n * z).re := fun {z c} =>
    (iff_of_eq (congrArg₂ (· ≤ ·) (hβ c) (hsh z))).trans (by
      rw [hn', add_le_add_iff_left, mul_le_mul_iff_right₀ hr0, sub_le_sub_iff_right])
  have hshrink : ∀ z ∈ unitSquare, shrink η z ∈ openUnitSquare := fun z hz =>
    homothety_mem_openUnitSquare ⟨by linarith [hη.2], by linarith [hη.1]⟩ hz
  obtain ⟨hrim, HL⟩ := hlegs f
  have hcf : discColour Y f = y.1 := by simp [discColour, hy]
  rw [hcf, exitLegs_cornerExits_eq o X A p L.colour s g e η f hs hg he, hp'] at hrim HL
  simp only [cond_true, List.cons_append, List.nil_append] at hrim HL
  obtain ⟨q₀, hq₀, hq₀e⟩ := (smul_cornerPoint_mem_iff hη (by linarith : q ≤ 1)).2
    (by linarith [hηq.2])
  obtain ⟨v₀, hv₀, hv₀e⟩ := (smul_cornerPoint_mem_iff hη le_rfl).2 (by linarith [hη.2])
  have hseg : ∀ {x z : ℂ} {t₀ : ℝ}, shrink η x = t₀ • cornerPoint → t₀ ≤ 1 →
      (z ∈ segment ℝ x v₀ ↔ ∃ t ∈ Icc t₀ 1, shrink η z = t • cornerPoint) := by
    intro x z t₀ hx ht
    have hinj : Function.Injective (shrink η) := (AffineMap.linear_injective_iff _).1
      (LinearMap.equivOfDetNeZero _ (det_homothety_pos hr0).ne').injective
    have h1 : (fun t : ℝ => t • cornerPoint) '' Icc t₀ 1 =
        segment ℝ (t₀ • cornerPoint) ((1 : ℝ) • cornerPoint) := segment_eq_Icc ht ▸
      image_segment ℝ ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight cornerPoint).toAffineMap t₀ 1
    rw [← hinj.mem_set_image, image_segment, hx, hv₀e, ← h1]
    exact exists_congr fun t => and_congr_right fun _ => eq_comm
  have hU : ∀ {x : S}, x ∈ faceDisc Δ η f '' unitSquare →
      (∀ z ∈ openUnitSquare, Δ.cell f z = x → c' ≤ z.re + z.im) →
        x ∈ faceDisc Δ η f '' (unitSquare ∩ upperSide n (β c')) := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact ⟨w, ⟨hw, hge'.1 (h _ (hshrink w hw) rfl)⟩, rfl⟩
  have hD : ∀ {x : S}, x ∈ faceDisc Δ η f '' unitSquare →
      (∀ z ∈ openUnitSquare, Δ.cell f z = x → z.re + z.im ≤ c) →
        x ∈ faceDisc Δ η f '' (unitSquare ∩ lowerSide n (β c)) := by
    rintro _ ⟨w, hw, rfl⟩ h
    exact ⟨w, ⟨hw, hle.1 (h _ (hshrink w hw) rfl)⟩, rfl⟩
  refine isFaceValue_discCornerValue_cross hC G' ((isEmbeddedDisc_faceDisc Δ ⟨hη.1,
    by linarith [hη.2]⟩ f).mono (subset_univ _)) (q := q') (v := v) (e := e₀) (l := l) (e₀ := e')
    (e' := a₀.1) (q₀ := q₀) (v₀ := v₀) (n := n) (b₁ := β c) (b₂ := β c') ?_ ?_ ?_ ?_ ?_ ?_ ?_
    o base.1 p A X f y hp' hhq heq hcq a _ _ _ _ _ _ ?_ hends ?_ ?_ ?_ ?_ HL hrim
  · exact fun h => by simpa [n] using congrArg Complex.re h
  · by_contra hlt
    push Not at hlt
    have h1 := hβ c
    have h2 := hβ c'
    nlinarith
  · refine ⟨hq₀, hle.1 (by rw [hq₀e, hht]; linarith), ?_⟩
    exact hq'v.trans (hX₀'.symm.trans (congrArg (Δ.cell f) hq₀e.symm))
  · refine ⟨hv₀, hge'.1 (by rw [hv₀e, hht]; linarith), hv.trans ?_⟩
    rw [faceDisc, Function.comp_apply, hv₀e, one_smul]
  · rintro w ⟨z, hz, hzw⟩
    exact hone w ⟨_, hshrink z hz, hzw⟩
  · intro z hz hzc hzs
    have h1 := hge'.2 hzc.1
    have h2 := hle.2 hzc.2
    have h3 := hstrip _ (hshrink z hz) ⟨by linarith, by linarith⟩ hzs
    exact (hseg hq₀e (by linarith)).2 ⟨_, ⟨by linarith, by linarith⟩, h3⟩
  · intro z hz hzc
    obtain ⟨t, ht, hze⟩ := (hseg hq₀e (by linarith)).1 hz
    have h1 := hge'.2 hzc.1.le
    rw [hze, hht] at h1
    obtain ⟨T, hT, h2, h3⟩ := hfoll₀ t ⟨by linarith, ht.2⟩ fun s hs =>
      hray s ⟨by linarith [hs.1], hs.2⟩
    rw [← ha₀]
    refine ⟨T, hT, h2.trans (congrArg (Δ.cell f) hze.symm), h3.trans ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨w, hw, hwe⟩ := (smul_cornerPoint_mem_iff hη hs.2).2
      (by linarith [hs.1, ht.1, hηq.2])
    exact ⟨w, (hseg hze ht.2).2 ⟨s, hs, hwe⟩, congrArg (Δ.cell f) hwe⟩
  · rw [← ha₀]
    exact hhe
  · have key : ∀ (x : Option (Center C)) (_ : x = some y)
        (φ : discSource x ⟶ boundaryWord M o base.1 X f), HEq ψy φ →
          HEq (bendDisc x φ) (bendDisc (some y) ψy) := by
      rintro _ rfl φ ⟨⟩
      rfl
    exact hvc.trans (key _ hy _ hψ)
  · obtain ⟨d, hd⟩ : ∃ d, d = lastSide base f := ⟨_, rfl⟩
    have hdb : (M.rot⁻¹ * M.flip) d = b := hd ▸ next_lastSide f.1
    have hdf : M.face d = f := by
      rw [← hbf, ← hdb]
      exact ((M.face_eq_iff _ _).2 ⟨1, by simp⟩)
    obtain ⟨h1, h2⟩ := hin.start_subset d b hdb rfl hstart
    rw [hdf] at h1 h2
    have hcs : s b ∈ cornerExits (M := M) p s g e b := mem_cornerExits.2 (.inl ⟨rfl, rfl⟩)
    have hce : e d ∈ cornerExits (M := M) p s g e d := mem_cornerExits.2 (.inr (.inr
      ⟨(_root_.StringNet.vert_flip_eq_vert_next M d).trans (congrArg M.vert hdb), rfl⟩))
    have hlo : ∀ {x : S}, x ∈ faceDisc Δ η f '' unitSquare ∩ Δ.cell f '' (arc b '' Icc 0 1) →
        x ∈ faceDisc Δ η f '' (unitSquare ∩ lowerSide n (β c)) := by
      rintro _ ⟨hx, _, ⟨u, hu, rfl⟩, rfl⟩
      refine hD hx fun z hz e => ?_
      have hu' := Hc.mem_Ioo rfl hu (by rw [hbf, ← e]; exact Δ.cell_notMem f z hz)
      rw [Δ.cell_injOn _ hz (Hc.arc_mem b rfl u hu') e]
      linarith [hlow u hu]
    have hs0 := htime hcs
    have he0 := htime hce
    rw [← hd]
    refine List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2
      ⟨⟨_, hs0, ?_, ?_⟩, List.forall_mem_cons.2 ⟨⟨_, he0, ?_, ?_⟩, by simp⟩⟩⟩
    · have hE : ∀ t ∈ Icc (0 : ℝ) 1, G'.germ (e₀, false) t =
          Δ.cell f ((q * (1 - t)) • cornerPoint) := fun t ht => by
        have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self 1 ht.1⟩
        exact (hedge _ ht').1.trans (hleg _ ht').symm
      have h8 : 8 * η / q ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith [hη.1]) hq.le, (div_le_one hq).2 (by linarith [hηq.2])⟩
      refine ⟨1 - 8 * η / q, ⟨sub_nonneg.2 h8.2, sub_le_self 1 h8.1⟩, ?_, ?_⟩
      · rw [hE _ ⟨sub_nonneg.2 h8.2, sub_le_self 1 h8.1⟩, sub_sub_cancel, mul_div_cancel₀ _ hq.ne']
        exact congrArg (Δ.cell f) (shrink_rim_legTime hη).symm
      · rintro _ ⟨t, ht, rfl⟩
        have h3 : 8 * η ≤ q * (1 - t) := (div_le_iff₀' hq).1 (by linarith [ht.2])
        have h4 : q * (1 - t) ≤ q := mul_le_of_le_one_right hq.le (by linarith [ht.1])
        obtain ⟨w, hw, hwe⟩ := (smul_cornerPoint_mem_iff hη (by linarith)).2 h3
        refine ⟨w, ⟨hw, hle.1 (by rw [hwe, hht]; linarith)⟩, (congrArg (Δ.cell f) hwe).trans ?_⟩
        exact (hE t ⟨ht.1, by linarith [ht.2, h8.1]⟩).symm
    · rw [(hpts f).2.2 b hbf _ hcs, (hge b).1]
      exact hT _ ⟨sub_nonneg.2 hs0.2, sub_le_self 1 hs0.1⟩
    · rintro _ ⟨t, ht, rfl⟩
      refine hlo (h1 ⟨t, ht, ?_⟩)
      rw [(hge b).1]
      exact (hT _ ⟨sub_nonneg.2 (ht.2.trans hs0.2), sub_le_self 1 ht.1⟩).symm
    · rw [(hpts f).2.2 d hdf _ hce, (hge d).2.2]
      exact hT _ he0
    · rintro _ ⟨t, ht, rfl⟩
      refine hlo (h2 ⟨t, ht, ?_⟩)
      rw [(hge d).2.2]
      exact (hT _ ⟨ht.1, ht.2.trans he0.2⟩).symm
  · intro d hd
    have hc : g d ∈ cornerExits (M := M) p s g e d := mem_cornerExits.2 (.inr (.inl rfl))
    have hr := htime hc
    have hL : ∀ t ∈ Icc (0 : ℝ) 1, (apexPlaces M cornerPoint_mem).crossPath Δ d t =
        L.germ (g d).germ t := fun t ht => by
      rw [(hge d).2.1, ← hgerm d t ht]
      exact (congrFun (germ_castSucc G₀.toGraphData γ A (ve (M.edge d), o.1 d)) t).symm
    obtain ⟨T, hT, h1, h2⟩ := hfoll d hd _ hr fun t ht =>
      disjoint_left.1 hK (hmiss d t ⟨ht.1, ht.2.trans hr.2⟩)
    refine ⟨T, hT, h1.trans ((hL _ hr).trans ((hpts f).2.2 d (hW d hd) _ hc).symm), ?_⟩
    rintro x hx
    obtain ⟨t, ht, hte⟩ := h2 hx
    refine hU (?_ : x ∈ faceDisc Δ η f '' unitSquare) fun z hz e => ?_
    · rw [← hte, hL t ⟨ht.1, ht.2.trans hr.2⟩, ← hW d hd]
      exact hin.germ_subset d ⟨t, ht, rfl⟩
    · have := hG₀ z (openUnitSquare_subset hz) (by
        rw [e, ← hte]
        exact hmiss d t ⟨ht.1, ht.2.trans hr.2⟩)
      linarith
  · intro d hd hd'
    obtain ⟨hpx, hxb⟩ := Bool.and_eq_true_iff.1 hd'
    have hpx : M.vert ((M.rot⁻¹ * M.flip) d) = p :=
      @of_decide_eq_true _ (Classical.propDecidable _) hpx
    have hxb : (M.rot⁻¹ * M.flip) d ≠ b := of_decide_eq_true hxb
    have hfn : M.face ((M.rot⁻¹ * M.flip) d) = f :=
      ((M.face_eq_iff _ _).2 ⟨1, by simp⟩).symm.trans (hW d hd)
    obtain ⟨hlt, hsub⟩ := hin.arc_subset d _ rfl hpx (hother _ hpx hfn hxb)
    have hce : e d ∈ cornerExits (M := M) p s g e d :=
      mem_cornerExits.2 (.inr (.inr ⟨(_root_.StringNet.vert_flip_eq_vert_next M d).trans hpx, rfl⟩))
    have hcs : s ((M.rot⁻¹ * M.flip) d) ∈
        cornerExits (M := M) p s g e ((M.rot⁻¹ * M.flip) d) := mem_cornerExits.2 (.inl ⟨hpx, rfl⟩)
    have h0 := htime hcs
    have h1 := htime hce
    rw [(hge _).1, hW d hd] at hsub
    refine ⟨l, _, ⟨sub_nonneg.2 h0.2, sub_le_self 1 h0.1⟩, _, h1, hlt, ?_, ?_, ?_⟩
    · rw [hT _ ⟨sub_nonneg.2 h0.2, sub_le_self 1 h0.1⟩, (hpts f).2.2 _ hfn _ hcs, (hge _).1]
      rfl
    · rw [hT _ h1, (hpts f).2.2 d (hW d hd) _ hce, (hge _).2.2]
      rfl
    · rintro _ ⟨t, ht, rfl⟩
      rw [hT t ⟨by linarith [ht.1, h0.2], ht.2.trans h1.2⟩]
      obtain ⟨h2, _, ⟨u, hu, rfl⟩, h3⟩ := hsub ⟨t, ht, rfl⟩
      refine hU h2 fun z hz e => ?_
      have hu' := Hc.mem_Ioo hpx hu (by
        rw [hfn, h3]
        exact e ▸ Δ.cell_notMem f z hz)
      rw [Δ.cell_injOn _ hz (Hc.arc_mem _ hpx u hu') (e.trans h3.symm)]
      linarith [hhigh _ hpx hfn hxb u hu]

end BordismPresentation.StringNets
