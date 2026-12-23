/-
The balance of a side on the singular set.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SideBalance
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SideLabels

/-!
# A side in three triangles

At a side in three triangles the lifts at the two ends agree near the side when they are labelled
by the triangle into which they go there.  So the products differ by the exponentials of the
logarithms of the edge for the two signs, which are real at the side, and the balance vanishes.

## Main results

* `Canon.ShadowRow.IsSetting.eventually_sideBalance_eq_zero`: the balance vanishes.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E} {x₀ : E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {hS : IsSpineComplex (restrict K X)}
  {t₀ t r r' : Finset E} {κ κ' : Fin 3} {A A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v w : E}
  {P : SheetSpace hS t₀ → ℝ → Sym2 E} {p : Fin 3 → E} {U U' : Set (SheetSpace hS t₀)}
  {a b a' b' : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ} {mh ch : SheetSpace hS t₀}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A set of three points has a listing. -/
theorem exists_listing (hr : r.card = 3) :
    ∃ q : Fin 3 → E, Function.Injective q ∧ Finset.univ.image q = r := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 hr
  refine ⟨![x, y, z], fun i j => ?_, image_univ_triple x y z⟩
  fin_cases i <;> fin_cases j <;> simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]

variable (h : IsSetting oW X T K g)

include h

/-- **Labelled pushes at an end.**  With a sign the pairs over a part with lifts consist of two
continuous pushes, one off the graph of the sign and one off the other, and the product is that
of their side coordinates. -/
theorem IsSetting.eventually_labelled (hv : v ∈ X) (hA : IsSheetFrame X (g v) κ A)
    (hev : IsSideEnd oW X K g hS t₀ P t v κ A U a b) {σ : ℝ} (hσ : |σ| = 1)
    {M : Set (SheetSpace hS t₀)} (hM : M ⊆ closure U ∩ (sheetSurface hS t₀).space) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ α β : SheetSpace hS t₀ → E, ContinuousOn α M ∧ ContinuousOn β M ∧
      ∀ z ∈ M, P z s = s(α z, β z) ∧
        (α z ∈ starOpen K v ∩ W.space → β z ∈ starOpen K v ∩ W.space →
          sideCoord κ σ (cornerCoord A (g v) (α z)) ≠ 0 ∧
          sideCoord κ (-σ) (cornerCoord A (g v) (β z)) ≠ 0 ∧
          cornerProduct (frameCube (g v) A) κ U a b P s z =
            modelScale * sideCoord κ σ (cornerCoord A (g v) (α z)) *
              (modelScale * sideCoord κ (-σ) (cornerCoord A (g v) (β z)))) := by
  obtain ⟨ε, hl⟩ := hev.lift
  have hp := hev.chart.patch
  filter_upwards [Ioc_mem_nhdsGT hl.pos] with s hs
  have hc : ContinuousOn (fun z : SheetSpace hS t₀ => (z, s)) M :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hm : MapsTo (fun z : SheetSpace hS t₀ => (z, s))
      M ((closure U ∩ (sheetSurface hS t₀).space) ×ˢ Icc 0 ε) :=
    fun z hz => ⟨hM hz, hs.1.le, hs.2⟩
  have hα : ContinuousOn (fun z => frameCube (g v) A (a (z, s))) M :=
    hp.isPositive.1.continuousOn.comp (hl.continuousOn_fst.comp hc hm) fun z hz =>
      (hl.mem_cube (hM hz) ⟨hs.1.le, hs.2⟩).1
  have hβ : ContinuousOn (fun z => frameCube (g v) A (b (z, s))) M :=
    hp.isPositive.1.continuousOn.comp (hl.continuousOn_snd.comp hc hm) fun z hz =>
      (hl.mem_cube (hM hz) ⟨hs.1.le, hs.2⟩).2
  have hval : ∀ z ∈ M, P z s = s(frameCube (g v) A (a (z, s)), frameCube (g v) A (b (z, s))) ∧
      (frameCube (g v) A (a (z, s)) ∈ starOpen K v ∩ W.space →
        frameCube (g v) A (b (z, s)) ∈ starOpen K v ∩ W.space →
        sideCoord κ 1 (cornerCoord A (g v) (frameCube (g v) A (a (z, s)))) ≠ 0 ∧
        sideCoord κ (-1) (cornerCoord A (g v) (frameCube (g v) A (b (z, s)))) ≠ 0 ∧
        cornerProduct (frameCube (g v) A) κ U a b P s z =
          modelScale * sideCoord κ 1 (cornerCoord A (g v) (frameCube (g v) A (a (z, s)))) *
            (modelScale *
              sideCoord κ (-1) (cornerCoord A (g v) (frameCube (g v) A (b (z, s)))))) := by
    intro z hz
    refine ⟨hl.eq z (hM hz) s hs, fun ha hb => ?_⟩
    have e1 := (hl.sideValue_lift hp (hM hz) ⟨hs.1.le, hs.2⟩ 1).1
    have e2 := (hl.sideValue_lift hp (hM hz) ⟨hs.1.le, hs.2⟩ (-1)).2
    rw [h.sideValue_frameCube hv hA ha] at e1
    rw [h.sideValue_frameCube hv hA hb] at e2
    obtain ⟨n1, n2⟩ := hl.ne z (hM hz) s hs
    refine ⟨right_ne_zero_of_mul (e1 ▸ n1), right_ne_zero_of_mul (e2 ▸ n2), ?_⟩
    rw [cornerProduct, if_pos (hM hz).1, liftProduct, e1, e2]
  rcases (abs_eq zero_le_one).1 hσ with rfl | rfl
  · exact ⟨_, _, hα, hβ, hval⟩
  · refine ⟨_, _, hβ, hα, fun z hz => ⟨(hval z hz).1.trans Sym2.eq_swap, fun hb ha => ?_⟩⟩
    obtain ⟨n1, n2, e⟩ := (hval z hz).2 ha hb
    rw [neg_neg]
    exact ⟨n2, n1, e.trans (mul_comm _ _)⟩

variable [FiniteDimensional ℝ E]

/-- Opposite signs for the two triangles beside one of three at an edge. -/
theorem IsSetting.exists_signs_of_three (hA : IsCornerFrame X (g v) κ A p)
    (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p) (hw : w ∈ range p) (hvw : v ≠ w)
    (hr : r ∈ (restrict K X).faces) (hr3 : r.card = 3) (her : {v, w} ⊆ r)
    (hr' : r' ∈ (restrict K X).faces) (hr'3 : r'.card = 3) (her' : {v, w} ⊆ r')
    (hrt : r ≠ Finset.univ.image p) (hr't : r' ≠ Finset.univ.image p) (hrr' : r ≠ r') :
    ∃ σ : ℝ, |σ| = 1 ∧
      (∀ z ∈ openStarDiff K {v, w}, sideCoord κ σ (cornerCoord A (g v) z) = 0 ↔
        z ∈ openFace (Finset.univ.image p) ∪ openFace r) ∧
      (∀ z ∈ openFace r', 0 < (signedSide A (g v) κ σ z).re) ∧
      (∀ z ∈ openStarDiff K {v, w}, sideCoord κ (-σ) (cornerCoord A (g v) z) = 0 ↔
        z ∈ openFace (Finset.univ.image p) ∪ openFace r') ∧
      ∀ z ∈ openFace r, 0 < (signedSide A (g v) κ (-σ) z).re := by
  obtain ⟨σ, hσ, hz, hpos⟩ :=
    h.exists_sign_of_three hA hp hv hw hvw hr hr3 her hr' hr'3 her' hrt hr't hrr'
  obtain ⟨τ, hτ, hz', hpos'⟩ :=
    h.exists_sign_of_three hA hp hv hw hvw hr' hr'3 her' hr hr3 her hr't hrt hrr'.symm
  obtain ⟨z₀, hz₀⟩ := openFace_nonempty (K.nonempty_of_mem_faces hr'.1)
  have hne : τ ≠ σ := fun e => by
    have hmem : z₀ ∈ openStarDiff K {v, w} := ⟨r', hr'.1, Finset.ssubset_iff_subset_ne.2
      ⟨her', fun e' => by simp [← e', Finset.card_pair hvw] at hr'3⟩, hz₀⟩
    have := hpos z₀ hz₀
    simp [← e, (hz' z₀ hmem).2 (.inr hz₀)] at this
  obtain rfl : τ = -σ := by
    rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
      rcases (abs_eq zero_le_one).1 hτ with rfl | rfl <;> simp at hne ⊢
  exact ⟨σ, hσ, hz, hpos, hz', hpos'⟩

/-- **A side in three triangles.**  Its balance vanishes. -/
theorem IsSetting.eventually_sideBalance_eq_zero
    (hC : IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀))
    (hp : (restrict K X).IsOrderedFace p) (hpt : Finset.univ.image p ∈ sheet hS t₀)
    (hv : v ∈ range p) (hw : w ∈ range p) (hvw : v ≠ w)
    (h3 : (trianglesAt hS.finite {v, w}).card = 3) (hA : IsCornerFrame X (g v) κ A p)
    (hA' : IsCornerFrame X (g w) κ' A' p)
    (hev : IsSideEnd oW X K g hS t₀ P (Finset.univ.image p) v κ A U a b)
    (hew : IsSideEnd oW X K g hS t₀ P (Finset.univ.image p) w κ' A' U' a' b')
    {Lv Lw : E → ℂ} {ν : E → Circle} (hL : IsSideLogs K X g p ν v A w A' Lv Lw)
    {Ψ : ℝ → E → E} (hΨ : IsEdgeIsotopy K X (chartHalf g) v w Ψ)
    (hmh : mh ∈ openFace (({v, w} : Finset E).image (cornerLift hS t₀ (Finset.univ.image p))))
    (hch : ch ∈ openFace ((Finset.univ.image p).image (cornerLift hS t₀ (Finset.univ.image p))))
    (hmU : mh ∈ U) (hmU' : mh ∈ U')
    (hP : ∀ z ∈ segment ℝ ch mh, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      sideBalance K X g ν Ψ (Finset.univ.image p) v w
        (cornerProduct (frameCube (g v) A) κ U a b P s)
        (cornerProduct (frameCube (g w) A') κ' U' a' b' P s) Lv Lw (P ch s) mh ch = 0 := by
  set t := Finset.univ.image p
  set e : Finset E := {v, w}
  have hvX := mem_of_mem_range hp hv
  have hwX := mem_of_mem_range hp hw
  have hvt : v ∈ t := by simpa [t] using hv
  have hwt : w ∈ t := by simpa [t] using hw
  have ht3 : t.card = 3 := by simp [t, Finset.card_image_of_injective _ hp.1]
  have het : e ⊆ t := pair_subset_image hv hw
  have he2 : e.card = 2 := Finset.card_pair hvw
  have hef : e ∈ (restrict K X).faces :=
    (restrict K X).down_closed hp.2 het (Finset.insert_nonempty _ _)
  -- the other two triangles
  obtain ⟨r, r', hrr', hre⟩ := Finset.card_eq_two.1 (show
      ((trianglesAt hS.finite e).erase t).card = 2 by
    rw [Finset.card_erase_of_mem ((mem_trianglesAt _).2 ⟨⟨hp.2, ht3⟩, het⟩), h3])
  have hmem : ∀ s ∈ ({r, r'} : Finset (Finset E)),
      s ≠ t ∧ (s ∈ (restrict K X).faces ∧ s.card = 3) ∧ e ⊆ s := fun s hs => by
    rw [← hre, Finset.mem_erase, mem_trianglesAt] at hs
    exact hs
  obtain ⟨hrt, ⟨hr, hr3⟩, her⟩ := hmem r (by simp)
  obtain ⟨hr't, ⟨hr', hr'3⟩, her'⟩ := hmem r' (by simp)
  have honly : ∀ s ∈ (restrict K X).faces, s.card = 3 → e ⊆ s → s ≠ t → s = r ∨ s = r' :=
    fun s hs hs3 hes hne => by
      have : s ∈ (trianglesAt hS.finite e).erase t :=
        Finset.mem_erase.2 ⟨hne, (mem_trianglesAt _).2 ⟨⟨hs, hs3⟩, hes⟩⟩
      rw [hre] at this
      simpa using this
  -- the signs at both ends
  obtain ⟨σ, hσ, hz, hpos, hz', hpos'⟩ :=
    h.exists_signs_of_three hA hp hv hw hvw hr hr3 her hr' hr'3 her' hrt hr't hrr'
  obtain ⟨τ, hτ, hy, hqos, hy', hqos'⟩ := h.exists_signs_of_three hA' hp hw hv hvw.symm hr hr3
    (by rwa [Finset.pair_comm]) hr' hr'3 (by rwa [Finset.pair_comm]) hrt hr't hrr'
  rw [Finset.pair_comm w v] at hy hy'
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have hτ0 : τ ≠ 0 := fun e => by simp [e] at hτ
  have hσ' : |(-σ)| = 1 := by rwa [abs_neg]
  have hτ' : |(-τ)| = 1 := by rwa [abs_neg]
  -- the logarithms of the edge, real at the side
  obtain ⟨Λ₀, hΛ₀, hΛ₀e⟩ := h.exists_edgeLog hA hp hv hw hvw hz hσ hA' hy hτ hr.1 hr3.le
  obtain ⟨x₁, hx₁⟩ := openFace_nonempty (K.nonempty_of_mem_faces hr'.1)
  have hn₁ : ∀ x ∈ edgeDomain K e t r,
      signedSide A (g v) κ σ x ≠ 0 ∧ signedSide A' (g w) κ' τ x ≠ 0 := fun x hx =>
    ⟨signedSide_ne_zero hσ0 hz hx, signedSide_ne_zero hτ0 hy hx⟩
  obtain ⟨Λ₁, hΛ₁, hΛ₁e, hreal₁, hrot₁⟩ := h.exists_edgeLog_anchored hA.frame hA'.frame hef hvw
    hp.2 hr hΛ₀ hn₁ hΛ₀e hr' hr'3 her' hr't hrr'.symm ht3.le hr3.le hx₁ (hpos x₁ hx₁)
    (hqos x₁ hx₁)
  obtain ⟨Λ₀', hΛ₀', hΛ₀'e⟩ :=
    h.exists_edgeLog hA hp hv hw hvw hz' hσ' hA' hy' hτ' hr'.1 hr'3.le
  obtain ⟨x₂, hx₂⟩ := openFace_nonempty (K.nonempty_of_mem_faces hr.1)
  have hn₂ : ∀ x ∈ edgeDomain K e t r',
      signedSide A (g v) κ (-σ) x ≠ 0 ∧ signedSide A' (g w) κ' (-τ) x ≠ 0 := fun x hx =>
    ⟨signedSide_ne_zero (neg_ne_zero.2 hσ0) hz' hx, signedSide_ne_zero (neg_ne_zero.2 hτ0) hy' hx⟩
  obtain ⟨Λ₂, hΛ₂, hΛ₂e, hreal₂, hrot₂⟩ := h.exists_edgeLog_anchored hA.frame hA'.frame hef hvw
    hp.2 hr' hΛ₀' hn₂ hΛ₀'e hr hr3 her hrt hrr' ht3.le hr'3.le hx₂ (hpos' x₂ hx₂) (hqos' x₂ hx₂)
  -- the constants of the two signs agree
  obtain ⟨c₁, hturn₁, hcore₁⟩ :=
    h.exists_sideConst hp hv hw hvw hA hA' hσ hτ hr.1 hr3.le hz hy hΛ₁ hΛ₁e hL hΨ
  obtain ⟨c₂, hturn₂, hcore₂⟩ :=
    h.exists_sideConst hp hv hw hvw hA hA' hσ' hτ' hr'.1 hr'3.le hz' hy' hΛ₂ hΛ₂e hL hΨ
  have hvanish : ∀ {s : Finset E}, s ∈ (restrict K X).faces → s.card = 3 → e ⊆ s →
      ∃ Q, Q ∈ levelFibre K X e ∩ levelPiece K X s ∩
        (chartHalf g v true ∩ chartHalf g v false) := fun {s} hs hs3 hes => by
    obtain ⟨q, hq, hqs⟩ := exists_listing hs3
    have hord : (restrict K X).IsOrderedFace q := ⟨hq, hqs ▸ hs⟩
    obtain ⟨Q, hQ⟩ := h.exists_mem_planePair hord
      (show v ∈ range q by simpa [← hqs] using hes (Finset.mem_insert_self v _))
      (show w ∈ range q by simpa [← hqs] using hes (show w ∈ e by simp [e]))
    exact ⟨Q, hqs ▸ hQ⟩
  have hρ₁ : ∀ Q ∈ planePair K X (chartHalf g) v w t,
      edgeRotation A' (g w) κ' τ Ψ Λ₁ Q = 0 := fun Q hQ => by
    obtain ⟨Q', hQ'⟩ := hvanish hr' hr'3 her'
    rw [h.edgeRotation_eq hA.frame hA'.frame hef hvw hp.2 hr hσ0 hτ0 hΨ hΛ₁ hn₁ hΛ₁e
      ⟨hQ'.1.1, hQ'.2⟩ ⟨hQ.1.1, hQ.2⟩, hrot₁ Ψ hΨ Q' hQ']
  have hρ₂ : ∀ Q ∈ planePair K X (chartHalf g) v w t,
      edgeRotation A' (g w) κ' (-τ) Ψ Λ₂ Q = 0 := fun Q hQ => by
    obtain ⟨Q', hQ'⟩ := hvanish hr hr3 her
    rw [h.edgeRotation_eq hA.frame hA'.frame hef hvw hp.2 hr' (neg_ne_zero.2 hσ0)
      (neg_ne_zero.2 hτ0) hΨ hΛ₂ hn₂ hΛ₂e ⟨hQ'.1.1, hQ'.2⟩ ⟨hQ.1.1, hQ.2⟩, hrot₂ Ψ hΨ Q' hQ']
  have hturns := hturn₁ 0 hρ₁
  have hcc : c₁.im = c₂.im := by linarith [hturn₁ 0 hρ₁, hturn₂ 0 hρ₂]
  -- the point up to which the lifts at both ends exist
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 (hev.isOpen.inter hew.isOpen) mh ⟨hmU, hmU'⟩
  obtain ⟨θ, hθR, hθ⟩ := (((AffineMap.lineMap_continuous (p := mh) (q := ch)).tendsto' 0 mh
    (by simp)).eventually_mem (ball_mem_nhds mh hR) |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set z₁ := AffineMap.lineMap mh ch θ
  have hz₁t : z₁ ∈ openFace (t.image (cornerLift hS t₀ t)) := lineMap_mem_openFace
    (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image het))
      (openFace_subset_convexHull _ hmh)) hch hθ
  have hz₁S : z₁ ∈ segment ℝ mh ch := by
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ (Ioc_subset_Icc_self hθ)
  have hnearS : segment ℝ mh z₁ ⊆ segment ℝ mh ch :=
    (convex_segment mh ch).segment_subset (left_mem_segment ℝ mh ch) hz₁S
  have hfarS : segment ℝ z₁ ch ⊆ segment ℝ mh ch :=
    (convex_segment mh ch).segment_subset hz₁S (right_mem_segment ℝ mh ch)
  have hfart : segment ℝ z₁ ch ⊆ openFace (t.image (cornerLift hS t₀ t)) :=
    (convex_openFace _).segment_subset hz₁t hch
  have hstar : ∀ z ∈ segment ℝ mh ch,
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v) ∧
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t w) :=
    fun z hz => by
      rw [segment_symm] at hz
      exact ⟨mem_star_of_segment hpt het hmh hch hz (by simp [e]),
        mem_star_of_segment hpt het hmh hch hz (by simp [e])⟩
  have hP' : ∀ z ∈ segment ℝ mh ch, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z :=
    segment_symm ℝ ch mh ▸ hP
  have hball : segment ℝ mh z₁ ⊆ U ∩ U' :=
    ((convex_ball mh R).segment_subset (mem_ball_self hR) hθR).trans hRU
  have hseg : ∀ x y : SheetSpace hS t₀, IsCompact (segment ℝ x y) := fun x y => by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hrim : segment ℝ mh ch ∩ ((sheetSurface hS t₀).boundary 2).space ⊆ U ∩ U' := fun z hz => by
    rcases eq_or_mem_openFace_of_segment het hmh hch (segment_symm ℝ mh ch ▸ hz.1) with rfl | hm
    exacts [⟨hmU, hmU'⟩, absurd hz.2 (notMem_boundary_of_mem_openFace hpt hm)]
  have hmB : mh ∈ ((sheetSurface hS t₀).boundary 2).space :=
    (mem_boundary_iff_card_trianglesAt hpt het he2 hmh).2 h3
  -- the logarithm of the triangle
  obtain ⟨u, hu, κu, Au, hAu, -, hLve, hLwe⟩ := hL.base
  have hl₀ : ∀ x ∈ openStarDiff K t, LineField.planeCoord (cornerCoord A (g v) x) ∈ sheetCore κ →
      LineField.planeCoord (cornerCoord A' (g w) x) ∈ sheetCore κ' →
      cornerNormal A' (g w) x = cornerNormal A (g v) x * Complex.exp (Lw x - Lv x) := by
    intro x hx _ _
    rw [Complex.exp_sub, hLve x hx, hLwe x hx,
      div_div_div_cancel_right₀ (h.openStarDiff_spec hAu hp hu hx).2,
      mul_div_cancel₀ _ (h.openStarDiff_spec hA hp hv hx).2]
  obtain ⟨ε, hl⟩ := hev.lift
  obtain ⟨ε', hl'⟩ := hew.lift
  filter_upwards [h.eventually_segTurn_sub hC hvX hwX hA.frame hA'.frame hev hew
      (fun z hz => ⟨(hstar z (hfarS hz)).1, (hstar z (hfarS hz)).2,
        notMem_boundary_of_mem_openFace hpt (hfart hz)⟩)
      (fun z hz => hP' z (hfarS hz)) hp.2
      (fun z hz => ⟨t, hp.2.1, subset_rfl, sheetProj_mem_openFace hpt subset_rfl (hfart hz)⟩)
      (D := openStarDiff K t) (fun _ hy _ => hy)
      (Λ := fun x => Lw x - Lv x) (hL.continuousOn_snd.sub hL.continuousOn_fst) hl₀,
    h.eventually_pairs_star (hseg mh ch) (fun z hz => (hstar z hz).1.1) hP'
      (fun z hz => exists_openFace_of_segment hpt het hmh hch (segment_symm ℝ mh ch ▸ hz)),
    eventually_cornerProduct hev.chart hC hl (hseg mh ch) (fun z hz => (hstar z hz).1) hP'
      hev.isOpen fun z hz => (hrim hz).1,
    eventually_cornerProduct hew.chart hC hl' (hseg mh ch) (fun z hz => (hstar z hz).2) hP'
      hew.isOpen fun z hz => (hrim hz).2,
    eventually_not_isDiag (hseg mh z₁) (fun z hz => (hstar z (hnearS hz)).1.1)
      (fun z hz => hP' z (hnearS hz)),
    h.eventually_labelled hvX hA.frame hev hσ (M := segment ℝ mh z₁)
      (fun z hz => ⟨subset_closure (hball hz).1, (hstar z (hnearS hz)).1.1⟩),
    h.eventually_labelled hwX hA'.frame hew hτ (M := segment ℝ mh z₁)
      (fun z hz => ⟨subset_closure (hball hz).2, (hstar z (hnearS hz)).2.1⟩)]
    with s ⟨hfar, hfarTurn⟩ hnear ⟨hcv, hnv, _⟩ ⟨hcw, hnw, _⟩ hdiag ⟨α, β, hαc, hβc, hv'⟩
      ⟨α', β', hα'c, hβ'c, hw'⟩
  have hopen : ∀ z ∈ segment ℝ mh z₁, ∀ y ∈ P z s,
      y ∈ starOpen K v ∩ W.space ∧ y ∈ starOpen K w ∩ W.space := fun z hz y hy => by
    obtain ⟨⟨s', hs', hes', hys'⟩, hyW, -⟩ := hnear z (hnearS hz) y hy
    exact ⟨⟨openFace_subset_starOpen hs' (hes' (Finset.mem_insert_self v _)) hys', hyW⟩,
      openFace_subset_starOpen hs' (hes' (show w ∈ e by simp [e])) hys', hyW⟩
  have hav : ∀ z ∈ segment ℝ mh z₁, α z ∈ P z s ∧ β z ∈ P z s := fun z hz =>
    ⟨(hv' z hz).1 ▸ Sym2.mem_mk_left _ _, (hv' z hz).1 ▸ Sym2.mem_mk_right _ _⟩
  have haw : ∀ z ∈ segment ℝ mh z₁, α' z ∈ P z s ∧ β' z ∈ P z s := fun z hz =>
    ⟨(hw' z hz).1 ▸ Sym2.mem_mk_left _ _, (hw' z hz).1 ▸ Sym2.mem_mk_right _ _⟩
  have hsv := fun z hz => (hv' z hz).2 (hopen z hz _ (hav z hz).1).1 (hopen z hz _ (hav z hz).2).1
  have hsw := fun z hz => (hw' z hz).2 (hopen z hz _ (haw z hz).1).2 (hopen z hz _ (haw z hz).2).2
  -- where a push off a graph lies
  have hwhere : ∀ {u : E} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {σ : ℝ} {r₁ : Finset E},
      IsCornerFrame X (g u) κ A p →
      (∀ x ∈ openStarDiff K e, sideCoord κ σ (cornerCoord A (g u) x) = 0 ↔
        x ∈ openFace t ∪ openFace r₁) →
      ∀ z ∈ segment ℝ mh z₁, ∀ y ∈ P z s, sideCoord κ σ (cornerCoord A (g u) y) ≠ 0 →
        y ∈ edgeDomain K e t r₁ ∧ (y ∈ X → ∃ s₁ ∈ (restrict K X).faces, s₁.card = 3 ∧ e ⊆ s₁ ∧
          s₁ ≠ t ∧ s₁ ≠ r₁ ∧ y ∈ openFace s₁) := by
    intro u κ A σ r₁ hAu' hzu z hz y hy hne
    obtain ⟨⟨s', hs', hes', hys'⟩, -, -⟩ := hnear z (hnearS hz) y hy
    have hss : e ⊂ s' := Finset.ssubset_iff_subset_ne.2 ⟨hes', fun e' => hne
      (hAu'.sideCoord_eq_zero (convexHull_mono (Finset.coe_subset.2 het)
        (e'.symm ▸ openFace_subset_convexHull s' hys')))⟩
    have hys : y ∈ openStarDiff K e := ⟨s', hs', hss, hys'⟩
    refine ⟨⟨hys, fun hm => hne ((hzu y hys).2 hm)⟩, fun hyX => ?_⟩
    have hsr : s' ∈ (restrict K X).faces :=
      ⟨hs', coe_subset_of_mem_openFace h.fullSet_eq hs' hys' hyX⟩
    refine ⟨s', hsr, le_antisymm (h.card_le s' hsr) ?_, hes', ?_, ?_, hys'⟩
    · have := Finset.card_lt_card hss
      omega
    · rintro rfl
      exact hne ((hzu y hys).2 (.inl hys'))
    · rintro rfl
      exact hne ((hzu y hys).2 (.inr hys'))
  have hmh₁ : mh ∈ segment ℝ mh z₁ := left_mem_segment ℝ mh z₁
  have hz₁₁ : z₁ ∈ segment ℝ mh z₁ := right_mem_segment ℝ mh z₁
  have hXm : ∀ y ∈ P mh s, y ∈ X := fun y hy =>
    (hnear mh (left_mem_segment ℝ mh ch) y hy).2.2.2 hmB
  have hside : ∀ {u : E} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {σ : ℝ} {r₁ r₂ : Finset E},
      IsCornerFrame X (g u) κ A p →
      (∀ x ∈ openStarDiff K e, sideCoord κ σ (cornerCoord A (g u) x) = 0 ↔
        x ∈ openFace t ∪ openFace r₁) →
      (∀ s₁, (s₁ = r ∨ s₁ = r') → s₁ ≠ r₁ → s₁ = r₂) →
      ∀ y ∈ P mh s, sideCoord κ σ (cornerCoord A (g u) y) ≠ 0 → y ∈ openFace r₂ := by
    intro u κ A σ r₁ r₂ hAu' hzu h12 y hy hne
    obtain ⟨s₁, hs₁, hs₁3, hes₁, hs₁t, hs₁r, hys₁⟩ :=
      (hwhere hAu' hzu mh hmh₁ y hy hne).2 (hXm y hy)
    exact h12 s₁ (honly s₁ hs₁ hs₁3 hes₁ hs₁t) hs₁r ▸ hys₁
  have to_r' : ∀ s₁, (s₁ = r ∨ s₁ = r') → s₁ ≠ r → s₁ = r' := fun _ h₁ h₂ => h₁.resolve_left h₂
  have to_r : ∀ s₁, (s₁ = r ∨ s₁ = r') → s₁ ≠ r' → s₁ = r := fun _ h₁ h₂ => h₁.resolve_right h₂
  have hαm := hside hA hz to_r' _ (hav mh hmh₁).1 (hsv mh hmh₁).1
  have hβm := hside hA hz' to_r _ (hav mh hmh₁).2 (hsv mh hmh₁).2.1
  have hα'm := hside hA' hy to_r' _ (haw mh hmh₁).1 (hsw mh hmh₁).1
  -- both ends label alike
  have hsame : ∀ z ∈ segment ℝ mh z₁, α' z = α z ∧ β' z = β z := by
    refine (eq_or_swap (convex_segment mh z₁).isPreconnected hαc hβc hα'c
      (fun z hz => (hw' z hz).1.symm.trans (hv' z hz).1)
      (fun z hz e' => hdiag z hz ((hv' z hz).1 ▸ Sym2.mk_isDiag_iff.2 e'))).resolve_right
        fun hswap => hrr' ?_
    exact face_eq_of_mem_openFace hr.1 hr'.1 hβm ((hswap mh hmh₁).1 ▸ hα'm)
  have hD₁ : ∀ z ∈ segment ℝ mh z₁, α z ∈ edgeDomain K e t r := fun z hzm =>
    (hwhere hA hz z hzm _ (hav z hzm).1 (hsv z hzm).1).1
  have hD₂ : ∀ z ∈ segment ℝ mh z₁, β z ∈ edgeDomain K e t r' := fun z hzm =>
    (hwhere hA hz' z hzm _ (hav z hzm).2 (hsv z hzm).2.1).1
  -- the turning near the side
  have hnearTurn := Complex.segTurn_mul_exp (F := cornerProduct (frameCube (g v) A) κ U a b P s)
    (G := cornerProduct (frameCube (g w) A') κ' U' a' b' P s)
    (l := fun z => Λ₁ (α z) + Λ₂ (β z)) (hcv.mono hnearS) (fun z hz => hnv z (hnearS hz))
    ((hΛ₁.comp hαc hD₁).add (hΛ₂.comp hβc hD₂)) fun z hz => by
      obtain ⟨n1, n2, e1⟩ := hsv z hz
      obtain ⟨-, -, e2⟩ := hsw z hz
      rw [(hsame z hz).1, (hsame z hz).2] at e2
      rw [e1, e2, Complex.exp_add, hΛ₁e _ (hD₁ z hz), hΛ₂e _ (hD₂ z hz)]
      simp only [signedSide]
      rcases (abs_eq zero_le_one).1 hσ with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 hτ with rfl | rfl <;>
        simp only [Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_neg, neg_one_mul] at n1 n2 ⊢ <;>
        field_simp
  -- at the side the logarithms are real
  have h3rd : ∀ {u : E}, u ∈ e → u ∈ X → ∀ {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ},
      IsSheetFrame X (g u) κ A → ∀ y ∈ P mh s, y ∈ openStarDiff K e →
        cornerCoord A (g u) y 3 = 0 :=
    fun {u} hue hu' {_ _} hAu' y hy hys => h.cornerCoord_last_of_mem hu' hAu'
      (h.openStarDiff_subset_image hu' hue hys) (hXm y hy)
  have him₁ : (Λ₁ (α mh)).im = 0 := hreal₁ _ (.inr hαm)
    (h3rd (by simp [e]) hvX hA.frame _ (hav mh hmh₁).1 (hD₁ mh hmh₁).1)
    (h3rd (by simp [e]) hwX hA'.frame _ (hav mh hmh₁).1 (hD₁ mh hmh₁).1)
  have him₂ : (Λ₂ (β mh)).im = 0 := hreal₂ _ (.inr hβm)
    (h3rd (by simp [e]) hvX hA.frame _ (hav mh hmh₁).2 (hD₂ mh hmh₁).1)
    (h3rd (by simp [e]) hwX hA'.frame _ (hav mh hmh₁).2 (hD₂ mh hmh₁).1)
  -- the two logarithms where both descriptions hold
  have hz₁₂ : z₁ ∈ segment ℝ z₁ ch := left_mem_segment ℝ z₁ ch
  obtain ⟨hα1, hα2, hα3⟩ := hfar z₁ hz₁₂ _ (hav z₁ hz₁₁).1
  obtain ⟨hβ1, hβ2, hβ3⟩ := hfar z₁ hz₁₂ _ (hav z₁ hz₁₁).2
  have eα := congrArg Complex.im (hcore₁ _ hα1 hα2 hα3)
  have eβ := congrArg Complex.im (hcore₂ _ hβ1 hβ2 hβ3)
  simp only [Complex.sub_im, Complex.add_im] at eα eβ
  rw [pairIm_sub, pairIm_sub, (hv' z₁ hz₁₁).1, pairIm_mk, pairIm_mk] at hfarTurn
  simp only [Complex.add_im, him₁, him₂, add_zero, sub_zero] at hnearTurn
  have hsplit := Complex.segTurn_add (convex_segment mh ch) hcv hnv
    (left_mem_segment ℝ mh ch) hz₁S (right_mem_segment ℝ mh ch)
  have hsplit' := Complex.segTurn_add (convex_segment mh ch) hcw hnw
    (left_mem_segment ℝ mh ch) hz₁S (right_mem_segment ℝ mh ch)
  have hsym := Complex.segTurn_symm hcw hnw
  simp only [sideBalance]
  linarith

end Canon.ShadowRow

end
