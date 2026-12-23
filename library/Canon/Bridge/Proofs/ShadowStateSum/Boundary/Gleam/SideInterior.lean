/-
The balance of a side inside a region.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SideBalance

/-!
# A side in two triangles

At a side in two triangles, both in the sheet of the frames at its ends, the logarithm of the
edge carries the products up to the middle of the side.  So the balance only depends on the pair
there and the rotation of the edge, which the two triangles share.

## Main results

* `Canon.ShadowRow.IsSetting.eventually_sideBalance_core`: the balance of one triangle.
* `Canon.ShadowRow.IsSetting.eventually_sideBalance_eq`: the two triangles have one balance.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E} {x₀ : E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {hS : IsSpineComplex (restrict K X)}
  {t₀ r : Finset E} {κ κ' : Fin 3} {A A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v w : E}
  {P : SheetSpace hS t₀ → ℝ → Sym2 E} {p : Fin 3 → E} {U U' : Set (SheetSpace hS t₀)}
  {a b a' b' : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ} {mh ch : SheetSpace hS t₀}
  (h : IsSetting oW X T K g)
  (hC : IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀))

include h hC

/-- The balance of a triangle at a side in two triangles. -/
theorem IsSetting.eventually_sideBalance_core (hp : (restrict K X).IsOrderedFace p)
    (hpt : Finset.univ.image p ∈ sheet hS t₀) (hv : v ∈ range p) (hw : w ∈ range p) (hvw : v ≠ w)
    (h2 : (trianglesAt hS.finite {v, w}).card = 2) (hA : IsCornerFrame X (g v) κ A p)
    (hA' : IsCornerFrame X (g w) κ' A' p)
    (hev : IsSideEnd oW X K g hS t₀ P (Finset.univ.image p) v κ A U a b)
    (hew : IsSideEnd oW X K g hS t₀ P (Finset.univ.image p) w κ' A' U' a' b')
    (hr : r ∈ (restrict K X).faces) (hr3 : r.card ≤ 3)
    (hzero : ∀ z ∈ openStarDiff K {v, w}, sideCoord κ 1 (cornerCoord A (g v) z) = 0 ↔
      z ∈ openFace (Finset.univ.image p) ∪ openFace r)
    (hzero' : ∀ z ∈ openStarDiff K {v, w}, sideCoord κ' 1 (cornerCoord A' (g w) z) = 0 ↔
      z ∈ openFace (Finset.univ.image p) ∪ openFace r)
    {Λ Lv Lw : E → ℂ} (hΛ : ContinuousOn Λ (edgeDomain K {v, w} (Finset.univ.image p) r))
    (hΛe : ∀ z ∈ edgeDomain K {v, w} (Finset.univ.image p) r,
      Complex.exp (Λ z) = signedSide A' (g w) κ' 1 z / signedSide A (g v) κ 1 z)
    {ν : E → Circle} (hL : IsSideLogs K X g p ν v A w A' Lv Lw) {Ψ : ℝ → E → E}
    (hΨ : IsEdgeIsotopy K X (chartHalf g) v w Ψ) {ρ : ℝ}
    (hρ : ∀ Q ∈ planePair K X (chartHalf g) v w (Finset.univ.image p),
      edgeRotation A' (g w) κ' 1 Ψ Λ Q = ρ)
    (hmh : mh ∈ openFace (({v, w} : Finset E).image (cornerLift hS t₀ (Finset.univ.image p))))
    (hch : ch ∈ openFace ((Finset.univ.image p).image (cornerLift hS t₀ (Finset.univ.image p))))
    (hP : ∀ z ∈ segment ℝ ch mh, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      sideBalance K X g ν Ψ (Finset.univ.image p) v w
          (cornerProduct (frameCube (g v) A) κ U a b P s)
          (cornerProduct (frameCube (g w) A') κ' U' a' b' P s) Lv Lw (P ch s) mh ch =
        pairIm Λ (P mh s) - 2 * ρ := by
  set t := Finset.univ.image p
  have hvX := mem_of_mem_range hp hv
  have hwX := mem_of_mem_range hp hw
  have het : ({v, w} : Finset E) ⊆ t := pair_subset_image hv hw
  have hef : ({v, w} : Finset E) ∈ (restrict K X).faces :=
    (restrict K X).down_closed hp.2 het (Finset.insert_nonempty _ _)
  obtain ⟨c, hturns, hcore⟩ := h.exists_sideConst hp hv hw hvw hA hA' abs_one abs_one hr.1 hr3
    hzero hzero' hΛ hΛe hL hΨ
  have hseg : ∀ z ∈ segment ℝ mh ch,
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v) ∧
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t w) ∧
      z ∉ ((sheetSurface hS t₀).boundary 2).space := fun z hz => by
    rw [segment_symm] at hz
    refine ⟨mem_star_of_segment hpt het hmh hch hz (by simp),
      mem_star_of_segment hpt het hmh hch hz (by simp), ?_⟩
    rcases eq_or_mem_openFace_of_segment het hmh hch hz with rfl | hm
    · rw [mem_boundary_iff_card_trianglesAt hpt het (Finset.card_pair hvw) hmh, h2]
      decide
    · exact notMem_boundary_of_mem_openFace hpt hm
  have hP' : ∀ z ∈ segment ℝ mh ch, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z :=
    segment_symm ℝ ch mh ▸ hP
  have hrs : ∀ z ∈ segment ℝ mh ch, ∃ s ∈ K.faces, ({v, w} : Finset E) ⊆ s ∧
      sheetProj hS t₀ z ∈ openFace s := fun z hz => by
    rw [segment_symm] at hz
    exact exists_openFace_of_segment hpt het hmh hch hz
  have hD : ∀ y ∈ openStarDiff K {v, w}, y ∉ X → y ∈ edgeDomain K {v, w} t r := fun y hy hyX =>
    ⟨hy, fun hm => hm.elim (notMem_openFace_of_notMem h.fullSet_eq hp.2 hyX)
      (notMem_openFace_of_notMem h.fullSet_eq hr hyX)⟩
  have hΛn : ∀ y ∈ edgeDomain K {v, w} t r,
      LineField.planeCoord (cornerCoord A (g v) y) ∈ sheetCore κ →
      LineField.planeCoord (cornerCoord A' (g w) y) ∈ sheetCore κ' →
        cornerNormal A' (g w) y = cornerNormal A (g v) y * Complex.exp (Λ y) := by
    intro y hy h1 h1'
    have hn : signedSide A (g v) κ 1 y ≠ 0 := signedSide_ne_zero one_ne_zero hzero hy
    rw [hΛe y hy]
    simp only [signedSide, Complex.ofReal_one, one_mul, sideCoord_eq_normalCoord h1,
      sideCoord_eq_normalCoord h1'] at hn ⊢
    exact (mul_div_cancel₀ _ hn).symm
  have hcont : IsCompact (segment ℝ mh ch) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hchC : ({ch} : Set (SheetSpace hS t₀)) ⊆ (sheetSurface hS t₀).space :=
    singleton_subset_iff.2 (hseg ch (right_mem_segment ℝ mh ch)).1.1
  obtain ⟨ε, hl⟩ := hev.lift
  obtain ⟨ε', hl'⟩ := hew.lift
  filter_upwards [h.eventually_segTurn_sub hC hvX hwX hA.frame hA'.frame hev hew hseg hP' hef hrs
      hD hΛ hΛn,
    h.eventually_pairs_star (r := t) isCompact_singleton hchC
      (fun z hz => hP z ((mem_singleton_iff.1 hz) ▸ left_mem_segment ℝ ch mh))
      (fun z hz => ⟨t, hp.2.1, subset_rfl, (mem_singleton_iff.1 hz) ▸
        sheetProj_mem_openFace hpt subset_rfl hch⟩),
    eventually_cornerProduct hev.chart hC hl hcont (fun z hz => (hseg z hz).1) hP' hev.isOpen
      fun z hz => absurd hz.2 (hseg z hz.1).2.2,
    eventually_cornerProduct hew.chart hC hl' hcont (fun z hz => (hseg z hz).2.1) hP' hew.isOpen
      fun z hz => absurd hz.2 (hseg z hz.1).2.2]
    with s ⟨hmem, hturn⟩ hstar ⟨hcv, hnv, _⟩ ⟨hcw, hnw, _⟩
  have hpair : pairIm Lw (P ch s) - pairIm Lv (P ch s) = pairIm Λ (P ch s) + 2 * c.im := by
    have hy : ∀ y ∈ P ch s, (Lw y).im - (Lv y).im = (Λ y).im + c.im := fun y hy => by
      obtain ⟨h0, -, hX⟩ := hstar ch rfl y hy
      obtain ⟨-, h1, h1'⟩ := hmem ch (right_mem_segment ℝ mh ch) y hy
      simpa using congrArg Complex.im (hcore y (mem_openStarDiff_of_notMem h.fullSet_eq hp.2 h0
        fun hyX => notMem_boundary_of_mem_openFace hpt hch (hX.1 hyX)) h1 h1')
    induction hπ : P ch s using Sym2.ind with
    | _ y y' =>
      simp only [pairIm_mk]
      linarith [hy y (hπ ▸ Sym2.mem_mk_left _ _), hy y' (hπ ▸ Sym2.mem_mk_right _ _)]
  have hsym := Complex.segTurn_symm hcw hnw
  have := hturns ρ hρ
  simp only [sideBalance]
  linarith

/-- **A side in two triangles.**  The two have the same balance. -/
theorem IsSetting.eventually_sideBalance_eq {q : Fin 3 → E}
    (hp : (restrict K X).IsOrderedFace p) (hq : (restrict K X).IsOrderedFace q)
    (hpt : Finset.univ.image p ∈ sheet hS t₀)
    (hpq : Finset.univ.image p ≠ Finset.univ.image q) (hv : v ∈ range p) (hw : w ∈ range p)
    (hvq : v ∈ range q) (hwq : w ∈ range q) (hvw : v ≠ w)
    (h2 : (trianglesAt hS.finite {v, w}).card = 2) (hA : IsCornerFrame X (g v) κ A p)
    (hA' : IsCornerFrame X (g w) κ' A' p) (hB : IsCornerFrame X (g v) κ A q)
    (hB' : IsCornerFrame X (g w) κ' A' q)
    (hev : IsSideEnd oW X K g hS t₀ P (Finset.univ.image p) v κ A U a b)
    (hew : IsSideEnd oW X K g hS t₀ P (Finset.univ.image p) w κ' A' U' a' b')
    {Lv Lw Mv Mw : E → ℂ} {ν μ : E → Circle} (hL : IsSideLogs K X g p ν v A w A' Lv Lw)
    (hM : IsSideLogs K X g q μ v A w A' Mv Mw) {Ψ : ℝ → E → E}
    (hΨ : IsEdgeIsotopy K X (chartHalf g) v w Ψ) {ch' : SheetSpace hS t₀}
    (hmh : mh ∈ openFace (({v, w} : Finset E).image (cornerLift hS t₀ (Finset.univ.image p))))
    (hch : ch ∈ openFace ((Finset.univ.image p).image (cornerLift hS t₀ (Finset.univ.image p))))
    (hch' : ch' ∈ openFace ((Finset.univ.image q).image (cornerLift hS t₀ (Finset.univ.image q))))
    (hP : ∀ z ∈ segment ℝ ch mh, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z)
    (hP' : ∀ z ∈ segment ℝ ch' mh, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      sideBalance K X g ν Ψ (Finset.univ.image p) v w
          (cornerProduct (frameCube (g v) A) κ U a b P s)
          (cornerProduct (frameCube (g w) A') κ' U' a' b' P s) Lv Lw (P ch s) mh ch =
        sideBalance K X g μ Ψ (Finset.univ.image q) v w
          (cornerProduct (frameCube (g v) A) κ U a b P s)
          (cornerProduct (frameCube (g w) A') κ' U' a' b' P s) Mv Mw (P ch' s) mh ch' := by
  set t := Finset.univ.image p
  set y := Finset.univ.image q
  have hvX := mem_of_mem_range hp hv
  have hwX := mem_of_mem_range hp hw
  have ht3 : t.card = 3 := by simp [t, Finset.card_image_of_injective _ hp.1]
  have hy3 : y.card = 3 := by simp [y, Finset.card_image_of_injective _ hq.1]
  have het : ({v, w} : Finset E) ⊆ t := pair_subset_image hv hw
  have hey : ({v, w} : Finset E) ⊆ y := pair_subset_image hvq hwq
  have hef : ({v, w} : Finset E) ∈ (restrict K X).faces :=
    (restrict K X).down_closed hp.2 het (Finset.insert_nonempty _ _)
  have htd : t ∈ trianglesAt hS.finite {v, w} := (mem_trianglesAt _).2 ⟨⟨hp.2, ht3⟩, het⟩
  have hyd : y ∈ trianglesAt hS.finite {v, w} := (mem_trianglesAt _).2 ⟨⟨hq.2, hy3⟩, hey⟩
  have honly : ∀ s ∈ (restrict K X).faces, s.card = 3 → ({v, w} : Finset E) ⊆ s →
      s = t ∨ s = y := fun s hs hs3 hes => by
    have e : ({t, y} : Finset (Finset E)) = trianglesAt hS.finite {v, w} :=
      Finset.eq_of_subset_of_card_le
        (Finset.insert_subset htd (Finset.singleton_subset_iff.2 hyd))
        (by rw [h2, Finset.card_pair hpq])
    have := e.symm ▸ (mem_trianglesAt _).2 ⟨⟨hs, hs3⟩, hes⟩
    simpa using this
  have hzero : ∀ {z : E} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}, z ∈ ({v, w} : Finset E) →
      z ∈ X → IsCornerFrame X (g z) κ A p → IsCornerFrame X (g z) κ A q →
      ∀ x ∈ openStarDiff K {v, w},
        sideCoord κ 1 (cornerCoord A (g z) x) = 0 ↔ x ∈ openFace t ∪ openFace y :=
    fun {z} _ _ hze hz h1 h1' => h.sideCoord_eq_zero_iff_of_two h1.frame hze hz abs_one
      (Finset.card_pair hvw) honly fun s hs x hx => by
        rcases hs with rfl | rfl
        exacts [h1.inSheet x (by simpa [t] using hx), h1'.inSheet x (by simpa [y] using hx)]
  have hz₁ := hzero (by simp) hvX hA hB
  have hz₂ := hzero (by simp) hwX hA' hB'
  obtain ⟨Λ, hΛ, hΛe⟩ := h.exists_edgeLog hA hp hv hw hvw hz₁ abs_one hA' hz₂ abs_one hq.2.1
    hy3.le
  obtain ⟨Q₀, hQ₀⟩ := h.exists_mem_planePair hp hv hw
  have hrot : ∀ Q ∈ levelFibre K X {v, w} ∩ (chartHalf g v true ∩ chartHalf g v false),
      edgeRotation A' (g w) κ' 1 Ψ Λ Q = edgeRotation A' (g w) κ' 1 Ψ Λ Q₀ := fun Q hQ =>
    h.edgeRotation_eq hA.frame hA'.frame hef hvw hp.2 hq.2 one_ne_zero one_ne_zero hΨ hΛ
      (fun x hx => ⟨signedSide_ne_zero one_ne_zero hz₁ hx,
        signedSide_ne_zero one_ne_zero hz₂ hx⟩) hΛe ⟨hQ₀.1.1, hQ₀.2⟩ hQ
  -- the second triangle has the same copy of the side
  have hlift : ∀ x ∈ ({v, w} : Finset E), cornerLift hS t₀ y x = cornerLift hS t₀ t x :=
    fun x hx => lift_eq_of_arcLinked hq.2 hy3 hp.2 ht3 (hey (by simp)) (het (by simp))
      (arcLinked_of_card_two hS hyd htd hvw.symm h2) (hey hx) (het hx)
  have hyt : y ∈ sheet hS t₀ :=
    mem_sheet_of_linked hpt (.single ⟨_, hef, Finset.card_pair hvw, h2, htd, hyd⟩) hq.2 hy3
  have hsymm : edgeDomain K {v, w} y t = edgeDomain K {v, w} t y := by
    simp only [edgeDomain, union_comm (openFace y)]
  filter_upwards [h.eventually_sideBalance_core hC hp hpt hv hw hvw h2 hA hA' hev hew hq.2
      hy3.le hz₁ hz₂ hΛ hΛe hL hΨ (fun Q hQ => hrot Q ⟨hQ.1.1, hQ.2⟩) hmh hch hP,
    h.eventually_sideBalance_core hC hq hyt hvq hwq hvw h2 hB hB'
      (hev.congr (hlift v (by simp))) (hew.congr (hlift w (by simp))) hp.2 ht3.le
      (fun x hx => (hz₁ x hx).trans (by rw [union_comm]))
      (fun x hx => (hz₂ x hx).trans (by rw [union_comm]))
      (by rwa [hsymm]) (by rwa [hsymm]) hM hΨ (fun Q hQ => hrot Q ⟨hQ.1.1, hQ.2⟩)
      (by rwa [Finset.image_congr hlift]) hch' hP'] with s hs hs'
  rw [hs, hs']

end Canon.ShadowRow

end
