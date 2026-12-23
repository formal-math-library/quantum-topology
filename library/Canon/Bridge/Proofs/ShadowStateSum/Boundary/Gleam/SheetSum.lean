/-
The turns along the sides of a region cut open.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CellTurning
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerSystem
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.EdgeTurns
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SideInterior
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SideSingular

/-!
# The turns along the sides of a sheet

The balances of the sides of the triangles of a sheet cancel: those of a singular side vanish and
those of an inner side are opposite in its two triangles.  Their total is `4 π` times the indices,
collected cell by cell, less `2 π` times the turns along the sides.

## Main results

* `Canon.ShadowRow.IsSetting.sum_edgeTurns_eq_sum_exponents`: turns along the sides and indices.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology HandleCalculus HandleCalculus.LineField
open scoped Real

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E} {x₀ : E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {t₀ t : Finset E}
  {hS : IsSpineComplex (restrict K X)} {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v w : E}
  {P : SheetSpace hS t₀ → ℝ → Sym2 E} {V : Set (SheetSpace hS t₀)}
  {a b : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ} {mh ch : SheetSpace hS t₀}

/-- Short pushes turn oppositely along the two directions of a segment to a side. -/
theorem eventually_segTurn_symm
    (hC : IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀))
    (ht : t ∈ sheet hS t₀) (hvw : ({v, w} : Finset E) ⊆ t)
    (hev : IsSideEnd oW X K g hS t₀ P t v κ A V a b)
    (hmh : mh ∈ openFace (({v, w} : Finset E).image (cornerLift hS t₀ t)))
    (hch : ch ∈ openFace (t.image (cornerLift hS t₀ t)))
    (hmV : mh ∈ ((sheetSurface hS t₀).boundary 2).space → mh ∈ V)
    (hP : ∀ z ∈ segment ℝ ch mh, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      Complex.segTurn (cornerProduct (frameCube (g v) A) κ V a b P s) ch mh =
        -Complex.segTurn (cornerProduct (frameCube (g v) A) κ V a b P s) mh ch := by
  obtain ⟨τ, hl⟩ := hev.lift
  have hc : IsCompact (segment ℝ ch mh) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hrim : segment ℝ ch mh ∩ ((sheetSurface hS t₀).boundary 2).space ⊆ V := fun z hz => by
    rcases eq_or_mem_openFace_of_segment hvw hmh hch hz.1 with rfl | hm
    exacts [hmV hz.2, absurd hz.2 (notMem_boundary_of_mem_openFace ht hm)]
  filter_upwards [eventually_cornerProduct hev.chart hC hl hc
    (fun z hz => mem_star_of_segment ht hvw hmh hch hz (Finset.mem_insert_self v _)) hP hev.isOpen
    hrim] with s ⟨hcont, hne, _⟩
  exact Complex.segTurn_symm (segment_symm ℝ ch mh ▸ hcont) (segment_symm ℝ ch mh ▸ hne)

variable {ε : (restrict K X).RegionOrientation}

open Classical in
/-- **The turns along the sides are twice the indices.**  The triangles of a sheet have positive
listings with frames at their first corners, and the angle on each fibre is the direction of the
normal coordinate there. -/
theorem IsSetting.sum_edgeTurns_eq_sum_exponents (h : IsSetting oW X T K g)
    (hC : IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀))
    {S : Finset (SheetSpace hS t₀)} {c : SheetSpace hS t₀ → ℝ}
    (hSsub : ↑S ⊆ (sheetSurface hS t₀).space \ ((sheetSurface hS t₀).boundary 2).space)
    (hP : ∀ y ∈ (sheetSurface hS t₀).space, y ∉ S → IsPushOffAt W.space X
      (sheetSurface hS t₀).space ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P y)
    (hexp : ∀ x ∈ S, HasExponentAt oW X (sheetSurface hS t₀) (sheetProj hS t₀) P x (c x))
    (hpos : ∀ t ∈ (restrict K X).faces, t.card = 3 → ∃ p, (restrict K X).IsOrderedFace p ∧
      Finset.univ.image p = t ∧ ε.toFun p = 1)
    {q : Finset E → Fin 3 → E}
    (hq : ∀ t ∈ sheet hS t₀, (restrict K X).IsOrderedFace (q t) ∧
      Finset.univ.image (q t) = t ∧ ε.toFun (q t) = 1)
    {κ : Finset E → Fin 3} {A : Finset E → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}
    (hA : ∀ t ∈ sheet hS t₀, IsCornerFrame X (g (q t 0)) (κ t) (A t) (q t))
    {ν : Finset E → E → Circle}
    (hν : ∀ t ∈ sheet hS t₀, ∀ z ∈ levelFibre K X t, (ν t z : ℂ) =
      cornerNormal (A t) (g (q t 0)) z / (‖cornerNormal (A t) (g (q t 0)) z‖ : ℝ))
    {Ψ : E → E → ℝ → E → E}
    (hΨ : ∀ v w, ({v, w} : Finset E) ∈ (restrict K X).faces → v ≠ w → WellOrderingRel v w →
      IsEdgeIsotopy K X (chartHalf g) v w (Ψ v w)) :
    ∑ t ∈ sheet hS t₀, ∑ j : Fin 3,
        edgeTurns K X (chartHalf g) (ν t) Ψ (q t j) (q t (j + 1)) t = 2 * ∑ x ∈ S, c x := by
  set C := sheetSurface hS t₀
  set n := (sheetCorners hS t₀).card
  -- the corners and their cells
  obtain ⟨μ, hgen⟩ := exists_cellWeights S
  have hrep : ∀ i : Fin n, ∃ t ∈ sheet hS t₀, ∃ v ∈ t,
      cornerLift hS t₀ t v = Pi.single i 1 := fun i => by
    have hm := ((sheetCorners hS t₀).equivFin.symm i).2
    simp only [sheetCorners, Finset.mem_biUnion, Finset.mem_image] at hm
    obtain ⟨t, ht, v, hv, he⟩ := hm
    refine ⟨t, ht, v, hv, ?_⟩
    rw [cornerLift, cornerPoint, dif_pos (corner_mem ht hv)]
    congr 1
    exact (congrArg _ (Subtype.ext he)).trans (Equiv.apply_symm_apply _ i)
  choose tr htr vr hvr hlr using hrep
  choose κc Ac hFc hAc using fun i =>
    h.exists_sectorFrame hS ε (mem_sheet.1 (htr i)).1.1 (mem_sheet.1 (htr i)).1.2 (hvr i)
  have hpos' : ∀ t ∈ sheet hS t₀, ∀ v ∈ t, ∃ j, q t j = v := fun t ht v hv => by
    simpa using ((hq t ht).2.1.symm ▸ hv : v ∈ Finset.univ.image (q t))
  choose! pos hpos'' using hpos'
  set Q := fun i (t : Finset E) (k : Fin 3) => q t (k + pos t (vr i))
  have hQ : ∀ i, ∀ t ∈ cornerTriangles hS t₀ (tr i) (vr i), (restrict K X).IsOrderedFace (Q i t) ∧
      Finset.univ.image (Q i t) = t ∧ ε.toFun (Q i t) = 1 ∧ Q i t 0 = vr i := fun i t ht => by
    obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
    obtain ⟨h1, h2, h3⟩ := hq t hts
    obtain ⟨r1, r2, r3⟩ := rotate_listing h1 h2 h3 (pos t (vr i))
    exact ⟨r1, r2, r3, by simp [Q, hpos'' t hts _ hvt]⟩
  choose V τ a b hVo hVN hVB hlift hcell using fun i =>
    h.exists_cornerTurning (hAc i) (hFc i) hpos (htr i) (hvr i) (hlr i) (hQ i) hC hSsub hP hexp hgen
  -- the class of a corner of a triangle
  have hcls : ∀ t ∈ sheet hS t₀, ∀ v ∈ t, ∃ i : Fin n, cornerLift hS t₀ t v = Pi.single i 1 :=
    fun t ht v hv => exists_cornerLift_eq_single ht hv
  have hn : ∀ t ∈ sheet hS t₀, ∀ v ∈ t, Nonempty (Fin n) := fun t ht v hv =>
    ⟨(hcls t ht v hv).choose⟩
  rcases (sheet hS t₀).eq_empty_or_nonempty with hemp | ⟨t', ht'⟩
  · have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨s, hs, -⟩ := mem_space_iff.1 (hSsub hx).1
      obtain ⟨u, hu, -⟩ := mem_sheetSurface.1 hs
      simp [hemp] at hu
    simp [hemp, hS0]
  have : Nonempty (Fin n) := by
    obtain ⟨v, hv⟩ := Finset.card_pos.1 (by rw [(mem_sheet.1 ht').1.2]; omega : 0 < t'.card)
    exact hn t' ht' v hv
  choose! idx hidx using hcls
  have hrv : ∀ {t v}, t ∈ sheet hS t₀ → v ∈ t → vr (idx t v) = v := fun {t v} ht hv => by
    rw [← sheetProj_cornerLift (htr (idx t v)) (hvr (idx t v)), hlr, ← hidx t ht v hv,
      sheetProj_cornerLift ht hv]
  have hcorner : ∀ {t v}, t ∈ sheet hS t₀ → v ∈ t →
      t ∈ cornerTriangles hS t₀ (tr (idx t v)) (vr (idx t v)) := fun {t v} ht hv => by
    rw [mem_cornerTriangles, hrv ht hv]
    refine ⟨ht, hv, ?_⟩
    have := hlr (idx t v)
    rw [hrv ht hv] at this
    rw [hidx t ht v hv, this]
  have hframe : ∀ {t v}, t ∈ sheet hS t₀ → v ∈ t →
      IsCornerFrame X (g v) (κc (idx t v)) (Ac (idx t v)) (q t) := fun {t v} ht hv => by
    have := hFc (idx t v) t (mem_sheet.1 ht).1.1 (mem_sheet.1 ht).1.2 (by rwa [hrv ht hv])
      (arcLinked_of_mem_cornerTriangles (htr _) (hvr _) (hcorner ht hv)) (q t) (hq t ht).1
      (hq t ht).2.1 (hq t ht).2.2
    rwa [hrv ht hv] at this
  have hend : ∀ {t v}, t ∈ sheet hS t₀ → v ∈ t →
      IsSideEnd oW X K g hS t₀ P t v (κc (idx t v)) (Ac (idx t v)) (V (idx t v)) (a (idx t v))
        (b (idx t v)) := fun {t v} ht hv => by
    have e := hlr (idx t v)
    have hs : IsSideEnd oW X K g hS t₀ P (tr (idx t v)) (vr (idx t v)) (κc (idx t v))
        (Ac (idx t v)) (V (idx t v)) (a (idx t v)) (b (idx t v)) :=
      ⟨h.isSheetChart_corner (hAc _) (hFc _) hpos (htr _) (hvr _), hVo _, τ _, hlift _⟩
    rw [hrv ht hv] at hs e
    exact hs.congr ((hidx t ht v hv).trans e.symm)
  have hlogs : ∀ t ∈ sheet hS t₀, ∀ v ∈ t, ∃ l : E → ℂ,
      ContinuousOn l (openStarDiff K (Finset.univ.image (q t))) ∧
      ∀ z ∈ openStarDiff K (Finset.univ.image (q t)), Complex.exp (l z) =
        cornerNormal (Ac (idx t v)) (g v) z / cornerNormal (A t) (g (q t 0)) z := fun t ht v hv =>
    h.exists_log_cornerNormal (hA t ht) (hframe ht hv) (hq t ht).1 ⟨0, rfl⟩
      ⟨_, hpos'' t ht v hv⟩
  choose! Lg hLc hLe using hlogs
  set M := fun t (v w : E) => sheetMark hS t₀ μ t {v, w}
  set Z := fun t => sheetMark hS t₀ μ t t
  set F := fun i s => cornerProduct (frameCube (g (vr i)) (Ac i)) (κc i) (V i) (a i) (b i) P s
  set bal := fun t (v w : E) s => sideBalance K X g (ν t) (Ψ v w) t v w (F (idx t v) s)
    (F (idx t w) s) (Lg t v) (Lg t w) (P (Z t) s) (M t v w) (Z t)
  -- the geometry of a side
  have hside : ∀ {t v w}, t ∈ sheet hS t₀ → v ∈ t → w ∈ t → v ≠ w →
      M t v w ∈ openFace (({v, w} : Finset E).image (cornerLift hS t₀ t)) ∧
      Z t ∈ openFace (t.image (cornerLift hS t₀ t)) ∧
      (∀ z ∈ segment ℝ (Z t) (M t v w), IsPushOffAt W.space X C.space (C.boundary 2).space
        (sheetProj hS t₀) P z) ∧
      (M t v w ∈ (C.boundary 2).space → M t v w ∈ V (idx t v)) := fun {t v w} ht hv hw hvw => by
    obtain ⟨ι, hι, -⟩ := exists_cornerIndices ht hv
    have hu : ({v, w} : Finset E) ⊆ t :=
      Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
    have h1 := sheetMark_mem_openFace hgen.1 hu (Finset.insert_nonempty _ _) hι
    have h2 := sheetMark_mem_openFace hgen.1 subset_rfl ⟨v, hv⟩ hι
    refine ⟨h1, h2, fun z hz => hP z (hull_subset_space (mem_cornerTriangles.2 ⟨ht, hv, rfl⟩)
      ((convex_convexHull ℝ _).segment_subset (openFace_subset_convexHull _ h2)
        (convexHull_mono (Finset.coe_subset.2 (Finset.image_subset_image hu))
          (openFace_subset_convexHull _ h1)) hz)) fun hzS =>
        notMem_segment_sheetMark hgen.1 hgen ht hv hw hvw hzS hz, fun hB => hVB _ _ hB ?_⟩
    exact isLargest_sheetMark hgen.1 ht hu (Finset.mem_insert_self v _) (hidx t ht v hv)
  have hL : ∀ {t v w}, t ∈ sheet hS t₀ → v ∈ t → w ∈ t →
      IsSideLogs K X g (q t) (ν t) v (Ac (idx t v)) w (Ac (idx t w)) (Lg t v) (Lg t w) :=
    fun {t v w} ht hv hw => ⟨hLc t ht v hv, hLc t ht w hw, q t 0, ⟨0, rfl⟩, κ t, A t, hA t ht,
      by rw [(hq t ht).2.1]; exact hν t ht, hLe t ht v hv, hLe t ht w hw⟩
  have hiso : ∀ {t v w}, t ∈ sheet hS t₀ → v ∈ t → w ∈ t → v ≠ w → WellOrderingRel v w →
      IsEdgeIsotopy K X (chartHalf g) v w (Ψ v w) := fun {t v w} ht hv hw hvw hr =>
    hΨ v w ((restrict K X).down_closed (mem_sheet.1 ht).1.1
      (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _))
      hvw hr
  have hF : ∀ {t v}, t ∈ sheet hS t₀ → v ∈ t → ∀ s, F (idx t v) s =
      cornerProduct (frameCube (g v) (Ac (idx t v))) (κc (idx t v)) (V (idx t v)) (a (idx t v))
        (b (idx t v)) P s := fun {t v} ht hv s => by
    simp only [F, hrv ht hv]
  -- the balance of a side in the direction of its listing
  set Φ := fun (p : Finset E × Fin 3) s =>
    if WellOrderingRel (q p.1 p.2) (q p.1 (p.2 + 1)) then bal p.1 (q p.1 p.2) (q p.1 (p.2 + 1)) s
    else -bal p.1 (q p.1 (p.2 + 1)) (q p.1 p.2) s
  set D := sheet hS t₀ ×ˢ (Finset.univ : Finset (Fin 3))
  have hzero : ∀ p ∈ D.filter fun p : Finset E × Fin 3 =>
      (trianglesAt hS.finite ({q p.1 p.2, q p.1 (p.2 + 1)} : Finset E)).card ≠ 2,
      ∀ᶠ s in 𝓝[>] (0 : ℝ), Φ p s = 0 := by
    rintro ⟨t, j⟩ hp
    obtain ⟨hp, h2⟩ := Finset.mem_filter.1 hp
    have ht : t ∈ sheet hS t₀ := (Finset.mem_product.1 hp).1
    obtain ⟨hv, hw, hne, -⟩ := side_spec hq ht j
    have key : ∀ {v w}, v ∈ t → w ∈ t → v ≠ w → WellOrderingRel v w →
        ({v, w} : Finset E) = {q t j, q t (j + 1)} → ∀ᶠ s in 𝓝[>] (0 : ℝ), bal t v w s = 0 := by
      intro v w hv hw hne hr he
      obtain ⟨h1, h2', h3, h4⟩ := hside ht hv hw hne
      obtain ⟨-, -, -, h4'⟩ := hside ht hw hv hne.symm
      have hu : ({v, w} : Finset E) ⊆ t :=
        Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)
      have h3c : (trianglesAt hS.finite ({v, w} : Finset E)).card = 3 :=
        (IsSpineComplex.card_trianglesAt hS.finite hS ((restrict K X).down_closed
          (mem_sheet.1 ht).1.1 hu (Finset.insert_nonempty _ _)) (Finset.card_pair hne)).resolve_left
          (he ▸ h2)
      have hB := (mem_boundary_iff_card_trianglesAt ht hu (Finset.card_pair hne) h1).2 h3c
      have hcomm : M t w v = M t v w := by simp only [M, Finset.pair_comm]
      rw [hcomm] at h4'
      have e := (hq t ht).2.1
      simpa only [e, bal, hF ht hv, hF ht hw] using
        h.eventually_sideBalance_eq_zero hC (hq t ht).1 (e.symm ▸ ht)
          ⟨_, hpos'' t ht v hv⟩ ⟨_, hpos'' t ht w hw⟩ hne h3c (hframe ht hv) (hframe ht hw)
          (e.symm ▸ hend ht hv) (e.symm ▸ hend ht hw) (hL ht hv hw) (hiso ht hv hw hne hr)
          (e.symm ▸ h1) (e.symm ▸ h2') (h4 hB) (h4' hB) h3
    by_cases hr : WellOrderingRel (q t j) (q t (j + 1))
    · simpa only [Φ, if_pos hr] using key hv hw hne hr rfl
    · have hr' := ((trichotomous (r := WellOrderingRel) (q t j) (q t (j + 1))).resolve_left
        hr).resolve_left hne
      simpa only [Φ, if_neg hr, neg_eq_zero] using key hw hv hne.symm hr' (Finset.pair_comm _ _)
  -- the other side
  have hex : ∀ p ∈ D.filter fun p : Finset E × Fin 3 =>
      (trianglesAt hS.finite ({q p.1 p.2, q p.1 (p.2 + 1)} : Finset E)).card = 2,
      ∃ p' : Finset E × Fin 3, p'.1 ∈ sheet hS t₀ ∧ p'.1 ≠ p.1 ∧
        q p'.1 p'.2 = q p.1 (p.2 + 1) ∧ q p'.1 (p'.2 + 1) = q p.1 p.2 ∧
        cornerLift hS t₀ p'.1 (q p.1 p.2) = cornerLift hS t₀ p.1 (q p.1 p.2) ∧
        cornerLift hS t₀ p'.1 (q p.1 (p.2 + 1)) = cornerLift hS t₀ p.1 (q p.1 (p.2 + 1)) := by
    intro p hp
    obtain ⟨hp, h2⟩ := Finset.mem_filter.1 hp
    obtain ⟨y, hy, k, hk⟩ := exists_otherSide hq (Finset.mem_product.1 hp).1 p.2 h2
    exact ⟨(y, k), hy, hk⟩
  choose o hos hone ho0 ho1 hol0 hol1 using hex
  have hcancel : ∀ p hp, ∀ᶠ s in 𝓝[>] (0 : ℝ), Φ p s + Φ (o p hp) s = 0 := by
    rintro ⟨t, j⟩ hp
    have h2 := (Finset.mem_filter.1 hp).2
    have ht : t ∈ sheet hS t₀ := (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
    have hy := hos _ hp
    have hyt := hone _ hp
    have hk := ho0 _ hp
    have hk' := ho1 _ hp
    have hl0 := hol0 _ hp
    have hl1 := hol1 _ hp
    generalize o _ hp = p' at hy hyt hk hk' hl0 hl1 ⊢
    obtain ⟨y, k⟩ := p'
    obtain ⟨hv, hw, hne, -⟩ := side_spec hq ht j
    obtain ⟨hwy, hvy, -, -⟩ := side_spec hq hy k
    rw [hk] at hwy
    rw [hk'] at hvy
    have key : ∀ {v w}, v ∈ t → w ∈ t → v ∈ y → w ∈ y → v ≠ w → WellOrderingRel v w →
        ({v, w} : Finset E) = {q t j, q t (j + 1)} →
        cornerLift hS t₀ y v = cornerLift hS t₀ t v → cornerLift hS t₀ y w = cornerLift hS t₀ t w →
        ∀ᶠ s in 𝓝[>] (0 : ℝ), bal t v w s = bal y v w s := by
      intro v w hv hw hvy hwy hne hr he hlv hlw
      obtain ⟨h1, h2', h3, -⟩ := hside ht hv hw hne
      obtain ⟨-, g2, g3, -⟩ := hside hy hvy hwy hne
      have hm : M y v w = M t v w := sheetMark_congr fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx
        exacts [hlv, Finset.mem_singleton.1 hx ▸ hlw]
      have hiv : idx y v = idx t v :=
        single_injective ((hidx y hy v hvy).symm.trans (hlv.trans (hidx t ht v hv)))
      have hiw : idx y w = idx t w :=
        single_injective ((hidx y hy w hwy).symm.trans (hlw.trans (hidx t ht w hw)))
      have e := (hq t ht).2.1
      have e' := (hq y hy).2.1
      have hB := hframe hy hvy
      have hB' := hframe hy hwy
      have hM := hL hy hvy hwy
      rw [hiv] at hB hM
      rw [hiw] at hB' hM
      rw [hm] at g3
      simp only [bal, hiv, hiw, hm, hF ht hv, hF ht hw]
      simpa only [e, e'] using
        h.eventually_sideBalance_eq hC (hq t ht).1 (hq y hy).1 (e.symm ▸ ht)
          (fun ee => hyt (e'.symm.trans (ee.symm.trans e))) ⟨_, hpos'' t ht v hv⟩
          ⟨_, hpos'' t ht w hw⟩ ⟨_, hpos'' y hy v hvy⟩ ⟨_, hpos'' y hy w hwy⟩ hne (he ▸ h2)
          (hframe ht hv) (hframe ht hw) hB hB' (e.symm ▸ hend ht hv) (e.symm ▸ hend ht hw)
          (hL ht hv hw) hM (hiso ht hv hw hne hr) (e.symm ▸ h1) (e.symm ▸ h2') (e'.symm ▸ g2) h3 g3
    by_cases hr : WellOrderingRel (q t j) (q t (j + 1))
    · have hr' : ¬WellOrderingRel (q t (j + 1)) (q t j) := fun hr' =>
        irrefl (r := WellOrderingRel) _ (_root_.trans hr hr')
      filter_upwards [key hv hw hvy hwy hne hr rfl hl0 hl1] with s hs
      simp only [Φ, if_pos hr, hk, hk', if_neg hr', hs, add_neg_cancel]
    · have hr' := ((trichotomous (r := WellOrderingRel) (q t j) (q t (j + 1))).resolve_left
        hr).resolve_left hne
      filter_upwards [key hw hv hwy hvy hne.symm hr' (Finset.pair_comm _ _) hl1 hl0] with s hs
      simp only [Φ, if_neg hr, hk, hk', if_pos hr', hs, neg_add_cancel]
  -- reversed segments
  have hsymm : ∀ p ∈ D, ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i : Fin 2,
      Complex.segTurn (F (idx p.1 (![q p.1 p.2, q p.1 (p.2 + 1)] i)) s) (Z p.1)
          (M p.1 (q p.1 p.2) (q p.1 (p.2 + 1))) =
        -Complex.segTurn (F (idx p.1 (![q p.1 p.2, q p.1 (p.2 + 1)] i)) s)
          (M p.1 (q p.1 p.2) (q p.1 (p.2 + 1))) (Z p.1) := by
    rintro ⟨t, j⟩ hp
    have ht : t ∈ sheet hS t₀ := (Finset.mem_product.1 hp).1
    obtain ⟨hv, hw, hne, -⟩ := side_spec hq ht j
    refine eventually_all.2 fun i => ?_
    have key : ∀ {v w}, v ∈ t → w ∈ t → v ≠ w → ∀ᶠ s in 𝓝[>] (0 : ℝ),
        Complex.segTurn (F (idx t v) s) (Z t) (M t v w) =
          -Complex.segTurn (F (idx t v) s) (M t v w) (Z t) := fun {v w} hv hw hne => by
      obtain ⟨h1, h2, h3, h4⟩ := hside ht hv hw hne
      simpa only [hF ht hv] using eventually_segTurn_symm hC ht
        (Finset.insert_subset hv (Finset.singleton_subset_iff.2 hw)) (hend ht hv) h1 h2 h4 h3
    have hcomm : M t (q t (j + 1)) (q t j) = M t (q t j) (q t (j + 1)) := by
      simp only [M, Finset.pair_comm]
    fin_cases i
    · exact key hv hw hne
    · simpa [hcomm] using key hw hv hne.symm
  obtain ⟨s, ⟨⟨hsz, hsc⟩, hss⟩, hcs⟩ :=
    (((((D.filter _).eventually_all.2 hzero).and (((D.filter _).attach.eventually_all).2
      fun p _ => hcancel p.1 p.2)).and (D.eventually_all.2 hsymm)).and
      (eventually_all.2 hcell)).exists
  -- the total of the balances vanishes
  have htot : ∑ p ∈ D, Φ p s = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not D fun p : Finset E × Fin 3 =>
      (trianglesAt hS.finite ({q p.1 p.2, q p.1 (p.2 + 1)} : Finset E)).card = 2,
      Finset.sum_eq_zero hsz, add_zero]
    have hmemF : ∀ p hp, o p hp ∈ D.filter fun p : Finset E × Fin 3 =>
        (trianglesAt hS.finite ({q p.1 p.2, q p.1 (p.2 + 1)} : Finset E)).card = 2 := by
      intro p hp
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hos p hp, Finset.mem_univ _⟩, ?_⟩
      rw [ho0, ho1, Finset.pair_comm]
      exact (Finset.mem_filter.1 hp).2
    refine Finset.sum_involution o (fun p hp => hsc ⟨p, hp⟩ (Finset.mem_attach _ _))
      (fun p hp _ e => hone p hp (congrArg Prod.fst e)) hmemF fun p hp => ?_
    obtain ⟨hp', h2⟩ := Finset.mem_filter.1 hp
    have ht := (Finset.mem_product.1 hp').1
    set r := o p hp with hr
    obtain ⟨e1, e2⟩ := otherSide_unique hq (hos p hp) ht
      (by rw [ho0, ho1, Finset.pair_comm]; exact h2) (hone p hp).symm
      (ho1 p hp).symm (ho0 p hp).symm (hos r (hmemF p hp)) (hone r (hmemF p hp))
      (ho0 r (hmemF p hp)) (ho1 r (hmemF p hp))
    exact Prod.ext e1 e2
  -- each triangle: the turnings at its corners less the turns along its sides
  set G := fun i t => Complex.segTurn (F i s) (M t (q t (pos t (vr i))) (q t (1 + pos t (vr i))))
      (Z t) +
    Complex.segTurn (F i s) (Z t) (M t (q t (2 + pos t (vr i))) (q t (pos t (vr i))))
  have htri : ∀ t ∈ sheet hS t₀, ∑ j : Fin 3, Φ (t, j) s =
      (∑ j : Fin 3, G (idx t (q t j)) t) - 2 * π * ∑ j : Fin 3,
        edgeTurns K X (chartHalf g) (ν t) Ψ (q t j) (q t (j + 1)) t := by
    intro t ht
    have hmem : ∀ j, q t j ∈ t := fun j => (side_spec hq ht j).1
    have hΦ : ∀ j, Φ (t, j) s =
        Complex.segTurn (F (idx t (q t j)) s) (M t (q t j) (q t (j + 1))) (Z t) +
          Complex.segTurn (F (idx t (q t (j + 1))) s) (Z t) (M t (q t j) (q t (j + 1))) +
          pairIm (Lg t (q t (j + 1))) (P (Z t) s) - pairIm (Lg t (q t j)) (P (Z t) s) -
          2 * π * edgeTurns K X (chartHalf g) (ν t) Ψ (q t j) (q t (j + 1)) t +
          cornerPhase K X g t (q t j) (Lg t (q t j)) -
          cornerPhase K X g t (q t (j + 1)) (Lg t (q t (j + 1))) := fun j => by
      by_cases hr : WellOrderingRel (q t j) (q t (j + 1))
      · simp only [Φ, bal, if_pos hr, sideBalance, edgeTurns_of_rel hr]
      · have hs := hss (t, j) (Finset.mem_product.2 ⟨ht, Finset.mem_univ j⟩)
        have e0 := hs 0
        have e1 := hs 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
        simp only [Φ, bal, if_neg hr, sideBalance, edgeTurns,
          show M t (q t (j + 1)) (q t j) = M t (q t j) (q t (j + 1)) by
            simp only [M, Finset.pair_comm], e0, e1]
        ring
    have hG : ∀ j, G (idx t (q t j)) t =
        Complex.segTurn (F (idx t (q t j)) s) (M t (q t j) (q t (j + 1))) (Z t) +
          Complex.segTurn (F (idx t (q t j)) s) (Z t) (M t (q t (j + 2)) (q t j)) := fun j => by
      have hp : pos t (vr (idx t (q t j))) = j := by
        rw [hrv ht (hmem j)]
        exact (hq t ht).1.1 (hpos'' t ht _ (hmem j))
      simp only [G, hp, add_comm 1 j, add_comm 2 j]
    simp only [hΦ, hG, Fin.sum_univ_three]
    rw [show (1 : Fin 3) + 1 = 2 by decide, show (2 : Fin 3) + 1 = 0 by decide,
      show (1 : Fin 3) + 2 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide, zero_add, zero_add]
    ring
  -- regrouped by corners
  have hgroup : ∑ t ∈ sheet hS t₀, ∑ j : Fin 3, G (idx t (q t j)) t =
      ∑ i, ∑ t ∈ cornerTriangles hS t₀ (tr i) (vr i), G i t := by
    rw [← Finset.sum_product' (f := fun t j => G (idx t (q t j)) t),
      ← Finset.sum_fiberwise D fun p => idx p.1 (q p.1 p.2)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_bij (fun p _ => p.1) (fun p hp => ?_)
      (fun p hp p' hp' e => ?_) (fun t ht => ?_) fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
      have ht := (Finset.mem_product.1 hp1).1
      rw [← hp2]
      exact hcorner ht (side_spec hq ht p.2).1
    · obtain ⟨hp, hi⟩ := Finset.mem_filter.1 hp
      obtain ⟨hp', hi'⟩ := Finset.mem_filter.1 hp'
      have ht := (Finset.mem_product.1 hp).1
      obtain ⟨t, j⟩ := p
      obtain ⟨t', j'⟩ := p'
      obtain rfl : t = t' := e
      refine Prod.ext rfl ((hq t ht).1.1 ?_)
      rw [← hrv ht (side_spec hq ht j).1, ← hrv ht (side_spec hq ht j').1, hi, hi']
    · obtain ⟨hts, hvt, he⟩ := mem_cornerTriangles.1 ht
      refine ⟨(t, pos t (vr i)), Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hts, Finset.mem_univ _⟩, ?_⟩, rfl⟩
      rw [hpos'' t hts _ hvt]
      exact single_injective ((hidx t hts _ hvt).symm.trans (he.trans (hlr i)))
  have hcellG : ∀ i, ∑ t ∈ cornerTriangles hS t₀ (tr i) (vr i), G i t =
      4 * π * ∑ x ∈ S, if IsLargest μ i x then c x else 0 := fun i => by
    refine Eq.trans (Finset.sum_congr rfl fun t ht => ?_) (hcs i)
    obtain ⟨hts, hvt, -⟩ := mem_cornerTriangles.1 ht
    simp only [G, M, Z, F, Q, hpos'' t hts _ hvt]
  have hone' : ∀ x ∈ S, ∑ i : Fin n, (if IsLargest μ i x then c x else 0) = c x := fun x hx => by
    obtain ⟨i, hi⟩ := exists_isLargest hgen.1 (coords_spec (hSsub hx).1).2
    rw [Finset.sum_eq_single i (fun k _ hk => if_neg fun hk' =>
      hk (hgen.eq_of_isLargest hx (coords_spec (hSsub hx).1).2 hk' hi))
      (fun hn => absurd (Finset.mem_univ i) hn), if_pos hi]
  rw [Finset.sum_product' (f := fun t j => Φ (t, j) s), Finset.sum_congr rfl htri,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hgroup, Finset.sum_congr rfl fun i _ => hcellG i,
    ← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl hone', sub_eq_zero] at htot
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)

end Canon.ShadowRow

end
