/-
The balance of a side of a triangle of the surface cut open.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerProduct
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.EdgeSigns
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SectorChart
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SideTurning
import Canon.Lemmas.HandleCalculus.LineField.ConvexTurning
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetManifold

/-!
# The balance of a side

Along the segment from an inner point of the copy of a triangle to one of the copy of a side the
products of the two corners differ, where the short pushes are over both cores, by the
exponential of a logarithm added up over the pairs.  The balance of a side puts the turnings of
these products, this logarithm and the turns of the pair of the triangle together.

## Main definitions

* `Canon.ShadowRow.sideBalance`: the balance.
* `Canon.ShadowRow.IsSideEnd`: the chart and the lifts at an end of a side.
* `Canon.ShadowRow.IsSideLogs`: the logarithms of a triangle at the ends of a side.

## Main results

* `Canon.ShadowRow.IsSetting.exists_sideConst`: the constant of a side.
* `Canon.ShadowRow.IsSetting.eventually_segTurn_sub`: the turnings over both cores.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The turnings of the products `Fv`, `Fw` of the two ends of a side of `t` along the segment
between `ch` and `mh`, the logarithms at the pair `π`, and the turns of the pair of `t` with the
phases of the corners, put together. -/
def sideBalance [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {V : Type*}
    [AddCommGroup V] [Module ℝ V] (K : SimplicialComplex ℝ E) (X : Set E)
    (g : E → (Fin 4 → ℝ) → E) (ν : E → Circle) (Ψ : ℝ → E → E) (t : Finset E) (v w : E)
    (Fv Fw : V → ℂ) (Lv Lw : E → ℂ) (π : Sym2 E) (mh ch : V) : ℝ :=
  Complex.segTurn Fv mh ch + Complex.segTurn Fw ch mh + pairIm Lw π - pairIm Lv π -
    2 * Real.pi * sideTurns K X (chartHalf g) ν Ψ v w t + cornerPhase K X g t v Lv -
      cornerPhase K X g t w Lw

/-- A multiple of the normal coordinate. -/
theorem normalCoord_real_smul (c : ℝ) (q : Fin 4 → ℝ) :
    normalCoord (c • q) = c • normalCoord q := by
  apply Complex.ext <;> simp [normalCoord]

/-- The core is a cone. -/
theorem smul_mem_sheetCore_iff {κ : Fin 3} {c : ℝ} (hc : 0 < c) (u : ℂ) :
    c • u ∈ sheetCore κ ↔ u ∈ sheetCore κ := by
  simp [sheetCore, mul_pos_iff_of_pos_left hc]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E} {x₀ : E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E} {hS : IsSpineComplex (restrict K X)}
  {t₀ t t' e r : Finset E} {κ κ' : Fin 3} {A A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}
  {v w x : E} {P : SheetSpace hS t₀ → ℝ → Sym2 E}

/-- The chart of the copy of the corner of `t` at `v` with lifts of the pairs on the closure of
`V`. -/
structure IsSideEnd (oW : W.Orientation 4) (X : Set E) (K : SimplicialComplex ℝ E)
    (g : E → (Fin 4 → ℝ) → E) (hS : IsSpineComplex (restrict K X)) (t₀ : Finset E)
    (P : SheetSpace hS t₀ → ℝ → Sym2 E) (t : Finset E) (v : E) (κ : Fin 3)
    (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (V : Set (SheetSpace hS t₀))
    (a b : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ) : Prop where
  /-- The frame is a chart of the surface at the corner. -/
  chart : IsSheetChart oW X (sheetSurface hS t₀) (sheetProj hS t₀) (frameCube (g v) A) κ
    (starOpen K v)
    ((sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v))
  /-- The part with lifts is open. -/
  isOpen : IsOpen V
  /-- The lifts. -/
  lift : ∃ ε, IsSideLift (sheetSurface hS t₀) (sheetProj hS t₀) P (frameCube (g v) A) κ
    (closure V ∩ (sheetSurface hS t₀).space) ε a b

/-- Logarithms `Lv`, `Lw` round the triangle of the normal coordinates at `v` and `w` over that
at one of its corners, whose angle is `ν` on the fibre. -/
structure IsSideLogs (K : SimplicialComplex ℝ E) (X : Set E) (g : E → (Fin 4 → ℝ) → E)
    (p : Fin 3 → E) (ν : E → Circle) (v : E) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (w : E)
    (A' : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (Lv Lw : E → ℂ) : Prop where
  /-- The first is continuous. -/
  continuousOn_fst : ContinuousOn Lv (openStarDiff K (Finset.univ.image p))
  /-- The second is continuous. -/
  continuousOn_snd : ContinuousOn Lw (openStarDiff K (Finset.univ.image p))
  /-- The base corner. -/
  base : ∃ u ∈ range p, ∃ κu Au, IsCornerFrame X (g u) κu Au p ∧
    (∀ z ∈ levelFibre K X (Finset.univ.image p),
      (ν z : ℂ) = cornerNormal Au (g u) z / (‖cornerNormal Au (g u) z‖ : ℝ)) ∧
    (∀ z ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (Lv z) = cornerNormal A (g v) z / cornerNormal Au (g u) z) ∧
    ∀ z ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (Lw z) = cornerNormal A' (g w) z / cornerNormal Au (g u) z

/-- A corner with the same copy has the same ends. -/
theorem IsSideEnd.congr {V : Set (SheetSpace hS t₀)} {a b : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ}
    (hev : IsSideEnd oW X K g hS t₀ P t v κ A V a b)
    (hc : cornerLift hS t₀ t' v = cornerLift hS t₀ t v) :
    IsSideEnd oW X K g hS t₀ P t' v κ A V a b :=
  ⟨by rw [hc]; exact hev.chart, hev.isOpen, hev.lift⟩

omit [DecidableEq E] in
/-- A point off the polyhedron round a face of it is properly above the face. -/
theorem mem_openStarDiff_of_notMem (hXfull : fullSet K X = X) (hr : r ∈ (restrict K X).faces)
    (hx : ∃ s ∈ K.faces, r ⊆ s ∧ x ∈ openFace s) (hxX : x ∉ X) : x ∈ openStarDiff K r := by
  obtain ⟨s, hs, hrs, hxs⟩ := hx
  exact ⟨s, hs, Finset.ssubset_iff_subset_ne.2 ⟨hrs, fun e => hxX (hXfull.subset
    (mem_biUnion (x := r) hr (e.symm ▸ openFace_subset_convexHull s hxs)))⟩, hxs⟩

omit [NormedSpace ℝ E] [NormedAddCommGroup E] [DecidableEq E] in
/-- The imaginary parts add up. -/
theorem pairIm_sub (L L' : E → ℂ) (π : Sym2 E) :
    pairIm (fun z => L z - L' z) π = pairIm L π - pairIm L' π := by
  induction π using Sym2.ind with
  | _ y z => simp; ring

omit [DecidableEq E] in
/-- Off the zeros of a side coordinate it keeps its sign. -/
theorem signedSide_ne_zero {σ : ℝ} {G : (Fin 4 → ℝ) → E} (hσ : σ ≠ 0)
    (hzero : ∀ z ∈ openStarDiff K e,
      sideCoord κ σ (cornerCoord A G z) = 0 ↔ z ∈ openFace t ∪ openFace r)
    (hx : x ∈ edgeDomain K e t r) : signedSide A G κ σ x ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 hσ) fun h => hx.2 ((hzero x hx.1).1 h)

section Frame

variable (h : IsSetting oW X T K g) (hv : v ∈ X) (hA : IsSheetFrame X (g v) κ A)

include h hv hA

/-- Over the core of the cube of a frame. -/
theorem IsSetting.mem_coreRegion_frameCube (hx : x ∈ starOpen K v ∩ W.space) :
    x ∈ coreRegion (frameCube (g v) A) κ ↔
      LineField.planeCoord (cornerCoord A (g v) x) ∈ sheetCore κ := by
  show LineField.planeCoord _ ∈ sheetCore κ ↔ _
  rw [h.cubeCoord_frameCube hv hA hx, planeCoord_real_smul,
    smul_mem_sheetCore_iff modelScale_pos]

/-- The normal coordinate in the cube of a frame. -/
theorem IsSetting.normalCoord_frameCube (hx : x ∈ starOpen K v ∩ W.space) :
    normalCoord (LineField.cubeCoord (frameCube (g v) A) x) =
      modelScale * cornerNormal A (g v) x := by
  rw [h.cubeCoord_frameCube hv hA hx, normalCoord_real_smul, Complex.real_smul]
  rfl

/-- The shadow is in the middle of a frame. -/
theorem IsSetting.cornerCoord_last_of_mem (hx : x ∈ g v '' Icc (-1) 1) (hxX : x ∈ X) :
    cornerCoord A (g v) x 3 = 0 := by
  obtain ⟨hc, he⟩ := IsSetting.cubeCoord_spec hx
  exact (hA.last _).2 (h.eq_zero v hv _ hc (he.symm ▸ hxX))

end Frame

section Segment

variable (ht : t ∈ sheet hS t₀) (he : e ⊆ t) {mh ch z : SheetSpace hS t₀}
  (hmh : mh ∈ openFace (e.image (cornerLift hS t₀ t)))
  (hch : ch ∈ openFace (t.image (cornerLift hS t₀ t))) (hz : z ∈ segment ℝ ch mh)

include hmh hch hz he in
/-- The segment to a point of a face is inside the copy of the triangle up to the end. -/
theorem eq_or_mem_openFace_of_segment : z = mh ∨ z ∈ openFace (t.image (cornerLift hS t₀ t)) := by
  rw [segment_symm, segment_eq_image_lineMap] at hz
  obtain ⟨c, hc, rfl⟩ := hz
  rcases hc.1.eq_or_lt with rfl | h0
  · simp
  · exact .inr (lineMap_mem_openFace (convexHull_mono (Finset.coe_subset.2
      (Finset.image_subset_image he)) (openFace_subset_convexHull _ hmh)) hch ⟨h0, hc.2⟩)

include ht hmh hch hz he in
/-- The segment lies in the surface near the corners of the face. -/
theorem mem_star_of_segment (hv : v ∈ e) :
    z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v) := by
  have hface : ∀ {s : Finset E}, s ⊆ t → v ∈ s → z ∈ openFace (s.image (cornerLift hS t₀ t)) →
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v) := by
    intro s hs hvs hzs
    have hf : s.image (cornerLift hS t₀ t) ∈ (sheetSurface hS t₀).faces :=
      mem_sheetSurface.2 ⟨t, ht, s, hs, ⟨v, hvs⟩, rfl⟩
    exact ⟨mem_space_iff.2 ⟨_, hf, openFace_subset_convexHull _ hzs⟩,
      openFace_subset_starOpen hf (Finset.mem_image_of_mem _ hvs) hzs⟩
  rcases eq_or_mem_openFace_of_segment he hmh hch hz with rfl | hm
  exacts [hface he hv hmh, hface subset_rfl (he hv) hm]

include ht hmh hch hz he in
/-- The segment goes into the open triangle and, at its end, into the open face. -/
theorem exists_openFace_of_segment :
    ∃ s ∈ K.faces, e ⊆ s ∧ sheetProj hS t₀ z ∈ openFace s := by
  have htf := (mem_sheet.1 ht).1.1.1
  rcases eq_or_mem_openFace_of_segment he hmh hch hz with rfl | hm
  · refine ⟨e, K.down_closed htf he ?_, subset_rfl, sheetProj_mem_openFace ht he hmh⟩
    obtain ⟨c, -, hc1, -⟩ := hmh
    exact Finset.image_nonempty.1 (Finset.nonempty_of_sum_ne_zero (by rw [hc1]; exact one_ne_zero))
  · exact ⟨t, htf, he, sheetProj_mem_openFace ht subset_rfl hm⟩

end Segment

variable [FiniteDimensional ℝ E]

/-- Inside the copy of a triangle there are no boundary points. -/
theorem notMem_boundary_of_mem_openFace (ht : t ∈ sheet hS t₀) {z : SheetSpace hS t₀}
    (hz : z ∈ openFace (t.image (cornerLift hS t₀ t))) :
    z ∉ ((sheetSurface hS t₀).boundary 2).space := by
  obtain ⟨⟨htf, ht3⟩, -⟩ := mem_sheet.1 ht
  have hzC : z ∈ (sheetSurface hS t₀).space := mem_space_iff.2 ⟨_, mem_sheetSurface.2
    ⟨t, ht, t, subset_rfl, Finset.card_pos.1 (by omega), rfl⟩, openFace_subset_convexHull _ hz⟩
  rw [mem_boundary_sheetSurface_iff hzC]
  exact notMem_singularSet_of_mem_triangle hS htf ht3 (sheetProj_mem_openFace ht subset_rfl hz)

/-- Inside the copy of a side the boundary points are those of sides in three triangles. -/
theorem mem_boundary_iff_card_trianglesAt (ht : t ∈ sheet hS t₀) (he : e ⊆ t) (hc : e.card = 2)
    {z : SheetSpace hS t₀} (hz : z ∈ openFace (e.image (cornerLift hS t₀ t))) :
    z ∈ ((sheetSurface hS t₀).boundary 2).space ↔ (trianglesAt hS.finite e).card = 3 := by
  have hne : e.Nonempty := Finset.card_pos.1 (by omega)
  have hef := (restrict K X).down_closed (mem_sheet.1 ht).1.1 he hne
  have hzC : z ∈ (sheetSurface hS t₀).space := mem_space_iff.2 ⟨_, mem_sheetSurface.2
    ⟨t, ht, e, he, hne, rfl⟩, openFace_subset_convexHull _ hz⟩
  rw [mem_boundary_sheetSurface_iff hzC,
    mem_singularSet_openFace_iff hS.finite hef (sheetProj_mem_openFace ht he hz)]
  refine ⟨fun ⟨d, _, hd, hd3, hed⟩ => ?_, fun h3 => ⟨e, hef, hc, h3, subset_rfl⟩⟩
  rwa [Finset.eq_of_subset_of_card_le hed (by omega)]

variable (h : IsSetting oW X T K g)

include h

omit [FiniteDimensional ℝ E] in
/-- Short pushes over points round a face are round the face. -/
theorem IsSetting.eventually_pairs_star {M : Set (SheetSpace hS t₀)} (hM : IsCompact M)
    (hMC : M ⊆ (sheetSurface hS t₀).space)
    (hP : ∀ z ∈ M, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z)
    (hr : ∀ z ∈ M, ∃ s ∈ K.faces, r ⊆ s ∧ sheetProj hS t₀ z ∈ openFace s) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ M, ∀ y ∈ P z s,
      (∃ s' ∈ K.faces, r ⊆ s' ∧ y ∈ openFace s') ∧ y ∈ W.space ∧
        (y ∈ X ↔ z ∈ ((sheetSurface hS t₀).boundary 2).space) := by
  refine eventually_pair_forall hM hMC hP
    (p := fun _ y => ∃ s' ∈ K.faces, r ⊆ s' ∧ y ∈ openFace s') fun z hz => ?_
  obtain ⟨s, hs, hrs, hzs⟩ := hr z hz
  obtain ⟨O, hO, hzO, hOsub⟩ := exists_star_nhds h.isManifold.1 hs hzs
  have hev : ∀ᶠ y in 𝓝[W.space] sheetProj hS t₀ z, y ∈ O ∩ W.space :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hzO)) self_mem_nhdsWithin
  refine tendsto_snd.eventually (hev.mono fun y hy =>
    (?_ : ∃ s' ∈ K.faces, r ⊆ s' ∧ y ∈ openFace s'))
  obtain ⟨s', hs', hss', hys'⟩ := hOsub y ⟨h.isSubdivision.space_eq.symm ▸ hy.2, hy.1⟩
  exact ⟨s', hs', hrs.trans hss', hys'⟩

variable {p : Fin 3 → E} (hp : (restrict K X).IsOrderedFace p) (hv : v ∈ range p)
  (hw : w ∈ range p) (hvw : v ≠ w) (hA : IsCornerFrame X (g v) κ A p)
  (hA' : IsCornerFrame X (g w) κ' A' p)

include hp hv hw hvw hA hA' in
/-- **The constant of a side.**  The turns of the pair of the triangle and, over both cores, the
logarithms of the triangle are those of the edge up to one constant. -/
theorem IsSetting.exists_sideConst {σ σ' : ℝ} (hσ : |σ| = 1) (hσ' : |σ'| = 1) (hr : r ∈ K.faces)
    (hr3 : r.card ≤ 3)
    (hzero : ∀ z ∈ openStarDiff K {v, w}, sideCoord κ σ (cornerCoord A (g v) z) = 0 ↔
      z ∈ openFace (Finset.univ.image p) ∪ openFace r)
    (hzero' : ∀ z ∈ openStarDiff K {v, w}, sideCoord κ' σ' (cornerCoord A' (g w) z) = 0 ↔
      z ∈ openFace (Finset.univ.image p) ∪ openFace r)
    {Λ Lv Lw : E → ℂ} (hΛ : ContinuousOn Λ (edgeDomain K {v, w} (Finset.univ.image p) r))
    (hΛe : ∀ z ∈ edgeDomain K {v, w} (Finset.univ.image p) r,
      Complex.exp (Λ z) = signedSide A' (g w) κ' σ' z / signedSide A (g v) κ σ z)
    {ν : E → Circle} (hL : IsSideLogs K X g p ν v A w A' Lv Lw) {Ψ : ℝ → E → E}
    (hΨ : IsEdgeIsotopy K X (chartHalf g) v w Ψ) :
    ∃ c : ℂ, (∀ ρ : ℝ, (∀ Q ∈ planePair K X (chartHalf g) v w (Finset.univ.image p),
        edgeRotation A' (g w) κ' σ' Ψ Λ Q = ρ) →
      2 * Real.pi * sideTurns K X (chartHalf g) ν Ψ v w (Finset.univ.image p) =
        2 * (ρ + c.im) + cornerPhase K X g (Finset.univ.image p) v Lv -
          cornerPhase K X g (Finset.univ.image p) w Lw) ∧
      ∀ z ∈ openStarDiff K (Finset.univ.image p),
        LineField.planeCoord (cornerCoord A (g v) z) ∈ sheetCore κ →
        LineField.planeCoord (cornerCoord A' (g w) z) ∈ sheetCore κ' → Lw z - Lv z = Λ z + c := by
  obtain ⟨u, hu, κu, Au, hAu, hν, hLve, hLwe⟩ := hL.base
  have hσ0 : σ ≠ 0 := fun e => by simp [e] at hσ
  have hσ0' : σ' ≠ 0 := fun e => by simp [e] at hσ'
  have hsub := openStarDiff_subset_edgeDomain (K := K) hp hv hw hvw hr hr3
  obtain ⟨lv, hlv, hlve, hlvr, hlv0⟩ := h.exists_log_sideRatio hA hp hv fun z hz =>
    right_ne_zero_of_mul (signedSide_ne_zero hσ0 hzero (hsub hz))
  obtain ⟨lw, hlw, hlwe, hlwr, hlw0⟩ := h.exists_log_sideRatio hA' hp hw fun z hz =>
    right_ne_zero_of_mul (signedSide_ne_zero hσ0' hzero' (hsub hz))
  have hl₀ : ∀ z ∈ openStarDiff K (Finset.univ.image p),
      Complex.exp (Lw z - Lv z) = cornerNormal A' (g w) z / cornerNormal A (g v) z := by
    intro z hz
    rw [Complex.exp_sub, hLve z hz, hLwe z hz,
      div_div_div_cancel_right₀ (h.openStarDiff_spec hAu hp hu hz).2]
  obtain ⟨c, hc⟩ := h.exists_edgeConst hA hp hv hw hvw hzero hσ hA' hzero' hσ' hr hr3 hΛ hΛe
    (l₀ := fun z => Lw z - Lv z) (hL.continuousOn_snd.sub hL.continuousOn_fst) hl₀ hlv hlve
    hlw hlwe
  refine ⟨c, fun ρ hρ => h.two_pi_mul_sideTurns hp hu hAu hv hw hA hA' hσ0' hν hΨ
    hL.continuousOn_fst hLve hL.continuousOn_snd hLwe hlw hlwe hlvr hlwr hc hρ,
    fun z hz h1 h2 => ?_⟩
  have := hc z hz
  rw [hlv0 z hz h1, hlw0 z hz h2] at this
  linear_combination this

omit [FiniteDimensional ℝ E] h [NormedSpace ℝ E] [NormedAddCommGroup E] hp in
include hv hw in
/-- The side lies in the triangle. -/
theorem pair_subset_image : ({v, w} : Finset E) ⊆ Finset.univ.image p :=
  Finset.insert_subset (by simpa using hv) (Finset.singleton_subset_iff.2 (by simpa using hw))

include hp hv hw in
/-- The pair of the plane points of a triangle over the middle of a side is not empty. -/
theorem IsSetting.exists_mem_planePair :
    ∃ Q, Q ∈ planePair K X (chartHalf g) v w (Finset.univ.image p) := by
  obtain ⟨κ₀, A₀, hA₀⟩ : ∃ κ A, IsCornerFrame X (g v) κ A p := by
    obtain ⟨i, rfl⟩ := id hv
    exact h.exists_cornerFrame hp i
  obtain ⟨y, y', hab, -⟩ := h.exists_planePoints hA₀ hp hv
    (by simp [Finset.card_image_of_injective _ hp.1])
  rw [inter_assoc] at hab
  obtain ⟨Q, hQ, -⟩ := (h.bijOn_fibrePoint_middle hp ((restrict K X).down_closed hp.2
      (pair_subset_image hv hw) (Finset.insert_nonempty _ _))
    (pair_subset_image hv hw) (mem_of_mem_range hp hv)).surjOn
      (show y ∈ _ by rw [hab]; exact mem_insert y _)
  exact ⟨Q, hQ⟩

variable {U U' : Set (SheetSpace hS t₀)} {a b a' b' : SheetSpace hS t₀ × ℝ → Fin 4 → ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The turnings over both cores.**  Off the boundary the two products differ by the
exponential of the logarithm added up over the pairs. -/
theorem IsSetting.eventually_segTurn_sub
    (hC : IsCutSurface X (regionAt X x₀) (sheetSurface hS t₀) (sheetProj hS t₀)) (hvX : v ∈ X)
    (hwX : w ∈ X) (hA : IsSheetFrame X (g v) κ A) (hA' : IsSheetFrame X (g w) κ' A')
    (hev : IsSideEnd oW X K g hS t₀ P t v κ A U a b)
    (hew : IsSideEnd oW X K g hS t₀ P t w κ' A' U' a' b') {y₁ y₂ : SheetSpace hS t₀}
    (hseg : ∀ z ∈ segment ℝ y₁ y₂,
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t v) ∧
      z ∈ (sheetSurface hS t₀).space ∩ starOpen (sheetSurface hS t₀) (cornerLift hS t₀ t w) ∧
      z ∉ ((sheetSurface hS t₀).boundary 2).space)
    (hP : ∀ z ∈ segment ℝ y₁ y₂, IsPushOffAt W.space X (sheetSurface hS t₀).space
      ((sheetSurface hS t₀).boundary 2).space (sheetProj hS t₀) P z)
    (hr : r ∈ (restrict K X).faces)
    (hrs : ∀ z ∈ segment ℝ y₁ y₂, ∃ s ∈ K.faces, r ⊆ s ∧ sheetProj hS t₀ z ∈ openFace s)
    {D : Set E} (hD : ∀ y ∈ openStarDiff K r, y ∉ X → y ∈ D) {Λ : E → ℂ} (hΛ : ContinuousOn Λ D)
    (hΛe : ∀ y ∈ D, LineField.planeCoord (cornerCoord A (g v) y) ∈ sheetCore κ →
      LineField.planeCoord (cornerCoord A' (g w) y) ∈ sheetCore κ' →
        cornerNormal A' (g w) y = cornerNormal A (g v) y * Complex.exp (Λ y)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (∀ z ∈ segment ℝ y₁ y₂, ∀ y ∈ P z s, y ∈ openStarDiff K r ∧
        LineField.planeCoord (cornerCoord A (g v) y) ∈ sheetCore κ ∧
        LineField.planeCoord (cornerCoord A' (g w) y) ∈ sheetCore κ') ∧
      Complex.segTurn (cornerProduct (frameCube (g w) A') κ' U' a' b' P s) y₁ y₂ -
          Complex.segTurn (cornerProduct (frameCube (g v) A) κ U a b P s) y₁ y₂ =
        pairIm Λ (P y₂ s) - pairIm Λ (P y₁ s) := by
  set S := segment ℝ y₁ y₂
  have hS' : IsCompact S := by
    show IsCompact (segment ℝ y₁ y₂)
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hSB : Disjoint S ((sheetSurface hS t₀).boundary 2).space :=
    disjoint_left.2 fun z hz => (hseg z hz).2.2
  obtain ⟨ε, hl⟩ := hev.lift
  obtain ⟨ε', hl'⟩ := hew.lift
  filter_upwards [h.eventually_pairs_star hS' (fun z hz => (hseg z hz).1.1) hP hrs,
    hev.chart.eventually_pairProduct hC hS' (fun z hz => (hseg z hz).1) hSB hP (U := W.space)
      (fun _ _ => self_mem_nhdsWithin),
    hew.chart.eventually_pairProduct hC hS' (fun z hz => (hseg z hz).2.1) hSB hP (U := W.space)
      (fun _ _ => self_mem_nhdsWithin),
    eventually_cornerProduct_eq hev.chart hC hl hS' (fun z hz => (hseg z hz).1) hP hSB,
    eventually_cornerProduct_eq hew.chart hC hl' hS' (fun z hz => (hseg z hz).2.1) hP hSB]
    with s hstar ⟨hmem, hcont, hne, hlift⟩ ⟨hmem', _, _, _⟩ heq heq'
  have hcore : ∀ z ∈ S, ∀ y ∈ P z s, y ∈ openStarDiff K r ∧
      LineField.planeCoord (cornerCoord A (g v) y) ∈ sheetCore κ ∧
      LineField.planeCoord (cornerCoord A' (g w) y) ∈ sheetCore κ' := fun z hz y hy => by
    obtain ⟨-, hyX, ⟨hyO, hyW⟩, hyc⟩ := hmem z hz y hy
    obtain ⟨-, -, ⟨hyO', -⟩, hyc'⟩ := hmem' z hz y hy
    exact ⟨mem_openStarDiff_of_notMem h.fullSet_eq hr (hstar z hz y hy).1 hyX,
      (h.mem_coreRegion_frameCube hvX hA ⟨hyO, hyW⟩).1 hyc,
      (h.mem_coreRegion_frameCube hwX hA' ⟨hyO', hyW⟩).1 hyc'⟩
  refine ⟨hcore, ?_⟩
  have hVD : ∀ z ∈ S, ∀ y ∈ P z s, y ∈ D := fun z hz y hy =>
    hD y (hcore z hz y hy).1 (hmem z hz y hy).2.1
  let L : SheetSpace hS t₀ → ℂ := fun z =>
    Sym2.lift ⟨fun y y' => Λ y + Λ y', fun _ _ => add_comm _ _⟩ (P z s)
  have hLc : ContinuousOn L S := continuousOn_pairFun (fun y y' => Λ y + Λ y')
    (fun _ _ => add_comm _ _)
    ((hΛ.comp continuousOn_fst fun q hq => hq.1).add (hΛ.comp continuousOn_snd fun q hq => hq.2))
    hlift hVD
  have hLim : ∀ z, (L z).im = pairIm Λ (P z s) := fun z => by
    simp only [L]
    induction P z s using Sym2.ind with
    | _ y y' => simp
  rw [← hLim, ← hLim, Complex.segTurn_mul_exp (hcont.congr heq) (fun z hz => heq z hz ▸ hne z hz)
    hLc fun z hz => ?_, add_sub_cancel_left]
  rw [heq' z hz, heq z hz]
  simp only [L]
  induction hπ : P z s using Sym2.ind with
  | _ y y' =>
    have hy : y ∈ P z s := hπ ▸ Sym2.mem_mk_left _ _
    have hy' : y' ∈ P z s := hπ ▸ Sym2.mem_mk_right _ _
    obtain ⟨-, h1, h2⟩ := hcore z hz y hy
    obtain ⟨-, h1', h2'⟩ := hcore z hz y' hy'
    rw [pairProduct_mk, pairProduct_mk, normalPair, normalPair,
      h.normalCoord_frameCube hwX hA' (hmem' z hz y hy).2.2.1,
      h.normalCoord_frameCube hwX hA' (hmem' z hz y' hy').2.2.1,
      h.normalCoord_frameCube hvX hA (hmem z hz y hy).2.2.1,
      h.normalCoord_frameCube hvX hA (hmem z hz y' hy').2.2.1,
      hΛe y (hVD z hz y hy) h1 h2, hΛe y' (hVD z hz y' hy') h1' h2', Sym2.lift_mk, Complex.exp_add]
    ring

end Canon.ShadowRow

end
