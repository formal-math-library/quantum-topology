/-
The glued surface of two merging sheets with its two projections.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleSheets
import Canon.Lemmas.RiemannSurface.StripGluing
import Canon.Lemmas.RiemannSurface.BranchedAtlas

/-!
# The glued surface of two merging sheets

At a pair of discs and a parameter of the deformations the surface over the completed deformed
projection in which the inner parts of the two sheets are replaced by their double cover carries a
projection to the strip and, for a family of sections, a map to the diagram: those of the old
source off the inner parts and of the piece of the half-plane.  Over a point off the inner half
disc the fibre is the old one, and over a point of it the two old points on the sheets are
replaced by the points of the double cover over it.

## Main definitions

* `BorderedFloer.Strips.East.DoublePair.IsGlued`: the surface.
* `BorderedFloer.Strips.East.DoublePair.gluedProj`, `DoublePair.gluedCurve`: its two projections.
* `BorderedFloer.Strips.East.DoublePair.gluedEast`: its punctures at east infinity.

## Main results

* `BorderedFloer.Strips.East.DoublePair.exists_isGlued`: the surface exists.
* `BorderedFloer.Strips.East.DoublePair.IsGlued.continuous_gluedCurve`: the map is continuous.
* `BorderedFloer.Strips.East.DoublePair.IsGlued.fibre_of_far`,
  `BorderedFloer.Strips.East.DoublePair.IsGlued.fibre_of_near`: the fibres.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover DiscBranchedCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East.DoublePair

private theorem exists_surface_of_stripMap {X : Type} [TopologicalSpace X] [CompactSpace X]
    {w : X → ℂ} {Pm Pp : Set X} {R r p q : ℝ} {c : ℂ → ℂ} {σ : Bool → ℂ → X}
    (hw : ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
      @BorderedRiemannSurface X _ C ∧ @IsStripMap X _ C w Pm Pp)
    (hσ : IsSheetPair (completion w Pm Pp) R c σ) (hr : 0 < r) (hrR : 3 * r ≤ R) (hp : 0 < p)
    (hq : 0 < q) (hpr : 8 * p < r) (hqr : 8 * q < r) :
    let A := {a : X | ∀ k, a ∉ σ k '' (ball 0 r ∩ {w : ℂ | 0 ≤ w.im})}
    let B := doublePiece p q (2 * r)
    (∀ a ∉ Pm ∪ Pp, (w a).re ∈ Icc (0 : ℝ) 1) ∧ Disjoint Pm Pp ∧
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : ChartedSpace (EuclideanHalfSpace 2) X')
      (f' : X' → ℂ) (i : X → X') (j : ℂ → X'),
      CompactSpace X' ∧ BorderedRiemannSurface X' ∧ IsDiscMap f' ∧ IsNowhereConstant f' ∧
      (∀ x, x ∈ (𝓡∂ 2).boundary X' ↔ ‖f' x‖ = 1) ∧
      ContinuousOn i A ∧ ContinuousOn j B ∧ InjOn i A ∧ InjOn j B ∧
      (∀ x, (∃ a ∈ A, i a = x) ∨ ∃ z ∈ B, j z = x) ∧
      (∀ a ∈ A, f' (i a) = completion w Pm Pp a) ∧
      (∀ z ∈ B, f' (j z) = c (doubleCover p q z)) ∧
      (∀ a ∈ A, ∀ z ∈ B, i a = j z ↔
        r ≤ ‖doubleCover p q z‖ ∧ a = σ (sheetIndex p q z) (doubleCover p q z)) ∧
      (∀ O : Set X, IsOpen O →
        (∀ k, Disjoint O (σ k '' (closedBall 0 r ∩ {w | 0 ≤ w.im}))) → IsOpen (i '' O)) ∧
      ∀ O : Set ℂ, IsOpen O →
        IsOpen (j '' {z ∈ B | z ∈ O ∧ ‖doubleCover p q z‖ < 2 * r}) := by
  obtain ⟨C, hC, hw⟩ := hw
  intro A B
  refine ⟨hw.strip, hw.disjoint, ?_⟩
  obtain ⟨X', tX', f, i, j, hT, hcpt, hbp, hic, hjc, hii, hji, hrest⟩ :=
    exists_doubleSurface hw.isDiscMap hw.isNowhereConstant hσ hr hrR hp hq hpr hqr
  obtain ⟨C', hC', hf, hnc, hbd⟩ := hbp.exists_borderedRiemannSurface
  exact ⟨X', tX', C', f, i, j, hcpt, hC', hf, hnc, hbd, hic, hjc, hii, hji, hrest⟩

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (D : DoublePair M t₀)

/-- The old source off the inner parts of the two sheets. -/
def outer : Set X :=
  {a | ∀ k, a ∉ D.sheet k '' (ball 0 D.gluingRadius ∩ {w | 0 ≤ w.im})}

/-- The piece of the half-plane that is glued in. -/
def piece (s : ℝ × ℝ) : Set ℂ :=
  doublePiece s.1 s.2 (2 * D.gluingRadius)

/-- The gluing radius is a third of the inner radius. -/
theorem gluingRadius_spec :
    0 < D.gluingRadius ∧ 3 * D.gluingRadius = D.cut.rIn ∧ D.cut.rIn < D.radius := by
  refine ⟨div_pos D.cut.rIn_pos (by norm_num), ?_, D.cut.rIn_lt_rOut.trans D.cut_lt⟩
  rw [gluingRadius]
  ring

/-- The punctures at the two ends stay. -/
theorem mem_outer_of_puncture {a : X} (ha : a ∈ Pm ∪ Pp) : a ∈ D.outer := by
  rintro k ⟨w, hw, rfl⟩
  refine D.sheet_notMem k ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw.1).trans_le ?_), hw.2⟩ ha
  obtain ⟨h1, h2, h3⟩ := D.gluingRadius_spec
  linarith

/-- The old source off the inner parts is closed. -/
theorem isClosed_outer : IsClosed D.outer := by
  obtain ⟨h1, h2, h3⟩ := D.gluingRadius_spec
  rw [show D.outer = (⋃ k, D.sheet k '' (ball 0 D.gluingRadius ∩ {w | 0 ≤ w.im} ∩ univ))ᶜ by
    ext; simp [outer]]
  exact (isOpen_iUnion fun k =>
    D.isOpen_sheet_image k (by linarith) isOpen_univ).isClosed_compl

/-- The surface glued at the parameter `b`, with the shift `β` and the small numbers `s`: `i` on
the old source off the inner parts and `j` on the piece. -/
structure IsGlued (b : M.data.Parameter) (β : ℝ) (s : ℝ × ℝ) {X' : Type} [TopologicalSpace X']
    [ChartedSpace (EuclideanHalfSpace 2) X'] (f : X' → ℂ) (i : X → X') (j : ℂ → X') : Prop where
  /-- The numbers are small. -/
  small : 0 < s.1 ∧ 0 < s.2 ∧ 8 * s.1 < D.gluingRadius ∧ 8 * s.2 < D.gluingRadius
  /-- The discs are small. -/
  radius_le : D.radius ≤ 1 / 2
  /-- The deformed projection on the sheets. -/
  shift : ∀ k, ∀ w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im},
    M.data.deform b (D.sheet k w) = eastPoint (t₀ + β) w
  /-- The deformed projection lies over the strip. -/
  strip : ∀ a ∉ Pm ∪ Pp, (M.data.deform b a).re ∈ Icc (0 : ℝ) 1
  /-- The two ends are different. -/
  disjoint : Disjoint Pm Pp
  /-- The glued space is a surface. -/
  surface : CompactSpace X' ∧ BorderedRiemannSurface X'
  /-- It lies over the disc. -/
  isDiscMap : IsDiscMap f ∧ IsNowhereConstant f
  /-- Its boundary lies over the circle. -/
  boundary_iff : ∀ q, q ∈ (𝓡∂ 2).boundary X' ↔ ‖f q‖ = 1
  /-- The map of the old part is continuous. -/
  continuousOn_left : ContinuousOn i D.outer
  /-- That of the piece is continuous. -/
  continuousOn_right : ContinuousOn j (D.piece s)
  /-- The map of the old part is injective. -/
  injOn_left : InjOn i D.outer
  /-- That of the piece is injective. -/
  injOn_right : InjOn j (D.piece s)
  /-- The two parts cover the surface. -/
  covers : ∀ x, (∃ a ∈ D.outer, i a = x) ∨ ∃ z ∈ D.piece s, j z = x
  /-- The cover of the disc on the old part. -/
  map_left : ∀ a ∈ D.outer, f (i a) = completion (M.data.deform b) Pm Pp a
  /-- The cover of the disc on the piece. -/
  map_right : ∀ z ∈ D.piece s, f (j z) = toDisc (eastPoint (t₀ + β) (doubleCover s.1 s.2 z))
  /-- The points that are identified. -/
  eq_iff : ∀ a ∈ D.outer, ∀ z ∈ D.piece s, i a = j z ↔
    D.gluingRadius ≤ ‖doubleCover s.1 s.2 z‖ ∧
      a = D.sheet (sheetIndex s.1 s.2 z) (doubleCover s.1 s.2 z)
  /-- Open sets off the closed inner parts stay open. -/
  isOpen_left : ∀ O : Set X, IsOpen O →
    (∀ k, Disjoint O (D.sheet k '' (closedBall 0 D.gluingRadius ∩ {w | 0 ≤ w.im}))) →
      IsOpen (i '' O)
  /-- Open sets of the inside of the piece stay open. -/
  isOpen_right : ∀ O : Set ℂ, IsOpen O →
    IsOpen (j '' {z ∈ D.piece s | z ∈ O ∧ ‖doubleCover s.1 s.2 z‖ < 2 * D.gluingRadius})

/-- The projection to the strip of a map to the disc. -/
def gluedProj {X' : Type} (f : X' → ℂ) (x : X') : ℂ :=
  stripInv (-Complex.I * f x)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

open scoped Classical in
/-- The map to the diagram of a family on the glued surface. -/
def gluedCurve (s : ℝ × ℝ) (η : Fin M.cover.size → TR.StripSections 1 p) {X' : Type}
    (i : X → X') (j : ℂ → X') (x : X') : H.Surface :=
  if h : ∃ a ∈ D.outer, i a = x then D.outerCurve s η h.choose
  else D.innerCurve s η (Function.invFunOn j (D.piece s) x)

/-- The punctures at east infinity of the glued surface. -/
def gluedEast (s : ℝ × ℝ) {X' : Type} (i : X → X') (j : ℂ → X') : Set X' :=
  i '' (E ∩ D.outer) ∪ j '' {z | z = (s.1 : ℂ) ∨ (D.right ≠ 0 ∧ z = -(s.2 : ℂ))}

variable {D} {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}

/-- **The surface exists.** -/
theorem exists_isGlued [CompactSpace X] (hEb : E ⊆ (𝓡∂ 2).boundary X)
    (hb : b ∈ M.params) (hR : D.radius ≤ 1 / 2) (hp : 0 < s.1) (hq : 0 < s.2)
    (hpr : 8 * s.1 < D.gluingRadius) (hqr : 8 * s.2 < D.gluingRadius)
    (hw : let w := M.data.deform b
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        @BorderedRiemannSurface X _ C ∧ @IsStripMap X _ C w Pm Pp) :
    ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X')
      (_ : ChartedSpace (EuclideanHalfSpace 2) X') (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
      D.IsGlued b β s f i j := by
  obtain ⟨β, hβ, hpair⟩ := D.exists_isSheetPair hEb hb hR
  obtain ⟨hr, hr3, -⟩ := D.gluingRadius_spec
  obtain ⟨hstrip, hdisj, X', tX', C', f, i, j, hcpt, hC', hf, hnc, hbd, hic, hjc, hii, hji, hcov,
    hfi, hfj, hij, hio, hjo⟩ := exists_surface_of_stripMap hw hpair hr hr3.le hp hq hpr hqr
  exact ⟨β, X', tX', C', f, i, j, ⟨⟨hp, hq, hpr, hqr⟩, hR, hβ, hstrip, hdisj, ⟨hcpt, hC'⟩,
    ⟨hf, hnc⟩, hbd, hic, hjc, hii, hji, hcov, hfi, hfj, hij, hio, hjo⟩⟩

namespace IsGlued

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] {f : X' → ℂ}
  {i : X → X'} {j : ℂ → X'} (h : D.IsGlued b β s f i j)
include h

/-- The cover of a point of the piece is in the half disc. -/
theorem doubleCover_mem {z : ℂ} (hz : z ∈ D.piece s) :
    doubleCover s.1 s.2 z ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} := by
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  exact ⟨mem_ball_zero_iff.2 (hz.2.2.trans_lt (by linarith)),
    doubleCover_im_nonneg h.small.1.le h.small.2.1.le hz.1⟩

/-- A point of the moved half disc lies over the strip. -/
theorem re_eastPoint_mem {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im}) :
    (eastPoint (t₀ + β) w).re ∈ Icc (0 : ℝ) 1 :=
  eastPoint_mem_strip _ ((mem_ball_zero_iff.1 hw.1).le.trans (by linarith [h.radius_le])) hw.2

/-- A point of the old source that is identified with one of the piece. -/
theorem sheetRoot_of_eq {a : X} (ha : a ∈ D.outer) {z : ℂ} (hz : z ∈ D.piece s)
    (he : i a = j z) :
    D.gluingRadius ≤ ‖doubleCover s.1 s.2 z‖ ∧
      a = D.sheet (sheetIndex s.1 s.2 z) (doubleCover s.1 s.2 z) ∧
      z = sheetRoot s.1 s.2 (sheetIndex s.1 s.2 z) (doubleCover s.1 s.2 z) := by
  obtain ⟨h1, h2⟩ := (h.eq_iff a ha z hz).1 he
  obtain ⟨hp, hq, hpr, hqr⟩ := h.small
  exact ⟨h1, h2, eq_sheetRoot hp hq hz.1 hz.2.1 (by linarith) (by linarith)⟩

/-- The projection of a point of the old source. -/
theorem gluedProj_left {a : X} (ha : a ∈ D.outer) (haP : a ∉ Pm ∪ Pp) :
    gluedProj f (i a) = M.data.deform b a := by
  rw [gluedProj, h.map_left a ha, IsStripMap.completion_of_notMem haP,
    stripInv_neg_I_mul_toDisc (h.strip a haP)]

/-- The projection of a point of the piece. -/
theorem gluedProj_right {z : ℂ} (hz : z ∈ D.piece s) :
    gluedProj f (j z) = eastPoint (t₀ + β) (doubleCover s.1 s.2 z) := by
  rw [gluedProj, h.map_right z hz,
    stripInv_neg_I_mul_toDisc (h.re_eastPoint_mem (h.doubleCover_mem hz))]

/-- The punctures at the lower end. -/
theorem map_eq_one_iff {x : X'} : f x = 1 ↔ x ∈ i '' Pm := by
  refine ⟨fun hx => ?_, ?_⟩
  · rcases h.covers x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · refine mem_image_of_mem i (by_contra fun hP => ?_)
      rw [h.map_left a ha, completion, if_neg hP] at hx
      split_ifs at hx with hQ
      · norm_num at hx
      · exact (toDisc_ne (h.strip a fun h' => h'.elim hP hQ)).1 hx
    · rw [h.map_right z hz] at hx
      exact absurd hx (toDisc_ne (h.re_eastPoint_mem (h.doubleCover_mem hz))).1
  · rintro ⟨a, ha, rfl⟩
    rw [h.map_left a (D.mem_outer_of_puncture (.inl ha)), completion, if_pos ha]

/-- The punctures at the upper end. -/
theorem map_eq_neg_one_iff {x : X'} : f x = -1 ↔ x ∈ i '' Pp := by
  refine ⟨fun hx => ?_, ?_⟩
  · rcases h.covers x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · refine mem_image_of_mem i (by_contra fun hQ => ?_)
      rw [h.map_left a ha, completion, if_neg hQ] at hx
      split_ifs at hx with hP
      · norm_num at hx
      · exact (toDisc_ne (h.strip a fun h' => h'.elim hP hQ)).2 hx
    · rw [h.map_right z hz] at hx
      exact absurd hx (toDisc_ne (h.re_eastPoint_mem (h.doubleCover_mem hz))).2
  · rintro ⟨a, ha, rfl⟩
    rw [h.map_left a (D.mem_outer_of_puncture (.inr ha)), completion,
      if_neg (fun hP => disjoint_left.1 h.disjoint hP ha), if_pos ha]

/-- A point of the old part is a puncture at an end only if it was one. -/
theorem mem_puncture_left {a : X} (ha : a ∈ D.outer) :
    i a ∈ i '' (Pm ∪ Pp) ↔ a ∈ Pm ∪ Pp :=
  ⟨fun ⟨_, hb', e⟩ => h.injOn_left (D.mem_outer_of_puncture hb') ha e ▸ hb',
    fun ha' => mem_image_of_mem i ha'⟩

/-- No point of the piece is a puncture at an end. -/
theorem notMem_puncture_right {z : ℂ} (hz : z ∈ D.piece s) : j z ∉ i '' (Pm ∪ Pp) := by
  rintro ⟨a, ha, he⟩
  obtain ⟨-, h2, -⟩ := h.sheetRoot_of_eq (D.mem_outer_of_puncture ha) hz he
  exact D.sheet_notMem _ (h.doubleCover_mem hz) (h2 ▸ ha)

/-- The map on the old part. -/
theorem gluedCurve_left (η : Fin M.cover.size → TR.StripSections 1 p) {a : X}
    (ha : a ∈ D.outer) : D.gluedCurve s η i j (i a) = D.outerCurve s η a := by
  classical
  have hex : ∃ a' ∈ D.outer, i a' = i a := ⟨a, ha, rfl⟩
  rw [gluedCurve, dif_pos hex, h.injOn_left hex.choose_spec.1 ha hex.choose_spec.2]

/-- **The map on the piece**, when the constants match. -/
theorem gluedCurve_right {η : Fin M.cover.size → TR.StripSections 1 p}
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η) {z : ℂ} (hz : z ∈ D.piece s) :
    D.gluedCurve s η i j (j z) = D.innerCurve s η z := by
  classical
  by_cases hex : ∃ a ∈ D.outer, i a = j z
  · obtain ⟨a, ha, he⟩ := hex
    obtain ⟨hr1, h2, h3⟩ := h.sheetRoot_of_eq ha hz he
    obtain ⟨hp, hq, hpr, hqr⟩ := h.small
    obtain ⟨hr, hr3, -⟩ := D.gluingRadius_spec
    rw [← he, h.gluedCurve_left η ha, h2, D.outerCurve_sheet_eq hp hq hmatch _
      (h.doubleCover_mem hz).2 (by linarith) (by linarith) (by linarith [hz.2.2]), ← h3]
  · rw [gluedCurve, dif_neg hex,
      h.injOn_right (Function.invFunOn_mem ⟨z, hz, rfl⟩) hz
        (Function.invFunOn_eq ⟨z, hz, rfl⟩)]

/-- **The map is continuous** if it is so on both parts. -/
theorem continuous_gluedCurve [CompactSpace X] {η : Fin M.cover.size → TR.StripSections 1 p}
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η) (hout : ContinuousOn (D.outerCurve s η) D.outer)
    (hin : ContinuousOn (D.innerCurve s η) (D.piece s)) :
    Continuous (D.gluedCurve s η i j) := by
  have := h.surface.2.toT2Space
  refine continuous_iff_isClosed.2 fun S hS => ?_
  have h1 : IsCompact (D.outer ∩ D.outerCurve s η ⁻¹' S) :=
    (hout.preimage_isClosed_of_isClosed D.isClosed_outer hS).isCompact
  have h2 : IsCompact (D.piece s ∩ D.innerCurve s η ⁻¹' S) := by
    have hc := isCompact_doublePiece h.small.1 h.small.2.1 (2 * D.gluingRadius)
    exact hc.of_isClosed_subset (hin.preimage_isClosed_of_isClosed hc.isClosed hS)
      inter_subset_left
  convert ((h1.image_of_continuousOn (h.continuousOn_left.mono inter_subset_left)).union
    (h2.image_of_continuousOn (h.continuousOn_right.mono inter_subset_left))).isClosed using 1
  ext x
  refine ⟨fun hx => ?_, ?_⟩
  · rcases h.covers x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · exact .inl (mem_image_of_mem i ⟨ha, by rwa [mem_preimage, h.gluedCurve_left η ha] at hx⟩)
    · exact .inr (mem_image_of_mem j
        ⟨hz, by rwa [mem_preimage, h.gluedCurve_right hmatch hz] at hx⟩)
  · rintro (⟨a, ⟨ha, hx⟩, rfl⟩ | ⟨z, ⟨hz, hx⟩, rfl⟩)
    · rwa [mem_preimage, h.gluedCurve_left η ha]
    · rwa [mem_preimage, h.gluedCurve_right hmatch hz]

/-- An old point over a point of the moved half disc that is off the outer part is on a sheet. -/
theorem notMem_outer {a : X} (ha : a ∉ D.outer) :
    ∃ k w, w ∈ ball (0 : ℂ) D.gluingRadius ∩ {w | 0 ≤ w.im} ∧ a = D.sheet k w ∧
      M.data.deform b a = eastPoint (t₀ + β) w := by
  simp only [outer, mem_ofPred_eq, not_forall, not_not] at ha
  obtain ⟨k, w, hw, rfl⟩ := ha
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  exact ⟨k, w, hw, rfl, h.shift k w
    ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw.1).trans (by linarith)), hw.2⟩⟩

/-- **The fibre off the inner half disc** is the old one. -/
theorem fibre_of_far {c : ℂ}
    (hc : c ∉ eastPoint (t₀ + β) '' (ball 0 D.gluingRadius ∩ {w | 0 ≤ w.im})) :
    {x | x ∉ i '' (Pm ∪ Pp) ∧ gluedProj f x = c} =
        i '' {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c} ∧
      {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c} ⊆ D.outer := by
  have hsub : {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = c} ⊆ D.outer := fun a ha =>
    by_contra fun hn => by
      obtain ⟨k, w, hw, -, he⟩ := h.notMem_outer hn
      exact hc ⟨w, hw, he.symm.trans ha.2⟩
  refine ⟨Subset.antisymm ?_ ?_, hsub⟩
  · rintro x ⟨hxP, hx⟩
    rcases h.covers x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · have haP : a ∉ Pm ∪ Pp := mt (h.mem_puncture_left ha).2 hxP
      exact mem_image_of_mem i ⟨haP, (h.gluedProj_left ha haP).symm.trans hx⟩
    · rw [h.gluedProj_right hz] at hx
      set w := doubleCover s.1 s.2 z
      have hw := h.doubleCover_mem hz
      have hwr : D.gluingRadius ≤ ‖w‖ := not_lt.1 fun hlt =>
        hc ⟨w, ⟨mem_ball_zero_iff.2 hlt, hw.2⟩, hx⟩
      refine ⟨D.sheet (sheetIndex s.1 s.2 z) w, ⟨D.sheet_notMem _ hw, ?_⟩, ?_⟩
      · rw [h.shift _ w hw, hx]
      · refine (h.eq_iff _ (hsub ⟨D.sheet_notMem _ hw, ?_⟩) z hz).2 ⟨hwr, rfl⟩
        rw [h.shift _ w hw, hx]
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨mt (h.mem_puncture_left (hsub ha)).1 ha.1,
      (h.gluedProj_left (hsub ha) ha.1).trans ha.2⟩

omit [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X'] h in
/-- The roots over a point of the inner half disc are in the piece. -/
theorem root_mem_piece {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.gluingRadius) {z : ℂ} (hi : 0 ≤ z.im)
    (hz : z ≠ 0) (he : doubleCover s.1 s.2 z = w) : z ∈ D.piece s :=
  ⟨hi, hz, by rw [he]; linarith [mem_ball_zero_iff.1 hw, D.gluingRadius_spec.1]⟩

/-- **The fibre over a point of the inner half disc**: the old one with the two points on the
sheets replaced by the points of the double cover. -/
theorem fibre_of_near {w : ℂ} (hw : w ∈ ball (0 : ℂ) D.gluingRadius ∩ {w | 0 ≤ w.im}) :
    let F := {a | a ∉ Pm ∪ Pp ∧ M.data.deform b a = eastPoint (t₀ + β) w}
    let R := {z : ℂ | 0 ≤ z.im ∧ z ≠ 0 ∧ doubleCover s.1 s.2 z = w}
    {x | x ∉ i '' (Pm ∪ Pp) ∧ gluedProj f x = eastPoint (t₀ + β) w} =
        i '' (F \ range fun k => D.sheet k w) ∪ j '' R ∧
      F ∩ D.outer = F \ range (fun k => D.sheet k w) ∧ range (fun k => D.sheet k w) ⊆ F ∧
      Disjoint (i '' (F \ range fun k => D.sheet k w)) (j '' R) := by
  intro F R
  obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
  have hwD : w ∈ ball (0 : ℂ) D.radius ∩ {w | 0 ≤ w.im} :=
    ⟨mem_ball_zero_iff.2 ((mem_ball_zero_iff.1 hw.1).trans (by linarith)), hw.2⟩
  have hrange : range (fun k => D.sheet k w) ⊆ F := by
    rintro _ ⟨k, rfl⟩
    exact ⟨D.sheet_notMem k hwD, h.shift k w hwD⟩
  have hout : F ∩ D.outer = F \ range fun k => D.sheet k w := by
    ext a
    refine ⟨fun ⟨haF, ha⟩ => ⟨haF, fun ⟨k, hk⟩ => ha k ⟨w, hw, hk⟩⟩, fun ⟨haF, ha⟩ => ⟨haF, ?_⟩⟩
    by_contra hn
    obtain ⟨k, w', hw', rfl, he⟩ := h.notMem_outer hn
    exact ha ⟨k, congrArg (D.sheet k) (eastPoint_injective _ (haF.2.symm.trans he))⟩
  refine ⟨Subset.antisymm ?_ ?_, hout, hrange, disjoint_left.2 ?_⟩
  · rintro x ⟨hxP, hx⟩
    rcases h.covers x with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · have haP : a ∉ Pm ∪ Pp := mt (h.mem_puncture_left ha).2 hxP
      exact .inl (mem_image_of_mem i
        (hout.subset ⟨⟨haP, (h.gluedProj_left ha haP).symm.trans hx⟩, ha⟩))
    · rw [h.gluedProj_right hz] at hx
      exact .inr (mem_image_of_mem j ⟨hz.1, hz.2.1, eastPoint_injective _ hx⟩)
  · rintro _ (⟨a, ha, rfl⟩ | ⟨z, ⟨hi, hz, he⟩, rfl⟩)
    · obtain ⟨⟨haP, hd⟩, hao⟩ := hout.symm.subset ha
      exact ⟨mt (h.mem_puncture_left hao).1 haP, (h.gluedProj_left hao haP).trans hd⟩
    · have hzp := root_mem_piece hw.1 hi hz he
      exact ⟨h.notMem_puncture_right hzp, by rw [h.gluedProj_right hzp, he]⟩
  · rintro _ ⟨a, ha, rfl⟩ ⟨z, ⟨hi, hz, he⟩, hza⟩
    obtain ⟨h1, -, -⟩ := h.sheetRoot_of_eq (hout.symm.subset ha).2
      (root_mem_piece (D := D) hw.1 hi hz he) hza.symm
    rw [he] at h1
    exact h1.not_gt (mem_ball_zero_iff.1 hw.1)

end IsGlued

end BorderedFloer.Strips.East.DoublePair
