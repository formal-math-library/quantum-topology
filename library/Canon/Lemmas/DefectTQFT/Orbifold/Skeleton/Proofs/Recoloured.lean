/-
Other colours of ribbon graphs drawn in cubes along the dual of a triangulation.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.AlongCoupons
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Pictures
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Points
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.RibbonPoints

/-!
# Other colours of graphs drawn in cubes

A ribbon graph along the dual of a triangulation is drawn in balls about the points and in tubes
along the lines.  The strands in the cubes are then parts of the ribbons of their lines, and a line
between two points lies in the cubes.  So its colour, and those of the coupons, can be changed
without changing the graph outside.

## Main results

* `DefectTQFT.IsDrawnIn.image_strandPoints_subset`: the strands in a ball are parts of the ribbons of
  their lines.
* `DefectTQFT.IsDrawnIn.ribbonPoints_subset`: the ribbon of an inner line lies in the cubes.
* `DefectTQFT.IsDrawnIn.exists_isAlongDual`: other colours of the lines between two points, and other
  coupons.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set DefectTQFT.SpecialOrbifoldDatum
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := S) (S' := S') W}

/-- The coupon of a graph along the dual of a triangulation is in no other tetrahedron. -/
theorem IsAlongDual.point_eq {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
    {point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3}
    (h : IsAlongDual t G line point) (hn : G.nhd.Nonempty) {c : Fin G.diagram.graph.coupons}
    {s : t.toTriangulation.Simplex 3}
    (hs : G.chart hn (G.diagram.plaque c (1 / 2, 1 / 2)) ∈ t.toTriangulation.simplex s.1) :
    point c = s := by
  have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by
    constructor <;> constructor <;> norm_num
  obtain ⟨y', hy', hx'⟩ := h.chart_plaque_mem hn c hq
  obtain ⟨y₂, hy₂, hx₂⟩ := hs
  obtain ⟨φ, r, -, hφ, hr, -, hc, -⟩ := h
  obtain ⟨⟨y, hy, hyx⟩, hcube⟩ := hc hn c _ hq
  obtain rfl : y₂ = y' := t.toTriangulation.toHomeomorph.injective (hx₂.trans hx'.symm)
  have hκ : ∀ j, coordinates (TriangulationB.ofHomeomorph t.toTriangulation.complex φ)
      (G.chart hn (G.diagram.plaque c (1 / 2, 1 / 2))) ((point c).vertex j) =
      (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex j) := fun j => by
    rw [← hyx]
    exact congrArg (fun z : t.toTriangulation.complex.stdRealization =>
      (z : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex j)) (φ.symm_apply_apply y)
  have hpos : ∀ j, 0 < (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex j) := by
    have h1 := congrArg Prod.fst hcube
    have h2 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hcube
    have h3 := congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hcube
    simp only [inCube, hκ] at h1 h2 h3
    have h2' : (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex 0) +
        (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex 2) -
        (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex 1) -
        (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex 3) = 0 := by
      rcases Int.units_eq_one_or (t.sign (point c)) with h | h <;> rw [h] at h2 <;>
        norm_num at h2 <;> linarith
    have hall : ∀ j, (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex j) =
        (y : Fin t.toTriangulation.numVertices → ℝ) ((point c).vertex 0) := by
      intro j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
    intro j
    refine lt_of_le_of_ne (hy.1.1 _) fun h0 => ?_
    have hz : ∀ w, (y : Fin t.toTriangulation.numVertices → ℝ) w = 0 := fun w => by
      by_cases hw : w ∈ (point c).1
      · obtain ⟨i, rfl⟩ : w ∈ range (point c).vertex :=
          (Finset.range_orderEmbOfFin (point c).1 (point c).2.2).ge hw
        rw [hall i, ← hall j, ← h0]
      · exact hy.2 w hw
    have := hy.1.2
    simp [hz] at this
  by_contra hne
  obtain ⟨v, hv, hvs⟩ : ∃ v ∈ (point c).1, v ∉ s.1 := by
    by_contra! hsub
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
      (s.2.2.trans (point c).2.2.symm).le))
  obtain ⟨i, rfl⟩ : v ∈ range (point c).vertex :=
    (Finset.range_orderEmbOfFin (point c).1 (point c).2.2).ge hv
  have hface : (y₂ : Fin t.toTriangulation.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace ((point c).face i).1 := ⟨hy'.1, fun w hw => by
    by_cases hwc : w ∈ (point c).1
    · rw [show w = (point c).vertex i from by_contra fun h => hw (Finset.mem_erase.2 ⟨h, hwc⟩)]
      exact hy₂.2 _ hvs
    · exact hy'.2 w hwc⟩
  have e : y₂ = y := φ.injective ((hφ _ _ hface).trans (hx'.trans hyx.symm))
  exact (hpos i).ne' (e ▸ hy₂.2 _ hvs)

section Along

variable {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- Which row of lines is at a base of the coupon of a tetrahedron. -/
def baseRow (t : BordismTriangulation W τ τ') (s : t.toTriangulation.Simplex 3)
    (top : Bool) : Bool :=
  top == decide (t.sign s = 1)

/-- The ribbons at a base of a coupon. -/
theorem IsAlongDual.exists_legs (h : IsAlongDual t G line point) (c : Fin G.diagram.graph.coupons)
    (top : Bool) : ∃ b b', G.diagram.graph.legs c top = [b, b'] ∧
      line b.1 = (point c).face (rowFace (baseRow t (point c) top) false) ∧
      line b'.1 = (point c).face (rowFace (baseRow t (point c) top) true) := by
  obtain ⟨φ, r, -, -, -, hl, -⟩ := h
  have h1 := (hl c top).1
  have h2 : legFaces (t.sign (point c)) top = [rowFace (baseRow t (point c) top) false,
      rowFace (baseRow t (point c) top) true] := by
    unfold legFaces baseRow
    by_cases h : t.sign (point c) = 1 <;> cases top <;> simp [h, rowFace]
  rw [List.filter_eq_self.2 fun _ _ => by simp, h2] at h1
  obtain ⟨b, l, e, hb, h1⟩ := List.map_eq_cons_iff.1 h1
  obtain ⟨b', l, rfl, hb', h1⟩ := List.map_eq_cons_iff.1 h1
  obtain rfl := List.map_eq_nil_iff.1 h1
  exact ⟨b, b', e, hb, hb'⟩

variable {M : t.toTriangulation.Simplex 2 → C} {f : PointMaps t M}
  {ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier}
  {tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier}

/-- The coupon in a ball is that of its tetrahedron. -/
theorem IsDrawnIn.isSameCoupon (hG : IsAlongDual t G line point) (hc : AreDualCubes t ball tube)
    (h : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      G.figure)
    (s : t.toTriangulation.Simplex 3) : ∃ hn : G.nhd.Nonempty, IsSameCoupon
      (G.chart hn ∘ unitSquare.domRestrict (G.diagram.plaque (point.symm s)))
      (ball s ∘ unitSquare.domRestrict pictureSquare) := by
  have hw : (ball s ∘ unitSquare.domRestrict pictureSquare, Arrow.mk (f s)) ∈
      (Figure.image (𝓡∂ (2 + 1)) (ball s) ((RibbonDiagramB.id _).comp
        ((pointCoupon _ (f s)).comp (RibbonDiagramB.id _))).figure).2 :=
    ⟨_, by rw [figure_pointCoupon_snd]; exact rfl, rfl, IsSameCoupon.refl _⟩
  rw [← h.part_ball s] at hw
  obtain ⟨hn, _, ⟨c, rfl⟩, -, hs⟩ := (G.mem_figure_snd_iff _).1 hw.1
  obtain ⟨R, hR, -⟩ := id hs
  obtain rfl : c = point.symm s := (point.eq_symm_apply).2 <| hG.point_eq hn <| by
    have hq : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by
      constructor <;> constructor <;> norm_num
    have e := hR (R.symm ⟨_, hq⟩)
    rw [R.apply_symm_apply] at e
    exact mem_of_eq_of_mem e.symm
      (hc.ball_subset s ⟨_, pictureSquare_mem_Icc (R.symm ⟨_, hq⟩).2, rfl⟩)
  exact ⟨hn, hs⟩

/-- The points of the strands in a ball are points of ribbons. -/
theorem IsDrawnIn.exists_mem_ribbonPoints
    (h : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      G.figure)
    (s : t.toTriangulation.Simplex 3) {top j : Bool} {x : W.carrier}
    (hx : x ∈ ball s '' strandPoints top j) : ∃ ρ, x ∈ G.ribbonPoints ρ := by
  rw [← fst_image_pictureStrand] at hx
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
  have hz : DGGPR.pushPoint (ball s) (w.1, w.2.1, w.2.2,
      M (s.face (rowFace (baseRow t s top) j))) ∈ (Figure.image (𝓡∂ (2 + 1)) (ball s)
        ((RibbonDiagramB.id _).comp ((pointCoupon _ (f s)).comp (RibbonDiagramB.id _))).figure).1 :=
    mem_image_of_mem _ ((mem_figure_pointCoupon_iff _ _ _).2 ⟨top, j, hw, rfl⟩)
  rw [← h.part_ball s] at hz
  exact DGGPR.CobordismGraph.exists_mem_ribbonPoints hz.1

/-- The place where a strand is attached to the coupon. -/
def couponPoint (top j : Bool) : unitSquare :=
  ⟨(rowPlace j, level top), by
    cases j <;> cases top <;> constructor <;> constructor <;> norm_num [rowPlace, level]⟩

/-- A ribbon on which a strand of a ball lies is attached to the coupon where the strand ends. -/
theorem exists_leg_of_subset {s : t.toTriangulation.Simplex 3} {c : Fin G.diagram.graph.coupons}
    {top j : Bool} {hn : G.nhd.Nonempty} {R : unitSquare ≃ₜ unitSquare}
    (hR : ∀ q : unitSquare, ball s (pictureSquare q) = G.chart hn (G.diagram.plaque c (R q)))
    (hR2 : ∀ q : unitSquare, ((R q : ℝ × ℝ).2 = 0 ↔ (q : ℝ × ℝ).2 = 0) ∧
      ((R q : ℝ × ℝ).2 = 1 ↔ (q : ℝ × ℝ).2 = 1)) {ρ : Fin G.diagram.graph.ribbons}
    (hρ : ball s '' strandPoints top j ⊆ G.ribbonPoints ρ) :
    ∃ e, (ρ, e) ∈ G.diagram.graph.legs c top ∧ (R (couponPoint top j) : ℝ × ℝ).2 = level top ∧
      G.diagram.strand ρ (level e) = G.diagram.plaque c (R (couponPoint top j)) := by
  obtain ⟨hn', u, hu, hcube, e⟩ := hρ (mem_image_of_mem _ (pictureSquare_mem_strandPoints top j))
  have e' : G.diagram.strand ρ u = G.diagram.plaque c (R (couponPoint top j)) :=
    G.injOn_chart hn (G.support_subset_nhd ⟨G.diagram.strand_mem_support _ hu, hcube⟩)
      (G.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨_, _, (R (couponPoint top j)).2, rfl⟩),
        G.diagram.plaque_mem_openCube _ _ (R (couponPoint top j)).2⟩)
      (e.trans (hR (couponPoint top j)))
  obtain ⟨ε, top', hmem, rfl, htop⟩ :=
    G.diagram.strand_plaque _ _ _ _ hu (R (couponPoint top j)).2 e'
  have hlev : (R (couponPoint top j) : ℝ × ℝ).2 = level top := by
    cases top
    · exact (hR2 _).1.2 rfl
    · exact (hR2 _).2.2 rfl
  obtain rfl : top' = top := by
    have := htop.symm.trans hlev
    cases top' <;> cases top <;> simp_all [level]
  exact ⟨ε, hmem, hlev, e'⟩

/-- **The strands in a ball are parts of the ribbons of their lines.** -/
theorem IsDrawnIn.image_strandPoints_subset (hG : IsAlongDual t G line point)
    (hc : AreDualCubes t ball tube)
    (h : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      G.figure)
    (s : t.toTriangulation.Simplex 3) (top j : Bool) : ball s '' strandPoints top j ⊆
      G.ribbonPoints (line.symm (s.face (rowFace (baseRow t s top) j))) := by
  obtain ⟨hn, R, hR, hR2, hR1⟩ := h.isSameCoupon hG hc s
  have hcont : Continuous (ball s) := (hc.isOrientedCube_ball s).1.continuous
  have hex : ∀ j, ∃ ρ, ball s '' strandPoints top j ⊆ G.ribbonPoints ρ := fun j =>
    DGGPR.CobordismGraph.exists_subset_ribbonPoints ((isCompact_strandPoints top j).image hcont)
      ((isPreconnected_strandPoints top j).image _ hcont.continuousOn)
      ⟨_, mem_image_of_mem _ (pictureSquare_mem_strandPoints top j)⟩
      fun x hx => h.exists_mem_ribbonPoints s hx
  choose ρ hρ using hex
  obtain ⟨b, b', hl, hb, hb'⟩ := hG.exists_legs (point.symm s) top
  obtain ⟨xs, hsort, h01, hatt⟩ := G.diagram.legs_attached (point.symm s) top
  rw [hl] at hatt
  obtain ⟨x, l, hx, h₁, rfl⟩ := List.forall₂_cons_left_iff.1 hatt
  obtain ⟨x', l', hx', h₂, rfl⟩ := List.forall₂_cons_left_iff.1 h₁
  obtain rfl := List.forall₂_nil_left_iff.1 h₂
  have hxx : x < x' := by simpa using hsort.pairwise
  have key : ∀ j, (ρ j = b.1 ∧ (R (couponPoint top j) : ℝ × ℝ) = (x, level top)) ∨
      ρ j = b'.1 ∧ (R (couponPoint top j) : ℝ × ℝ) = (x', level top) := fun j => by
    obtain ⟨ε, hmem, hlev, e'⟩ := exists_leg_of_subset hR hR2 (hρ j)
    rw [hl] at hmem
    have hpl : ∀ {x}, IsLegAt (G.diagram.strand (ρ j)) (G.diagram.framing (ρ j))
        (G.diagram.plaque (point.symm s)) ε top x → x ∈ Icc (0 : ℝ) 1 →
          (R (couponPoint top j) : ℝ × ℝ) = (x, level top) := fun {x} hx hx01 =>
      (G.diagram.plaque_injective _ _ _ _ (R _).2 ⟨hx01, by cases top <;> simp [level]⟩
        (e'.symm.trans hx.1)).2
    rcases List.mem_pair.1 hmem with rfl | rfl
    · exact Or.inl ⟨rfl, hpl hx (Ioo_subset_Icc_self (h01 _ (by simp)))⟩
    · exact Or.inr ⟨rfl, hpl hx' (Ioo_subset_Icc_self (h01 _ (by simp)))⟩
  have hne : (R (couponPoint top false) : ℝ × ℝ) ≠ R (couponPoint top true) := fun e => by
    have := congrArg (fun z : unitSquare => (z : ℝ × ℝ).1) (R.injective (Subtype.ext e))
    norm_num [couponPoint, rowPlace] at this
  have hle : (R (couponPoint top false) : ℝ × ℝ).1 ≤ (R (couponPoint top true) : ℝ × ℝ).1 :=
    hR1 _ _ rfl (by cases top <;> simp [couponPoint, level]) (by norm_num [couponPoint, rowPlace])
  rw [point.apply_symm_apply] at hb hb'
  have hfin : ρ false = b.1 ∧ ρ true = b'.1 := by
    rcases key false with ⟨h₁, e₁⟩ | ⟨h₁, e₁⟩ <;> rcases key true with ⟨h₂, e₂⟩ | ⟨h₂, e₂⟩
    · exact (hne (e₁.trans e₂.symm)).elim
    · exact ⟨h₁, h₂⟩
    · rw [e₁, e₂] at hle
      exact (hxx.not_ge hle).elim
    · exact (hne (e₁.trans e₂.symm)).elim
  cases j
  · rw [← hb, line.symm_apply_apply, ← hfin.1]
    exact hρ false
  · rw [← hb', line.symm_apply_apply, ← hfin.2]
    exact hρ true

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Where a line begins or ends at a point, it is in the row of this base. -/
theorem exists_rowFace_eq (s : t.toTriangulation.Simplex 3) (i : Fin 4) (top : Bool)
    (h : LineBegins t s i ↔ top = true) : ∃ j, rowFace (baseRow t s top) j = i := by
  unfold LineBegins at h
  unfold baseRow
  by_cases hs : t.sign s = 1 <;> cases top <;> fin_cases i <;> simp_all [rowFace]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines in the upper row begin at the point, those in the lower row end there. -/
theorem lineBegins_rowFace (s : t.toTriangulation.Simplex 3) (top j : Bool) :
    LineBegins t s (rowFace (baseRow t s top) j) ↔ top = true := by
  unfold LineBegins baseRow
  by_cases hs : t.sign s = 1 <;> cases top <;> cases j <;> simp [hs, rowFace]

theorem lineHalf_rowFace (b j : Bool) (y : ℝ) :
    lineHalf (rowFace b j) (1 / 2, 1 / 2, y) = (1 / 2, rowPlace j, y) := by
  cases b <;> cases j <;> simp [lineHalf, rowFace, rowPlace, Block.tube, Block.lHalf, Block.rHalf,
    Block.app_rect] <;> norm_num

/-- The core of a tube. -/
def tubeCore : Set (ℝ × ℝ × ℝ) :=
  (fun y => ((1 / 2 : ℝ), (1 / 2 : ℝ), y)) '' Icc (0 : ℝ) 1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The core of a tube meets the strands of its line in the balls at both ends. -/
theorem AreDualCubes.exists_mem_inter (hc : AreDualCubes t ball tube)
    {s : t.toTriangulation.Simplex 3} {top j : Bool}
    (hF : IsInnerLine t (s.face (rowFace (baseRow t s top) j))) :
    (tube (s.face (rowFace (baseRow t s top) j)) '' tubeCore ∩
      ball s '' strandPoints top j).Nonempty := by
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
    constructor <;> refine ⟨?_, ?_, ?_⟩ <;> norm_num
  cases top
  · refine ⟨_, ⟨squeeze true (squeeze true (1 / 2, 1 / 2, 1 / 2)),
      ⟨7 / 8, by norm_num, ?_⟩, rfl⟩, ?_⟩
    · norm_num [squeeze, level]
    · rw [hc.tube_end hF (fun h => by simpa using (lineBegins_rowFace s false j).1 h) hp,
        lineHalf_rowFace]
      exact mem_image_of_mem _ (Or.inr ⟨1 / 2, by norm_num, rfl⟩)
  · refine ⟨_, ⟨squeeze false (1 / 2, 1 / 2, 1 / 2), ⟨1 / 4, by norm_num, ?_⟩, rfl⟩, ?_⟩
    · norm_num [squeeze, level]
    · rw [hc.tube_begin hF ((lineBegins_rowFace s true j).2 rfl) hp, lineHalf_rowFace]
      exact mem_image_of_mem _ (Or.inr ⟨1 / 2, by norm_num, rfl⟩)

/-- **The core of a tube is a part of the ribbon of its line.** -/
theorem IsDrawnIn.image_tubeCore_subset (hG : IsAlongDual t G line point)
    (hc : AreDualCubes t ball tube)
    (h : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      G.figure)
    {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F) :
    tube F '' tubeCore ⊆ G.ribbonPoints (line.symm F) := by
  have hcont : Continuous (tube F) := (hc.isOrientedCube_tube hF).1.continuous
  have hcore : Continuous fun y : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), y) := by fun_prop
  obtain ⟨ρ, hρ⟩ := DGGPR.CobordismGraph.exists_subset_ribbonPoints (G := G)
    ((isCompact_Icc.image hcore).image hcont)
    ((isPreconnected_Icc.image _ hcore.continuousOn).image _ hcont.continuousOn)
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))⟩ fun x hx => by
      rw [← fst_image_verticalStrand] at hx
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hx
      have hz : DGGPR.pushPoint (tube F) (w.1, w.2.1, w.2.2, M F) ∈
          (Figure.image (𝓡∂ (2 + 1)) (tube F)
            (RibbonDiagramB.id (FreeMonoidalCategory.of (M F, true))).figure).1 :=
        mem_image_of_mem _ ((mem_cylinder_of _ _).2 ⟨hw, rfl⟩)
      rw [← h.part_tube hF] at hz
      exact DGGPR.CobordismGraph.exists_mem_ribbonPoints hz.1
  obtain ⟨s, i, hi, hb⟩ := hF.1
  obtain ⟨j, rfl⟩ := exists_rowFace_eq s i true (iff_of_true hb rfl)
  subst hi
  obtain ⟨x, hx, hx'⟩ := hc.exists_mem_inter hF
  rwa [← DGGPR.CobordismGraph.eq_of_mem_ribbonPoints (hρ hx)
    (h.image_strandPoints_subset hG hc s true j hx')]

/-- The end of a ribbon at a coupon is the one that its direction says. -/
theorem IsAlongDual.snd_eq (h : IsAlongDual t G line point) {c : Fin G.diagram.graph.coupons}
    {top : Bool} {b : Fin G.diagram.graph.ribbons × Bool} (hb : b ∈ G.diagram.graph.legs c top) :
    b.2 = (G.diagram.graph.dir b.1 == !top) := by
  obtain ⟨φ, r, -, -, -, hl, -⟩ := h
  have key : ∀ d e top : Bool, ((e == d) == !top) = true → e = (d == !top) := by decide
  exact key _ _ _ ((hl c top).2 b hb)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The balls consist of points of the cubes. -/
theorem ball_subset_cubePoints (s : t.toTriangulation.Simplex 3) :
    ball s '' Icc 0 1 ⊆ cubePoints ball tube :=
  fun _ hx => Or.inl (mem_iUnion.2 ⟨s, hx⟩)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The tubes consist of points of the cubes. -/
theorem tube_subset_cubePoints {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F) :
    tube F '' Icc 0 1 ⊆ cubePoints ball tube :=
  fun _ hx => Or.inr (mem_iUnion₂.2 ⟨F, hF, hx⟩)

/-- **The ribbon of an inner line lies in the balls and tubes**, and it has no free ends. -/
theorem IsDrawnIn.ribbonPoints_subset (hG : IsAlongDual t G line point)
    (hc : AreDualCubes t ball tube)
    (h : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      G.figure)
    {F : t.toTriangulation.Simplex 2} (hF : IsInnerLine t F) :
    (∀ e, ¬G.diagram.graph.IsFree (line.symm F, e)) ∧
      G.ribbonPoints (line.symm F) ⊆ cubePoints ball tube := by
  have hend : ∀ top, ∃ (s : t.toTriangulation.Simplex 3) (j : Bool),
      s.face (rowFace (baseRow t s top) j) = F := by
    rintro (_ | _)
    · obtain ⟨s, i, hi, hb⟩ := hF.2
      obtain ⟨j, hj⟩ := exists_rowFace_eq s i false (by simp [hb])
      exact ⟨s, j, hj ▸ hi⟩
    · obtain ⟨s, i, hi, hb⟩ := hF.1
      obtain ⟨j, hj⟩ := exists_rowFace_eq s i true (by simp [hb])
      exact ⟨s, j, hj ▸ hi⟩
  choose s j hs using hend
  have hleg : ∀ top, ∃ e, (line.symm F, e) ∈ G.diagram.graph.legs (point.symm (s top)) top ∧
      ∃ hn, G.chart hn (G.diagram.strand (line.symm F) (level e)) ∈
        ball (s top) '' strandPoints top (j top) := fun top => by
    obtain ⟨hn, R, hR, hR2, -⟩ := h.isSameCoupon hG hc (s top)
    obtain ⟨e, he, -, h'⟩ := exists_leg_of_subset hR hR2
      (h.image_strandPoints_subset hG hc (s top) top (j top))
    rw [hs] at he h'
    refine ⟨e, he, hn, mem_of_eq_of_mem ((congrArg _ h').trans (hR _).symm)
      (mem_image_of_mem _ (pictureSquare_mem_strandPoints _ _))⟩
  choose e he hn hx using hleg
  have hall : ∀ e', ∃ top, e top = e' := fun e' => by
    have key : ∀ d e' : Bool, (d == !(d == !e')) = e' := by decide
    exact ⟨G.diagram.graph.dir (line.symm F) == !e', (hG.snd_eq (he _)).trans (key _ e')⟩
  have hfree : ∀ e', ¬G.diagram.graph.IsFree (line.symm F, e') := fun e' hf => by
    obtain ⟨top, rfl⟩ := hall e'
    exact hf.2 _ _ (he top)
  have hsub : ∀ top, ball (s top) '' strandPoints top (j top) ⊆ G.ribbonPoints (line.symm F) :=
    fun top => by simpa only [hs] using h.image_strandPoints_subset hG hc (s top) top (j top)
  have hmeet : ∀ top, (tube F '' tubeCore ∩ ball (s top) '' strandPoints top (j top)).Nonempty :=
    fun top => by
      have := hc.exists_mem_inter (s := s top) (j := j top) (top := top) (by rwa [hs])
      rwa [hs] at this
  have hconn : ∀ top, _root_.IsPreconnected (ball (s top) '' strandPoints top (j top)) := fun top =>
    (isPreconnected_strandPoints top (j top)).image _
      (hc.isOrientedCube_ball (s top)).1.continuous.continuousOn
  have hcore : _root_.IsPreconnected (tube F '' tubeCore) :=
    (isPreconnected_Icc.image _ (by fun_prop)).image _
      (hc.isOrientedCube_tube hF).1.continuous.continuousOn
  obtain ⟨x, hx₁, hx₂⟩ := hmeet true
  obtain ⟨y, hy₁, hy₂⟩ := hmeet false
  refine ⟨hfree, (DGGPR.CobordismGraph.ribbonPoints_subset hfree
    ((hcore.union x hx₁ hx₂ (hconn true)).union y (Or.inl hy₁) hy₂ (hconn false))
    (union_subset (union_subset (h.image_tubeCore_subset hG hc hF) (hsub true)) (hsub false))
    (h := hn true)
    (Bool.eq_false_iff.2 fun ha => G.diagram.graph.annular_not_leg _ _ _ _ ha (he true))
    fun e' => ?_).trans (union_subset (union_subset ?_ ?_) ?_)⟩
  · obtain ⟨_ | _, rfl⟩ := hall e'
    · exact Or.inr (hx false)
    · exact Or.inl (Or.inr (hx true))
  · refine (image_mono ?_).trans (tube_subset_cubePoints hF)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨⟨by norm_num, by norm_num, hy.1⟩, by norm_num, by norm_num, hy.2⟩
  · exact (image_mono (strandPoints_subset _ _)).trans (ball_subset_cubePoints _)
  · exact (image_mono (strandPoints_subset _ _)).trans (ball_subset_cubePoints _)


/-- The colours `M'` of the lines at a coupon form the objects at its bases. -/
theorem IsAlongDual.baseColour_eq (h : IsAlongDual t G line point)
    (N : t.toTriangulation.Simplex 2 → C) (c : Fin G.diagram.graph.coupons) (top : Bool) :
    G.diagram.graph.baseColour (fun ρ => N (line ρ)) c top =
      lineProduct (fun i => N ((point c).face i)) (baseRow t (point c) top) := by
  obtain ⟨b, b', hl, hb, hb'⟩ := h.exists_legs c top
  obtain ⟨φ, r, -, -, -, hu, -⟩ := h
  have hu := (hu c top).2
  rw [hl] at hu
  unfold RibbonGraphB.baseColour
  rw [hl]
  refine (congrArg₂ (· ⊗ ·) ((if_pos (hu b (by simp))).trans (congrArg N hb))
    ((if_pos (hu b' (by simp))).trans (congrArg N hb'))).trans ?_
  cases baseRow t (point c) top <;> rfl

/-- **Other colours in cubes.** A graph along the dual of a triangulation that is drawn in cubes may
have other colours and coupons. -/
theorem IsDrawnIn.exists_isAlongDual (hc : AreDualCubes t ball tube)
    (hG : IsAlongDual t G line point) {M M' : t.toTriangulation.Simplex 2 → C}
    (hM : ∀ ρ, G.diagram.colouring.ribbon ρ = M (line ρ)) {f : PointMaps t M}
    (h : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      G.figure)
    (hM' : ∀ F, ¬IsInnerLine t F → M' F = M F) (f' : PointMaps t M') :
    ∃ (G' : DGGPR.CobordismGraph (S := S) (S' := S') W)
      (line' : Fin G'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point' : Fin G'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual t G' line' point' ∧
      (∀ ρ, G'.diagram.colouring.ribbon ρ = M' (line' ρ)) ∧
      (∀ c, Arrow.mk (G'.diagram.colouring.coupon c) = Arrow.mk (f' (point' c))) ∧
      IsDrawnIn ball tube (R := fun F => .of (M' F, true)) (fun s => pointCoupon _ (f' s))
        G'.figure ∧
      ManifoldFigure.part G'.figure (cubePoints ball tube)ᶜ =
        ManifoldFigure.part G.figure (cubePoints ball tube)ᶜ := by
  have hbase (c : Fin G.diagram.graph.coupons) :
      G.diagram.graph.baseColour (fun ρ => M' (line ρ)) c false =
        lineProduct (fun i => M' ((point c).face i)) (!decide (t.sign (point c) = 1)) ∧
      G.diagram.graph.baseColour (fun ρ => M' (line ρ)) c true =
        lineProduct (fun i => M' ((point c).face i)) (decide (t.sign (point c) = 1)) :=
    ⟨(hG.baseColour_eq M' c false).trans (congrArg _ (by simp [baseRow])),
      (hG.baseColour_eq M' c true).trans (congrArg _ (by simp [baseRow]))⟩
  let χ : G.diagram.graph.Colouring C :=
    { ribbon ρ := M' (line ρ)
      coupon c := eqToHom (hbase c).1 ≫ f' (point c) ≫ eqToHom (hbase c).2.symm }
  have hχ : ∀ b, G.diagram.graph.IsFree b → χ.ribbon b.1 = G.diagram.colouring.ribbon b.1 :=
    fun b hb => (hM' _ fun hF => (h.ribbonPoints_subset hG hc hF).1 b.2
      (by rwa [line.symm_apply_apply])).trans (hM b.1).symm
  have hcoupon (c) : Arrow.mk (χ.coupon c) = Arrow.mk (f' (point c)) :=
    (Arrow.mk_eq_mk_iff _ _).2 ⟨(hbase c).1, (hbase c).2, rfl⟩
  have hsame (hn) (c : Fin G.diagram.graph.coupons) :
      IsSameCoupon (ball (point c) ∘ unitSquare.domRestrict pictureSquare)
        (G.chart hn ∘ unitSquare.domRestrict (G.diagram.plaque c)) := by
    obtain ⟨hn, hs⟩ := h.isSameCoupon hG hc (point c)
    rw [point.symm_apply_apply] at hs
    exact hs.symm
  have hrange {s : t.toTriangulation.Simplex 3} {w : unitSquare → W.carrier}
      (hs : IsSameCoupon (ball s ∘ unitSquare.domRestrict pictureSquare) w) :
      range w ⊆ ball s '' Icc 0 1 := by
    rw [hs.range_eq]
    rintro _ ⟨q, rfl⟩
    exact mem_image_of_mem _ (pictureSquare_mem_Icc q.2)
  have hsnd (w : (unitSquare → W.carrier) × Arrow C) (hw : w ∈ (G.recolour χ hχ).figure.2) :
      ∃ hn c, w.2 = Arrow.mk (f' (point c)) ∧
        IsSameCoupon (G.chart hn ∘ unitSquare.domRestrict (G.diagram.plaque c)) w.1 := by
    obtain ⟨hn, _, ⟨c, rfl⟩, e, hs⟩ := (DGGPR.CobordismGraph.mem_figure_snd_iff _ _).1 hw
    exact ⟨hn, c, e.trans (hcoupon c), hs⟩
  have hout (hn) (c : Fin G.diagram.graph.coupons) {w : unitSquare → W.carrier}
      (hs : IsSameCoupon (G.chart hn ∘ unitSquare.domRestrict (G.diagram.plaque c)) w) :
      ¬(range w ∩ (cubePoints ball tube)ᶜ).Nonempty := fun ⟨_, hx, hxK⟩ =>
    hxK (ball_subset_cubePoints _ (hrange ((hsame hn c).trans hs) hx))
  refine ⟨G.recolour χ hχ, line, point, hG, fun _ => rfl, hcoupon,
    ⟨fun s => Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩),
      fun {F} hF => Prod.ext ?_ (Set.ext fun w => ⟨?_, fun ⟨_, h, _⟩ => h.elim⟩)⟩,
    Prod.ext (DGGPR.CobordismGraph.part_recolour_fst_of_eq fun ρ ⟨x, hx, hxK⟩ =>
      (hM' _ fun hF => hxK ((h.ribbonPoints_subset hG hc hF).2
        (by rwa [line.symm_apply_apply]))).trans (hM ρ).symm) (Set.ext fun w => ⟨?_, ?_⟩)⟩
  · exact DGGPR.CobordismGraph.part_recolour_fst (ι := Bool × Bool)
      (A := fun i => pictureStrand i.1 i.2)
      (r := fun i => line.symm (s.face (rowFace (baseRow t s i.1) i.2)))
      (fun z => by simpa [hM, baseRow] using mem_figure_pointCoupon_iff _ (f s) z)
      (fun z => by simpa [χ, baseRow] using mem_figure_pointCoupon_iff _ (f' s) z)
      (fun i => by
        rw [fst_image_pictureStrand]
        exact h.image_strandPoints_subset hG hc s i.1 i.2) (h.part_ball s)
  · rintro ⟨hw, x, hx, hxs⟩
    obtain ⟨hn, c, e, hs⟩ := hsnd w hw
    have hs' := (hsame hn c).trans hs
    obtain rfl : point c = s := by_contra fun hne =>
      (hc.disjoint_ball hne).ne_of_mem (hrange hs' hx) hxs rfl
    exact ⟨_, by rw [figure_pointCoupon_snd]; exact rfl, e, hs'⟩
  · rintro ⟨w₀, hw₀, e, hs⟩
    rw [figure_pointCoupon_snd] at hw₀
    obtain rfl := hw₀
    obtain ⟨hn, hs'⟩ := h.isSameCoupon hG hc s
    exact ⟨(DGGPR.CobordismGraph.mem_figure_snd_iff _ _).2 ⟨hn, _, ⟨point.symm s, rfl⟩,
      e.trans ((hcoupon _).trans (by rw [point.apply_symm_apply])).symm, hs'.trans hs⟩,
      w.1 (couponPoint true true), mem_range_self _, hrange hs (mem_range_self _)⟩
  · exact DGGPR.CobordismGraph.part_recolour_fst (ι := Unit) (A := fun _ => verticalStrand (1 / 2))
      (r := fun _ => line.symm F) (fun z => (mem_cylinder_of (M F) z).trans (by simp [hM]))
      (fun z => (mem_cylinder_of (M' F) z).trans (by simp [χ]))
      (fun _ => by
        rw [fst_image_verticalStrand]
        exact h.image_tubeCore_subset hG hc hF) (h.part_tube hF)
  · rintro ⟨hw, hne⟩
    obtain ⟨hn, c, -, hs⟩ := hsnd w hw
    have hm := (G.mem_figure_snd_iff (w.1, Arrow.mk (G.diagram.colouring.coupon c))).2
      ⟨hn, _, ⟨c, rfl⟩, rfl, hs⟩
    obtain ⟨_, h, -⟩ := (congrArg Prod.snd (h.part_tube hF)).subset ⟨hm, hne⟩
    exact h.elim
  · rintro ⟨hw, hne⟩
    obtain ⟨hn, c, -, hs⟩ := hsnd w hw
    exact (hout hn c hs hne).elim
  · rintro ⟨hw, hne⟩
    obtain ⟨hn, _, ⟨c, rfl⟩, -, hs⟩ := (G.mem_figure_snd_iff w).1 hw
    exact (hout hn c hs hne).elim

end Along

end DefectTQFT

end
