/-
Balls about the coupons and tubes along the ribbons of a graph along the dual of a triangulation.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Cubes
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.CouponRegion
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.FigureParts
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.RibbonTubes
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.TubeCube
import Canon.Lemmas.RibbonDiagram.FigureAt

/-!
# Balls and tubes along the dual of a triangulation

The coupons of a graph along the dual of a triangulation are standard in balls, if the legs continue
them smoothly, and these balls are joined by tubes along the ribbons.

## Main results

* `DefectTQFT.exists_couponBalls`: disjoint balls about the coupons, each in its tetrahedron.
* `DefectTQFT.exists_lineTubes`: tubes along the lines between them.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open DefectTQFT.SpecialOrbifoldDatum (legFaces)
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

/-- The place of a face among those at one side of a coupon. -/
theorem exists_get_eq {α β : Type*} {L : List α} {g : α → β} {φ : Fin 4 → β} {ε : ℤˣ} {top : Bool}
    (hL : L.map g = (legFaces ε top).map φ) {i : Fin 4}
    (hi : top = true ↔ (ε = 1 ↔ i = 1 ∨ i = 3)) :
    ∃ l : Fin L.length, g (L.get l) = φ i ∧ (l : ℕ) = if i = 1 ∨ i = 2 then 0 else 1 := by
  have h : ∃ l : Fin (legFaces ε top).length,
      (legFaces ε top).get l = i ∧ (l : ℕ) = if i = 1 ∨ i = 2 then 0 else 1 := by
    obtain rfl | rfl := Int.units_eq_one_or ε <;> cases top <;> revert i <;> decide
  obtain ⟨l, rfl, hl⟩ := h
  have hlen : L.length = (legFaces ε top).length := by simpa using congrArg List.length hL
  refine ⟨l.cast hlen.symm, ?_, hl⟩
  have := List.getElem_of_eq hL (i := l) (by simp [hlen])
  simpa using this

/-- Two places among the quarters, from left to right. -/
theorem place_eq {n : ℕ} (hn : n = 2) {x : Fin n → ℝ} (hm : StrictMono x)
    (hx : ∀ i, x i = 1 / 4 ∨ x i = 3 / 4) (i : Fin n) : x i = (2 * i + 1) / 4 := by
  subst hn
  have h := hm (show (0 : Fin 2) < 1 by decide)
  have h0 : x 0 = 1 / 4 := (hx 0).resolve_right fun h0 => by rcases hx 1 with h1 | h1 <;> linarith
  have h1 : x 1 = 3 / 4 := (hx 1).resolve_left fun h1 => by linarith
  fin_cases i
  · exact h0.trans (by norm_num)
  · exact h1.trans (by norm_num)

section Graph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := S) (S' := S') W}
  {line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- The lines at a coupon along the dual of a triangulation, from left to right; they run
upwards. -/
theorem map_legs_eq (h : IsAlongDual t G line point) (c : Fin G.diagram.graph.coupons)
    (top : Bool) : (G.diagram.graph.legs c top).map (fun b => line b.1) =
        (legFaces (t.sign (point c)) top).map (point c).face ∧
      ∀ b ∈ G.diagram.graph.legs c top, G.diagram.graph.upward b (!top) = true := by
  obtain ⟨φ, r, -, -, -, hl, -⟩ := h
  obtain ⟨h1, h2⟩ := hl c top
  rw [List.filter_eq_self.2 fun _ _ => by simp] at h1
  exact ⟨h1, h2⟩

/-- Two lines are at each side of a coupon along the dual of a triangulation. -/
theorem length_legs_eq (h : IsAlongDual t G line point) (c : Fin G.diagram.graph.coupons)
    (top : Bool) : (G.diagram.graph.legs c top).length = 2 := by
  have hl := congrArg List.length (map_legs_eq h c top).1
  rw [List.length_map, List.length_map] at hl
  rw [hl, legFaces]
  split_ifs <;> rfl

/-- The leg of a coupon along the line dual to a face. -/
theorem exists_leg (h : IsAlongDual t G line point) {s : t.toTriangulation.Simplex 3} {i : Fin 4}
    {top : Bool} (hi : top = true ↔ LineBegins t s i) :
    ∃ l : Fin (G.diagram.graph.legs (point.symm s) top).length,
      (G.diagram.graph.legs (point.symm s) top).get l =
        (line.symm (s.face i), G.diagram.graph.dir (line.symm (s.face i)) ^^ top) ∧
      (l : ℕ) = if i = 1 ∨ i = 2 then 0 else 1 := by
  obtain ⟨h1, h2⟩ := map_legs_eq h (point.symm s) top
  rw [point.apply_symm_apply] at h1
  obtain ⟨l, hl, hl'⟩ := exists_get_eq h1 hi
  refine ⟨l, Prod.ext (line.eq_symm_apply.2 hl) ?_, hl'⟩
  have h3 := h2 _ (List.get_mem _ l)
  rw [RibbonGraphB.upward, line.eq_symm_apply.2 hl] at h3
  revert h3
  cases ((G.diagram.graph.legs (point.symm s) top).get l).2 <;>
    cases G.diagram.graph.dir (line.symm (s.face i)) <;> cases top <;> simp

/-- The coupons are standard in disjoint balls, each in its tetrahedron. -/
theorem exists_couponBalls (h : IsAlongDual t G line point) (hs : G.diagram.HasSmoothCoupons)
    (hn : G.nhd.Nonempty) :
    ∃ (x : ∀ c top, Fin (G.diagram.graph.legs c top).length → ℝ)
      (K : Fin G.diagram.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
      (κ : ∀ c top, Fin (G.diagram.graph.legs c top).length → ℝ → ℝ),
      (∀ c, IsCouponBall G.diagram c (x c) (G.nhd ∩ openCube) (K c) (κ c)) ∧
      (Pairwise fun c c' => Disjoint (range (K c)) (range (K c'))) ∧
      (∀ c top, StrictMono (x c top)) ∧ (∀ c top i, x c top i = (2 * i + 1) / 4) ∧
      ∀ c p, G.chart hn (K c p) ∈ t.toTriangulation.simplex (point c).1 := by
  choose O hO hOG hcO hOs using exists_couponRegion h hn
  obtain ⟨N, hN, hcN, hd⟩ := exists_pairwise_disjoint_open
    (K := fun c => G.diagram.plaque c '' unitSquare)
    (fun c => (isCompact_Icc.prod isCompact_Icc).image (G.diagram.plaque_contDiff c).continuous)
    fun c c' hne => disjoint_left.2 fun _ ⟨q, hq, hqe⟩ ⟨q', hq', hqe'⟩ =>
      hne (G.diagram.plaque_injective c c' q q' hq hq' (hqe.trans hqe'.symm)).1
  choose x hx hxq using hs
  choose K κ hK using fun c => exists_isCouponBall (hx c) ((hO c).inter (hN c))
    fun q hq => ⟨hcO c q hq, hcN c ⟨q, hq, rfl⟩⟩
  refine ⟨x, K, κ, fun c => { hK c with mem := fun p => hOG c ((hK c).mem p).1 },
    fun c c' hne => (hd hne).mono ?_ ?_, fun c => (hx c).strictMono, fun c top =>
    place_eq (length_legs_eq h c top) ((hx c).strictMono top) (hxq c top),
    fun c p => hOs c _ ((hK c).mem p).1⟩
  · exact range_subset_iff.2 fun p => ((hK c).mem p).2
  · exact range_subset_iff.2 fun p => ((hK c').mem p).2

/-- The left or right half of the cube. -/
theorem lineHalf_apply (i : Fin 4) (p : ℝ × ℝ × ℝ) :
    lineHalf i p = (p.1, halfPlace (!decide (i = 1 ∨ i = 2)) p.2.1, p.2.2) := by
  by_cases h : i = 1 ∨ i = 2 <;> simp [lineHalf, h, Block.tube, Block.lHalf, Block.rHalf,
    Block.rect, Block.app, halfPlace, level] <;> ring

/-- **Tubes along the lines**: with the balls about the coupons they are dual cubes, and in each of
them the graph shows one vertical ribbon. -/
theorem exists_lineTubes (h : IsAlongDual t G line point) (hn : G.nhd.Nonempty)
    {x : ∀ c top, Fin (G.diagram.graph.legs c top).length → ℝ}
    {K : Fin G.diagram.graph.coupons → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {κ : ∀ c top, Fin (G.diagram.graph.legs c top).length → ℝ → ℝ}
    (hK : ∀ c, IsCouponBall G.diagram c (x c) (G.nhd ∩ openCube) (K c) (κ c))
    (hd : Pairwise fun c c' => Disjoint (range (K c)) (range (K c')))
    (hm : ∀ c top, StrictMono (x c top)) (hx : ∀ c top i, x c top i = (2 * i + 1) / 4)
    (hs : ∀ c p, G.chart hn (K c p) ∈ t.toTriangulation.simplex (point c).1) :
    ∃ tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier,
      AreDualCubes t (fun s => couponCube G hn (K (point.symm s))) tube ∧
      ∀ F, IsInnerLine t F → ManifoldFigure.part G.figure (tube F '' Icc 0 1) =
        Figure.image (𝓡∂ (2 + 1)) (tube F)
          (RibbonDiagramB.id (.of (G.diagram.colouring.ribbon (line.symm F), true))).figure := by
  classical
  -- the legs at the two ends of a line
  choose s₀ i₀ hs₀ hb₀ using fun F : {F // IsInnerLine t F} => F.2.1
  choose s₁ i₁ hs₁ hb₁ using fun F : {F // IsInnerLine t F} => F.2.2
  choose l₀ hl₀ hn₀ using fun F => exists_leg h (top := true) (iff_of_true rfl (hb₀ F))
  choose l₁ hl₁ hn₁ using fun F => exists_leg h (top := false)
    (iff_of_false Bool.false_ne_true (hb₁ F))
  simp only [hs₀, hs₁] at hl₀ hl₁
  have hplace {i : Fin 4} {l : ℕ} (hl : l = if i = 1 ∨ i = 2 then 0 else 1) :
      (2 * (l : ℝ) + 1) / 4 = halfPlace (!decide (i = 1 ∨ i = 2)) (1 / 2) := by
    by_cases hi : i = 1 ∨ i = 2 <;> simp [hl, hi, halfPlace, level] <;> norm_num
  replace hl₁ (F) : (G.diagram.graph.legs (point.symm (s₁ F)) false).get (l₁ F) =
      (line.symm F.1, !(G.diagram.graph.dir (line.symm F.1) ^^ true)) := by rw [hl₁ F]; simp
  have hO : ∀ (F : {F // IsInnerLine t F}), ∀ u ∈ Icc (0 : ℝ) 1,
      G.diagram.strand (line.symm F.1) u ∈ G.nhd ∩ openCube := fun F u hu => by
    have hu' : G.diagram.strand (line.symm F.1) u ∈ openCube :=
      G.diagram.strand_mem_openCube _ u hu fun e he => by
        rcases Bool.eq_or_eq_not e (G.diagram.graph.dir (line.symm F.1) ^^ true) with rfl | rfl
        · exact absurd (hl₀ F ▸ List.get_mem _ (l₀ F)) (he.2 _ _)
        · exact absurd (hl₁ F ▸ List.get_mem _ (l₁ F)) (he.2 _ _)
    exact ⟨G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨_, u, hu, rfl⟩), hu'⟩, hu'⟩
  have hx' (c top i) : ∃ right, x c top i = halfPlace right (1 / 2) := by
    have hi := i.2.trans_eq (length_legs_eq h c top)
    obtain hi | hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 := by lia
    · exact ⟨false, by rw [hx, hi]; norm_num [halfPlace, level]⟩
    · exact ⟨true, by rw [hx, hi]; norm_num [halfPlace, level]⟩
  -- the tubes
  obtain ⟨T, U, σ, hT, hends, hball, htubes, haxis, hstrand, hplaque⟩ := exists_ribbonTubes
    (G.isOpen_nhd.inter isOpen_openCube) hK hd hm hx'
    (rib := fun F : {F // IsInnerLine t F} => line.symm F.1)
    (line.symm.injective.comp Subtype.val_injective) hO hl₀ hl₁
    (fun F => (hx _ _ _).trans (hplace (hn₀ F))) (fun F => (hx _ _ _).trans (hplace (hn₁ F)))
  choose β hβ hβe using fun F => exists_isOrientedCube G hn (hT F)
  have hβT : ∀ F, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β F p = G.chart hn (T F p) := fun F p hp =>
    (hβe F p hp).eq_of_nhds
  let tube (F : t.toTriangulation.Simplex 2) : ℝ × ℝ × ℝ → W.carrier :=
    if hF : IsInnerLine t F then β ⟨F, hF⟩ else fun _ => G.chart hn hn.some
  have ht : ∀ F (hF : IsInnerLine t F), tube F = β ⟨F, hF⟩ := fun F hF => dif_pos hF
  have hs₀' {F s i} (hF : s.face i = F.1) (hb : LineBegins t s i) : s₀ F = s ∧ i₀ F = i := by
    obtain ⟨l, hl, -⟩ := exists_leg h (top := true) (iff_of_true rfl hb)
    obtain rfl := point.symm.injective (eq_of_get_legs_eq ((hF ▸ hl).trans (hl₀ F).symm)).1
    exact ⟨rfl, TriangulationB.Simplex.face_injective _ ((hs₀ F).trans hF.symm)⟩
  have hs₁' {F s i} (hF : s.face i = F.1) (hb : ¬LineBegins t s i) : s₁ F = s ∧ i₁ F = i := by
    obtain ⟨l, hl, -⟩ := exists_leg h (top := false) (iff_of_false Bool.false_ne_true hb)
    have := (eq_of_get_legs_eq ((hF ▸ hl).trans ((hl₁ F).trans (by simp)).symm)).1
    obtain rfl := point.symm.injective this
    exact ⟨rfl, TriangulationB.Simplex.face_injective _ ((hs₁ F).trans hF.symm)⟩
  have hKn (c) : K c '' ballBox ⊆ G.nhd := by
    rintro _ ⟨p, -, rfl⟩
    exact ((hK c).mem p).1
  have hTn (F) : T F '' middleOfTube ⊆ G.nhd := by
    rintro _ ⟨p, hp, rfl⟩
    exact ((hT F).2.2.2.2.1 ((hT F).2.1 hp.1)).1
  have hcube (c) : couponCube G hn (K c) '' Icc 0 1 ⊆ G.chart hn '' (K c '' ballBox) := by
    rintro _ ⟨p, ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩, rfl⟩
    refine ⟨_, ⟨(p.1, p.2.1, 4 * p.2.2 - 2), ⟨⟨⟨h1, h4⟩, h2, h5⟩, ?_⟩, rfl⟩, rfl⟩
    simp only [Prod.snd_zero, Prod.snd_one] at h3 h6
    constructor <;> linarith
  have htube (F) (hF : IsInnerLine t F) :
      tube F '' middleOfTube ⊆ G.chart hn '' (T ⟨F, hF⟩ '' middleOfTube) := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by rw [ht _ hF, hβT _ _ hp.1]⟩
  -- they fit the balls
  refine ⟨tube, ⟨fun s => isOrientedCube_couponCube G hn (hK _), fun hF => ?_, fun s => ?_,
    fun hF hb p hp => ?_, fun hF hb p hp => ?_, fun s s' hne => ?_, fun hF s => ?_,
    fun hF hF' hne => ?_⟩, fun F hF => ?_⟩
  · rw [ht _ hF]
    exact hβ _
  · rintro _ ⟨p, -, rfl⟩
    have := hs (point.symm s) (p.1, p.2.1, 4 * p.2.2 - 2)
    rwa [point.apply_symm_apply] at this
  · obtain ⟨h1, h2⟩ := hs₀' (F := ⟨_, hF⟩) rfl hb
    rw [ht _ hF, hβT _ _ (squeeze_mem_cube false hp), (hends _ p hp).1, h1, h2, couponCube,
      lineHalf_apply]
    refine congrArg (fun q => G.chart hn (K _ q)) (Prod.ext rfl (Prod.ext rfl ?_))
    simp only [squeeze, level, if_true]
    ring
  · obtain ⟨h1, h2⟩ := hs₁' (F := ⟨_, hF⟩) rfl hb
    rw [ht _ hF, hβT _ _ (squeeze_mem_cube true (squeeze_mem_cube true hp)), (hends _ p hp).2, h1,
      h2, couponCube, lineHalf_apply]
    refine congrArg (fun q => G.chart hn (K _ q)) (Prod.ext rfl (Prod.ext rfl ?_))
    simp only [squeeze, level, Bool.false_eq_true, if_false]
    ring
  · exact (((hd (point.symm.injective.ne hne)).mono (image_subset_range _ _)
      (image_subset_range _ _)).image (G.injOn_chart hn) (hKn _) (hKn _)).mono (hcube _) (hcube _)
  · exact ((hball _ _).image (G.injOn_chart hn) (hKn _) (hTn _)).mono (hcube _) (htube _ hF)
  · exact ((htubes fun e => hne (congrArg Subtype.val e)).image (G.injOn_chart hn) (hTn _)
      (hTn _)).mono (htube _ hF) (htube _ hF')
  · rw [ht F hF]
    refine part_tube G hn (hT _) (hβe _) ?_ (haxis _).1 (haxis _).2 (hstrand _) (hplaque _)
    rw [RibbonGraphB.upward]
    cases G.diagram.graph.dir (line.symm F) <;> rfl

end Graph

end DefectTQFT

end
