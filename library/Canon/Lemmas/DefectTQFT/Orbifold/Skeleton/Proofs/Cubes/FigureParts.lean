/-
What a graph in a bordism shows in the balls and tubes about its coupons and ribbons.
-/
import Canon.Bridge.Proofs.CGP.State.Value.Pullback
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Cubes.CouponBall
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.RibbonGraph.StackProfile
import Canon.Lemmas.Skein.RibbonSkein.Local

/-!
# What a graph shows in balls and tubes

## Main definitions

* `DefectTQFT.couponCube`: the ball about a coupon in which the coupon is standard.

## Main results

* `DefectTQFT.part_ball`: in a ball where a coupon is standard a graph shows the standard drawing of
  the coupon between parallel ribbons.
* `DefectTQFT.part_tube`: in a tube about a ribbon it shows one vertical ribbon.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open RibbonDiagramB (ends leg leg_apply legStep_of_free obj rowEnd rowIso rowY rowY_mem square)
open TangleB (revParam revParam_revParam)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT

/-! ### The standard drawing of a coupon between parallel ribbons -/

/-- The change of heights that carries the cube to the ball about a standard coupon. -/
def stretch : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  heightMap fun t => 4 * t - 2

theorem hasDerivAt_stretch (t : ℝ) : HasDerivAt (fun t : ℝ => 4 * t - 2) 4 t := by
  simpa using ((hasDerivAt_id t).const_mul 4).sub_const 2

theorem contDiff_stretch : ContDiff ℝ ∞ stretch :=
  contDiff_heightMap (by fun_prop)

theorem stretch_injective : Function.Injective stretch :=
  heightMap_injective fun s t h => by linarith

theorem mem_image_stretch_iff {p : ℝ × ℝ × ℝ} : p ∈ stretch '' Icc 0 1 ↔
    p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.1 ∈ Icc (0 : ℝ) 1 ∧ p.2.2 ∈ Icc (-2 : ℝ) 2 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := mem_Icc_space_iff.1 hp
    exact ⟨h₁, h₂, show (-2 : ℝ) ≤ 4 * p.2.2 - 2 by linarith [h₃.1],
      show 4 * p.2.2 - 2 ≤ 2 by linarith [h₃.2]⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨(p.1, p.2.1, (p.2.2 + 2) / 4), mem_Icc_space_iff.2 ⟨h₁, h₂, ?_, ?_⟩, ?_⟩
    · linarith [h₃.1]
    · linarith [h₃.2]
    · simp only [stretch, heightMap]
      ring_nf

section Curves

variable {C : Type u} [Category.{v} C] {J : Set ℝ} {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ}

/-- Framed curves that run along each other in the same direction have one figure. -/
theorem curveFigureOn_eq_image {σ σ' : ℝ} (hσ : σ ≠ 0) (hσ' : σ' ≠ 0) (g : ℝ → ℝ) (V : C)
    (h : ∀ s ∈ J, γ s = γ' (g s) ∧ (∃ r > (0 : ℝ), σ • deriv γ s = (r * σ') • deriv γ' (g s)) ∧
      ∃ a > (0 : ℝ), ∃ b : ℝ, ν s = a • ν' (g s) + b • deriv γ' (g s)) :
    curveFigureOn J γ ν σ V = curveFigureOn (g '' J) γ' ν' σ' V := by
  have key : ∀ {s r : ℝ}, σ • deriv γ s = (r * σ') • deriv γ' (g s) →
      deriv γ s = (r * σ' / σ) • deriv γ' (g s) := fun {s r} h => by
    rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hσ]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    obtain ⟨h1, ⟨r, hr, h2⟩, a, ha, b, h3⟩ := h s hs
    refine ⟨g s, ⟨s, hs, rfl⟩, x * r, mul_pos hx hr, y * a, mul_pos hy ha,
      y * b + e * (r * σ' / σ), ?_⟩
    rw [mul_smul, h2, h1, h3, key h2]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;> module
  · rintro ⟨_, ⟨s, hs, rfl⟩, x, hx, y, hy, e, rfl⟩
    obtain ⟨h1, ⟨r, hr, h2⟩, a, ha, b, h3⟩ := h s hs
    refine ⟨s, hs, x / r, div_pos hx hr, y / a, div_pos hy ha, (e - y / a * b) / (r * σ' / σ), ?_⟩
    rw [mul_smul (x / r), h2, h1, h3, key h2]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show (x * σ') • _ = (x / r) • (r * σ') • _
      match_scalars
      field_simp
    · show y • _ + e • _ = (y / a) • (_ + _) + ((e - y / a * b) / (r * σ' / σ)) • (r * σ' / σ) • _
      match_scalars <;> field_simp
      ring

/-- The image of a framed curve under a map of space that is differentiable along it. -/
theorem curveFigureOn_map_of_differentiableAt {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ)
    (hT : ∀ s ∈ J, DifferentiableAt ℝ T (γ s)) (σ : ℝ) (V : C) : (curveFigureOn J γ ν σ V).map T =
      curveFigureOn J (T ∘ γ) (fun s => fderiv ℝ T (γ s) (ν s)) σ V := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (image_empty _)
  · rintro ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, rfl⟩
    exact ⟨s, hs, x, hx, y, hy, e, by
      simp only [fderiv_comp_deriv s (hT s hs) (hγ s), map_add, map_smul, Function.comp_apply]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨_, ⟨s, hs, x, hx, y, hy, e, rfl⟩, by
      simp only [fderiv_comp_deriv s (hT s hs) (hγ s), map_add, map_smul, Function.comp_apply]⟩

end Curves

/-- The times at which a leg of the standard coupon, continued straight on, is in the ball. -/
def legTimes (top : Bool) : Set ℝ :=
  if top then Icc 0 4 else Icc (-6) 1

theorem revParam_nonneg_of_mem_legTimes {top : Bool} {s : ℝ} (hs : s ∈ legTimes top) :
    0 ≤ revParam (!top) s := by
  cases top <;> simp [legTimes, revParam] at hs ⊢ <;> linarith [hs.1, hs.2]

theorem leg_mem_iff {top : Bool} {y s : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ revParam (!top) s) :
    leg top y s ∈ stretch '' Icc 0 1 ↔ s ∈ legTimes top := by
  rw [mem_image_stretch_iff, and_iff_right (by norm_num [leg]),
    and_iff_right (Ioo_subset_Icc_self (RibbonDiagramB.leg_snd_mem hy top s))]
  cases top <;> simp only [leg, legTimes, revParam, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, if_false, if_true, mem_Icc] at hs ⊢ <;> constructor <;> rintro ⟨h, h'⟩ <;>
    constructor <;> linarith

variable {C : Type u} [Category.{v} C]

/-- Parallel ribbons are legs of a coupon beyond the faces of the cube. -/
theorem mem_column_iff (top : Bool) {J : Set ℝ} (hJ : ∀ s ∈ J, if top then 2 / 3 < s else s < 1 / 3)
    (X : FreeMonoidalCategory (C × Bool)) (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (RibbonDiagramB.boundary X).column ∧ 3 * z.1.2.2 - 2 * level top ∈ J ↔
      ∃ j, z ∈ (curveFigureOn J (leg top (rowY X j)) (fun _ => (1, 0, 0)) (outward (rowEnd X j).2)
        (rowEnd X j).1).1 := by
  have hleg : ∀ y, ∀ s ∈ J, leg top y s = (1 / 2, y, (s + 2 * level top) / 3) ∧
      deriv (leg top y) s = (0, 0, 1 / 3) := fun y s hs => by
    have h := hJ s hs
    rw [leg_apply, RibbonDiagramB.deriv_leg, legStep_of_free top (by
      cases top <;> simp at h ⊢ <;> exact h.le), RibbonDiagramB.deriv_legStep_of_not_mem top (by
        cases top <;> simp at h <;> tauto)]
    cases top
    · simp [level]
    · simp [level]
      ring
  constructor
  · rintro ⟨⟨a, ha, x, hx, y, hy, h1, h2, h3, h4, h5, h6, h7, h8⟩, hs⟩
    obtain ⟨j, rfl⟩ := (RibbonDiagramB.mem_boundary_pts_iff X).1 ha
    obtain ⟨⟨p1, p2, p3⟩, ⟨v1, v2, v3⟩, ⟨n1, n2, n3⟩, c⟩ := z
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 hs
    subst h1 h2 h3 h4 h5 h6 h7 h8
    refine ⟨j, _, hs, 3 * x, by positivity, y, hy, 3 * n3, ?_⟩
    rw [(hleg _ _ hs).1, (hleg _ _ hs).2]
    simp
    ring_nf
    simp
  · rintro ⟨j, s, hs, x, hx, y, hy, e, rfl⟩
    rw [(hleg _ _ hs).1, (hleg _ _ hs).2]
    refine ⟨⟨_, (RibbonDiagramB.mem_boundary_pts_iff X).2 ⟨j, rfl⟩, x / 3, by positivity, y, hy,
      ?_⟩, ?_⟩
    · simp
      ring
    · rwa [show 3 * ((s + 2 * level top) / 3) - 2 * level top = s by ring]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **A coupon between parallel ribbons**, stretched so that the coupon is standard, has the legs of
the standard coupon, continued straight on. -/
theorem mem_map_stretch_fst_iff {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ (((RibbonDiagramB.id X).comp ((RibbonDiagramB.coupon X Y f).comp
        (RibbonDiagramB.id Y))).figure.map stretch).1 ↔
      ∃ top, ∃ j : Fin (ends (if top then Y else X)).length, z ∈ (curveFigureOn (legTimes top)
        (leg top (rowY _ j)) (fun _ => (1, 0, 0)) (outward (rowEnd _ j).2) (rowEnd _ j).1).1 := by
  have hlegs : ∀ (top : Bool) (X : FreeMonoidalCategory (C × Bool)),
      z ∈ (⨆ w ∈ (RibbonDiagramB.places X).zip (ends X), RibbonDiagramB.legFigure top w.1 w.2).1 ↔
        ∃ j, z ∈ (curveFigureOn (Icc 0 1) (leg top (rowY X j)) (fun _ => (1, 0, 0))
          (outward (rowEnd X j).2) (rowEnd X j).1).1 :=
    fun top X => RibbonDiagramB.mem_iSup_legFigure_iff top X
  have hX := mem_column_iff false (J := Icc (-6) 0) (fun s hs => by simp; linarith [hs.2]) X z
  have hY := mem_column_iff true (J := Icc 1 4) (fun s hs => by simp; linarith [hs.1]) Y z
  have hX' : 2 * ((z.1.2.2 + 2) / 4) - level false ∈ Icc (0 : ℝ) 1 ↔
      3 * z.1.2.2 - 2 * level false ∈ Icc (-6 : ℝ) 0 := by
    simp only [level, Bool.false_eq_true, if_false, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have hY' : 2 * (2 * ((z.1.2.2 + 2) / 4) - level true) - level true ∈ Icc (0 : ℝ) 1 ↔
      3 * z.1.2.2 - 2 * level true ∈ Icc (1 : ℝ) 4 := by
    simp only [level, if_true, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [stretch, Figure.mem_map_heightMap_iff _ (by fun_prop) (fun t => by
    rw [(hasDerivAt_stretch t).deriv]; norm_num) z (s := (z.1.2.2 + 2) / 4) (by ring),
    (hasDerivAt_stretch _).deriv]
  simp only [RibbonDiagramB.figure, Prod.fst_sup, sup_eq_union, mem_union,
    Figure.mem_map_squeeze_iff, relevel_relevel, relevel_height, mem_empty_iff_false, or_false]
  rw [relevel_eq_self z (s := 2 * (2 * ((z.1.2.2 + 2) / 4) - level true) - level false)
    (by simp only [level, if_true, Bool.false_eq_true, if_false]; ring) (by norm_num),
    Boundary.relevel_mem_cylinder_iff _ (by norm_num), Boundary.relevel_mem_cylinder_iff _
      (by norm_num), hlegs, hlegs, Bool.exists_bool, and_comm,
    and_comm (b := z ∈ (RibbonDiagramB.boundary Y).column), hX', hY', hX, hY,
    show legTimes false = _ from (Icc_union_Icc_eq_Icc (by norm_num : (-6 : ℝ) ≤ 0)
      zero_le_one).symm, show legTimes true = _ from (Icc_union_Icc_eq_Icc (zero_le_one (α := ℝ))
        (by norm_num : (1 : ℝ) ≤ 4)).symm]
  simp only [curveFigureOn_union, Prod.fst_sup, sup_eq_union, mem_union, exists_or, or_assoc]
  rfl

/-- **The coupon between parallel ribbons**, stretched. -/
theorem map_stretch_snd {X Y : FreeMonoidalCategory (C × Bool)} (f : obj X ⟶ obj Y) :
    (((RibbonDiagramB.id X).comp ((RibbonDiagramB.coupon X Y f).comp
      (RibbonDiagramB.id Y))).figure.map stretch).2 = {(unitSquare.domRestrict square,
        Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))} := by
  have h : ∀ q, stretch (slab (square q)) = square q := fun q => by
    rw [slab_apply, stretch, heightMap]
    simp only [square]
    ring_nf
  have hc : (RibbonDiagramB.coupon X Y f).figure.2 = {(unitSquare.domRestrict square,
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv))} :=
    (congrArg₂ (· ∪ ·) (congrArg₂ (· ∪ ·) (RibbonDiagramB.iSup_legFigure_snd false X)
      (RibbonDiagramB.iSup_legFigure_snd true Y)) rfl).trans (by simp)
  rw [RibbonDiagramB.figure_comp_comp, Figure.map_sup, Figure.map_sup]
  refine (congrArg₂ (· ∪ ·) (by simp [Figure.map, RibbonDiagramB.figure, Boundary.cylinder])
    rfl).trans ((empty_union _).trans ?_)
  simp only [Figure.map, hc, image_singleton]
  exact congrArg (fun w => {(w, _)}) (funext fun q => h q)

/-! ### The legs of a coupon in a ball where it is standard -/

namespace IsCouponBall

variable {A B : Boundary C} {D : Diagram A B} {c : Fin D.graph.coupons}
  {x : ∀ top, Fin (D.graph.legs c top).length → ℝ} {O : Set (ℝ × ℝ × ℝ)}
  {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : ∀ top, Fin (D.graph.legs c top).length → ℝ → ℝ}

/-- A leg of the coupon is the leg of the standard coupon. -/
theorem map_leg (hK : IsCouponBall D c x O K τ) (top : Bool) (i : Fin (D.graph.legs c top).length)
    (V : C) : (curveFigureOn (legTimes top) (leg top (x top i)) (fun _ => (1, 0, 0))
        (outward (D.graph.upward ((D.graph.legs c top).get i) (!top))) V).map K =
      curveFigureOn ((fun s => revParam ((D.graph.legs c top).get i).2
          (τ top i (revParam (!top) s))) '' legTimes top)
        (D.strand ((D.graph.legs c top).get i).1) (D.framing ((D.graph.legs c top).get i).1)
        (outward (D.graph.dir ((D.graph.legs c top).get i).1)) V := by
  set b := (D.graph.legs c top).get i
  set g : ℝ → ℝ := fun s => revParam b.2 (τ top i (revParam (!top) s))
  have hγ := (RibbonDiagramB.contDiff_leg top (x top i)).differentiable (by simp)
  have hKd := hK.contDiff.differentiable (by simp)
  have hD := (D.strand_contDiff b.1).differentiable (by simp)
  have hg : ∀ s, HasDerivAt g (-outward b.2 * (deriv (τ top i) (revParam (!top) s) *
      -outward (!top))) s := fun s => (hasDerivAt_revParam _ _).comp s
    ((((hK.time_contDiff top i).differentiable (by simp) _).hasDerivAt).comp s
      (hasDerivAt_revParam _ _))
  have heq : EqOn (K ∘ leg top (x top i)) (D.strand b.1 ∘ g) (legTimes top) := fun s hs => by
    have := hK.leg_eq top i _ (revParam_nonneg_of_mem_legTimes hs)
    rwa [revParam_revParam] at this
  rw [curveFigureOn_map hKd hγ]
  refine curveFigureOn_eq_image (outward_ne_zero _) (outward_ne_zero _) g V fun s hs =>
    ⟨heq hs, ⟨deriv (τ top i) (revParam (!top) s), hK.time_pos _ _ _, ?_⟩, ?_⟩
  · have hd : deriv (K ∘ leg top (x top i)) s = deriv (D.strand b.1 ∘ g) s := by
      have h₁ := (hKd (leg top (x top i) s)).comp s (hγ s)
      have h₂ := (hD (g s)).comp s (hg s).differentiableAt
      cases top
      · exact deriv_eq_of_eqOn_Icc (by norm_num) h₁ h₂ heq hs
      · exact deriv_eq_of_eqOn_Icc (by norm_num) h₁ h₂ heq hs
    rw [hd, ((hD (g s)).hasDerivAt.scomp s (hg s)).deriv, smul_smul]
    congr 1
    unfold RibbonGraphB.upward
    cases b.2 <;> cases top <;> cases D.graph.dir b.1 <;> simp [outward]
  · obtain ⟨μ, hμ, h⟩ := hK.framing_eq top i _ (revParam_nonneg_of_mem_legTimes hs)
    rw [revParam_revParam] at h
    exact ⟨μ, hμ, 0, by rw [h, zero_smul, add_zero]⟩

theorem time_mem (hK : IsCouponBall D c x O K τ) (top : Bool) (i : Fin (D.graph.legs c top).length)
    {u : ℝ} (hu : 0 ≤ u) : τ top i u ∈ Icc (0 : ℝ) 1 :=
  ⟨hK.time_zero top i ▸ (strictMono_of_deriv_pos (hK.time_pos top i)).monotone hu,
    (hK.time_lt top i u).le.trans (by norm_num)⟩

/-- **The ribbons in the ball** are the legs of the coupon. -/
theorem mem_figure_iff (hK : IsCouponBall D c x O K τ) (hx : ∀ top i, x top i ∈ Ioo (0 : ℝ) 1)
    (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    z ∈ D.figure.1 ∧ z.1 ∈ (K ∘ stretch) '' Icc 0 1 ↔ ∃ top i, z ∈ ((curveFigureOn (legTimes top)
      (leg top (x top i)) (fun _ => (1, 0, 0))
        (outward (D.graph.upward ((D.graph.legs c top).get i) (!top)))
          (D.colouring.ribbon ((D.graph.legs c top).get i).1)).map K).1 := by
  simp only [hK.map_leg, image_comp]
  constructor
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, e, rfl⟩, p, hp, hpz⟩
    obtain ⟨top, i, rfl, u, hu, rfl⟩ := hK.strand_mem r s hs ⟨p, hpz⟩
    refine ⟨top, i, _, ⟨revParam (!top) u, ?_, ?_⟩, a, ha, b, hb, e, rfl⟩
    · rw [← leg_mem_iff (hx top i) (by rwa [revParam_revParam]),
        hK.injective ((hK.leg_eq top i u hu).trans hpz.symm)]
      exact hp
    · beta_reduce
      rw [revParam_revParam]
  · rintro ⟨top, i, _, ⟨s, hs, rfl⟩, a, ha, b, hb, e, rfl⟩
    have hu := revParam_nonneg_of_mem_legTimes hs
    refine ⟨⟨_, _, TangleB.revParam_mem_Icc _ (hK.time_mem top i hu), a, ha, b, hb, e, rfl⟩,
      _, (leg_mem_iff (hx top i) hu).2 hs, ?_⟩
    have := hK.leg_eq top i _ hu
    rwa [revParam_revParam] at this

end IsCouponBall

/-! ### Graphs in a bordism -/

variable {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  (G : DGGPR.CobordismGraph (S := S) (S' := S') W) (h : G.nhd.Nonempty)

/-- **What a graph shows in a cube** is what its drawing shows there. -/
theorem part_eq_image {β : ℝ × ℝ × ℝ → W.carrier} {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {X Y : FreeMonoidalCategory (C × Bool)} {P : RibbonDiagramB C X Y}
    (hT : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, DifferentiableAt ℝ T p ∧ T p ∈ G.nhd ∩ openCube)
    (hβ : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β =ᶠ[𝓝 p] G.chart h ∘ T)
    (h₁ : ∀ z, z ∈ (P.figure.map T).1 ↔ z ∈ G.diagram.figure.1 ∧ z.1 ∈ T '' Icc 0 1)
    (h₂ : ∀ w, w ∈ (P.figure.map T).2 ↔ w ∈ G.diagram.figure.2 ∧ ∃ q, w.1 q ∈ T '' Icc 0 1) :
    ManifoldFigure.part G.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β P.figure := by
  obtain ⟨hF, hF'⟩ : (∀ z ∈ P.figure.1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1) ∧
      ∀ w ∈ P.figure.2, ∀ q, w.1 q ∈ openCube := by
    obtain ⟨D, hD⟩ := P.isDrawn
    exact hD ▸ D.figure_subset_cube
  have hTi : T '' Icc 0 1 ⊆ G.nhd ∩ openCube := image_subset_iff.2 fun p hp => (hT p hp).2
  have hβi : β '' Icc 0 1 = G.chart h '' (T '' Icc 0 1) := by
    rw [image_image]
    exact image_congr fun p hp => (hβ p hp).self_of_nhds
  have hin : ∀ p ∈ G.diagram.support, p ∈ openCube →
      (G.chart h p ∈ β '' Icc 0 1 ↔ p ∈ T '' Icc 0 1) := fun p hp hc => by
    rw [hβi]
    exact (G.injOn_chart h).mem_image_iff (hTi.trans inter_subset_left)
      (G.support_subset_nhd ⟨hp, hc⟩)
  have hsupp := G.diagram.support_eq_figure
  have hcoupon : ∀ w ∈ G.diagram.figure.2, ∀ q,
      (G.chart h (w.1 q) ∈ β '' Icc 0 1 ↔ w.1 q ∈ T '' Icc 0 1) := fun w hw q =>
    hin _ (hsupp ▸ Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)) (by
      obtain ⟨c, rfl⟩ := hw
      exact G.diagram.plaque_mem_openCube c q q.2)
  rw [← Figure.image_map_of_eventuallyEq P.figure (fun z hz => (hT _ (hF z hz)).1)
    (fun z hz => G.mdifferentiableAt_chart h (hT _ (hF z hz)).2.1)
    (fun z hz => (hβ _ (hF z hz)).symm) fun w hw q =>
      ((hβ _ (interior_subset (openCube_subset_interior_cube (hF' w hw q)))).self_of_nhds).symm]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨hz, hzi⟩
    obtain ⟨_, z₀, hz₀, hc, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
    exact ⟨z₀, (h₁ z₀).2 ⟨hz₀, (hin _ (hsupp ▸ Or.inl ⟨z₀, hz₀, rfl⟩) hc).1 hzi⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hz, hzi⟩ := (h₁ z).1 hz
    have hc := (hTi hzi).2
    exact ⟨(G.mem_figure_fst_iff _).2 ⟨h, z, hz, hc, rfl⟩,
      (hin _ (hsupp ▸ Or.inl ⟨z, hz, rfl⟩) hc).2 hzi⟩
  · rintro ⟨hw, x, hx, hxi⟩
    obtain ⟨_, w₀, hw₀, e, hs⟩ := (G.mem_figure_snd_iff w).1 hw
    rw [hs.range_eq] at hx
    obtain ⟨q, rfl⟩ := hx
    exact ⟨w₀, (h₂ w₀).2 ⟨hw₀, q, (hcoupon w₀ hw₀ q).1 hxi⟩, e, hs⟩
  · rintro ⟨w₀, hw₀, e, hs⟩
    obtain ⟨hw₀, q, hq⟩ := (h₂ w₀).1 hw₀
    exact ⟨(G.mem_figure_snd_iff w).2 ⟨h, w₀, hw₀, e, hs⟩, _,
      hs.range_eq ▸ mem_range_self q, (hcoupon w₀ hw₀ q).2 hq⟩

/-- The ball about a coupon, with the coupon in the third quarter. -/
def couponCube (K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : W.carrier :=
  G.chart h (K (p.1, p.2.1, 4 * p.2.2 - 2))

variable {c : Fin G.diagram.graph.coupons}
  {x : ∀ top, Fin (G.diagram.graph.legs c top).length → ℝ} {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  {τ : ∀ top, Fin (G.diagram.graph.legs c top).length → ℝ → ℝ}

theorem isOrientedCube_couponCube (hK : IsCouponBall G.diagram c x (G.nhd ∩ openCube) K τ) :
    IsOrientedCube W.orientation (couponCube G h K) := by
  have hN : ∀ p, K p ∈ G.nhd := fun p => (hK.mem p).1
  have hχ : ContDiff ℝ ∞ (K ∘ stretch) := hK.contDiff.comp contDiff_stretch
  refine ⟨(G.contMDiffOn_chart h).comp_contMDiff hχ.contMDiff fun p => hN _, fun p =>
    Manifold.Orientation.PreservesAt.comp (f := K ∘ stretch) (G.preservesAt_chart h _ (hN _))
      ((preservesAt_space_of_det3_pos (hK.det3_pos _)).comp (preservesAt_space_of_det3_pos ?_)
        (hK.contDiff.differentiable (by simp) _).mdifferentiableAt
        (contDiff_stretch.differentiable (by simp) p).mdifferentiableAt)
      (G.mdifferentiableAt_chart h (hN _))
      (hχ.differentiable (by simp) p).mdifferentiableAt, fun p _ q _ e =>
        stretch_injective (hK.injective (G.injOn_chart h (hN _) (hN _) e))⟩
  have hd := hasDerivAt_stretch p.2.2
  rw [stretch, fderiv_heightMap hd.differentiableAt, fderiv_heightMap hd.differentiableAt,
    fderiv_heightMap hd.differentiableAt, hd.deriv]
  norm_num [heightLin_apply, det3]

/-- **A standard coupon in a bordism.**  Its legs below are the ribbons of the row `X`, its legs
above those of the row `Y`. -/
theorem part_ball (hK : IsCouponBall G.diagram c x (G.nhd ∩ openCube) K τ)
    {X Y : FreeMonoidalCategory (C × Bool)} {f : obj X ⟶ obj Y}
    (hrow : ∀ top, (G.diagram.graph.legs c top).map (fun b =>
      (G.diagram.colouring.ribbon b.1, G.diagram.graph.upward b (!top))) =
        ends (if top then Y else X))
    (hplace : ∀ top (i : Fin (G.diagram.graph.legs c top).length),
      x top i = rowY (if top then Y else X) (i.cast (by rw [← hrow top, List.length_map])))
    (hf : Arrow.mk (G.diagram.colouring.coupon c) =
      Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv)) :
    ManifoldFigure.part G.figure (couponCube G h K '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) (couponCube G h K) ((RibbonDiagramB.id X).comp
        ((RibbonDiagramB.coupon X Y f).comp (RibbonDiagramB.id Y))).figure := by
  have hKd := hK.contDiff.differentiable (by simp)
  have hSd := contDiff_stretch.differentiable (by simp)
  refine part_eq_image G h (T := K ∘ stretch) (fun p _ => ⟨(hKd _).comp p (hSd p), hK.mem _⟩)
    (fun p _ => Filter.EventuallyEq.rfl) (fun z => ?_) fun w => ?_
  · have hend : ∀ top (i : Fin (G.diagram.graph.legs c top).length),
        rowEnd (if top then Y else X) (i.cast (by rw [← hrow top, List.length_map])) =
          (G.diagram.colouring.ribbon ((G.diagram.graph.legs c top).get i).1,
            G.diagram.graph.upward ((G.diagram.graph.legs c top).get i) (!top)) := fun top i => by
      simp [rowEnd, ← hrow top]
    have hleg : ∀ w, w ∈ (((RibbonDiagramB.id X).comp ((RibbonDiagramB.coupon X Y f).comp
        (RibbonDiagramB.id Y))).figure.map stretch).1 ↔ ∃ top i, w ∈ (curveFigureOn (legTimes top)
          (leg top (x top i)) (fun _ => (1, 0, 0))
            (outward (G.diagram.graph.upward ((G.diagram.graph.legs c top).get i) (!top)))
              (G.diagram.colouring.ribbon ((G.diagram.graph.legs c top).get i).1)).1 := fun w => by
      rw [mem_map_stretch_fst_iff]
      refine exists_congr fun top => ?_
      rw [(finCongr (by rw [← hrow top, List.length_map])).surjective.exists]
      simp only [finCongr_apply, hend, hplace]
    rw [← Figure.map_map hSd hKd, hK.mem_figure_iff fun top i => hplace top i ▸ rowY_mem _ _]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨top, i, hw⟩ := (hleg w).1 hw
      exact ⟨top, i, w, hw, rfl⟩
    · rintro ⟨top, i, w, hw, rfl⟩
      exact ⟨w, (hleg w).2 ⟨top, i, hw⟩, rfl⟩
  · have h : (((RibbonDiagramB.id X).comp ((RibbonDiagramB.coupon X Y f).comp
        (RibbonDiagramB.id Y))).figure.map (K ∘ stretch)).2 = {(unitSquare.domRestrict
          (G.diagram.plaque c), Arrow.mk (G.diagram.colouring.coupon c))} := by
      rw [← Figure.map_map hSd hKd, hf]
      refine (congrArg (image _) (map_stretch_snd f)).trans (image_singleton.trans ?_)
      exact congrArg (fun w => {(w, _)}) (funext fun q => hK.plaque_eq q q.2)
    rw [h]
    constructor
    · rintro rfl
      have h0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := by simp [unitSquare]
      refine ⟨⟨c, rfl⟩, ⟨_, h0⟩, ?_⟩
      rw [image_comp]
      exact ⟨square (0, 0), mem_image_stretch_iff.2 (by norm_num [square]), hK.plaque_eq _ h0⟩
    · rintro ⟨⟨c', rfl⟩, q, p, -, e⟩
      obtain rfl : c' = c := by_contra fun hc => hK.plaque_notMem c' hc q q.2 ⟨_, e⟩
      rfl

/-- **A ribbon in a tube.**  The map `T` is used on the cube only; `β` is a map of space into the
bordism that agrees with it near the cube. -/
theorem part_tube {T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hT : IsChartInto (G.nhd ∩ openCube) (Icc 0 1) U T) {β : ℝ × ℝ × ℝ → W.carrier}
    (hβ : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β =ᶠ[𝓝 p] G.chart h ∘ T)
    {r : Fin G.diagram.graph.ribbons} {e : Bool} (he : G.diagram.graph.upward (r, e) false = true)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (haxis : ∀ z ∈ Icc (0 : ℝ) 1, 0 < deriv σ z ∧ σ z ∈ Icc (0 : ℝ) 1 ∧
      T (1 / 2, 1 / 2, z) = G.diagram.strand r (revParam e (σ z)) ∧
      ∃ b > (0 : ℝ), ∃ k : ℝ, fderiv ℝ T (1 / 2, 1 / 2, z) (1, 0, 0) =
        b • G.diagram.framing r (revParam e (σ z)) +
          k • deriv (G.diagram.strand r) (revParam e (σ z)))
    (hstrand : ∀ r', ∀ s ∈ Icc (0 : ℝ) 1, G.diagram.strand r' s ∈ T '' Icc 0 1 →
      r' = r ∧ ∃ z ∈ Icc (0 : ℝ) 1, s = revParam e (σ z))
    (hplaque : ∀ c, ∀ q ∈ unitSquare, G.diagram.plaque c q ∉ T '' Icc 0 1) :
    ManifoldFigure.part G.figure (β '' Icc 0 1) = Figure.image (𝓡∂ (2 + 1)) β
      (RibbonDiagramB.id (.of (G.diagram.colouring.ribbon r, true))).figure := by
  obtain ⟨hU, hI, hTs, -, hTm, -⟩ := hT
  have hTd : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, DifferentiableAt ℝ T p := fun p hp =>
    (hTs.contDiffAt (hU.mem_nhds (hI hp))).differentiableAt (by simp)
  set V := G.diagram.colouring.ribbon r
  let γ (t : ℝ) : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, t)
  have hγ : Differentiable ℝ γ := by fun_prop
  have hγI : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun t ht =>
    mem_Icc_space_iff.2 ⟨by norm_num, by norm_num, ht⟩
  have hid : (RibbonDiagramB.id (.of (V, true))).figure =
      curveFigureOn (Icc 0 1) γ (fun _ => (1, 0, 0)) (outward true) V :=
    (Boundary.cylinder_eq_iSup_curveFigure _).trans iSup_singleton
  have hfig : (RibbonDiagramB.id (.of (V, true))).figure.map T = curveFigureOn
      ((fun z => revParam e (σ z)) '' Icc 0 1) (G.diagram.strand r) (G.diagram.framing r)
        (outward (G.diagram.graph.dir r)) V := by
    rw [hid, curveFigureOn_map_of_differentiableAt hγ fun t ht => hTd _ (hγI t ht)]
    refine curveFigureOn_eq_image (outward_ne_zero _) (outward_ne_zero _) _ V fun z hz =>
      ⟨(haxis z hz).2.2.1, ⟨deriv σ z, (haxis z hz).1, ?_⟩, (haxis z hz).2.2.2⟩
    have hs := ((G.diagram.strand_contDiff r).differentiable (by simp) _).hasDerivAt.scomp z
      ((hasDerivAt_revParam e _).comp z ((hσ.differentiable (by simp) z).hasDerivAt))
    rw [deriv_eq_of_eqOn_Icc zero_lt_one ((hTd _ (hγI z hz)).comp z (hγ z)) hs.differentiableAt
      (fun z hz => (haxis z hz).2.2.1) hz, hs.deriv, smul_smul]
    congr 1
    unfold RibbonGraphB.upward at he
    cases e <;> cases hr : G.diagram.graph.dir r <;> simp [hr, outward] at he ⊢
  refine part_eq_image G h (fun p hp => ⟨hTd p hp, hTm (hI hp)⟩) hβ (fun z => ?_) fun w => ?_
  · rw [hfig]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, a, ha, b, hb, k, rfl⟩
      exact ⟨⟨r, _, TangleB.revParam_mem_Icc _ (haxis z hz).2.1, a, ha, b, hb, k, rfl⟩,
        _, hγI z hz, (haxis z hz).2.2.1⟩
    · rintro ⟨⟨r', s, hs, a, ha, b, hb, k, rfl⟩, hp⟩
      obtain ⟨rfl, z, hz, rfl⟩ := hstrand r' s hs hp
      exact ⟨_, ⟨z, hz, rfl⟩, a, ha, b, hb, k, rfl⟩
  · rw [hfig]
    refine ⟨fun h => h.elim, ?_⟩
    rintro ⟨⟨c, rfl⟩, q, hq⟩
    exact (hplaque c q q.2 hq).elim

end DefectTQFT

end
