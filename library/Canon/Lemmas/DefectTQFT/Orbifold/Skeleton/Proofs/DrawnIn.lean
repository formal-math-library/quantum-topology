/-
Ribbon graphs drawn in the cubes about the points and lines of a dual foam.
-/
import Canon.DGGPR.Proofs.Local.PressedCoupons
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.CubeEnds
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Exchange

/-!
# Ribbon graphs drawn in the cubes along a dual foam

A ribbon graph that shows coupons in the balls about the points of a dual foam and ribbons in the
tubes about its inner lines can be changed there: the coupons to any diagrams between the new lines,
and the ribbons to several parallel ones.  If the new diagrams have the values of the old ones, up
to a retraction of the lines, the graph stays the same by graphical calculus.

## Main results

* `DefectTQFT.IsDrawnIn.exists_pictures`: other diagrams in the cubes.
* `DefectTQFT.IsDrawnIn.exists_pictures_of_eq`: the same without a condition on values.
-/

open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Supplements RibbonDiagramB
open FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

noncomputable section

universe w v u

namespace DefectTQFT

section Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coupon of a point between vertical ribbons can be pressed together. -/
theorem isCompressible_pointCoupon (M : Fin 4 → C) {side : Bool}
    (f : lineProduct M (!side) ⟶ lineProduct M side) :
    ((RibbonDiagramB.id _).comp ((pointCoupon M f).comp (RibbonDiagramB.id _))).IsCompressible := by
  cases side <;> exact isCompressible_coupon _ _ _

/-- A graph drawn in cubes is determined by its pictures and by its part outside. -/
theorem IsDrawnIn.figure_eq {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
    {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}
    {ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier}
    {tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier}
    {R : t.toTriangulation.Simplex 2 → FreeMonoidalCategory (C × Bool)} {P : PointPictures t R}
    {G G' : DGGPR.BordismFigure C W.carrier} (hG : IsDrawnIn ball tube P G)
    (hG' : IsDrawnIn ball tube P G') (h : ManifoldFigure.part G (cubePoints ball tube)ᶜ =
      ManifoldFigure.part G' (cubePoints ball tube)ᶜ) : G = G' := by
  refine (FurtherTheory.Orbifold.part_compl_sup_part G (cubePoints ball tube)).symm.trans
    (Eq.trans (congrArg₂ _ h (FurtherTheory.Orbifold.part_eq_of_forall ?_))
      (FurtherTheory.Orbifold.part_compl_sup_part G' (cubePoints ball tube)))
  rintro x (hx | hx)
  · obtain ⟨s, hs⟩ := mem_iUnion.1 hx
    exact ⟨_, hs, (hG.part_ball s).trans (hG'.part_ball s).symm⟩
  · obtain ⟨F, hF, hx⟩ := mem_iUnion₂.1 hx
    exact ⟨_, hx, (hG.part_tube hF).trans (hG'.part_tube hF).symm⟩

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- The value of diagrams side by side. -/
theorem eval_rowDiagram {R R' : Fin 4 → FreeMonoidalCategory (C × Bool)}
    (e : ∀ i, RibbonDiagramB C (R i) (R' i)) (side : Bool) :
    (rowDiagram e side).eval θ = DefectTQFT.rowMap (fun i => (e i).eval θ) side := by
  cases side <;> rfl

/-- Maps `u` and `v` between the lines `X` and a line of the colour `V` as diagrams: coupons if `P`
holds, and vertical ribbons if not, where `u` and `v` are identities. -/
theorem exists_lineDiagram {X : FreeMonoidalCategory (C × Bool)} {V : C} (P : Prop)
    (u : RibbonDiagramB.obj X ⟶ V) (v : V ⟶ RibbonDiagramB.obj X)
    (h : ¬P → ∃ h : X = .of (V, true), u = eqToHom (congrArg RibbonDiagramB.obj h) ∧
      v = eqToHom (congrArg RibbonDiagramB.obj h.symm)) :
    ∃ (up : RibbonDiagramB C X (.of (V, true))) (down : RibbonDiagramB C (.of (V, true)) X),
      up.eval θ = u ∧ down.eval θ = v ∧
      (P → up = .coupon X (.of (V, true)) u ∧ down = .coupon (.of (V, true)) X v) ∧
      (¬P → up.figure = (.id X : RibbonDiagramB C X X).figure ∧
        down.figure = (.id X : RibbonDiagramB C X X).figure) := by
  by_cases hP : P
  · exact ⟨.coupon X (.of (V, true)) u, .coupon (.of (V, true)) X v, rfl, rfl, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd hP h⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h hP
    exact ⟨.id _, .id _, rfl, rfl, fun h => absurd h hP, fun _ => ⟨rfl, rfl⟩⟩

end Lines

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C] (θ : 𝟭 C ≅ 𝟭 C)
  {S S' : DGGPR.DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {ball : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → W.carrier}
  {tube : t.toTriangulation.Simplex 2 → ℝ × ℝ × ℝ → W.carrier}
  {M : t.toTriangulation.Simplex 2 → C}
  {R : t.toTriangulation.Simplex 2 → FreeMonoidalCategory (C × Bool)}

/-- **Other diagrams in the cubes.**  Let `Γ` show the coupons `f s` in the balls and ribbons in the
tubes.  Then some ribbon graph shows the diagrams `P s` in the balls and the lines `R F` in the
tubes and agrees with `Γ` elsewhere.  It is equal to `Γ` by graphical calculus if maps `u F` and
`v F`, which compose to the identity of the lines `R F`, turn the values of the diagrams `P s` into
`f s`. -/
theorem IsDrawnIn.exists_pictures (hc : AreDualCubes t ball tube)
    {f : ∀ s : t.toTriangulation.Simplex 3,
      lineProduct (fun i => M (s.face i)) (!decide (t.sign s = 1)) ⟶
        lineProduct (fun i => M (s.face i)) (decide (t.sign s = 1))}
    {Γ : DGGPR.CobordismGraph (S := S) (S' := S') W}
    (hΓ : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      Γ.figure) (P : PointPictures t R)
    (u : ∀ F, RibbonDiagramB.obj (R F) ⟶ M F) (v : ∀ F, M F ⟶ RibbonDiagramB.obj (R F))
    (h : ∀ F, ¬IsInnerLine t F → ∃ h : R F = .of (M F, true),
      u F = eqToHom (congrArg RibbonDiagramB.obj h) ∧
      v F = eqToHom (congrArg RibbonDiagramB.obj h.symm)) :
    ∃ G : DGGPR.CobordismGraph (S := S) (S' := S') W, IsDrawnIn ball tube P G.figure ∧
      ManifoldFigure.part G.figure (cubePoints ball tube)ᶜ =
        ManifoldFigure.part Γ.figure (cubePoints ball tube)ᶜ ∧
      ((∀ F, u F ≫ v F = 𝟙 _) →
        (∀ s : t.toTriangulation.Simplex 3,
          DefectTQFT.rowMap (R := fun i => .of (M (s.face i), true)) (R' := fun i => R (s.face i))
              (fun i => v (s.face i)) _ ≫ (P s).eval θ ≫
            DefectTQFT.rowMap (R := fun i => R (s.face i)) (R' := fun i => .of (M (s.face i), true))
              (fun i => u (s.face i)) _ = (pointCoupon _ (f s)).eval θ) →
        ∀ n, IsEqualInCalculus k θ ⟨W, Γ, n⟩ ⟨W, G, n⟩) := by
  choose up down hu hv hin hout using fun F =>
    exists_lineDiagram (θ := θ) (IsInnerLine t F) (u F) (v F) (h F)
  -- first the balls
  obtain ⟨T, hT, hoT, hcT⟩ := exists_exchange k θ Γ hc.isOrientedCube_ball
    (fun s s' hs p hp q hq e => absurd e ((hc.disjoint_ball hs).ne_of_mem
      (mem_image_of_mem _ hp) (mem_image_of_mem _ hq)))
    (fun s => isCompressible_pointCoupon _ (f s)) hΓ.part_ball
    fun s => (rowDiagram (fun i => down (s.face i)) _).comp
      ((P s).comp (rowDiagram (fun i => up (s.face i)) _))
  have hmb (s) : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (ball s) :=
    (hc.isOrientedCube_ball s).1.mdifferentiable (by simp)
  have hmt {F} (hF : IsInnerLine t F) : MDifferentiable 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tube F) :=
    (hc.isOrientedCube_tube hF).1.mdifferentiable (by simp)
  have hbs (s) {p : ℝ × ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) :=
    (part_cube_eq_iff (hc.isOrientedCube_ball s).2.2 _ _).1 (hT s) p hp
  -- then the tubes
  obtain ⟨G, hG, hoG, hcG⟩ := exists_exchange k θ T
    (ι := {F : t.toTriangulation.Simplex 2 // IsInnerLine t F}) (β := fun F => tube F.1)
    (fun F => hc.isOrientedCube_tube F.2)
    (fun F F' h p hp q hq e => hc.face_of_tube_eq F.2 F'.2 (fun h' => h (Subtype.ext h')) hp hq e)
    (fun F => isCompressible_coupons (R F.1) (R F.1) (M F.1, true) (u F.1) (v F.1))
    (fun ⟨F, hF⟩ => by
      refine (part_cube_eq_iff (hc.isOrientedCube_tube hF).2.2 _ _).2 fun p hp => ?_
      by_cases h3 : p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)
      · have hx := hoT (tube F p) fun s hs =>
          (hc.disjoint_ball_tube hF s).ne_of_mem hs ⟨p, ⟨hp, h3⟩, rfl⟩ rfl
        have h1 := (part_cube_eq_iff (hc.isOrientedCube_tube hF).2.2 _ _).1 (hΓ.part_tube hF) p hp
        obtain ⟨q, hq, rfl⟩ := exists_slab_eq hp h3
        have hq' := squeeze_mem_cube false hq
        refine (showsAt_comp_upper (hmt hF) hq').2 ((showsAt_comp_lower
          (mdifferentiable_squeeze (hmt hF) true) hq).2 (hx.trans ?_))
        exact (showsAt_id_squeeze (mdifferentiable_squeeze (hmt hF) true) hq false).1
          ((showsAt_id_squeeze (hmt hF) hq' true).1 h1)
      · obtain ⟨s, i, b, rfl, hb, q, hq, rfl⟩ := exists_tubeEnd_eq hF hp h3
        have hs := hbs s (ballEnd_mem_cube b i hq)
        obtain ⟨hup, hdown⟩ := hin _ hF
        have hend {X Y} {D : RibbonDiagramB C X Y} := hc.showsAt_tubeEnd_iff hF hb hq
          (G := T.figure) (D := D)
        rw [LineBegins] at hb
        cases b
        · refine (showsAt_comp_upper (hmt hF) (squeeze_mem_cube true hq)).2 ((showsAt_comp_upper
            (mdifferentiable_squeeze (hmt hF) true) hq).2 ?_)
          rw [← hdown]
          exact hend.2 ((showsAt_ballEnd_false (hmb s) hq (by simp; tauto)).1 hs)
        · refine (showsAt_comp_lower (hmt hF) hq).2 ?_
          rw [← hup]
          exact hend.2 ((showsAt_ballEnd_true (hmb s) hq (by simp; tauto)).1 hs))
    fun F => .id (R F.1)
  refine ⟨G, ⟨fun s => (part_cube_eq_iff (hc.isOrientedCube_ball s).2.2 _ _).2 fun p hp => ?_,
    fun hF => hG ⟨_, hF⟩⟩, FurtherTheory.Orbifold.part_eq_of_forall fun x hx => ⟨{x}, rfl,
      (hoG x fun F h => hx (Or.inr (mem_iUnion₂.2 ⟨F.1, F.2, h⟩))).trans
        (hoT x fun s h => hx (Or.inl (mem_iUnion.2 ⟨s, h⟩)))⟩, fun h1 h2 n =>
    isEqualInCalculus_equivalence.trans (hcT (fun s => ?_) n) (hcG (fun F => ?_) n)⟩
  · by_cases hx : ∃ F, IsInnerLine t F ∧ ball s p ∈ tube F '' Icc 0 1
    · obtain ⟨F, hF, q, hq, e⟩ := hx
      have h3 : q.2.2 ∉ Ioo (1 / 2 : ℝ) (3 / 4) := fun h3 =>
        (hc.disjoint_ball_tube hF s).ne_of_mem (mem_image_of_mem _ hp) ⟨q, ⟨hq, h3⟩, rfl⟩ e.symm
      have h4 := (part_cube_eq_iff (hc.isOrientedCube_tube hF).2.2 _ _).1 (hG ⟨F, hF⟩) q hq
      obtain ⟨s₁, i, b, rfl, hb, r, hr, rfl⟩ := exists_tubeEnd_eq hF hq h3
      rw [hc.tube_eq hF hb hr] at e
      have hr' := ballEnd_mem_cube b i hr
      obtain rfl : s₁ = s := by_contra fun hne => (hc.disjoint_ball hne).ne_of_mem
        (mem_image_of_mem _ hr') (mem_image_of_mem _ hp) e
      obtain rfl := (hc.isOrientedCube_ball s₁).2.2 hr' hp e
      refine (showsAt_ballEnd_id (hmb s₁) hr (by rw [hb, LineBegins]; simp)).2 ?_
      exact (hc.showsAt_tubeEnd_iff hF hb hr).1 ((showsAt_tubeEnd_id (hmt hF) hr b).1 h4)
    · refine (hoG _ fun F h => hx ⟨F.1, F.2, h⟩).trans ?_
      have hs := hbs s hp
      by_cases h3 : p.2.2 ∈ Ioo (1 / 2 : ℝ) (3 / 4)
      · obtain ⟨q, hq, rfl⟩ := exists_slab_eq hp h3
        have hq' := squeeze_mem_cube false hq
        have h := mdifferentiable_squeeze (hmb s) true
        exact (showsAt_comp_upper (hmb s) hq').2 ((showsAt_comp_lower h hq).2
          ((showsAt_comp_lower h hq).1 ((showsAt_comp_upper (hmb s) hq').1 hs)))
      · obtain ⟨i, b, hb, q, hq, rfl⟩ := exists_ballEnd_eq s hp h3
        have hF : ¬IsInnerLine t (s.face i) := fun hF =>
          hx ⟨_, hF, tubeEnd b q, tubeEnd_mem_cube b hq, hc.tube_eq hF hb hq⟩
        obtain ⟨hup, hdown⟩ := hout _ hF
        rw [LineBegins] at hb
        refine (showsAt_ballEnd_id (hmb s) hq (by rw [hb]; simp)).2 ?_
        cases b
        · rw [ShowsAt, ← hdown]
          exact (showsAt_ballEnd_false (hmb s) hq (by simp; tauto)).1 hs
        · rw [ShowsAt, ← hup]
          exact (showsAt_ballEnd_true (hmb s) hq (by simp; tauto)).1 hs
  · show 𝟙 _ ≫ (pointCoupon _ (f s)).eval θ ≫ 𝟙 _ =
      (rowDiagram _ _).eval θ ≫ (P s).eval θ ≫ (rowDiagram _ _).eval θ
    rw [Category.id_comp, Category.comp_id, ← h2 s, eval_rowDiagram, eval_rowDiagram]
    simp only [hu, hv]
  · show u F.1 ≫ 𝟙 _ ≫ v F.1 = 𝟙 _
    rw [← h1 F.1]
    exact congrArg (u F.1 ≫ ·) (Category.id_comp _)

/-- **Any diagrams can be drawn in the cubes**, if the lines that end on the boundary stay. -/
theorem IsDrawnIn.exists_pictures_of_eq (hc : AreDualCubes t ball tube)
    {f : ∀ s : t.toTriangulation.Simplex 3,
      lineProduct (fun i => M (s.face i)) (!decide (t.sign s = 1)) ⟶
        lineProduct (fun i => M (s.face i)) (decide (t.sign s = 1))}
    {Γ : DGGPR.CobordismGraph (S := S) (S' := S') W}
    (hΓ : IsDrawnIn ball tube (R := fun F => .of (M F, true)) (fun s => pointCoupon _ (f s))
      Γ.figure) (P : PointPictures t R) (h : ∀ F, ¬IsInnerLine t F → R F = .of (M F, true)) :
    ∃ G : DGGPR.CobordismGraph (S := S) (S' := S') W, IsDrawnIn ball tube P G.figure ∧
      ManifoldFigure.part G.figure (cubePoints ball tube)ᶜ =
        ManifoldFigure.part Γ.figure (cubePoints ball tube)ᶜ := by
  classical
  obtain ⟨G, hG, ho, -⟩ := IsDrawnIn.exists_pictures ℤ (.refl _) hc hΓ P
    (fun F => if hF : IsInnerLine t F then 0 else eqToHom (congrArg RibbonDiagramB.obj (h F hF)))
    (fun F => if hF : IsInnerLine t F then 0 else
      eqToHom (congrArg RibbonDiagramB.obj (h F hF)).symm)
    fun F hF => ⟨h F hF, dif_neg hF, dif_neg hF⟩
  exact ⟨G, hG, ho⟩

end DefectTQFT

end
