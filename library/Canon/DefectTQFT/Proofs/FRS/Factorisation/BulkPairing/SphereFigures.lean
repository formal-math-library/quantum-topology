/-
The closed drawing of the two-point sphere in the coordinates of the drawing.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ClosedSphere
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.OuterGraph
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.CurveBand
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Figure

/-!
# The figure of the closed drawing

In the coordinates of the drawing each ribbon of the two-point sphere is a band along the graph of
its elevation and place over the levels, framed out of the screen, and each square lies at the
height of the lift of the middle slice: `0` for the six squares of the network, `2` and `-2` at
the bottom.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.drawingBands`: the bands over given levels.
* `DefectTQFT.FRS.SphereSketch.liftDrawing`: a decorated point of the drawing in the sphere.
* `DefectTQFT.FRS.SphereSketch.squarePoint`: the squares.

## Main results

* `DefectTQFT.FRS.SphereSketch.figure_closedSphere_fst`: the ribbons of the closed drawing.
* `DefectTQFT.FRS.SphereSketch.figure_closedSphere_snd`: its squares.
-/

open CategoryTheory MonoidalCategory MonObj Set RibbonGraphB DGGPR BordismB
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open DGGPR.StateSpace.SphereGluing (near isLocalDiffeomorph_near)
open DefectTQFT.ArcBall (curveBand)
open DefectTQFT.HandlebodyModel (figure_eq_image)
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

/-- A ribbon on a level, in the coordinates of the drawing. -/
def ribbonPoint (x : Ribbon) (Z : ℝ) : ℝ × ℝ × ℝ :=
  (x.elevation Z, x.place Z, Z)

theorem contDiff_ribbonPoint (x : Ribbon) : ContDiff ℝ ∞ (ribbonPoint x) :=
  x.contDiff_elevation.prodMk (x.contDiff_place.prodMk contDiff_id)

/-- The six squares of the network are in the middle slice. -/
theorem lift_square {R : Rect} (hR : ∀ u, R ≠ .cap u) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    lift (R.square q).1 (R.square q).2 = 0 := by
  obtain ⟨⟨x1, x2⟩, z1, z2⟩ := R.square_mem hq
  generalize (R.square q).1 = X at x1 x2
  generalize (R.square q).2 = Z at z1 z2
  have hε : scale = 1 / 100 := rfl
  have clear : ∀ {b : Bool} {Z : ℝ}, poleLevel b + scale ≤ Z → 1 ≤ segment b Z := fun h =>
    le_segment_iff.2 (by linarith)
  rcases R with u | b | b | b
  · exact absurd rfl (hR u)
  · simp only [Rect.sides] at x1 x2 z1 z2
    have h : -(12 / 5) ≤ Z := by cases b <;> simp [poleLevel] at z1 <;> linarith
    have hg : segment b Z ≤ -1 := segment_le_iff.2 (by rw [hε]; linarith)
    have hown : poleLift b X Z = 0 := poleLift_eq_zero fun above => by
      rw [gap_of_le (by linarith), columnPlace_of_ge b above h, standPlace_of_le b above hg, hε]
      rw [hε] at x1 x2
      cases above
      · exact le_abs.2 (Or.inr (by norm_num; linarith))
      · exact le_abs.2 (Or.inl (by norm_num; linarith))
    rw [lift_of_clear (by linarith)]
    cases b
    · rw [hown, poleLift_of_far fun _ a => le_abs.2 (Or.inl ?_), zero_add]
      rw [columnPlace_north_of_le a h (by simp [poleLevel] at z2; linarith)]
      simp only [stand, Bool.false_eq_true, if_false, hε] at x1
      cases a <;> norm_num [hε] <;> linarith
    · rw [hown, poleLift_of_level (clear ?_), add_zero]
      simp [poleLevel, hε] at z1 ⊢
      linarith
  · simp only [Rect.sides] at x1 x2 z1 z2
    have h : -(12 / 5) ≤ Z := by cases b <;> simp [poleLevel, hε] at z1 <;> linarith
    rw [lift_of_clear (by linarith)]
    cases b
    · rw [poleLift_of_level (clear z1), poleLift_of_far fun _ a => le_abs.2 (Or.inl ?_), zero_add]
      rw [columnPlace_north_of_le a h (by simp [poleLevel, hε] at z2; linarith)]
      cases a <;> norm_num [hε] <;> linarith
    · rw [poleLift_of_level (clear z1), poleLift_of_level (clear ?_), add_zero]
      simp [poleLevel, hε] at z1 ⊢
      linarith
  · have hb : ∀ b', poleLevel b' + scale ≤ Z := fun b' => by
      cases b <;> cases b' <;> simp [Rect.sides, poleLevel, hε] at z1 ⊢ <;> linarith
    have hZ : -(17 / 5) ≤ Z := by
      have := hb true
      simp [poleLevel, hε] at this
      linarith
    exact lift_eq_zero hZ fun b' hs => absurd (clear (hb b')) (not_le.2 hs)

/-- A square in the coordinates of the drawing. -/
def squarePoint (R : Rect) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (lift (R.square q).1 (R.square q).2, R.square q)

theorem squarePoint_of_ne_cap {R : Rect} (hR : ∀ u, R ≠ .cap u) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : squarePoint R q = (0, R.square q) :=
  Prod.ext (lift_square hR hq) rfl

theorem squarePoint_cap (above : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    squarePoint (.cap above) q = capSquare above q :=
  Prod.ext (lift_capSquare above hq) rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A] {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
  (a : 𝟙_ C ⟶ l true ⊗ l false) (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- The bands of the ribbons over given levels. -/
def drawingBands (I : Ribbon → Set ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :=
  ⋃ x : Ribbon, curveBand (ribbonPoint x) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) 1 (I x)
    ((sketch A φ a c).colour x)

/-- A decorated point of the drawing in the three-sphere. -/
def liftDrawing (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : (BordismB.sphere 2).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨near (drawingSpace z.1), readVec z.1 z.2.1, readVec z.1 z.2.2.1, z.2.2.2⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Decorated points of the three-sphere are equal when their vectors are equal in the model
space, so that no two points are compared. -/
theorem spherePoint_ext {x y : (BordismB.sphere 2).carrier} (h : x = y)
    {a b c d : EuclideanSpace ℝ (Fin (2 + 1))} (h1 : a = b) (h2 : c = d) {X Y : C} (h3 : X = Y) :
    (⟨x, a, c, X⟩ : Σ x : (BordismB.sphere 2).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) = ⟨y, b, d, Y⟩ := by
  subst h h1 h2 h3
  rfl

theorem mfderiv_screenChart (p v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) screenChart p v : EuclideanSpace ℝ (Fin (2 + 1))) =
      readVec (unscreen p) (fderiv ℝ unscreen p v) := by
  refine (mfderiv_comp_apply p (g := near ∘ drawingSpace) (f := unscreen)
    ((isLocalDiffeomorph_near.contMDiff.comp
      contDiff_drawingSpace.contMDiff).mdifferentiableAt (by simp))
    ((contDiff_unscreen.differentiable (by simp)) p).mdifferentiableAt v).trans ?_
  rw [mfderiv_eq_fderiv]
  exact readVec_eq _ _

/-- A vector of the screen in the three-sphere. -/
def screenVector (p v : ℝ × ℝ × ℝ) : EuclideanSpace ℝ (Fin (2 + 1)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) screenChart p v

theorem fderiv_unscreen_depth (p : ℝ × ℝ × ℝ) :
    fderiv ℝ unscreen p ((1 : ℝ), (0 : ℝ), (0 : ℝ)) = ((40 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  rw [← ((contDiff_unscreen.differentiable (by simp)) p).lineDeriv_eq_fderiv]
  obtain ⟨d, s, h⟩ := p
  have e : ∀ t : ℝ, unscreen ((d, s, h) + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))) =
      unscreen (d, s, h) + t • ((40 : ℝ), (0 : ℝ), (0 : ℝ)) := fun t => by
    simp [unscreen]
    ring
  simp only [lineDeriv, e]
  exact (((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).deriv.trans (one_smul _ _)

omit [RightRigidCategory C] in
theorem unscreen_cubePoint (x : Ribbon) (t : ℝ) :
    unscreen ((screenSketch A φ a c).cubePoint 0 1 x t) = ribbonPoint x (climb t) := by
  refine Eq.trans ?_ (unscreen_screen _ _ t)
  exact congrArg unscreen (Prod.ext rfl (Prod.ext rfl (by
    show (t - 0) / (1 - 0) = t
    simp)))

omit [RightRigidCategory C] in
theorem fderiv_unscreen_cubeSpeed (x : Ribbon) (t : ℝ) :
    fderiv ℝ unscreen ((screenSketch A φ a c).cubePoint 0 1 x t)
        ((screenSketch A φ a c).cubeSpeed 0 1 x t) =
      (79 / 10 : ℝ) • deriv (ribbonPoint x) (climb t) := by
  set S := screenSketch A φ a c
  have h1 : HasDerivAt (fun s => unscreen (S.cubePoint 0 1 x s))
      (fderiv ℝ unscreen (S.cubePoint 0 1 x t) (S.cubeSpeed 0 1 x t)) t :=
    ((contDiff_unscreen.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
      (S.hasDerivAt_cubePoint 0 1 x t)
  have hc : HasDerivAt climb (79 / 10) t := by
    rw [show ⇑climb = fun s => -6 + 79 / 10 * s from funext climb_apply]
    exact (((hasDerivAt_id' t).const_mul (79 / 10 : ℝ)).const_add (-6 : ℝ)).congr_deriv (mul_one _)
  have h2 : HasDerivAt (fun s => ribbonPoint x (climb s))
      ((79 / 10 : ℝ) • deriv (ribbonPoint x) (climb t)) t :=
    ((contDiff_ribbonPoint x).differentiable (by simp) _).hasDerivAt.scomp t hc
  exact h1.unique (h2.congr_of_eventuallyEq
    (.of_forall fun s => unscreen_cubePoint A φ a c x s))

theorem ends_mem_climb (x : Ribbon) : climb 0 ≤ x.ends.1 ∧ x.ends.2 ≤ climb 1 := by
  rw [climb_apply, climb_apply]
  rcases x with ⟨_ | _, _ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
    norm_num [Ribbon.ends, poleLevel, scale]

/-- A decorated point of the screen in the three-sphere. -/
def screenPoint (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : (BordismB.sphere 2).carrier,
      TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C :=
  ⟨screenChart z.1, screenVector z.1 z.2.1, screenVector z.1 z.2.2.1, z.2.2.2⟩

omit [RightRigidCategory C] in
/-- A point of a ribbon of the diagram is that point of its band. -/
theorem screenPoint_ribbon (x : Ribbon) (t α β g : ℝ) (X : C) :
    screenPoint ((screenSketch A φ a c).cubePoint 0 1 x t,
        α • (screenSketch A φ a c).cubeSpeed 0 1 x t,
        β • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + g • (screenSketch A φ a c).cubeSpeed 0 1 x t, X) =
      liftDrawing (ribbonPoint x (climb t), (α * (79 / 10) * 1) • deriv (ribbonPoint x) (climb t),
        (β * 40) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          (g * (79 / 10)) • deriv (ribbonPoint x) (climb t), X) := by
  refine spherePoint_ext (congrArg (fun P => near (drawingSpace P))
    (unscreen_cubePoint A φ a c x t)) ?_ ?_ rfl
  · refine (mfderiv_screenChart _ _).trans ?_
    erw [map_smul, fderiv_unscreen_cubeSpeed, unscreen_cubePoint]
    rw [smul_smul]
    show _ = readVec _ ((α * (79 / 10) * 1) • _)
    rw [_root_.mul_one]
  · refine (mfderiv_screenChart _ _).trans ?_
    erw [map_add, map_smul, map_smul, fderiv_unscreen_cubeSpeed, fderiv_unscreen_depth,
      unscreen_cubePoint]
    rw [smul_smul, show β • ((40 : ℝ), (0 : ℝ), (0 : ℝ)) =
      (β * 40) • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) by simp]

theorem mem_Icc_climb (x : Ribbon) {t : ℝ} :
    climb t ∈ Icc x.ends.1 x.ends.2 ↔
      t ∈ Icc (climb.symm x.ends.1) (climb.symm x.ends.2) :=
  and_congr climb.symm_apply_le.symm climb.le_symm_apply.symm

omit [RightRigidCategory C] in
theorem unscreen_cubeSquare (R : Rect) (q : ℝ × ℝ) :
    unscreen ((screenSketch A φ a c).cubeSquare 0 1 R q) = squarePoint R q := by
  have e : (screenSketch A φ a c).cubeSquare 0 1 R q =
      (drawDepth (lift (R.square q).1 (R.square q).2) (R.square q).1 (R.square q).2,
        screen (R.square q).1, climb.symm (R.square q).2) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show (1 / 2 : ℝ) = _
      simp [drawDepth]
    · show screen R.sides.1.1 + (screen R.sides.1.2 - screen R.sides.1.1) * q.1 = _
      simp [screen, Rect.square]
      ring
    · show (climb.symm R.sides.2.1 + (climb.symm R.sides.2.2 - climb.symm R.sides.2.1) * q.2 - 0) /
        (1 - 0) = _
      show ((R.sides.2.1 + 6) * (10 / 79) +
        ((R.sides.2.2 + 6) * (10 / 79) - (R.sides.2.1 + 6) * (10 / 79)) * q.2 - 0) / (1 - 0) =
        ((R.square q).2 + 6) * (10 / 79)
      simp [Rect.square]
      ring
  rw [e, squarePoint]
  generalize R.square q = P
  have := unscreen_screen (lift P.1 P.2) P.1 (climb.symm P.2)
  rw [climb.apply_symm_apply] at this
  exact this

/-- **The ribbons of the closed drawing.** -/
theorem figure_closedSphere_fst :
    (closedSphere A φ a c).graph.figure.1 =
      liftDrawing '' drawingBands A φ a c fun x => Icc x.ends.1 x.ends.2 := by
  have hfig : (closedSphere A φ a c).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) screenChart (screenDiagram A φ a c).figure :=
    figure_eq_image (closedSphere A φ a c).graph (row_screenSketch_eq_empty A φ a c (Or.inl rfl)
        (isWindow_screenSketch A φ a c).low)
      (row_screenSketch_eq_empty A φ a c (Or.inr rfl) (isWindow_screenSketch A φ a c).high) fun _ => rfl
  rw [hfig]
  show screenPoint '' (screenDiagram A φ a c).strandFigure = _
  ext z
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, t, ht, -, α, hα, β, hβ, g, rfl⟩ :=
      ((screenSketch A φ a c).mem_strandFigure_diagram (isWindow_screenSketch A φ a c)).1 hp
    exact ⟨_, mem_iUnion.2 ⟨x, climb t, (mem_Icc_climb x).2 ht, α * (79 / 10), by positivity,
      β * 40, by positivity, g * (79 / 10), rfl⟩, (screenPoint_ribbon A φ a c x t α β g _).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨x, Z, hZ, α, hα, β, hβ, g, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨t, rfl⟩ := climb.surjective Z
    obtain ⟨m1, m2⟩ := ends_mem_climb x
    refine ⟨_, ((screenSketch A φ a c).mem_strandFigure_diagram
      (isWindow_screenSketch A φ a c)).2 ⟨x, t, (mem_Icc_climb x).1 hZ,
        ⟨climb.le_iff_le.1 (m1.trans hZ.1), climb.le_iff_le.1 (hZ.2.trans m2)⟩,
        α / (79 / 10), by positivity, β / 40, by positivity, g / (79 / 10), rfl⟩, ?_⟩
    refine (screenPoint_ribbon A φ a c x t _ _ _ _).trans ?_
    rw [div_mul_cancel₀ _ (by norm_num), div_mul_cancel₀ _ (by norm_num),
      div_mul_cancel₀ _ (by norm_num)]
    rfl

/-- **The squares of the closed drawing.** -/
theorem figure_closedSphere_snd :
    (closedSphere A φ a c).graph.figure.2 = {w | ∃ R : Rect,
      w.2 = Arrow.mk ((sketch A φ a c).morph R) ∧
      IsSameCoupon (fun q : unitSquare => near (drawingSpace (squarePoint R (q : ℝ × ℝ)))) w.1} := by
  set S := screenSketch A φ a c
  have hfig : (closedSphere A φ a c).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) screenChart (screenDiagram A φ a c).figure :=
    figure_eq_image (closedSphere A φ a c).graph (row_screenSketch_eq_empty A φ a c (Or.inl rfl)
        (isWindow_screenSketch A φ a c).low)
      (row_screenSketch_eq_empty A φ a c (Or.inr rfl) (isWindow_screenSketch A φ a c).high) fun _ => rfl
  have hall : ∀ R : Rect, 0 < S.bot R ∧ S.top R < 1 := fun R => by
    show 0 < (R.sides.2.1 + 6) * (10 / 79) ∧ (R.sides.2.2 + 6) * (10 / 79) < 1
    rcases R with ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ | ⟨_ | _⟩ <;>
      norm_num [Rect.sides, poleLevel, scale]
  have hsq : ∀ R : Rect, screenChart ∘ unitSquare.domRestrict (S.cubeSquare 0 1 R) =
      fun q : unitSquare => near (drawingSpace (squarePoint R (q : ℝ × ℝ))) := fun R =>
    funext fun q => congrArg (fun P => near (drawingSpace P)) (unscreen_cubeSquare A φ a c R q)
  rw [hfig]
  ext w
  simp only [Figure.image, Diagram.figure, screenDiagram]
  rw [S.couponFigure_diagram (isWindow_screenSketch A φ a c)]
  constructor
  · rintro ⟨_, ⟨R, -, rfl⟩, h2, h3⟩
    exact ⟨R, h2, hsq R ▸ h3⟩
  · rintro ⟨R, h2, h3⟩
    exact ⟨_, ⟨R, hall R, rfl⟩, h2, (hsq R).symm ▸ h3⟩

end DefectTQFT.FRS.SphereSketch

end
