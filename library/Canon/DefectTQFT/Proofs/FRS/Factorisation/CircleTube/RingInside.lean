/-
The figure of the sheet in the tube of the surgery along a circle to cut along.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.ColumnJoining
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleTube.RingSheet

/-!
# The sheet's figure in the tube

Read through the embedding of a filling of the sheet the tube of radius one is the band at the
level zero, where the network spliced from the figure round the circle has the ring, the two
lines and the four rectangles.  So the filling meets the tube of radius `ρ ≤ l` in the line at the
angle `π` alone, and inside the tube of radius one the surgery makes of the rest the picture of
the ring and of the two verticals.

Everything here is a helper for the factorisation of the correlators.

## Main definitions

* `DefectTQFT.FRS.readFramed f r h`: a point with two vectors of the coordinates of the old tube,
  read in `X × ℝ`.

## Main results

* `DefectTQFT.FRS.image_readFramed_ringCoords`: the ribbons round the circle, read in the sheet.
* `DefectTQFT.FRS.ringFigure_inside`: the figure of the sheet in the tube.
-/

open CategoryTheory DGGPR RibbonGraphB Set Filter Real
open scoped Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {D : Double X}

/-- A coloured point of the coordinates of the old tube with two vectors, read in `X × ℝ`. -/
def readFramed (f : ℝ × ℝ × ℝ → X.carrier) (r : ℝ) (h : X.carrier → ℝ)
    (y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) :
    Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C :=
  ⟨readCoord f r h y.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r h) y.1 y.2.1,
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r h) y.1 y.2.2.1, y.2.2.2⟩

/-- Along the level a straight line of angle and radius is read as the curve it runs over. -/
theorem mfderiv_readCoord_level (hf : IsCircleCollar X f r) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : E → X.carrier} {c : ℝ → E} {w : E} {φ x a b : ℝ}
    (hG : MDifferentiableAt 𝓘(ℝ, E) (𝓡∂ 2) G (c 0)) (hc : HasDerivAt c w 0)
    (he : (fun s : ℝ => bandLine f r (φ + a * s) (ringHeight (x + b * s))) =ᶠ[𝓝 0] G ∘ c) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) (φ, x, 0)
        (a, b, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv 𝓘(ℝ, E) (𝓡∂ 2) G (c 0) w : EuclideanSpace ℝ (Fin 2)), 0) := by
  set q : ℝ → ℝ × ℝ × ℝ := fun s => (φ + a * s, x + b * s, 0)
  have hq : HasDerivAt q (a, b, 0) 0 :=
    ((((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add φ).congr_deriv (_root_.mul_one a)).prodMk
      (((((hasDerivAt_id' (0 : ℝ)).const_mul b).const_add x).congr_deriv
        (_root_.mul_one b)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  have h1 := (mdifferentiableAt_readCoord (D := D) hf (q 0)).hasMFDerivAt.comp (f := q) (0 : ℝ)
    hq.hasFDerivAt.hasMFDerivAt
  have h2 := (hG.hasMFDerivAt.comp (f := c) (0 : ℝ) hc.hasFDerivAt.hasMFDerivAt).prodMk
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (0 : ℝ) (0 : ℝ))
  have hev : readCoord f r D.height ∘ q =ᶠ[𝓝 0] fun s => ((G ∘ c) s, (0 : ℝ)) := by
    filter_upwards [he] with s hs
    exact (readCoord_level_zero _ _ _).trans (Prod.ext hs rfl)
  have e := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1)
    ((h1.congr_of_eventuallyEq hev.symm).mfderiv.symm.trans h2.mfderiv)
  have q0 : q 0 = (φ, x, 0) := by simp [q]
  have e' : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) (q 0)
      (a, b, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) =
      ((mfderiv 𝓘(ℝ, E) (𝓡∂ 2) G (c 0) w : EuclideanSpace ℝ (Fin 2)), 0) :=
    ((congrArg _ (one_smul ℝ ((a, b, 0) : ℝ × ℝ × ℝ)).symm).trans e).trans
      (Prod.ext (congrArg (mfderiv 𝓘(ℝ, E) (𝓡∂ 2) G (c 0)) (one_smul ℝ w)) rfl)
  rwa [q0] at e'

/-- A ribbon of the coordinates is read as one in the slice. -/
theorem image_readFramed_framedPoints (hf : IsCircleCollar X f r) {φ x : ℝ} {E : ℝ × ℝ × ℝ}
    {V : EuclideanSpace ℝ (Fin 2)}
    (hE : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) (φ, x, 0) E :
      EuclideanSpace ℝ (Fin 2) × ℝ) = (V, 0)) :
    readFramed f r D.height '' framedPoints A (φ, x, 0) E (0, 0, 1) =
      levelPoints (bandLine f r φ (ringHeight x)) V := by
  obtain ⟨κ, hκ, hup⟩ := exists_mfderiv_readCoord_up (D := D) hf φ x
  set P : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (readCoord f r D.height) (φ, x, 0)
  have hv : ∀ a : ℝ, P (a • E) = a • ((V, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun a =>
    (map_smul P a E).trans (congrArg (a • ·) hE)
  have hw : ∀ b c : ℝ, P (b • (0, 0, 1) + c • E) =
      (b * κ) • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
        c • ((V, 0) : EuclideanSpace ℝ (Fin 2) × ℝ) := fun b c => by
    rw [map_add, hv, map_smul, show P (0, 0, 1) = _ from hup]
    simp [Prod.smul_mk]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨a, ha, b * κ, mul_pos hb hκ, c,
      Network.figurePoint_ext (readCoord_level_zero _ _ _) (hv a) (hw b c)⟩
  · rintro ⟨a, ha, b, hb, c, rfl⟩
    refine ⟨_, ⟨a, ha, b / κ, div_pos hb hκ, c, rfl⟩,
      Network.figurePoint_ext (readCoord_level_zero _ _ _) (hv a) ?_⟩
    refine (hw _ _).trans ?_
    rw [div_mul_cancel₀ _ hκ.ne']

section Sheet

variable [RightRigidCategory C] {ε : ℝ} {hf : IsCircleCollar X f ε} (B : BandLayout hf D)

omit [RightRigidCategory C] in
/-- A collar is one at the width of a band layout in it. -/
theorem BandLayout.isCircleCollar_width : IsCircleCollar X f B.width :=
  hf.narrow B.width_pos (by linarith [B.width_mul, B.width_pos])

omit [RightRigidCategory C] in
/-- **The ribbons round the circle, read in the sheet.** -/
theorem image_readFramed_ringCoords {l : ℝ} :
    readFramed f B.width D.height '' ringCoords A l = ringStrands f B.width l := by
  have hf' := B.isCircleCollar_width
  have hloop : ∀ {t φ σ a b : ℝ}, 0 < σ → ringPolar (φ, σ) = CapPiece.loop t →
      HasDerivAt (fun s => ringPolar (φ + a * s, σ + b * s))
        (CapPiece.loopVel t 1 • CapPiece.loopVel t) 0 →
      readFramed f B.width D.height '' framedPoints A (φ, l * σ, 0) (a, l * b, 0) (0, 0, 1) =
        levelPoints (ringFrame f B.width l (CapPiece.loop t))
          (mfderiv 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f B.width l) (CapPiece.loop t)
            (CapPiece.loopVel t 1 • CapPiece.loopVel t)) := by
    intro t φ σ a b hσ hp hd
    set c := fun s => ringPolar (φ + a * s, σ + b * s)
    have hc0 : c 0 = CapPiece.loop t := by simp [c, hp]
    have hG : MDifferentiableAt 𝓘(ℝ, Plane) (𝓡∂ 2) (ringFrame f B.width l) (c 0) :=
      (hf.contMDiffAt_ringFrame B.width_pos B.width_mul
        (fun h => (CapPiece.loop_mem_window true t).2 (hc0 ▸ h))).mdifferentiableAt (by simp)
    have hE := mfderiv_readCoord_level (D := D) hf' (φ := φ) (a := a) (x := l * σ) (b := l * b)
      hG hd ?_
    · refine (image_readFramed_framedPoints hf' hE).trans ?_
      rw [hc0, ← hp, IsCircleCollar.ringFrame_polar f B.width l hσ]
      rfl
    · have hpos : ContinuousAt (fun s : ℝ => σ + b * s) 0 := by fun_prop
      filter_upwards [hpos.eventually (Ioi_mem_nhds (show (0 : ℝ) < σ + b * 0 by simpa using hσ))]
        with s hs
      show bandLine f B.width (φ + a * s) (ringHeight (l * σ + l * b * s)) =
        ringFrame f B.width l (ringPolar (φ + a * s, σ + b * s))
      rw [IsCircleCollar.ringFrame_polar f B.width l hs, mul_add, ← _root_.mul_assoc]
      rfl
  have hline : ∀ (b : Bool) {x : ℝ}, x ∈ lineReach l b →
      readFramed f B.width D.height '' framedPoints A (sideAngle b, x, 0) (0, side b, 0) (0, 0, 1) =
        levelPoints (bandLine f B.width (sideAngle b) (ringHeight x)) (side b •
          (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (bandLine f B.width (sideAngle b)) (ringHeight x) (1 : ℝ) :
            EuclideanSpace ℝ (Fin 2))) := by
    intro b x hx
    obtain ⟨d, hd, hdh⟩ := exists_hasDerivAt_ringHeight x
    set c := fun s => ringHeight (x + side b * s)
    have hc0 : c 0 = ringHeight x := by simp [c]
    have hd' : HasDerivAt c (d * side b) 0 :=
      HasDerivAt.comp_of_eq (0 : ℝ) hdh
        ((((hasDerivAt_id' (0 : ℝ)).const_mul (side b)).const_add x).congr_deriv
          (_root_.mul_one _)) (by simp)
    have hG : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (bandLine f B.width (sideAngle b)) (c 0) :=
      (hf.contMDiffAt_bandLine B.width_pos B.width_mul _
        (hc0 ▸ (abs_ringHeight_lt x).le.trans (by norm_num))).mdifferentiableAt (by simp)
    have hE := mfderiv_readCoord_level (D := D) hf' (φ := sideAngle b) (a := 0) (x := x)
      (b := side b) hG hd'
      (Eventually.of_forall fun s => by simp [c])
    refine (image_readFramed_framedPoints hf' hE).trans ?_
    rw [hc0]
    refine Eq.trans ?_ (levelPoints_smul _ _ hd)
    refine congrArg (levelPoints _) ?_
    refine (congrArg _ (show d * side b = (d * side b) • (1 : ℝ) from
      (_root_.mul_one _).symm)).trans ((map_smul _ _ _).trans ?_)
    exact (smul_smul d (side b) _).symm
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨y, ⟨t, φ, σ, a, b, ht, hσ, hp, hd, hy⟩ | hy, rfl⟩
    · exact Or.inl (mem_iUnion₂.2 ⟨t, ht, (hloop hσ hp hd).subset (mem_image_of_mem _ hy)⟩)
    · simp only [mem_iUnion] at hy
      obtain ⟨b, x, hx, hy⟩ := hy
      exact Or.inr (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨x, hx,
        (hline b hx).subset (mem_image_of_mem _ hy)⟩⟩)
  · rintro (hz | hz)
    · obtain ⟨t, ht, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨φ, σ, a, b, hσ, hp, hd⟩ := exists_ringPolar_line
        (fun h : CapPiece.loop t = !₂[0, 3] => (CapPiece.loop_mem_window true t).2 h)
        (CapPiece.loopVel t 1 • CapPiece.loopVel t)
      obtain ⟨y, hy, rfl⟩ := (hloop hσ hp hd).superset hz
      exact mem_image_of_mem _ (Or.inl ⟨t, φ, σ, a, b, ht, hσ, hp, hd, hy⟩)
    · obtain ⟨b, hz⟩ := mem_iUnion.1 hz
      obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨y, hy, rfl⟩ := (hline b hx).superset hz
      exact mem_image_of_mem _ (Or.inr (mem_iUnion.2 ⟨b, mem_iUnion₂.2 ⟨x, hx, hy⟩⟩))

variable {M : DecoratedCobordism DecoratedSurface.empty D.surface}
  {e : M.toBordismB.carrier → X.carrier × ℝ} {τ : Circle × ℂ → M.toBordismB.carrier}

/-- A point of the tube of radius one is read over the band. -/
theorem fst_mem_bandSet_of_mem_tube (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    {p : M.toBordismB.carrier} (hp : p ∈ τ '' (univ ×ˢ Metric.closedBall 0 1)) :
    (e p).1 ∈ bandSet f B.width (ringHeight 1) := by
  obtain ⟨⟨c, v⟩, ⟨-, hv⟩, rfl⟩ := hp
  rw [mem_closedBall_zero_iff] at hv
  rw [hτ]
  show f (bandPoint B.width c (discPoint v.re v.im).1) ∈ _
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = c := ⟨_, Circle.exp_arg c⟩
  have e1 : bandPoint B.width (Circle.exp θ) (discPoint v.re v.im).1 =
      annulusPoint θ (B.width / 2 * (discPoint v.re v.im).1) := by
    rw [bandPoint, annulusPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  rw [e1]
  refine bandMap_mem_bandSet f B.width (q := (θ, (discPoint v.re v.im).1)) ?_
  refine le_trans ?_ (abs_ringHeight_le (x := v.re) ((Complex.abs_re_le_norm v).trans hv))
  show |v.re / (2 * √(1 + v.re ^ 2 + v.im ^ 2))| ≤ |v.re / (2 * √(1 + v.re ^ 2))|
  rw [abs_div, abs_div]
  refine div_le_div_of_nonneg_left (abs_nonneg _) (abs_pos.2 (by positivity)) ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) zero_le_two
  linarith [sq_nonneg v.im]

/-- What is carried into the tube of radius one lies in the old one of that radius. -/
theorem mem_tube_of_carry_mem_tubeBall (hf : IsCircleCollar X f r)
    (hτ : ∀ p, e (τ p) = circlePoint f r D.height p) (Sg : RT.TubeSurgery M.toBordismB τ)
    {p : M.toBordismB.carrier} (hp : p ∉ Canon.coreCircle τ)
    (h : Sg.carry p ∈ tubeBall Sg 1) : p ∈ τ '' (univ ×ˢ Metric.closedBall 0 1) := by
  obtain ⟨⟨c, v⟩, ⟨-, hv⟩, hcv⟩ := h
  rw [mem_closedBall_zero_iff] at hv
  have hv0 : v ≠ 0 := fun h0 =>
    Sg.image_carry.subset (mem_image_of_mem Sg.carry hp) ⟨c, by rw [← hcv, h0]⟩
  have hne : ((‖v‖ : ℝ) : ℂ) * c ≠ 0 := by simp [hv0]
  have hinj : Function.Injective τ := fun x y hxy => circlePoint_injective (D := D) hf (by
    rw [← hτ, ← hτ, hxy])
  refine ⟨Canon.exchangeCircles (c, v), ⟨mem_univ _, ?_⟩, Sg.injOn_carry ?_ hp ?_⟩
  · rw [mem_closedBall_zero_iff]
    show ‖((‖v‖ : ℝ) : ℂ) * (c : ℂ)‖ ≤ 1
    rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, Circle.norm_coe,
      _root_.mul_one]
  · rintro ⟨z, hz⟩
    exact hne (congrArg Prod.snd (hinj hz)).symm
  · show Sg.carry (τ (Circle.exp v.arg, ((‖v‖ : ℝ) : ℂ) * (c : ℂ))) = _
    rw [← hcv, Sg.carry_tube _ _ hne]
    exact congrArg Sg.newTube (Canon.exchangeCircles_exchangeCircles (p := (c, v)) hv0)

variable {g : ∀ s, (B.layout.piece s).part.Inner → ℝ → X.carrier × ℝ}
  {ν : ∀ s, (B.layout.piece s).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
  (h : ∀ s, (B.layout.piece s).part.IsDrawn D B.chart B.domain (g s) (ν s))

/-- **The sheet's figure in the tube.**  For the figure round the circle the filling meets the
tube of radius `ρ` in the line at the angle `π` alone and off the ends; inside the tube of radius
one the surgery makes of the rest the ring and the two verticals, and each coupon is wholly
inside that tube or wholly outside. -/
theorem ringFigure_inside (he : D.IsConnectingManifold M.toBordismB e)
    (hτ : ∀ p, e (τ p) = circlePoint f B.width D.height p)
    {hc : range B.collar.map ⊆ B.outsidePart.toPart.source} {F : BandFill B B.outsidePart hc}
    (T : F.splice.NewDrawing D) {eF : F.Inner ≃ Fin 4} {l ρ : ℝ} (hF : F.IsRing l eF)
    (hM : HasFigureOf M e (F.splice.splicedNetwork (SheetPart.matches_ofOpen _ _ _ _ D)
      B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart (fun s _ => h s) T))
    (hMc : (fun w => (e ∘ w.1, w.2)) '' M.graph.figure.2 = (F.splice.splicedNetwork
      (SheetPart.matches_ofOpen _ _ _ _ D) B.chart_apart B.isFieldChart B.chart_mapsTo_outsidePart
      (fun s _ => h s) T).couponFigure)
    (Sg : RT.TubeSurgery M.toBordismB τ) (hl : 0 < l) (hl' : l ≤ 1 / 32) (hρ : ρ ∈ Ioc 0 l) :
    ({z ∈ M.graph.figure.1 | z.1 ∈ τ '' (univ ×ˢ Metric.closedBall 0 ρ)} = piLine τ ρ A) ∧
    (∀ w ∈ M.graph.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)) ∧
    Disjoint (τ '' (univ ×ˢ Metric.closedBall 0 ρ))
      (M.toBordismB.inEnd '' univ ∪ M.toBordismB.outEnd '' univ) ∧
    (BordismFigure.map Sg.carry ({z ∈ M.graph.figure.1 |
          z.1 ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ)}, M.graph.figure.2)).part (tubeBall Sg 1) =
      BordismFigure.part (Figure.image (𝓡∂ (2 + 1)) (tubePlace Sg)
        (({z ∈ (windowLoop false l 3 (⋃ i, apexInside i) A).1 ∪
            (windowLine false l 3 (Icc (1 + CapPiece.apexHeight 0) 3 ∪
              Ici (5 + CapPiece.apexHeight 1)) A).1 ∪
            (windowLine true 1 0 (Ici 0) A).1 | ρ < |z.1.2.1| ∨ z.1.2.2 ≠ 0},
          range (siteCoupon A false l 3)) : Figure C)) (tubeBall Sg 1) ∧
    ∀ w ∈ M.graph.figure.2, (∀ q, Sg.carry (w.1 q) ∈ tubeBall Sg 1) ∨
      ∀ q, Sg.carry (w.1 q) ∉ tubeBall Sg 1 := by
  have hf' := B.isCircleCollar_width
  have hρ1 : ρ ≤ 1 := by linarith [hρ.2]
  have hinj : Function.Injective τ := fun x y hxy => circlePoint_injective (D := D) hf' (by
    rw [← hτ, ← hτ, hxy])
  have hcore : ∀ {p}, p ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ) → p ∉ Canon.coreCircle τ := by
    rintro p hp ⟨z, rfl⟩
    exact hp ⟨(z, 0), ⟨mem_univ _, Metric.mem_closedBall_self hρ.1.le⟩, rfl⟩
  have hball : ∀ (φ x : ℝ) {σ : ℝ},
      tubeCoord τ (φ, x, 0) ∈ τ '' (univ ×ˢ Metric.closedBall 0 σ) ↔ |x| ≤ σ := by
    intro φ x σ
    rw [tubeCoord, hinj.mem_set_image]
    simp [show (⟨x, 0⟩ : ℂ) = (x : ℂ) from rfl, Complex.norm_real]
  -- the figure in the tube of radius one
  have hread : ∀ y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C,
      (⟨e (pushPoint (tubeCoord τ) y).1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (pushPoint (tubeCoord τ) y).1
          (pushPoint (tubeCoord τ) y).2.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e (pushPoint (tubeCoord τ) y).1
          (pushPoint (tubeCoord τ) y).2.2.1, y.2.2.2⟩ :
        Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) = readFramed f B.width D.height y := fun y => by
    have hcomp : readCoord f B.width D.height = e ∘ tubeCoord τ := funext fun t => (hτ _).symm
    have hd := fun v => mfderiv_comp_apply y.1 (he.contMDiff.mdifferentiableAt (by simp))
      (mdifferentiableAt_tubeCoord hf' he hτ y.1) v
    refine Network.figurePoint_ext (congrFun hcomp y.1).symm ?_ ?_ <;> rw [hcomp]
    exacts [(hd _).symm, (hd _).symm]
  have hfigA : ∀ z ∈ M.graph.figure.1, z.1 ∈ τ '' (univ ×ˢ Metric.closedBall 0 1) →
      ∃ y ∈ ringCoords A l, pushPoint (tubeCoord τ) y = z := by
    intro z hz hz1
    have hring := hF.strandFigure_band h T hl hl' (fst_mem_bandSet_of_mem_tube B hτ hz1)
      ((show _ = _ from hM).subset (mem_image_of_mem _ hz))
    obtain ⟨y, hy, hyz⟩ := (image_readFramed_ringCoords B).superset hring
    exact ⟨y, hy, (eq_pushPoint_tubeCoord hf' he hτ z y.1 y.2.1 y.2.2.1 y.2.2.2 hyz.symm).symm⟩
  have hfigB : ∀ y ∈ ringCoords A l, pushPoint (tubeCoord τ) y ∈ M.graph.figure.1 := by
    intro y hy
    obtain ⟨z, hz, hze⟩ := (show _ = _ from hM).superset (hF.mem_strandFigure h T hl hl'
      ((image_readFramed_ringCoords B).subset (mem_image_of_mem _ hy)))
    rwa [← eq_pushPoint_tubeCoord hf' he hτ z y.1 y.2.1 y.2.2.1 y.2.2.2 hze]
  have hplace : ∀ y ∈ ringCoords A l, ∃ φ x : ℝ, y.1 = (φ, x, 0) ∧ |x| ≤ 1 := fun y hy => by
    obtain ⟨h1, h2⟩ := ringCoords_place hl hl' hy
    exact ⟨y.1.1, y.1.2.1, Prod.ext rfl (Prod.ext rfl h2), h1⟩
  -- the rectangles
  have hpoint : ∀ i (q : unitSquare) p, e p = (ringFrame f B.width l
      (affineSquare (apexCorner i) (apexBase i) (apexSide i) q), 0) →
      p ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ) ∧ Sg.carry p ∈ tubeBall Sg 1 ∧
        Sg.carry p = tubePlace Sg (windowPlace false l 3
          (affineSquare (apexCorner i) (apexBase i) (apexSide i) q)) := by
    intro i q p hp
    set z := affineSquare (apexCorner i) (apexBase i) (apexSide i) q with hz
    obtain ⟨⟨hq1, hq1'⟩, hq2, hq2'⟩ := q.2
    obtain ⟨hW, hH, -, -⟩ := CapPiece.apex_pos i
    obtain ⟨hbox, hn1, hn8⟩ := CapPiece.one_lt_norm_apex_sub i (z := z) (by
        rw [hz, affineSquare_apex]
        simp [boxSquare_apply, abs_mul, abs_of_pos hW]
        exact mul_le_of_le_one_right hW.le (abs_le.2 ⟨by linarith, by linarith⟩)) (by
        rw [hz, affineSquare_apex]
        simp [boxSquare_apply, abs_mul, abs_of_pos hH]
        exact mul_le_of_le_one_right hH.le (abs_le.2 ⟨by linarith, by linarith⟩))
    obtain ⟨φ, hφ⟩ := exists_ringPolar_eq z
    set σ := ‖z - !₂[0, 3]‖
    have hσ : 0 < σ := zero_lt_one.trans hn1
    have hx : 0 < l * σ := mul_pos hl hσ
    obtain rfl : p = tubeCoord τ (φ, l * σ, 0) := he.injective (hp.trans (Eq.symm (by
      rw [tubeCoord, hτ]
      refine (readCoord_level_zero (f := f) (r := B.width) D.height φ (l * σ)).trans ?_
      rw [← hφ, IsCircleCollar.ringFrame_polar f B.width l hσ]
      rfl)))
    have hne : ((l * σ, 0) : ℝ × ℝ) ≠ 0 := fun h0 => hx.ne' (congrArg Prod.fst h0)
    have hcarry : Sg.carry (tubeCoord τ (φ, l * σ, 0)) =
        tubePlace Sg (windowPlace false l 3 z) := by
      rw [carry_tubeCoord Sg (q := (φ, l * σ, 0)) hne, exchangeCoord_of_pos φ hx]
      refine congrArg (tubePlace Sg) ?_
      rw [← hφ]
      simp [windowPlace, ringPolar, capAngle, side]
      constructor <;> ring
    refine ⟨fun hmem => ?_, ?_, hcarry⟩
    · have := (hball φ (l * σ)).1 hmem
      rw [abs_of_pos hx] at this
      nlinarith [hρ.2]
    · refine carry_tube_mem_tubeBall (fun h0 => hx.ne' (congrArg Complex.re h0)) ?_
      rw [show (⟨l * σ, 0⟩ : ℂ) = ((l * σ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hx]
      nlinarith
  have hcoupon : ∀ w ∈ M.graph.figure.2,
      (∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 1)) ∨
      ∃ i, w.2 = siteMorphism A i ∧ IsSameCoupon (fun q : unitSquare => (ringFrame f B.width l
        (affineSquare (apexCorner i) (apexBase i) (apexSide i) q), (0 : ℝ))) (e ∘ w.1) :=
    fun w hw => (hF.couponFigure_band h T (hMc.subset (mem_image_of_mem _ hw))).imp_left
      fun hout q hq => hout q (fst_mem_bandSet_of_mem_tube B hτ hq)
  have hcoff : ∀ w ∈ M.graph.figure.2, ∀ q, w.1 q ∉ τ '' (univ ×ˢ Metric.closedBall 0 ρ) := by
    intro w hw q
    rcases hcoupon w hw with hout | ⟨i, -, hs⟩
    · exact fun hq => hout q (image_mono (Set.prod_mono Subset.rfl
        (Metric.closedBall_subset_closedBall hρ1)) hq)
    · obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self q)
      exact (hpoint i q' _ hq'.symm).1
  refine ⟨?_, hcoff, ?_, Prod.ext (Subset.antisymm ?_ ?_) (Subset.antisymm ?_ ?_), ?_⟩
  · -- near the core
    refine Set.ext fun z => ⟨fun ⟨hz, hzρ⟩ => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hfigA z hz (image_mono (Set.prod_mono Subset.rfl
        (Metric.closedBall_subset_closedBall hρ1)) hzρ)
      obtain ⟨φ, x, hyx, -⟩ := hplace y hy
      refine mem_image_of_mem _ ((ringCoords_core hl hl' hρ).subset ⟨hy, ?_⟩)
      rw [hyx]
      exact (hball φ x).1 (hyx ▸ hzρ)
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hyr, hyρ⟩ := (ringCoords_core hl hl' hρ).superset hy
      obtain ⟨φ, x, hyx, -⟩ := hplace y hyr
      refine ⟨hfigB y hyr, ?_⟩
      show tubeCoord τ y.1 ∈ _
      rw [hyx] at hyρ ⊢
      exact (hball φ x).2 hyρ
  · -- the ends
    refine disjoint_left.2 fun p hp hend => ?_
    obtain ⟨q, -, rfl⟩ := hp
    have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (τ q) := he.isInteriorPoint_of_sq_lt (by
      rw [hτ]
      exact circlePoint_mem hf' q)
    rcases hend with ⟨x, -, -⟩ | ⟨x, -, hx⟩
    · exact isEmptyElim x
    · exact Double.IsConnectingManifold.not_isInteriorPoint_outEnd x (hx ▸ hint)
  · -- carried
    rintro _ ⟨⟨z, ⟨hz, hzρ⟩, rfl⟩, hin⟩
    refine ⟨?_, hin⟩
    obtain ⟨y, hy, rfl⟩ := hfigA z hz
      (mem_tube_of_carry_mem_tubeBall hf' hτ Sg (hcore hzρ) hin)
    obtain ⟨φ, x, hyx, hx1⟩ := hplace y hy
    obtain ⟨q, v, w, c⟩ := y
    obtain rfl : q = (φ, x, 0) := hyx
    have hxρ : ρ < |x| := not_le.1 fun h0 => hzρ ((hball φ x).2 h0)
    have hm := (map_ringCoords (A := A) hl hl' hρ).subset (mem_image_of_mem _
      (show ((φ, x, (0 : ℝ)), v, w, c) ∈ {y ∈ ringCoords A l | ρ < |y.1.2.1|} from ⟨hy, hxρ⟩))
    refine ⟨_, ⟨hm.1, hm.2.1⟩, ?_⟩
    exact (map_carry_pushPoint hf' he hτ Sg φ
      (fun h0 => by rw [h0, abs_zero] at hxρ; exact hρ.1.not_gt hxρ) v w c).symm
  · -- the picture
    rintro _ ⟨⟨z, ⟨hz, hfar⟩, rfl⟩, hin⟩
    obtain ⟨⟨q, v, w, c⟩, ⟨hy, hyρ⟩, hyz⟩ := (map_ringCoords (A := A) hl hl' hρ).superset
      ⟨hz, hfar, tubePlace_mem_tubeBall_iff.1 hin⟩
    obtain ⟨φ, x, hyx, hx1⟩ := hplace _ hy
    obtain rfl : q = (φ, x, 0) := hyx
    have hx : x ≠ 0 := fun h0 => by
      simp [h0] at hyρ
      exact hρ.1.not_gt hyρ
    have hpush := map_carry_pushPoint hf' he hτ Sg φ hx v w c
    refine ⟨⟨pushPoint (tubeCoord τ) ((φ, x, 0), v, w, c), ⟨hfigB _ hy,
      fun h0 => (not_le.2 hyρ) ((hball φ x).1 h0)⟩, ?_⟩, hin⟩
    subst hyz
    exact hpush
  · -- carried coupons
    rintro _ ⟨⟨w, hw, rfl⟩, hin⟩
    refine ⟨?_, hin⟩
    rcases hcoupon w hw with hout | ⟨i, hi, hs⟩
    · have q0 : unitSquare := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
      exact absurd (mem_tube_of_carry_mem_tubeBall hf' hτ Sg (hcore (hcoff w hw q0)) (hin q0))
        (hout q0)
    obtain ⟨ρh, hρh, hρh'⟩ := hs
    refine ⟨_, mem_range_self i, hi, ρh, fun q => ?_, hρh'⟩
    exact (hpoint i (ρh q) (w.1 q) (hρh q)).2.2
  · rintro ⟨w', c⟩ ⟨⟨_, ⟨i, rfl⟩, hc, hs⟩, hin⟩
    obtain ⟨ρh, hρh, hρh'⟩ := hs
    obtain rfl : c = siteMorphism A i := hc
    obtain ⟨w, hw, hwe⟩ := hMc.superset (hF.mem_couponFigure h T i
      (w := fun q => (ringFrame f B.width l (affineSquare (apexCorner i) (apexBase i) (apexSide i)
        (ρh q)), (0 : ℝ))) ⟨ρh, fun _ => rfl, hρh'⟩)
    refine ⟨⟨w, hw, Prod.ext (funext fun q => ?_) (congrArg Prod.snd hwe :)⟩, hin⟩
    show Sg.carry (w.1 q) = w' q
    exact (hpoint i (ρh q) (w.1 q) (congrFun (congrArg Prod.fst hwe) q)).2.2.trans (hρh q).symm
  · -- each coupon
    intro w hw
    rcases hcoupon w hw with hout | ⟨i, -, hs⟩
    · exact Or.inr fun q hq =>
        hout q (mem_tube_of_carry_mem_tubeBall hf' hτ Sg (hcore (hcoff w hw q)) hq)
    · refine Or.inl fun q => ?_
      obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self q)
      exact (hpoint i q' _ hq'.symm).2.1

end Sheet

end DefectTQFT.FRS

end
