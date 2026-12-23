/-
Surgery presentations can be put side by side.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Juxtaposition
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.Placement

/-!
# Surgery presentations of juxtaposed tangles

When framed tangles in cubes are surgery presentations of two bottom-top tangles, the two cubes,
placed smoothly left and right of the seam, give a surgery presentation of the juxtaposed tangle:
surgery along the links is done in each of the two parts.

## Main results

* `FiniteTypeFoundations.BottomTopTangle.IsJuxtaposition.exists_isSurgeryPresentation`.
-/

open Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {g f h k c c' : ℕ}

section Exterior

variable {S : FramedTangleB (g + f) c} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin c → ℝ × ℂ → Space}

/-- A point of the boundary of the cube is off the tubes of the circles. -/
theorem AreTubesOf.boundary_mem_cubeExterior (hT : AreTubesOf S K J) {q : Space}
    (hq : q ∈ standardCube) (hb : q ∉ openCube) : q ∈ cubeExterior J := by
  refine ⟨hq, fun h => ?_⟩
  obtain ⟨j, ⟨t, w⟩, hw, rfl⟩ := mem_iUnion.1 h
  exact hb (hT.2.2.2.2.1 j t w ((le_of_lt (show ‖w‖ < 1 from hw)).trans one_le_two)).1

/-- The boundary of a tube around a circle is off the open tubes. -/
theorem AreTubesOf.circle_mem_cubeExterior (hT : AreTubesOf S K J) (j : Fin c) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ = 1) : J j (t, w) ∈ cubeExterior J := by
  have h2 : ‖w‖ ≤ 2 := hw.trans_le one_le_two
  refine ⟨openCube_subset_standardCube (hT.2.2.2.2.1 j t w h2).1, fun h => ?_⟩
  obtain ⟨i, ⟨s, v⟩, hv, e⟩ := mem_iUnion.1 h
  replace hv : ‖v‖ < 1 := hv
  have hv2 : ‖v‖ ≤ 2 := hv.le.trans one_le_two
  rw [← hT.periodic i hv2 s, ← hT.periodic j h2 t] at e
  have := hT.2.2.2.2.2.2.1 (x₁ := (i, Int.fract s, v))
    ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, hv2⟩ (x₂ := (j, Int.fract t, w))
    ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, h2⟩ e
  rw [show v = w from congrArg (fun p : Fin c × ℝ × ℂ => p.2.2) this, hw] at hv
  exact lt_irrefl _ hv

/-- The glued solid tori miss the boundary of the manifold. -/
theorem AreTubesOf.torus_ne_param (hT : AreTubesOf S K J) (B : BottomTopTangle g f)
    {hS : C(cubeExterior J, B.carrier)}
    {ν : Fin c → C(Circle × Metric.closedBall (0 : ℂ) 1, B.carrier)}
    (hinj : Function.Injective hS) (hmeet : ∀ q j p, hS q = ν j p → ‖(p.2 : ℂ)‖ = 1)
    (hpar : ∀ (q : cubeExterior J) (q' : modelSurface 0 0), (q : Space) = q' →
      hS q = B.param q')
    (htor : ∀ (q : cubeExterior J) (j : Fin c) (t θ : ℝ),
      (q : Space) = J j (t, Circle.exp θ) →
        hS q = ν j (Circle.exp θ,
          ⟨Circle.exp (2 * Real.pi * t), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩))
    (j : Fin c) (p : Circle × Metric.closedBall (0 : ℂ) 1) (q' : modelSurface 0 0) :
    ν j p ≠ B.param q' := fun e => by
  obtain ⟨hcube, hnot⟩ := mem_modelSurface_zero.1 q'.2
  let x : cubeExterior J := ⟨q', hT.boundary_mem_cubeExterior hcube hnot⟩
  have hx : hS x = ν j p := (hpar x q' rfl).trans e.symm
  obtain ⟨u, w, hw⟩ := p
  have h1 : ‖w‖ = 1 := hmeet x j _ hx
  let θ : ℝ := Complex.arg (u : ℂ)
  let t : ℝ := Complex.arg w / (2 * Real.pi)
  have hu : Circle.exp θ = u := Circle.exp_arg u
  have hw' : (Circle.exp (2 * Real.pi * t) : ℂ) = w := by
    rw [show 2 * Real.pi * t = Complex.arg w by simp only [t]; field_simp, Circle.coe_exp]
    simpa [h1] using Complex.norm_mul_exp_arg_mul_I w
  let y : cubeExterior J := ⟨J j (t, Circle.exp θ),
    hT.circle_mem_cubeExterior j t (Circle.norm_coe _)⟩
  have hy : hS y = ν j (u, ⟨w, hw⟩) := by
    rw [htor y j t θ rfl]
    exact congrArg (ν j) (Prod.ext hu (Subtype.ext hw'))
  have : (y : Space) = x := congrArg Subtype.val (hinj (hy.trans hx.symm))
  refine hnot ?_
  rw [show (q' : Space) = J j (t, Circle.exp θ) from this.symm]
  exact (hT.2.2.2.2.1 j t _ ((Circle.norm_coe _).trans_le one_le_two)).1

end Exterior

/-- An embedded piece of a cube exterior has closed images. -/
theorem isClosedMap_placed {J : Fin c → ℝ × ℂ → Space} {J'' : Fin c' → ℝ × ℂ → Space}
    {H : Space → Space} (hH : Continuous H)
    (hmem : ∀ x ∈ cubeExterior J, H x ∈ cubeExterior J'')
    (hrev : ∀ x ∈ standardCube, H x ∈ cubeExterior J'' → x ∈ cubeExterior J) :
    IsClosedMap fun x : cubeExterior J => (⟨H x, hmem x x.2⟩ : cubeExterior J'') := by
  intro A hA
  obtain ⟨A₀, hA₀, rfl⟩ := isClosed_induced_iff.1 hA
  have hK : IsCompact (standardCube ∩ A₀) :=
    (Metric.isCompact_iff_isClosed_bounded.2 ⟨isClosed_standardCube,
      isBounded_standardCube⟩).inter_right hA₀
  refine isClosed_induced_iff.2 ⟨H '' (standardCube ∩ A₀), (hK.image hH).isClosed, ?_⟩
  refine Set.ext fun q => ⟨?_, ?_⟩
  · rintro ⟨x, ⟨hx, hxA⟩, e⟩
    exact ⟨⟨x, hrev x hx (e ▸ q.2)⟩, hxA, Subtype.ext e⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨x.2.1, hx⟩, rfl⟩

/-- The coordinates of the disc around an end of a component. -/
theorem coe_endPoint (a : ArcIndex g f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    (endPoint a b w : Space) = !₂[a.endX b + a.footWidth *
      (if a.rightEnd b then w.im else -w.im), -(w.re / 12), faceHeight a.isTop] := by
  have hr := abs_le.1 ((Complex.abs_re_le_norm w).trans hw)
  refine coe_facePoint _ ?_ ⟨by linarith, by linarith⟩
  cases a with
  | inl a => exact abs_endPoint_coord_le a b (BottomTopTangle.abs_offset_le hw b)
  | inr a => exact abs_endPoint_coord_le a (!b) (BottomTopTangle.abs_offset_le hw (!b))

/-- The side of the left piece at the height of a face. -/
theorem sideLeftCoord_faceHeight (top : Bool) (x : ℝ) :
    sideLeftCoord g f h k x (faceHeight top) =
      if top then leftCoord g h x else leftCoord f k x := by
  cases top <;> simp [sideLeftCoord, faceHeight]

/-- The side of the right piece at the height of a face. -/
theorem sideRightCoord_faceHeight (top : Bool) (x : ℝ) :
    sideRightCoord g f h k x (faceHeight top) =
      if top then rightCoord g h x else rightCoord f k x := by
  cases top <;> simp [sideRightCoord, faceHeight]

/-- A side coordinate of the left piece carries the discs of its ends to those of the sum. -/
theorem sideLeftCoord_endX (a : ArcIndex g f) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    sideLeftCoord g f h k (a.endX b + a.footWidth * (if a.rightEnd b then w.im else -w.im))
        (faceHeight a.isTop) =
      ArcIndex.endX (a.map (Fin.castAdd h) (Fin.castAdd k)) b +
        ArcIndex.footWidth (a.map (Fin.castAdd h) (Fin.castAdd k)) *
          (if ArcIndex.rightEnd (a.map (Fin.castAdd h) (Fin.castAdd k)) b then w.im
            else -w.im) := by
  cases a with
  | inl a =>
    exact (sideLeftCoord_faceHeight true _).trans
      (leftCoord_pairPoint_add (h := h) a b (BottomTopTangle.abs_offset_le hw b))
  | inr a =>
    exact (sideLeftCoord_faceHeight false _).trans
      (leftCoord_pairPoint_add (h := k) a (!b) (BottomTopTangle.abs_offset_le hw (!b)))

/-- A side coordinate of the right piece carries the discs of its ends to those of the sum. -/
theorem sideRightCoord_endX (a : ArcIndex h k) (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    sideRightCoord g f h k (a.endX b + a.footWidth * (if a.rightEnd b then w.im else -w.im))
        (faceHeight a.isTop) =
      ArcIndex.endX (a.map (Fin.natAdd g) (Fin.natAdd f)) b +
        ArcIndex.footWidth (a.map (Fin.natAdd g) (Fin.natAdd f)) *
          (if ArcIndex.rightEnd (a.map (Fin.natAdd g) (Fin.natAdd f)) b then w.im else -w.im) := by
  cases a with
  | inl a =>
    exact (sideRightCoord_faceHeight true _).trans
      (rightCoord_pairPoint_add (g := g) a b (BottomTopTangle.abs_offset_le hw b))
  | inr a =>
    exact (sideRightCoord_faceHeight false _).trans
      (rightCoord_pairPoint_add (g := f) a (!b) (BottomTopTangle.abs_offset_le hw (!b)))

/-- **Placed boundaries.**  A point of the placed cube on the boundary comes from the boundary, the
two parametrisations agreeing where they do on the faces and on the side. -/
theorem IsPlacement.exists_param {τ : ℝ → ℝ → ℝ} {C : Set Space} {φ : ℝ × ℝ → ℝ}
    {H : Space → Space} (P : IsPlacement τ C φ H) {X Y : Type*} (m : modelSurface 0 0 → X)
    (mR : modelSurface 0 0 → Y) (ι : X → Y)
    (hτ : ∀ x z, |x| ≤ 1 → |z| ≤ 1 → |τ x z| ≤ 1)
    (houter : ∀ x ∈ standardCube, |H x 0| = 1 → |x 0| = 1)
    (hface : ∀ top x y, x ∈ Icc (-1 : ℝ) 1 → y ∈ Icc (-1 : ℝ) 1 →
      mR (facePoint top (τ x (faceHeight top)) y) = ι (m (facePoint top x y)))
    (hside : ∀ p q : sideFaces, (p : Space) 0 = τ ((q : Space) 0) ((q : Space) 2) →
      (p : Space) 1 = (q : Space) 1 → (p : Space) 2 = (q : Space) 2 →
      mR (modelSide 0 0 p) = ι (m (modelSide 0 0 q)))
    (q' : modelSurface 0 0) {x : Space} (hx : x ∈ standardCube) (e : H x = q') :
    ∃ p : modelSurface 0 0, (p : Space) = x ∧ mR q' = ι (m p) := by
  obtain ⟨hqc, hqn⟩ := mem_modelSurface_zero.1 q'.2
  have e1 : (q' : Space) 1 = x 1 := e ▸ (P.coord x).1
  have e2 : (q' : Space) 2 = x 2 := e ▸ (P.coord x).2
  have hb := fun hb => (e ▸ P.boundary x hb hx.2.2 : (q' : Space) 0 = τ (x 0) (x 2))
  have x0 := abs_le.1 hx.1
  have x1 := abs_le.1 hx.2.1
  by_cases hz : |x 2| = 1
  · obtain ⟨top, htop⟩ : ∃ top, x 2 = faceHeight top := by
      rcases (abs_eq zero_le_one).1 hz with h | h
      exacts [⟨true, by simp [faceHeight, h]⟩, ⟨false, by simp [faceHeight, h]⟩]
    have hb' := hb (Or.inr (Or.inr hz))
    refine ⟨facePoint top (x 0) (x 1), ?_, ?_⟩
    · rw [coe_facePoint top x0 x1]; exact space_ext rfl rfl htop.symm
    · rw [← hface top _ _ x0 x1]
      refine congrArg mR (Subtype.ext ?_)
      have hs := abs_le.1 (hτ (x 0) (x 2) hx.1 hx.2.2)
      rw [htop] at hs
      rw [coe_facePoint top hs x1]
      exact space_ext (by rw [hb', htop]; rfl) e1 (by rw [e2, htop]; rfl)
  · have hq : |(q' : Space) 0| = 1 ∨ |(q' : Space) 1| = 1 := by
      by_contra hc
      rw [not_or] at hc
      exact hqn ⟨lt_of_le_of_ne hqc.1 hc.1, lt_of_le_of_ne hqc.2.1 hc.2,
        lt_of_le_of_ne hqc.2.2 (by rw [e2]; exact hz)⟩
    have hxs : |x 0| = 1 ∨ |x 1| = 1 :=
      hq.imp (fun h => houter x hx (e ▸ h)) fun h => e1 ▸ h
    let p : sideFaces := ⟨x, le_antisymm (max_le hx.1 hx.2.1)
      (hxs.elim (fun h => le_max_of_le_left h.ge) fun h => le_max_of_le_right h.ge), hx.2.2⟩
    let p₂ : sideFaces := ⟨q', le_antisymm (max_le hqc.1 hqc.2.1)
      (hq.elim (fun h => le_max_of_le_left h.ge) fun h => le_max_of_le_right h.ge), hqc.2.2⟩
    exact ⟨modelSide 0 0 p, rfl, (congrArg mR (Subtype.ext rfl)).trans
      (hside p₂ p (hb (hxs.imp id Or.inl)) e1 e2)⟩

/-- The framed tangle `S''` in the cube is made of the arcs and circles of `S` and of `S'`, moved
by the horizontal maps of `φ` and `φ'` to the two sides of the seam, the framings going along by
the differentials. -/
structure IsPlacedBeside (S : FramedTangleB (g + f) c) (S' : FramedTangleB (h + k) c')
    (φ φ' : ℝ × ℝ → ℝ) (S'' : FramedTangleB ((g + h) + (f + k)) (c + c')) : Prop where
  /-- The map of the left tangle is smooth. -/
  contDiff_left : ContDiff ℝ ∞ φ
  /-- The map of the right tangle is smooth. -/
  contDiff_right : ContDiff ℝ ∞ φ'
  /-- The map of the left tangle increases along each level. -/
  deriv_pos_left : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ (t, z)) x
  /-- The map of the right tangle increases along each level. -/
  deriv_pos_right : ∀ x, ∀ z ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun t => φ' (t, z)) x
  /-- The circles of the left tangle come first. -/
  circle_left : ∀ j t, S''.circle (j.castAdd c') t = Knot.coords3
      (horizontalMap φ (boxToCube S.toTangleB (S.circle j t))) + (1, 0, 1) ∧
    S''.circleFrame (j.castAdd c') t = Knot.coords3
      (fderiv ℝ (horizontalMap φ) (boxToCube S.toTangleB (S.circle j t))
        (boxToCubeLinear S.toTangleB (S.circleFrame j t)))
  /-- The circles of the right tangle follow. -/
  circle_right : ∀ j t, S''.circle (j.natAdd c) t = Knot.coords3
      (horizontalMap φ' (boxToCube S'.toTangleB (S'.circle j t))) + (1, 0, 1) ∧
    S''.circleFrame (j.natAdd c) t = Knot.coords3
      (fderiv ℝ (horizontalMap φ') (boxToCube S'.toTangleB (S'.circle j t))
        (boxToCubeLinear S'.toTangleB (S'.circleFrame j t)))
  /-- The arcs of the left tangle come first on each face. -/
  arc_left : ∀ a t, S''.arc (finSumFinEquiv (Sum.map (Fin.castAdd h) (Fin.castAdd k) a)) t =
      Knot.coords3 (horizontalMap φ (boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t))) +
        (1, 0, 1) ∧
    S''.arcFrame (finSumFinEquiv (Sum.map (Fin.castAdd h) (Fin.castAdd k) a)) t = Knot.coords3
      (fderiv ℝ (horizontalMap φ) (boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t))
        (boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t)))
  /-- The arcs of the right tangle follow. -/
  arc_right : ∀ a t, S''.arc (finSumFinEquiv (Sum.map (Fin.natAdd g) (Fin.natAdd f) a)) t =
      Knot.coords3 (horizontalMap φ' (boxToCube S'.toTangleB (S'.arc (finSumFinEquiv a) t))) +
        (1, 0, 1) ∧
    S''.arcFrame (finSumFinEquiv (Sum.map (Fin.natAdd g) (Fin.natAdd f) a)) t = Knot.coords3
      (fderiv ℝ (horizontalMap φ') (boxToCube S'.toTangleB (S'.arc (finSumFinEquiv a) t))
        (boxToCubeLinear S'.toTangleB (S'.arcFrame (finSumFinEquiv a) t)))
  /-- The width of the box. -/
  width_eq : S''.width = 2
  /-- The height of the box. -/
  height_eq : S''.height = 2
  /-- The left tangle is left of the seam. -/
  lt_seam : ∀ p ∈ S.carrier, (horizontalMap φ (boxToCube S.toTangleB p)) 0 <
    sideLeftCoord g f h k 1 ((boxToCube S.toTangleB p) 2)
  /-- The right tangle is right of the seam. -/
  seam_lt : ∀ p ∈ S'.carrier, sideLeftCoord g f h k 1 ((boxToCube S'.toTangleB p) 2) <
    (horizontalMap φ' (boxToCube S'.toTangleB p)) 0

namespace BottomTopTangle

variable {T : BottomTopTangle g f} {T' : BottomTopTangle h k}
  {R : BottomTopTangle (g + h) (f + k)} {ι : C(T.carrier, R.carrier)}
  {κ : C(T'.carrier, R.carrier)}

/-- The seam of a sum is inside the cube. -/
theorem abs_seam_lt {z : ℝ} (hz : |z| ≤ 1) : |sideLeftCoord g f h k 1 z| < 1 := by
  have h1 := strictMono_sideLeftCoord (g := g) (f := f) (h := h) (k := k) hz
    (by norm_num : (-1 : ℝ) < 1)
  have h2 := strictMono_sideRightCoord (g := g) (f := f) (h := h) (k := k) hz
    (by norm_num : (-1 : ℝ) < 1)
  simp only [sideLeftCoord_neg_one] at h1
  simp only [sideRightCoord_one, ← sideLeftCoord_one_eq] at h2
  exact abs_lt.2 ⟨h1, h2⟩

/-- **Surgery presentations side by side present the juxtaposed tangle.**  The arcs and circles of
the new tangle are those of the two tangles moved by horizontal smooth maps to the two sides of the
seam, the framings by their differentials. -/
theorem IsJuxtaposition.exists_isSurgeryPresentation (hJux : IsJuxtaposition T T' R ι κ)
    {S : FramedTangleB (g + f) c} {S' : FramedTangleB (h + k) c'}
    (hS : IsSurgeryOn S T) (hS' : IsSurgeryOn S' T') :
    ∃ (S'' : FramedTangleB ((g + h) + (f + k)) (c + c')) (φ φ' : ℝ × ℝ → ℝ),
      IsSurgeryOn S'' R ∧ IsPlacedBeside S S' φ φ' S'' := by
  obtain ⟨K, J, hT, hh, ν, hinj, hνinj, hcov, hmeet, hpar, htube, htor⟩ := hS
  obtain ⟨K', J', hT', hh', ν', hinj', hνinj', hcov', hmeet', hpar', htube', htor'⟩ := hS'
  obtain ⟨φ, H, P⟩ := exists_isPlacement_left hT h k
  obtain ⟨φ', H', P'⟩ := exists_isPlacement_right hT' g f
  have hC : ∀ {q}, q ∈ tubeSet K J → q ∈ standardCube := fun hq =>
    let h := hT.tubeSet_stretched hq
    ⟨h.1.le, h.2.1.le, h.2.2.1⟩
  have hC' : ∀ {q}, q ∈ tubeSet K' J' → q ∈ standardCube := fun hq =>
    let h := hT'.tubeSet_stretched hq
    ⟨h.1.le, h.2.1.le, h.2.2.1⟩
  set seam : ℝ → ℝ := fun z => sideLeftCoord g f h k 1 z with hseam
  -- the two sides of the seam
  have hsideL : ∀ {x : Space}, x ∈ standardCube →
      (-1 ≤ H x 0 ∧ H x 0 ≤ seam (x 2)) ∧ (-1 < x 0 → -1 < H x 0) ∧
        (x 0 < 1 → H x 0 < seam (x 2)) := fun {x} hx => by
    simpa only [sideLeftCoord_neg_one] using P.bounds hx
  have hsideR : ∀ {x : Space}, x ∈ standardCube →
      (seam (x 2) ≤ H' x 0 ∧ H' x 0 ≤ 1) ∧ (-1 < x 0 → seam (x 2) < H' x 0) ∧
        (x 0 < 1 → H' x 0 < 1) := fun {x} hx => by
    simpa only [sideRightCoord_one, ← sideLeftCoord_one_eq] using P'.bounds hx
  have hcubeL : ∀ {x}, x ∈ standardCube → H x ∈ standardCube := fun {x} hx => by
    have hs := (abs_lt.1 (abs_seam_lt (g := g) (f := f) (h := h) (k := k) hx.2.2)).2
    obtain ⟨⟨h1, h2⟩, -⟩ := hsideL hx
    exact ⟨abs_le.2 ⟨h1, h2.trans hs.le⟩, by rw [(P.coord x).1]; exact hx.2.1,
      by rw [(P.coord x).2]; exact hx.2.2⟩
  have hcubeR : ∀ {x}, x ∈ standardCube → H' x ∈ standardCube := fun {x} hx => by
    have hs := (abs_lt.1 (abs_seam_lt (g := g) (f := f) (h := h) (k := k) hx.2.2)).1
    obtain ⟨⟨h1, h2⟩, -⟩ := hsideR hx
    exact ⟨abs_le.2 ⟨hs.le.trans h1, h2⟩, by rw [(P'.coord x).1]; exact hx.2.1,
      by rw [(P'.coord x).2]; exact hx.2.2⟩
  have hopenL : ∀ {x}, x ∈ openCube → H x ∈ openCube := fun {x} hx => by
    have hx' := openCube_subset_standardCube hx
    have hs := (abs_lt.1 (abs_seam_lt (g := g) (f := f) (h := h) (k := k) hx'.2.2)).2
    obtain ⟨⟨-, h2⟩, h3, -⟩ := hsideL hx'
    exact ⟨abs_lt.2 ⟨h3 (abs_lt.1 hx.1).1, h2.trans_lt hs⟩,
      by rw [(P.coord x).1]; exact hx.2.1, by rw [(P.coord x).2]; exact hx.2.2⟩
  have hopenR : ∀ {x}, x ∈ openCube → H' x ∈ openCube := fun {x} hx => by
    have hx' := openCube_subset_standardCube hx
    have hs := (abs_lt.1 (abs_seam_lt (g := g) (f := f) (h := h) (k := k) hx'.2.2)).1
    obtain ⟨⟨h2, -⟩, -, h3⟩ := hsideR hx'
    exact ⟨abs_lt.2 ⟨hs.trans_le h2, h3 (abs_lt.1 hx.1).2⟩,
      by rw [(P'.coord x).1]; exact hx.2.1, by rw [(P'.coord x).2]; exact hx.2.2⟩
  -- a point of the tubes is strictly on its side
  have hneq : ∀ {x x'}, x ∈ standardCube → x' ∈ standardCube →
      x 0 < 1 ∨ -1 < x' 0 → H x ≠ H' x' := fun {x x'} hx hx' hor e => by
    have e0 : H x 0 = H' x' 0 := congrArg (fun r : Space => r 0) e
    have e2 : x 2 = x' 2 := (P.coord x).2.symm.trans ((congrArg (fun r : Space => r 2) e).trans
      (P'.coord x').2)
    rcases hor with hl | hr
    · have a := (hsideL hx).2.2 hl
      have b := (hsideR hx').1.1
      rw [← e2] at b
      linarith
    · have a := (hsideL hx).1.2
      have b := (hsideR hx').2.1 hr
      rw [← e2] at b
      linarith
  have hCneq : ∀ {x x'}, x ∈ tubeSet K J → x' ∈ standardCube → H x ≠ H' x' := fun hx hx' =>
    hneq (hC hx) hx' (Or.inl (abs_lt.1 (hT.tubeSet_stretched hx).1).2)
  have hC'neq : ∀ {x x'}, x ∈ standardCube → x' ∈ tubeSet K' J' → H x ≠ H' x' := fun hx hx' =>
    hneq hx (hC' hx') (Or.inr (abs_lt.1 (hT'.tubeSet_stretched hx').1).1)
  have hH : ∀ {x}, x ∈ tubeSet K J → horizontalMap φ x = H x := fun hx =>
    (P.eq_horizontalMap hx).symm
  have hH' : ∀ {x}, x ∈ tubeSet K' J' → horizontalMap φ' x = H' x := fun hx =>
    (P'.eq_horizontalMap hx).symm
  -- the curves, their frames and tubes
  let γ := fun a t => boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t)
  let v := fun a t => boxToCubeLinear S.toTangleB (S.arcFrame (finSumFinEquiv a) t)
  let δ := fun j t => boxToCube S.toTangleB (S.circle j t)
  let u := fun j t => boxToCubeLinear S.toTangleB (S.circleFrame j t)
  let γ' := fun a t => boxToCube S'.toTangleB (S'.arc (finSumFinEquiv a) t)
  let v' := fun a t => boxToCubeLinear S'.toTangleB (S'.arcFrame (finSumFinEquiv a) t)
  let δ' := fun j t => boxToCube S'.toTangleB (S'.circle j t)
  let u' := fun j t => boxToCubeLinear S'.toTangleB (S'.circleFrame j t)
  have hγ : ∀ a, ContDiff ℝ ∞ (γ a) := fun a => contDiff_boxToCube_comp _ (S.arc_contDiff _)
  have hγ' : ∀ a, ContDiff ℝ ∞ (γ' a) := fun a => contDiff_boxToCube_comp _ (S'.arc_contDiff _)
  have hδ : ∀ j, ContDiff ℝ ∞ (δ j) := fun j => contDiff_boxToCube_comp _ (S.circle_contDiff _)
  have hδ' : ∀ j, ContDiff ℝ ∞ (δ' j) := fun j =>
    contDiff_boxToCube_comp _ (S'.circle_contDiff _)
  have hv : ∀ a, ContDiff ℝ ∞ (v a) := fun a =>
    (boxLinear S.toTangleB).contDiff.comp (S.arcFrame_contDiff _)
  have hv' : ∀ a, ContDiff ℝ ∞ (v' a) := fun a =>
    (boxLinear S'.toTangleB).contDiff.comp (S'.arcFrame_contDiff _)
  have hu : ∀ j, ContDiff ℝ ∞ (u j) := fun j =>
    (boxLinear S.toTangleB).contDiff.comp (S.circleFrame_contDiff _)
  have hu' : ∀ j, ContDiff ℝ ∞ (u' j) := fun j =>
    (boxLinear S'.toTangleB).contDiff.comp (S'.circleFrame_contDiff _)
  let app : ∀ {α : Type}, (ArcIndex g f → α) → (ArcIndex h k → α) → ArcIndex (g + h) (f + k) → α :=
    fun A A' => Sum.elim (Fin.append (fun i => A (.inl i)) fun i => A' (.inl i))
      (Fin.append (fun i => A (.inr i)) fun i => A' (.inr i))
  have appL : ∀ {α : Type} (A : ArcIndex g f → α) (A' : ArcIndex h k → α) (a : ArcIndex g f),
      app A A' (a.map (Fin.castAdd h) (Fin.castAdd k)) = A a := fun A A' a => by
    cases a <;> simp [app]
  have appR : ∀ {α : Type} (A : ArcIndex g f → α) (A' : ArcIndex h k → α) (a : ArcIndex h k),
      app A A' (a.map (Fin.natAdd g) (Fin.natAdd f)) = A' a := fun A A' a => by
    cases a <;> simp [app]
  let γ₂ := app (fun a => horizontalMap φ ∘ γ a) (fun a => horizontalMap φ' ∘ γ' a)
  let v₂ := app (fun a t => fderiv ℝ (horizontalMap φ) (γ a t) (v a t))
    (fun a t => fderiv ℝ (horizontalMap φ') (γ' a t) (v' a t))
  let K₂ := app (fun a => horizontalMap φ ∘ K a) (fun a => horizontalMap φ' ∘ K' a)
  let δ₂ := Fin.append (fun j => horizontalMap φ ∘ δ j) (fun j => horizontalMap φ' ∘ δ' j)
  let u₂ := Fin.append (fun j t => fderiv ℝ (horizontalMap φ) (δ j t) (u j t))
    (fun j t => fderiv ℝ (horizontalMap φ') (δ' j t) (u' j t))
  let J₂ := Fin.append (fun j => horizontalMap φ ∘ J j) (fun j => horizontalMap φ' ∘ J' j)
  have h20 : ‖(0 : ℂ)‖ ≤ 2 := by norm_num
  have hγmem : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, |γ a t 2| ≤ 1 := fun a t ht => by
    rw [← show K a (t, 0) = γ a t from ((hT.1 a).2 t ht).1]
    exact (hT.tubeSet_stretched (hT.mem_tubeSet_arc a ht h20)).2.2.1
  have hγmem' : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, |γ' a t 2| ≤ 1 := fun a t ht => by
    rw [← show K' a (t, 0) = γ' a t from ((hT'.1 a).2 t ht).1]
    exact (hT'.tubeSet_stretched (hT'.mem_tubeSet_arc a ht h20)).2.2.1
  have hδJ : ∀ j t, J j (t, 0) = δ j t := fun j t => ((hT.2.1 j).2 t (mem_univ t)).1
  have hδJ' : ∀ j t, J' j (t, 0) = δ' j t := fun j t => ((hT'.2.1 j).2 t (mem_univ t)).1
  have hδC : ∀ j t, δ j t ∈ tubeSet K J := fun j t => hδJ j t ▸ hT.mem_tubeSet_circle j t h20
  have hδC' : ∀ j t, δ' j t ∈ tubeSet K' J' :=
    fun j t => hδJ' j t ▸ hT'.mem_tubeSet_circle j t h20
  have harc := fun a t (ht : t ∈ Icc (0 : ℝ) 1) =>
    (P.placed_curve (hγ a) (hv a)).2.2 t (hγmem a t ht)
      (by
        rw [deriv_boxToCube_comp _ (S.arc_contDiff _)]
        exact fun e => S.arc_deriv_ne_zero _ t ht
          (boxLinear_injective _ (e.trans (map_zero _).symm)))
      (fun r e => S.arcFrame_not_tangent _ t ht r (boxLinear_injective _ (by
        rw [map_smul, ← deriv_boxToCube_comp _ (S.arc_contDiff _)]; exact e)))
  have hloop := fun j t =>
    (P.placed_curve (hδ j) (hu j)).2.2 t (hT.tubeSet_stretched (hδC j t)).2.2.1
      (by
        rw [deriv_boxToCube_comp _ (S.circle_contDiff _)]
        exact fun e => S.circle_deriv_ne_zero _ t
          (boxLinear_injective _ (e.trans (map_zero _).symm)))
      (fun r e => S.circleFrame_not_tangent _ t r (boxLinear_injective _ (by
        rw [map_smul, ← deriv_boxToCube_comp _ (S.circle_contDiff _)]; exact e)))
  have harc' := fun a t (ht : t ∈ Icc (0 : ℝ) 1) =>
    (P'.placed_curve (hγ' a) (hv' a)).2.2 t (hγmem' a t ht)
      (by
        rw [deriv_boxToCube_comp _ (S'.arc_contDiff _)]
        exact fun e => S'.arc_deriv_ne_zero _ t ht
          (boxLinear_injective _ (e.trans (map_zero _).symm)))
      (fun r e => S'.arcFrame_not_tangent _ t ht r (boxLinear_injective _ (by
        rw [map_smul, ← deriv_boxToCube_comp _ (S'.arc_contDiff _)]; exact e)))
  have hloop' := fun j t =>
    (P'.placed_curve (hδ' j) (hu' j)).2.2 t (hT'.tubeSet_stretched (hδC' j t)).2.2.1
      (by
        rw [deriv_boxToCube_comp _ (S'.circle_contDiff _)]
        exact fun e => S'.circle_deriv_ne_zero _ t
          (boxLinear_injective _ (e.trans (map_zero _).symm)))
      (fun r e => S'.circleFrame_not_tangent _ t r (boxLinear_injective _ (by
        rw [map_smul, ← deriv_boxToCube_comp _ (S'.circle_contDiff _)]; exact e)))
  -- the ends
  have hendL : ∀ (a : ArcIndex g f) (b : Bool) (w : ℂ), ‖w‖ ≤ 2 →
      (endPoint a b w : Space) ∈ tubeSet K J →
      horizontalMap φ (endPoint a b w : Space) =
        (endPoint (a.map (Fin.castAdd h) (Fin.castAdd k)) b w : Space) := fun a b w hw hm => by
    have hz : |(endPoint a b w : Space) 2| = 1 := by
      rw [coe_endPoint a b hw]; cases a <;> simp [ArcIndex.isTop, faceHeight]
    rw [hH hm]
    refine space_ext ((P.boundary _ (Or.inr (Or.inr hz)) hz.le).trans ?_) ?_ ?_
    · rw [coe_endPoint a b hw, coe_endPoint _ b hw]
      exact sideLeftCoord_endX a b hw
    · rw [(P.coord _).1, coe_endPoint a b hw, coe_endPoint _ b hw]; rfl
    · rw [(P.coord _).2, coe_endPoint a b hw, coe_endPoint _ b hw]; cases a <;> rfl
  have hendR : ∀ (a : ArcIndex h k) (b : Bool) (w : ℂ), ‖w‖ ≤ 2 →
      (endPoint a b w : Space) ∈ tubeSet K' J' →
      horizontalMap φ' (endPoint a b w : Space) =
        (endPoint (a.map (Fin.natAdd g) (Fin.natAdd f)) b w : Space) := fun a b w hw hm => by
    have hz : |(endPoint a b w : Space) 2| = 1 := by
      rw [coe_endPoint a b hw]; cases a <;> simp [ArcIndex.isTop, faceHeight]
    rw [hH' hm]
    refine space_ext ((P'.boundary _ (Or.inr (Or.inr hz)) hz.le).trans ?_) ?_ ?_
    · rw [coe_endPoint a b hw, coe_endPoint _ b hw]
      exact sideRightCoord_endX a b hw
    · rw [(P'.coord _).1, coe_endPoint a b hw, coe_endPoint _ b hw]; rfl
    · rw [(P'.coord _).2, coe_endPoint a b hw, coe_endPoint _ b hw]; cases a <;> rfl
  have hz01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hz11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨S'', hT₂, hcirc, hframe, hw₂, hh₂, harc₂⟩ :=
    exists_framedTangle_of_tubes γ₂ v₂ δ₂ u₂ K₂ J₂
    (fun b => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [γ₂, appL, appR]
      exacts [(P.placed_curve (hγ a) (hv a)).1, (P'.placed_curve (hγ' a) (hv' a)).1])
    (fun b => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [v₂, appL, appR]
      exacts [(P.placed_curve (hγ a) (hv a)).2.1, (P'.placed_curve (hγ' a) (hv' a)).2.1])
    (fun j => by
      induction j using Fin.addCases with
      | left a =>
        simp only [δ₂, Fin.append_left]
        exact (P.placed_curve (hδ a) (hu a)).1
      | right a =>
        simp only [δ₂, Fin.append_right]
        exact (P'.placed_curve (hδ' a) (hu' a)).1)
    (fun j => by
      induction j using Fin.addCases with
      | left a =>
        simp only [u₂, Fin.append_left]
        exact (P.placed_curve (hδ a) (hu a)).2.1
      | right a =>
        simp only [u₂, Fin.append_right]
        exact (P'.placed_curve (hδ' a) (hu' a)).2.1)
    (fun b t ht => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [γ₂, appL, appR]
      exacts [(harc a t ht).1, (harc' a t ht).1])
    (fun j t => by
      induction j using Fin.addCases with
      | left a =>
        simp only [δ₂, Fin.append_left]
        exact (hloop a t).1
      | right a =>
        simp only [δ₂, Fin.append_right]
        exact (hloop' a t).1)
    (fun b t ht => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [γ₂, v₂, appL, appR]
      exacts [(harc a t ht).2, (harc' a t ht).2])
    (fun j t => by
      induction j using Fin.addCases with
      | left a =>
        simp only [δ₂, u₂, Fin.append_left]
        exact (hloop a t).2
      | right a =>
        simp only [δ₂, u₂, Fin.append_right]
        exact (hloop' a t).2)
    (fun b => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [v₂, appL, appR, v, v']
      · rw [S.arcFrame_zero]
        convert fderiv_horizontalMap_end P.contDiff _ using 2
        simp [boxToCubeLinear]
      · rw [S'.arcFrame_zero]
        convert fderiv_horizontalMap_end P'.contDiff _ using 2
        simp [boxToCubeLinear])
    (fun b => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [v₂, appL, appR, v, v']
      · rw [S.arcFrame_one]
        convert fderiv_horizontalMap_end P.contDiff _ using 2
        simp [boxToCubeLinear]
      · rw [S'.arcFrame_one]
        convert fderiv_horizontalMap_end P'.contDiff _ using 2
        simp [boxToCubeLinear])
    (fun j t => by
      induction j using Fin.addCases <;> simp only [δ₂, Fin.append_left, Fin.append_right,
        Function.comp_apply, δ, δ', (S.circle_periodic _) t, (S'.circle_periodic _) t])
    (fun j t => by
      induction j using Fin.addCases <;> simp only [u₂, Fin.append_left, Fin.append_right,
        δ, δ', u, u', (S.circle_periodic _) t, (S'.circle_periodic _) t,
        (S.circleFrame_periodic _) t, (S'.circleFrame_periodic _) t])
    (fun b => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> simp only [γ₂, v₂, K₂, appL, appR]
      exacts [(hT.1 a).comp_horizontalMap P.contDiff (hγ a),
        (hT'.1 a).comp_horizontalMap P'.contDiff (hγ' a)])
    (fun j => by
      induction j using Fin.addCases <;>
        simp only [δ₂, u₂, J₂, Fin.append_left, Fin.append_right]
      exacts [(hT.2.1 _).comp_horizontalMap P.contDiff (hδ _),
        (hT'.2.1 _).comp_horizontalMap P'.contDiff (hδ' _)])
    (fun b w hw => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        simp only [K₂, appL, appR, Function.comp_apply]
      · rw [(hT.2.2.1 a w hw).1, (hT.2.2.1 a w hw).2]
        exact ⟨hendL a false w hw ((hT.2.2.1 a w hw).1 ▸ hT.mem_tubeSet_arc a hz01 hw),
          hendL a true w hw ((hT.2.2.1 a w hw).2 ▸ hT.mem_tubeSet_arc a hz11 hw)⟩
      · rw [(hT'.2.2.1 a w hw).1, (hT'.2.2.1 a w hw).2]
        exact ⟨hendR a false w hw ((hT'.2.2.1 a w hw).1 ▸ hT'.mem_tubeSet_arc a hz01 hw),
          hendR a true w hw ((hT'.2.2.1 a w hw).2 ▸ hT'.mem_tubeSet_arc a hz11 hw)⟩)
    (fun b t ht w hw => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        simp only [K₂, appL, appR, Function.comp_apply]
      · rw [hH (hT.mem_tubeSet_arc a (Ioo_subset_Icc_self ht) hw)]
        exact hopenL (hT.2.2.2.1 a t ht w hw)
      · rw [hH' (hT'.mem_tubeSet_arc a (Ioo_subset_Icc_self ht) hw)]
        exact hopenR (hT'.2.2.2.1 a t ht w hw))
    (fun j t w hw => by
      induction j using Fin.addCases <;>
        simp only [J₂, Fin.append_left, Fin.append_right, Function.comp_apply]
      · rw [(hT.2.2.2.2.1 _ t w hw).2, hH (hT.mem_tubeSet_circle _ t hw)]
        exact ⟨hopenL (hT.2.2.2.2.1 _ t w hw).1, rfl⟩
      · rw [(hT'.2.2.2.2.1 _ t w hw).2, hH' (hT'.mem_tubeSet_circle _ t hw)]
        exact ⟨hopenR (hT'.2.2.2.2.1 _ t w hw).1, rfl⟩)
    (by
      rintro ⟨b, t, w⟩ ⟨ht, hw⟩ ⟨b', t', w'⟩ ⟨ht', hw'⟩ e
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases arcIndex_cases b' with ⟨a', rfl⟩ | ⟨a', rfl⟩ <;>
        simp only [K₂, appL, appR, Function.comp_apply] at e
      · have m := hT.mem_tubeSet_arc a ht hw
        have m' := hT.mem_tubeSet_arc a' ht' hw'
        rw [hH m, hH m'] at e
        obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ t = t' ∧ w = w' := by
          simpa using hT.2.2.2.2.2.1 (x₁ := (a, t, w)) ⟨ht, hw⟩ (x₂ := (a', t', w')) ⟨ht', hw'⟩
            (P.injOn (hC m) (hC m') e)
        rfl
      · have m := hT.mem_tubeSet_arc a ht hw
        have m' := hT'.mem_tubeSet_arc a' ht' hw'
        rw [hH m, hH' m'] at e
        exact absurd e (hCneq m (hC' m'))
      · have m := hT'.mem_tubeSet_arc a ht hw
        have m' := hT.mem_tubeSet_arc a' ht' hw'
        rw [hH' m, hH m'] at e
        exact absurd e.symm (hCneq m' (hC' m))
      · have m := hT'.mem_tubeSet_arc a ht hw
        have m' := hT'.mem_tubeSet_arc a' ht' hw'
        rw [hH' m, hH' m'] at e
        obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ t = t' ∧ w = w' := by
          simpa using hT'.2.2.2.2.2.1 (x₁ := (a, t, w)) ⟨ht, hw⟩ (x₂ := (a', t', w')) ⟨ht', hw'⟩
            (P'.injOn (hC' m) (hC' m') e)
        rfl)
    (by
      rintro ⟨b, t, w⟩ ⟨ht, hw⟩ ⟨b', t', w'⟩ ⟨ht', hw'⟩ e
      induction b using Fin.addCases with
      | left a =>
        induction b' using Fin.addCases with
        | left a' =>
          simp only [J₂, Fin.append_left, Function.comp_apply] at e
          have m := hT.mem_tubeSet_circle a t hw
          have m' := hT.mem_tubeSet_circle a' t' hw'
          rw [hH m, hH m'] at e
          obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ t = t' ∧ w = w' := by
            simpa using hT.2.2.2.2.2.2.1 (x₁ := (a, t, w)) ⟨ht, hw⟩ (x₂ := (a', t', w'))
              ⟨ht', hw'⟩ (P.injOn (hC m) (hC m') e)
          rfl
        | right a' =>
          simp only [J₂, Fin.append_left, Fin.append_right, Function.comp_apply] at e
          have m := hT.mem_tubeSet_circle a t hw
          have m' := hT'.mem_tubeSet_circle a' t' hw'
          rw [hH m, hH' m'] at e
          exact absurd e (hCneq m (hC' m'))
      | right a =>
        induction b' using Fin.addCases with
        | left a' =>
          simp only [J₂, Fin.append_left, Fin.append_right, Function.comp_apply] at e
          have m := hT'.mem_tubeSet_circle a t hw
          have m' := hT.mem_tubeSet_circle a' t' hw'
          rw [hH' m, hH m'] at e
          exact absurd e.symm (hCneq m' (hC' m))
        | right a' =>
          simp only [J₂, Fin.append_right, Function.comp_apply] at e
          have m := hT'.mem_tubeSet_circle a t hw
          have m' := hT'.mem_tubeSet_circle a' t' hw'
          rw [hH' m, hH' m'] at e
          obtain ⟨rfl, rfl, rfl⟩ : a = a' ∧ t = t' ∧ w = w' := by
            simpa using hT'.2.2.2.2.2.2.1 (x₁ := (a, t, w)) ⟨ht, hw⟩ (x₂ := (a', t', w'))
              ⟨ht', hw'⟩ (P'.injOn (hC' m) (hC' m') e)
          rfl)
    (fun b j t w t' w' ht hw hw' e => by
      rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        induction j using Fin.addCases <;>
        simp only [K₂, J₂, appL, appR, Fin.append_left, Fin.append_right,
          Function.comp_apply] at e
      · rename_i j'
        have m := hT.mem_tubeSet_arc a ht hw
        have m' := hT.mem_tubeSet_circle j' t' hw'
        rw [hH m, hH m'] at e
        exact hT.2.2.2.2.2.2.2 a j' t w t' w' ht hw hw' (P.injOn (hC m) (hC m') e)
      · rename_i j'
        have m := hT.mem_tubeSet_arc a ht hw
        have m' := hT'.mem_tubeSet_circle j' t' hw'
        rw [hH m, hH' m'] at e
        exact hCneq m (hC' m') e
      · rename_i j'
        have m := hT'.mem_tubeSet_arc a ht hw
        have m' := hT.mem_tubeSet_circle j' t' hw'
        rw [hH' m, hH m'] at e
        exact hCneq m' (hC' m) e.symm
      · rename_i j'
        have m := hT'.mem_tubeSet_arc a ht hw
        have m' := hT'.mem_tubeSet_circle j' t' hw'
        rw [hH' m, hH' m'] at e
        exact hT'.2.2.2.2.2.2.2 a j' t w t' w' ht hw hw' (P'.injOn (hC' m) (hC' m') e))
  -- the exteriors
  have hJ₂L : ∀ j p, ‖p.2‖ ≤ 2 → J₂ (j.castAdd c') p = H (J j p) := fun j p hp => by
    simp only [J₂, Fin.append_left, Function.comp_apply]
    exact hH (hT.mem_tubeSet_circle j p.1 hp)
  have hJ₂R : ∀ j p, ‖p.2‖ ≤ 2 → J₂ (j.natAdd c) p = H' (J' j p) := fun j p hp => by
    simp only [J₂, Fin.append_right, Function.comp_apply]
    exact hH' (hT'.mem_tubeSet_circle j p.1 hp)
  have hp2 : ∀ {p : ℝ × ℂ}, ‖p.2‖ < 1 → ‖p.2‖ ≤ 2 := fun hp => hp.le.trans one_le_two
  have hmemL : ∀ x ∈ cubeExterior J, H x ∈ cubeExterior J₂ := fun x hx => by
    refine ⟨hcubeL hx.1, fun hin => ?_⟩
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hin
    induction j using Fin.addCases with
    | left j =>
      rw [hJ₂L j p (hp2 hp)] at e
      exact hx.2 (mem_iUnion.2
        ⟨j, p, hp, P.injOn (hC (hT.mem_tubeSet_circle j p.1 (hp2 hp))) hx.1 e⟩)
    | right j =>
      rw [hJ₂R j p (hp2 hp)] at e
      exact hC'neq hx.1 (hT'.mem_tubeSet_circle j p.1 (hp2 hp)) e.symm
  have hmemR : ∀ x ∈ cubeExterior J', H' x ∈ cubeExterior J₂ := fun x hx => by
    refine ⟨hcubeR hx.1, fun hin => ?_⟩
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hin
    induction j using Fin.addCases with
    | left j =>
      rw [hJ₂L j p (hp2 hp)] at e
      exact hCneq (hT.mem_tubeSet_circle j p.1 (hp2 hp)) hx.1 e
    | right j =>
      rw [hJ₂R j p (hp2 hp)] at e
      exact hx.2 (mem_iUnion.2
        ⟨j, p, hp, P'.injOn (hC' (hT'.mem_tubeSet_circle j p.1 (hp2 hp))) hx.1 e⟩)
  have hrevL : ∀ x ∈ standardCube, H x ∈ cubeExterior J₂ → x ∈ cubeExterior J := fun x hx hxe => by
    refine ⟨hx, fun hin => hxe.2 ?_⟩
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hin
    exact mem_iUnion.2 ⟨j.castAdd c', p, hp, hJ₂L j p (hp2 hp)⟩
  have hrevR : ∀ x ∈ standardCube, H' x ∈ cubeExterior J₂ → x ∈ cubeExterior J' :=
    fun x hx hxe => by
    refine ⟨hx, fun hin => hxe.2 ?_⟩
    obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hin
    exact mem_iUnion.2 ⟨j.natAdd c, p, hp, hJ₂R j p (hp2 hp)⟩
  let eL : C(cubeExterior J, cubeExterior J₂) := ⟨fun x => ⟨H x, hmemL x x.2⟩,
    (P.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let eR : C(cubeExterior J', cubeExterior J₂) := ⟨fun x => ⟨H' x, hmemR x x.2⟩,
    (P'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hsurj : ∀ q : cubeExterior J₂, (∃ x, eL x = q) ∨ ∃ x, eR x = q := fun q => by
    obtain ⟨hq0, hq1, hq2⟩ := q.2.1
    rw [abs_le] at hq0
    rcases le_total ((q : Space) 0) (seam ((q : Space) 2)) with hs | hs
    · obtain ⟨p, hp, e⟩ := P.exists_eq hq1 hq2 (by rw [sideLeftCoord_neg_one]; exact hq0.1) hs
      exact Or.inl ⟨⟨p, hrevL p hp (e ▸ q.2)⟩, Subtype.ext e⟩
    · obtain ⟨p, hp, e⟩ := P'.exists_eq hq1 hq2
        (by rw [← sideLeftCoord_one_eq]; exact hs) (by rw [sideRightCoord_one]; exact hq0.2)
      exact Or.inr ⟨⟨p, hrevR p hp (e ▸ q.2)⟩, Subtype.ext e⟩
  have hseamFace : ∀ (x : cubeExterior J) (x' : cubeExterior J'), eL x = eR x' →
      ι (hh x) = κ (hh' x') := fun x x' e => by
    have e' : H x = H' x' := congrArg Subtype.val e
    have h0 : (x : Space) 0 = 1 := le_antisymm (abs_le.1 x.2.1.1).2
      (not_lt.1 fun hl => hneq x.2.1 x'.2.1 (Or.inl hl) e')
    have h0' : (x' : Space) 0 = -1 := le_antisymm
      (not_lt.1 fun hl => hneq x.2.1 x'.2.1 (Or.inr hl) e') (abs_le.1 x'.2.1.1).1
    have h1 : (x : Space) 1 = (x' : Space) 1 := (P.coord _).1.symm.trans
      ((congrArg (fun r : Space => r 1) e').trans (P'.coord _).1)
    have h2 : (x : Space) 2 = (x' : Space) 2 := (P.coord _).2.symm.trans
      ((congrArg (fun r : Space => r 2) e').trans (P'.coord _).2)
    let y : Icc (-1 : ℝ) 1 := ⟨(x : Space) 1, abs_le.1 x.2.1.2.1⟩
    let z : Icc (-1 : ℝ) 1 := ⟨(x : Space) 2, abs_le.1 x.2.1.2.2⟩
    have a : hh x = T.side (rightFace y z) :=
      hpar x (modelSide 0 0 (rightFace y z)) (space_ext h0 rfl rfl)
    have b : hh' x' = T'.side (leftFace y z) :=
      hpar' x' (modelSide 0 0 (leftFace y z)) (space_ext h0' h1.symm h2.symm)
    exact (hJux.meet _ _).2 ⟨y, z, a, b⟩
  have hseamExterior : ∀ (x : cubeExterior J) (y : cubeExterior J'), ι (hh x) = κ (hh' y) →
      eL x = eR y := fun x y e => by
    obtain ⟨y', z, ea, eb⟩ := (hJux.meet _ _).1 e
    have m : ((modelSide 0 0 (rightFace y' z) : modelSurface 0 0) : Space) ∈ cubeExterior J :=
      hT.boundary_mem_cubeExterior (mem_modelSurface_zero.1 (Subtype.prop _)).1
        (mem_modelSurface_zero.1 (Subtype.prop _)).2
    have m' : ((modelSide 0 0 (leftFace y' z) : modelSurface 0 0) : Space) ∈ cubeExterior J' :=
      hT'.boundary_mem_cubeExterior (mem_modelSurface_zero.1 (Subtype.prop _)).1
        (mem_modelSurface_zero.1 (Subtype.prop _)).2
    rw [hinj (ea.trans (hpar ⟨_, m⟩ (modelSide 0 0 (rightFace y' z)) rfl).symm),
      hinj' (eb.trans (hpar' ⟨_, m'⟩ (modelSide 0 0 (leftFace y' z)) rfl).symm)]
    refine Subtype.ext (space_ext ?_
      ((P.coord _).1.trans (P'.coord (modelSide 0 0 (leftFace y' z)).1).1.symm)
      ((P.coord _).2.trans (P'.coord (modelSide 0 0 (leftFace y' z)).1).2.symm))
    show H _ 0 = H' _ 0
    rw [P.boundary _ (Or.inl (by show |(1 : ℝ)| = 1; simp)) m.1.2.2,
      P'.boundary _ (Or.inl (by show |(-1 : ℝ)| = 1; simp)) m'.1.2.2]
    exact sideLeftCoord_one_eq _
  let src : C(cubeExterior J ⊕ cubeExterior J', cubeExterior J₂) :=
    ⟨Sum.elim eL eR, eL.continuous.sumElim eR.continuous⟩
  have hsrc : Function.Surjective src := fun q => by
    rcases hsurj q with ⟨x, rfl⟩ | ⟨x, rfl⟩
    exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr x, rfl⟩]
  have hq : IsQuotientMap src :=
    ((isClosedMap_placed P.continuous hmemL hrevL).sumElim
      (isClosedMap_placed P'.continuous hmemR hrevR)).isQuotientMap src.continuous hsrc
  let tgt : C(cubeExterior J ⊕ cubeExterior J', R.carrier) :=
    ⟨Sum.elim (ι.comp hh) (κ.comp hh'),
      (ι.comp hh).continuous.sumElim (κ.comp hh').continuous⟩
  have hf : Function.FactorsThrough tgt src := by
    rintro (x | x) (y | y) e <;>
      simp only [src, tgt, ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr] at e ⊢
    · rw [Subtype.ext (P.injOn x.2.1 y.2.1 (congrArg Subtype.val e))]
    · exact hseamFace x y e
    · exact (hseamFace y x e.symm).symm
    · rw [Subtype.ext (P'.injOn x.2.1 y.2.1 (congrArg Subtype.val e))]
  have hL : ∀ x, hq.lift tgt hf (eL x) = ι (hh x) := fun x =>
    DFunLike.congr_fun (hq.lift_comp tgt hf) (Sum.inl x)
  have hR : ∀ x, hq.lift tgt hf (eR x) = κ (hh' x) := fun x =>
    DFunLike.congr_fun (hq.lift_comp tgt hf) (Sum.inr x)
  let ν₂ : Fin (c + c') → C(Circle × Metric.closedBall (0 : ℂ) 1, R.carrier) :=
    Fin.append (fun j => ι.comp (ν j)) fun j => κ.comp (ν' j)
  have hνside : ∀ j p a, ι (ν j p) ≠ κ a := fun j p a e => by
    obtain ⟨y, z, ea, -⟩ := (hJux.meet _ _).1 e
    exact hT.torus_ne_param T hinj hmeet hpar htor j p _ ea
  have hνside' : ∀ j p a, ι a ≠ κ (ν' j p) := fun j p a e => by
    obtain ⟨y, z, -, eb⟩ := (hJux.meet _ _).1 e
    exact hT'.torus_ne_param T' hinj' hmeet' hpar' htor' j p _ eb
  have hboundary := P.exists_param T.param R.param ι
    (fun _ _ hx hz => abs_sideLeftCoord_le hx hz)
    (fun x hx hx1 => by
      rcases (abs_eq zero_le_one).1 hx1 with h' | h'
      · obtain ⟨⟨-, hle⟩, -⟩ := hsideL hx
        linarith [(abs_lt.1 (abs_seam_lt (g := g) (f := f) (h := h) (k := k) hx.2.2)).2]
      · have := (abs_le.1 hx.1).1.eq_or_lt.resolve_right fun hlt =>
          (hsideL hx).2.1 hlt |>.ne h'.symm
        rw [← this, abs_neg, abs_one])
    (fun top x y hx hy => by
      rw [sideLeftCoord_faceHeight]
      cases top
      exacts [hJux.bottom_left x y hx hy, hJux.top_left x y hx hy])
    hJux.side_left
  have hboundary' := P'.exists_param T'.param R.param κ
    (fun _ _ hx hz => abs_sideRightCoord_le hx hz)
    (fun x hx hx1 => by
      rcases (abs_eq zero_le_one).1 hx1 with h' | h'
      · have := (abs_le.1 hx.1).2.eq_or_lt.resolve_right fun hlt => (hsideR hx).2.2 hlt |>.ne h'
        rw [this, abs_one]
      · obtain ⟨⟨hle, -⟩, -⟩ := hsideR hx
        linarith [(abs_lt.1 (abs_seam_lt (g := g) (f := f) (h := h) (k := k) hx.2.2)).1])
    (fun top x y hx hy => by
      rw [sideRightCoord_faceHeight]
      cases top
      exacts [hJux.bottom_right x y hx hy, hJux.top_right x y hx hy])
    hJux.side_right
  refine ⟨S'', φ, φ', ⟨K₂, J₂, hT₂, hq.lift tgt hf, ν₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨P.contDiff, P'.contDiff, P.deriv_pos, P'.deriv_pos, fun j t => ?_, fun j t => ?_,
      fun a t => ?_, fun a t => ?_, hw₂, hh₂, fun p hp => ?_, fun p hp => ?_⟩⟩
  · intro a b e
    rcases hsurj a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases hsurj b with ⟨y, rfl⟩ | ⟨y, rfl⟩ <;>
      simp only [hL, hR] at e
    · rw [hinj (hJux.injective_left e)]
    · exact hseamExterior x y e
    · exact (hseamExterior y x e.symm).symm
    · rw [hinj' (hJux.injective_right e)]
  · rintro ⟨j, p⟩ ⟨j', p'⟩ e
    induction j using Fin.addCases with
    | left j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [ν₂, Fin.append_left, ContinuousMap.comp_apply] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj
          (hνinj (a₁ := (j, p)) (a₂ := (j', p')) (hJux.injective_left e))
        rfl
      | right j' =>
        simp only [ν₂, Fin.append_left, Fin.append_right, ContinuousMap.comp_apply] at e
        exact absurd e (hνside j p _)
    | right j =>
      induction j' using Fin.addCases with
      | left j' =>
        simp only [ν₂, Fin.append_left, Fin.append_right, ContinuousMap.comp_apply] at e
        exact absurd e.symm (hνside j' p' _)
      | right j' =>
        simp only [ν₂, Fin.append_right, ContinuousMap.comp_apply] at e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj
          (hνinj' (a₁ := (j, p)) (a₂ := (j', p')) (hJux.injective_right e))
        rfl
  · refine eq_univ_of_forall fun r => ?_
    rcases hJux.range_union.symm.subset (mem_univ r) with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rcases hcov.symm.subset (mem_univ a) with ⟨x, rfl⟩ | ha
      · exact Or.inl ⟨eL x, hL x⟩
      · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 ha
        exact Or.inr (mem_iUnion.2 ⟨j.castAdd c', p, by simp [ν₂]⟩)
    · rcases hcov'.symm.subset (mem_univ a) with ⟨x, rfl⟩ | ha
      · exact Or.inl ⟨eR x, hR x⟩
      · obtain ⟨j, p, rfl⟩ := mem_iUnion.1 ha
        exact Or.inr (mem_iUnion.2 ⟨j.natAdd c, p, by simp [ν₂]⟩)
  · intro q j p e
    rcases hsurj q with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> induction j using Fin.addCases <;>
      simp only [ν₂, hL, hR, Fin.append_left, Fin.append_right, ContinuousMap.comp_apply] at e
    · exact hmeet x _ p (hJux.injective_left e)
    · exact absurd e (hνside' _ p _)
    · exact absurd e.symm (hνside _ p _)
    · exact hmeet' x _ p (hJux.injective_right e)
  · intro q q' e
    rcases hsurj q with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨p, hp, e'⟩ := hboundary q' x.2.1 e
      rw [hL, e', hpar x p hp.symm]
    · obtain ⟨p, hp, e'⟩ := hboundary' q' x.2.1 e
      rw [hR, e', hpar' x p hp.symm]
  · intro q b p e
    have ht : (p.1 : ℝ) ∈ Icc (0 : ℝ) 1 := p.1.2
    have hw : ‖(p.2 : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 p.2.2
    rcases arcIndex_cases b with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
      simp only [K₂, appL, appR, Function.comp_apply] at e
    · have m := hT.mem_tubeSet_arc a ht hw
      rw [hH m] at e
      have hx := hrevL _ (hC m) (e ▸ q.2)
      have hqx : q = eL ⟨_, hx⟩ := Subtype.ext e
      subst hqx
      rw [hL, hJux.tube_left]
      exact congrArg ι (htube _ a p rfl)
    · have m := hT'.mem_tubeSet_arc a ht hw
      rw [hH' m] at e
      have hx := hrevR _ (hC' m) (e ▸ q.2)
      have hqx : q = eR ⟨_, hx⟩ := Subtype.ext e
      subst hqx
      rw [hR, hJux.tube_right]
      exact congrArg κ (htube' _ a p rfl)
  · intro q j t θ e
    have hw : ‖(Circle.exp θ : ℂ)‖ ≤ 2 := (Circle.norm_coe _).trans_le one_le_two
    induction j using Fin.addCases with
    | left j =>
      rw [hJ₂L j _ hw] at e
      have hx := hrevL _ (hC (hT.mem_tubeSet_circle j t hw)) (e ▸ q.2)
      have hqx : q = eL ⟨_, hx⟩ := Subtype.ext e
      subst hqx
      simp only [ν₂, hL, Fin.append_left, ContinuousMap.comp_apply]
      exact congrArg ι (htor _ j t θ rfl)
    | right j =>
      rw [hJ₂R j _ hw] at e
      have hx := hrevR _ (hC' (hT'.mem_tubeSet_circle j t hw)) (e ▸ q.2)
      have hqx : q = eR ⟨_, hx⟩ := Subtype.ext e
      subst hqx
      simp only [ν₂, hR, Fin.append_right, ContinuousMap.comp_apply]
      exact congrArg κ (htor' _ j t θ rfl)
  · rw [hcirc, hframe]
    simp [δ₂, u₂, δ, u]
  · rw [hcirc, hframe]
    simp [δ₂, u₂, δ', u']
  · rw [(harc₂ _).1, (harc₂ _).2]
    simp only [γ₂, v₂, appL, Function.comp_apply, γ, v, and_self]
  · rw [(harc₂ _).1, (harc₂ _).2]
    simp only [γ₂, v₂, appR, Function.comp_apply, γ', v', and_self]
  · obtain ⟨m, hm, e⟩ : ∃ m ∈ tubeSet K J, m = boxToCube S.toTangleB p := by
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
        exact ⟨_, (show K a (t, 0) = boxToCube S.toTangleB (S.arc (finSumFinEquiv a) t) from
          ((hT.1 a).2 t ht).1) ▸ hT.mem_tubeSet_arc a ht h20, rfl⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, hδC j t, rfl⟩
    rw [← e, hH hm]
    exact (hsideL (hC hm)).2.2 (abs_lt.1 (hT.tubeSet_stretched hm).1).2
  · obtain ⟨m, hm, e⟩ : ∃ m ∈ tubeSet K' J', m = boxToCube S'.toTangleB p := by
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
        exact ⟨_, (show K' a (t, 0) = boxToCube S'.toTangleB (S'.arc (finSumFinEquiv a) t) from
          ((hT'.1 a).2 t ht).1) ▸ hT'.mem_tubeSet_arc a ht h20, rfl⟩
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨_, hδC' j t, rfl⟩
    rw [← e, hH' hm]
    exact (hsideR (hC' hm)).2.1 (abs_lt.1 (hT'.tubeSet_stretched hm).1).1

end BottomTopTangle

end FiniteTypeFoundations

end
