/-
Pictures with turned holes.
-/
import Canon.BarNatan.TangleAct
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints
import Canon.Lemmas.BarNatan.ArcPicture.Collared

/-!
# Pictures with turned holes

The crossings of a tangle diagram and their darts can be numbered in different ways.  A picture of
the diagram is changed accordingly by renaming its holes and turning their base points by quarter
turns. -/

open Set Filter Metric Topology
open scoped Real

noncomputable section

namespace BarNatan

/-- The turn of the base point of a crossing that belongs to a rotation of the numbering of its
darts. -/
def quarter (r : Fin 4) : Circle := Circle.exp (-(π / 2 * (r : ℕ)))

theorem exp_markAngle_mul_quarter (p r : Fin 4) :
    quarter r * Circle.exp (markAngle 4 (p + r)) = Circle.exp (markAngle 4 p) := by
  rw [quarter, ← Circle.exp_add, Circle.exp_eq_exp]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (((p + r : Fin 4) : ℕ) : ℝ) = (p : ℕ) + (r : ℕ) - 4 * m :=
    ⟨((p : ℕ) + r) / 4, by
      rw [Fin.val_add, eq_sub_iff_add_eq]
      exact_mod_cast Nat.mod_add_div _ 4⟩
  refine ⟨-m, ?_⟩
  simp only [markAngle, hm]
  push_cast
  ring

theorem quarter_mul_mem_circlePoints {r : Fin 4} {z : ℂ} :
    quarter r * z ∈ circlePoints 4 ↔ z ∈ circlePoints 4 := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p + r, mul_left_cancel₀ (Circle.coe_ne_zero (quarter r)) (Eq.trans ?_ hp)⟩
    rw [← Circle.coe_mul, exp_markAngle_mul_quarter]
  · rintro ⟨p, rfl⟩
    refine ⟨p - r, ?_⟩
    dsimp only
    rw [← exp_markAngle_mul_quarter (p - r) r, sub_add_cancel, Circle.coe_mul]

namespace ArcPicture

variable {n n' k : ℕ} {P : ArcPicture (Fin n) (fun _ => 4) k} (hP : P.IsCollared)
  (e : Fin n ≃ Fin n') (r : Fin n → Fin 4)

theorem relabel_surjective : Function.Surjective (TangleDiagram.relabel (k := k) e r) := by
  rintro (q | ⟨c, p⟩)
  · exact ⟨Sum.inl q, rfl⟩
  · refine ⟨Sum.inr ⟨e.symm c, p - r (e.symm c)⟩, ?_⟩
    simp [TangleDiagram.relabel]

/-- The disc with the holes of `P`, renamed along `e` and with base points turned back by `r`
quarter turns. -/
def turnedDisc (P : ArcPicture (Fin n) (fun _ => 4) k) (e : Fin n ≃ Fin n') (r : Fin n → Fin 4) :
    HoledDisc (Fin n') where
  centre c := P.centre (e.symm c)
  radius c := P.radius (e.symm c)
  radius_pos _ := P.radius_pos _
  closedBall_subset _ := P.closedBall_subset _
  pairwise_disjoint _ _ h := P.pairwise_disjoint (e.symm.injective.ne h)
  start c := c.elim (P.start none) fun c => P.start (some (e.symm c)) * quarter (r (e.symm c))

/-- The angles of the marked points of a picture with turned holes. -/
def turnedAngle (P : ArcPicture (Fin n) (fun _ => 4) k) (n' : ℕ)
    (x : ArcEnd (Fin n') (fun _ => 4) k) : ℝ :=
  x.elim (fun q => P.angle (Sum.inl q)) fun y => markAngle 4 (y.2 : Fin 4)

theorem inner_turnedDisc : (P.turnedDisc e r).inner = P.inner := by
  unfold HoledDisc.inner
  rw [← e.symm.surjective.iUnion_comp]
  rfl

theorem surface_turnedDisc : (P.turnedDisc e r).surface = P.surface := by
  unfold HoledDisc.surface
  rw [← e.symm.surjective.iUnion_comp]
  rfl

include hP in
theorem point_turnedDisc (x : ArcEnd (Fin n) (fun _ => 4) k) :
    (P.turnedDisc e r).point (ArcDiagram.circle (TangleDiagram.relabel e r x))
      (P.turnedAngle n' (TangleDiagram.relabel e r x)) = P.mark x := by
  rcases x with q | ⟨c, p⟩
  · rfl
  · have h1 : P.angle (Sum.inr ⟨c, p⟩) = markAngle 4 p := hP.angle_eq (some c) p
    rw [mark, h1]
    change P.centre (e.symm (e c)) + P.radius (e.symm (e c)) *
      (P.start (some (e.symm (e c))) * quarter (r (e.symm (e c))) *
        Circle.exp (markAngle 4 (p + r c)) : Circle) = _
    rw [e.symm_apply_apply, mul_assoc, exp_markAngle_mul_quarter]
    rfl

/-- The picture `P` with its holes renamed along `e` and with their base points turned back by `r`
quarter turns. -/
def turned : ArcPicture (Fin n') (fun _ => 4) k where
  toHoledDisc := P.turnedDisc e r
  angle := P.turnedAngle n'
  angle_mem := by
    rintro (q | ⟨c, p⟩)
    · exact P.angle_mem _
    · exact markAngle_mem p
  angle_outer := P.angle_outer
  angle_hole _ := strictMono_markAngle 4
  arcs := P.arcs
  finite_arcs := P.finite_arcs
  disjoint_arcs := P.disjoint_arcs
  closed_or_ends A hA := by
    rw [inner_turnedDisc]
    refine (P.closed_or_ends A hA).imp_right fun ⟨x, y, h⟩ =>
      ⟨TangleDiagram.relabel e r x, TangleDiagram.relabel e r y, ?_⟩
    rw [point_turnedDisc hP, point_turnedDisc hP]
    exact h
  exists_arc x := by
    obtain ⟨x, rfl⟩ := relabel_surjective e r x
    rw [point_turnedDisc hP]
    exact P.exists_arc x

theorem mark_turned (x : ArcEnd (Fin n) (fun _ => 4) k) :
    (turned hP e r).mark (TangleDiagram.relabel e r x) = P.mark x :=
  point_turnedDisc hP e r x

theorem coord_turned (c : Fin n) (w : ℂ) :
    (turned hP e r).coord (e c) w = P.coord c (quarter (r c) * w) := by
  change P.centre (e.symm (e c)) + P.radius (e.symm (e c)) *
    (P.start (some (e.symm (e c))) * quarter (r (e.symm (e c))) : Circle) * w = _
  rw [e.symm_apply_apply, Circle.coe_mul, HoledDisc.coord]
  ring

theorem isCollared_turned : (turned hP e r).IsCollared where
  start_none := hP.start_none
  exists_collar := by
    obtain ⟨ε, hε, h1, h2⟩ := hP.exists_collar
    refine ⟨ε, hε, h1, fun c w hw hw' => ?_⟩
    obtain ⟨c, rfl⟩ := e.surjective c
    have hq : ‖quarter (r c) * w‖ = ‖w‖ := by rw [norm_mul, Circle.norm_coe, one_mul]
    have := h2 c (quarter (r c) * w) (by rwa [hq]) (by rwa [hq])
    rw [coord_turned]
    refine this.trans ?_
    rw [hq, mul_div_assoc]
    exact quarter_mul_mem_circlePoints

/-- The point of a turned hole at the angle `θ`. -/
theorem point_turned (c : Fin n) (p : Fin 4) (θ : ℝ) : (turned hP e r).point (some (e c)) θ =
    P.point (some c) (θ + (markAngle 4 p - markAngle 4 (p + r c))) := by
  rw [HoledDisc.point_eq_coord, HoledDisc.point_eq_coord]
  refine (coord_turned hP e r c _).trans (congrArg _ ?_)
  rw [← Circle.coe_mul, Circle.coe_inj, Circle.exp_add, Circle.exp_sub,
    ← exp_markAngle_mul_quarter p (r c), mul_div_cancel_right, mul_comm]

variable {d : PlanarArcCode (Fin n) (fun _ => 4) k} {d' : PlanarArcCode (Fin n') (fun _ => 4) k}

/-- A picture with turned holes is a picture of the renumbered record, with the renumbered closed
arcs and regions. -/
theorem isNumbering_turned {L : Fin d.toArcDiagram.loops → Set ℂ} {R : Fin d.regions → Set ℂ}
    (h : P.IsNumbering d L R) (eL : Fin d.toArcDiagram.loops ≃ Fin d'.toArcDiagram.loops)
    (eR : Fin d.regions ≃ Fin d'.regions)
    (hpair : ∀ x, d'.toArcDiagram.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (d.toArcDiagram.pair x))
    (hregion : ∀ x, d'.region (TangleDiagram.relabel e r x) = eR (d.region x))
    (hbase : d'.base none = eR (d.base none)) (hsides : ∀ l, d'.sides (eL l) = (d.sides l).map eR) :
    (turned hP e r).IsNumbering d' (L ∘ eL.symm) (R ∘ eR.symm) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨x, rfl⟩ := relabel_surjective e r x
    rw [hpair, mark_turned, mark_turned]
    exact h.pair x
  · exact h.closed_arcs.comp eL.symm.bijective.bijOn_univ
  · have : (turned hP e r).regions = P.regions := by
      unfold regions
      rw [show (turned hP e r).surface = P.surface from surface_turnedDisc e r]
      rfl
    rw [this]
    exact h.regions.comp eR.symm.bijective.bijOn_univ
  · intro q
    have := hregion (Sum.inl q)
    change d'.region (Sum.inl q) = _ at this
    rw [this, Function.comp_apply, eR.symm_apply_apply]
    exact h.region_outer q
  · rintro ⟨c, p⟩
    obtain ⟨c, rfl⟩ := e.surjective c
    obtain ⟨p, rfl⟩ : ∃ p', p' + r c = p := ⟨p - r c, sub_add_cancel _ _⟩
    have := hregion (Sum.inr ⟨c, p⟩)
    change d'.region (Sum.inr ⟨e c, p + r c⟩) = _ at this
    rw [this, Function.comp_apply, eR.symm_apply_apply]
    have h1 := h.region_hole ⟨c, p⟩
    rw [show P.angle (Sum.inr ⟨c, p⟩) = markAngle 4 p from hP.angle_eq (some c) p] at h1
    have h2 : Tendsto (fun θ => θ + (markAngle 4 p - markAngle 4 (p + r c)))
        (𝓝[<] markAngle 4 (p + r c)) (𝓝[<] markAngle 4 p) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Continuous fun θ => θ + (markAngle 4 p - markAngle 4 (p + r c)) := by fun_prop
        simpa using (this.tendsto (markAngle 4 (p + r c))).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with θ hθ
        rw [mem_Iio] at hθ ⊢
        linarith
    refine (h2.eventually h1).mono fun θ hθ => ?_
    rw [point_turned hP e r c p]
    exact hθ
  · rintro (- | c)
    · rw [hbase, Function.comp_apply, eR.symm_apply_apply]
      exact h.base none
    obtain ⟨c, rfl⟩ := e.surjective c
    have h1 : d'.base (some (e c)) = eR (d.region (Sum.inr ⟨c, 0 - r c⟩)) := by
      rw [← hregion, ← d'.isRegions.2.2.1.2 (e c) 0 rfl]
      congr 1
      simp [TangleDiagram.relabel]
    rw [h1, Function.comp_apply, eR.symm_apply_apply, point_turned hP e r c (0 - r c)]
    have h2 : ∀ q : Fin 4, P.angle (Sum.inr ⟨c, q⟩) = markAngle 4 q := hP.angle_eq (some c)
    have h3 : ∀ q : Fin 4, markAngle 4 q = π / 4 + π / 2 * (q : ℕ) := fun q => by
      rw [markAngle]
      push_cast
      ring
    have h4 : 0 + (markAngle 4 (0 - r c) - markAngle 4 (0 - r c + r c)) =
        π / 2 * ((0 - r c : Fin 4) : ℕ) := by
      rw [sub_add_cancel, h3, h3]
      simp
    have hπ := Real.pi_pos
    rw [h4]
    refine h.point_mem_hole (by positivity) ?_ fun (q : Fin 4) hq => ?_
    · rw [h2, h3]
      linarith
    · change P.angle (Sum.inr ⟨c, q⟩) ∈ _ at hq
      rw [h2, h2, h3, h3] at hq
      obtain ⟨hq1, hq2⟩ := hq
      have h5 : ((q : ℕ) : ℝ) < ((0 - r c : Fin 4) : ℕ) := by
        by_contra h5
        nlinarith
      have h6 : ((q : ℕ) : ℝ) + 1 ≤ ((0 - r c : Fin 4) : ℕ) := by exact_mod_cast h5
      nlinarith
  · intro l s
    obtain ⟨l, rfl⟩ := eL.surjective l
    obtain ⟨s, rfl⟩ := eR.surjective s
    rw [hsides, Function.comp_apply, Function.comp_apply, eL.symm_apply_apply,
      eR.symm_apply_apply, ← h.sides, Sym2.mem_map]
    simp

/-- **A picture with turned holes is a picture of the renumbered record.** -/
theorem isRecord_turned (hd : P.IsRecord d)
    (eL : Fin d.toArcDiagram.loops ≃ Fin d'.toArcDiagram.loops)
    (eR : Fin d.regions ≃ Fin d'.regions)
    (hpair : ∀ x, d'.toArcDiagram.pair (TangleDiagram.relabel e r x) =
      TangleDiagram.relabel e r (d.toArcDiagram.pair x))
    (hregion : ∀ x, d'.region (TangleDiagram.relabel e r x) = eR (d.region x))
    (hbase : d'.base none = eR (d.base none)) (hsides : ∀ l, d'.sides (eL l) = (d.sides l).map eR) :
    (turned hP e r).IsRecord d' :=
  let ⟨_, _, h⟩ := hd
  ⟨_, _, isNumbering_turned hP e r h eL eR hpair hregion hbase hsides⟩

end ArcPicture

end BarNatan
