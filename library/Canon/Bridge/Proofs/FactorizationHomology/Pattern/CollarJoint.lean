/-
Attaching a plane along the collar of a gluing pattern, as a joint of the glued pieces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.DiscMoves
import Canon.FactorizationHomology.CollarCells

/-!
# The joint of the collar

In the disc with legs the collar of the marked interval is the half plane above height `1`, the end
at infinity.  Attaching a plane beside embedded planes pushed away is joining by a joint: a box high
above and a slide pressing every column below it.

## Main definitions

* `FactorizationHomology.Bridge.jointOfBox`: a box and a slide missing it as a joint.
* `FactorizationHomology.Bridge.joinPlanes`: a plane attached beside pushed planes.
* `FactorizationHomology.Bridge.collarJoint`: the joint of the collar.

## Main results

* `FactorizationHomology.Bridge.planesDiscs_joinPlanes`: attaching is joining.
* `FactorizationHomology.Bridge.isSteady_planesDiscs_of_axis`: planes along the axis of the collar
  are steady pairs.
-/

open Set Topology CategoryTheory
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

universe u

/-- The radial identification of the disc with the plane keeps the axis. -/
theorem spreadDisc_im_eq_zero {z : Canon.PlaneDisc} (hz : (z : ℂ).im = 0) :
    (spreadDisc z).im = 0 := by
  have h := congrArg Complex.im (squeeze_spreadDisc z)
  rw [squeeze, Complex.smul_im, smul_eq_mul, hz] at h
  exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero (by positivity))

section Joints

variable {n : ℕ} (Q : Canon.GluingPattern n)

/-- A box above the legs and a slide missing it form a joint. -/
def jointOfBox (B : Box) (S : Slide n) (hpos : ∀ v, 0 < (B.plane v).im)
    (hmiss : ∀ z v, 0 < z.im → S.plane z ≠ B.plane v) : Joint Q.orientation :=
  ⟨(B.disc Q hpos, S.map Q), S.isOpenEmbedding_map Q, fun hh => S.isPositiveAt_map_comp Q hh,
    fun _ _ h =>
      have ⟨z, hz, e⟩ := S.exists_of_map_eq_discMap Q (hpos _) h
      hmiss z _ hz e⟩

/-- A joint of a box turned by at most a quarter and a slide is tidy. -/
theorem isTidy_jointOfBox (B : Box) (S : Slide n) (hpos hmiss)
    (hcos : 0 ≤ Real.cos B.angle) : IsTidy Q (jointOfBox Q B S hpos hmiss) :=
  ⟨B.isAxisRightward Q hpos hcos, S.isLeftward_map Q⟩

theorem continuous_jointOfBox {X : Type*} [TopologicalSpace X] (B : X → Box) (S : X → Slide n)
    (hpos : ∀ t v, 0 < ((B t).plane v).im)
    (hmiss : ∀ t z v, 0 < z.im → (S t).plane z ≠ (B t).plane v)
    (hB : Continuous fun q : X × ℂ => (B q.1).plane q.2)
    (hS : Continuous fun q : X × ℂ => (S q.1).plane q.2) :
    Continuous fun t => jointOfBox Q (B t) (S t) (hpos t) (hmiss t) :=
  ((Box.continuous_disc Q B hB hpos).prodMk (Slide.continuous_map Q S hS)).subtype_mk _

end Joints

variable {n : ℕ} (P : Surface.GluingPattern n)

/-- The collar in the disc with legs: the half plane above height `1`. -/
def collarPoint (v : ℂ) : ℂ :=
  ⟨-2 * v.im - 1 / 2, 1 + 2 * Real.exp v.re⟩

theorem one_lt_collarPoint_im (v : ℂ) : 1 < (collarPoint v).im := by
  have := Real.exp_pos v.re
  simp only [collarPoint]
  linarith

theorem exists_collarPoint_eq {z : ℂ} (hz : 1 < z.im) : ∃ v, collarPoint v = z := by
  refine ⟨⟨Real.log ((z.im - 1) / 2), -(z.re + 1 / 2) / 2⟩, Complex.ext ?_ ?_⟩
  · simp only [collarPoint]
    ring
  · simp only [collarPoint]
    rw [Real.exp_log (by linarith)]
    ring

theorem collarPoint_mem (v : ℂ) : collarPoint v ∈ Canon.gluingDisc n :=
  Or.inl (one_pos.trans (one_lt_collarPoint_im v))

/-- The collar drawn in the disc with legs. -/
theorem surfaceHomeomorph_collarPoint (v : ℂ) :
    surfaceHomeomorph.{u} P ((ofPattern P).discMap
        ⟨collarPoint v, collarPoint_mem v⟩) =
      Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P)
        (ModelDisk.ofPlane (planePoint v)) := by
  have hy := one_lt_collarPoint_im v
  refine ULift.ext _ _ (Subtype.ext (Prod.ext ?_ (legHeight_of_nonneg P (one_pos.trans hy).le)))
  change planePoint (discPlane (collarPoint v)) =
    GluingPattern.collarMap (ModelDisk.toPlane (ModelDisk.ofPlane.{u} (planePoint v)))
  rw [ModelDisk.toPlane_ofPlane]
  refine PiLp.ext fun i => ?_
  fin_cases i
  · change planePoint (discPlane (collarPoint v)) 0 = -planePoint v 1
    rw [planePoint_zero, planePoint_one]
    simp only [discPlane, collarPoint]
    ring
  · change planePoint (discPlane (collarPoint v)) 1 = GluingPattern.collarHeight (planePoint v 0)
    rw [planePoint_zero, planePoint_one]
    simp only [discPlane, GluingPattern.collarHeight, Real.sigmoid_def, Real.exp_neg]
    rw [max_eq_right (one_pos.trans hy).le]
    simp only [collarPoint]
    have := Real.exp_pos v.re
    field_simp
    ring

/-- The push in the disc with legs: it presses a column below `1 + 2 exp 2`. -/
def pressHeight (y : ℝ) : ℝ :=
  min y 2 + (1 + 2 * Real.exp (IncreasingMap.squeeze (Real.log ((max 2 y - 1) / 2))) - 2)

theorem pressHeight_two_eq :
    1 + 2 * Real.exp (IncreasingMap.squeeze (Real.log ((2 - 1 : ℝ) / 2))) = 2 := by
  rw [IncreasingMap.squeeze_of_nonpos (Real.log_nonpos (by norm_num) (by norm_num)),
    Real.exp_log (by norm_num)]
  norm_num

theorem pressHeight_of_le {y : ℝ} (h : y ≤ 2) : pressHeight y = y := by
  rw [pressHeight, min_eq_left h, max_eq_left h, pressHeight_two_eq]
  ring

theorem pressHeight_of_one_lt {y : ℝ} (h : 1 < y) :
    pressHeight y = 1 + 2 * Real.exp (IncreasingMap.squeeze (Real.log ((y - 1) / 2))) := by
  rcases le_or_gt y 2 with h' | h'
  · rw [pressHeight_of_le h',
      IncreasingMap.squeeze_of_nonpos (Real.log_nonpos (by linarith) (by linarith)),
      Real.exp_log (by linarith)]
    ring
  · rw [pressHeight, min_eq_right h'.le, max_eq_right h'.le]
    ring

theorem continuous_pressHeight : Continuous pressHeight := by
  have h : Continuous fun y : ℝ => Real.log ((max 2 y - 1) / 2) :=
    Continuous.log (by fun_prop) fun y => ne_of_gt (by linarith [le_max_left 2 y])
  exact (continuous_id.min continuous_const).add ((continuous_const.add (continuous_const.mul
    (Real.continuous_exp.comp (IncreasingMap.squeeze.contDiff.continuous.comp h)))).sub
      continuous_const)

theorem strictMono_pressHeight : StrictMono pressHeight := fun x y hxy => by
  rcases le_or_gt y 2 with hy | hy
  · rwa [pressHeight_of_le (hxy.le.trans hy), pressHeight_of_le hy]
  · have key : ∀ {a b : ℝ}, 1 < a → a < b → pressHeight a < pressHeight b := fun {a b} ha hab => by
      rw [pressHeight_of_one_lt ha, pressHeight_of_one_lt (ha.trans hab)]
      have := Real.exp_lt_exp.2 (IncreasingMap.squeeze.strictMono (Real.log_lt_log
        (div_pos (sub_pos.2 ha) two_pos) (show (a - 1) / 2 < (b - 1) / 2 by linarith)))
      linarith
    rcases lt_or_ge 1 x with hx | hx
    · exact key hx hxy
    · calc pressHeight x = x := pressHeight_of_le (by linarith)
        _ < 2 := by linarith
        _ = pressHeight 2 := (pressHeight_of_le le_rfl).symm
        _ < pressHeight y := key one_lt_two hy

theorem pressHeight_lt {y : ℝ} : pressHeight y < 1 + 2 * Real.exp 2 := by
  have h2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.2 two_pos
  rcases le_or_gt y 1 with h | h
  · rw [pressHeight_of_le (by linarith)]
    linarith
  · rw [pressHeight_of_one_lt h]
    have := Real.exp_lt_exp.2 (IncreasingMap.squeeze_lt (Real.log ((y - 1) / 2)))
    linarith

theorem pressHeight_pos {y : ℝ} (h : 0 < y) : 0 < pressHeight y := by
  calc (0 : ℝ) = pressHeight 0 := (pressHeight_of_le (by norm_num)).symm
    _ < pressHeight y := strictMono_pressHeight h

/-- The slide of the push. -/
def pressSlide (n : ℕ) : Slide n where
  column x := x
  height _ := pressHeight
  continuous_column := continuous_id
  continuous_height := continuous_pressHeight.comp continuous_snd
  strictMono_column := strictMono_id
  strictMono_height _ := strictMono_pressHeight
  column_le _ := le_rfl
  column_eq _ := rfl
  height_eq _ h := pressHeight_of_le (h.trans two_pos.le)
  height_pos := pressHeight_pos

/-- The box of the attached plane. -/
def collarBox : Box where
  centre := ⟨-1 / 2, 0⟩
  angle := Real.pi / 2
  strength := 0
  along x := 1 + 2 * Real.exp (IncreasingMap.beyond x)
  across y := 2 * y
  continuous_along := by
    have := IncreasingMap.beyond.contDiff.continuous
    fun_prop
  continuous_across := by fun_prop
  strictMono_along x y h := by
    have := Real.exp_lt_exp.2 (IncreasingMap.beyond.strictMono h)
    linarith
  strictMono_across x y h := by linarith

theorem collarBox_plane (v : ℂ) :
    collarBox.plane v = collarPoint ⟨IncreasingMap.beyond v.re, v.im⟩ := by
  apply Complex.ext <;>
    simp [Box.plane, collarBox, collarPoint, squeeze_zero_left, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, -Complex.ofReal_div]
  all_goals first | ring | exact Complex.exp_ofReal_re _

theorem collarBox_plane_im_pos (v : ℂ) : 0 < (collarBox.plane v).im := by
  rw [collarBox_plane]
  exact one_pos.trans (one_lt_collarPoint_im _)

theorem lt_collarBox_plane_im (v : ℂ) : 1 + 2 * Real.exp 2 < (collarBox.plane v).im := by
  rw [collarBox_plane]
  simp only [collarPoint]
  linarith [Real.exp_lt_exp.2 (IncreasingMap.two_lt_beyond v.re)]

theorem pressSlide_ne_collarBox (z v : ℂ) : (pressSlide n).plane z ≠ collarBox.plane v := fun h =>
  lt_irrefl _ ((lt_collarBox_plane_im v).trans_le ((congrArg Complex.im h).symm.trans_le
    (pressHeight_lt (y := z.im)).le))

/-- The joint of the collar: a disc high above, the surface pressed below it. -/
def collarJoint : Joint (ofPattern P).orientation :=
  jointOfBox (ofPattern P) collarBox (pressSlide n) collarBox_plane_im_pos
    fun z v _ => pressSlide_ne_collarBox z v

/-- The push along the collar is the slide. -/
theorem surfaceHomeomorph_pressSlide (x : (ofPattern P).Surface) :
    surfaceHomeomorph.{u} P ((pressSlide n).map (ofPattern P) x) =
      Surface.Hom.toContinuousMap (Surface.push (GluingPattern.collarHom.{u} P)
        (GluingPattern.isProperAtEnd_collarHom P) IncreasingMap.squeeze
        IncreasingMap.fixesNonpos_squeeze) (surfaceHomeomorph.{u} P x) := by
  have himage : ∀ {y : (ofPattern P).Surface},
      (GluingPattern.proj.{u} P (surfaceHomeomorph.{u} P y)).val 1 ≤ 1 / 2 →
      surfaceHomeomorph.{u} P y ∉ Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P) ''
        {p | 0 ≤ ModelDisk.toPlane p 0} := by
    rintro y hy ⟨p, -, e⟩
    rw [← e] at hy
    exact (GluingPattern.half_lt_collarHeight (ModelDisk.toPlane p 0)).not_ge hy
  rcases (ofPattern P).exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · rcases lt_or_ge 1 (z : ℂ).im with hz | hz
    · obtain ⟨v, hv⟩ := exists_collarPoint_eq hz
      obtain rfl : z = ⟨collarPoint v, collarPoint_mem v⟩ :=
        Subtype.ext hv.symm
      rw [surfaceHomeomorph_collarPoint]
      refine Eq.trans ?_ (Surface.extend_apply (GluingPattern.collarHom.{u} P)
        (Surface.planeProd IncreasingMap.squeeze IncreasingMap.id)
        {p | 0 ≤ ModelDisk.toPlane p 0} (GluingPattern.isProperAtEnd_collarHom P 0)
        (Surface.planeProd_apply_of_fixesNonpos IncreasingMap.fixesNonpos_squeeze)
        (ModelDisk.ofPlane (planePoint v))).symm
      rw [Slide.map_discMap]
      have e : (pressSlide n).move
            ⟨collarPoint v, collarPoint_mem v⟩ =
          ⟨collarPoint ⟨IncreasingMap.squeeze v.re, v.im⟩,
            collarPoint_mem _⟩ := by
        refine Subtype.ext (Complex.ext rfl ?_)
        change pressHeight (collarPoint v).im = _
        rw [pressHeight_of_one_lt (one_lt_collarPoint_im v)]
        simp only [collarPoint]
        rw [show (1 + 2 * Real.exp v.re - 1) / 2 = Real.exp v.re by ring, Real.log_exp]
      rw [e, surfaceHomeomorph_collarPoint]
      refine congrArg (Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P))
        ((congrArg ModelDisk.ofPlane ?_).trans (ModelDisk.ofPlane_toPlane _))
      refine Eq.trans ?_ (Surface.toPlane_forget_map_planeProd _ _ _).symm
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [planePoint_zero, planePoint_one, PlaneMap.prod_apply_zero,
        PlaneMap.prod_apply_one, ModelDisk.toPlane_ofPlane]
    · rw [Surface.push, Surface.extend_of_notMem _ _ _ _ _ (himage ?_), Slide.map_discMap]
      · rw [show (pressSlide n).move z = z from
          Subtype.ext (Complex.ext rfl (pressHeight_of_le (hz.trans one_le_two)))]
      · rw [proj_surfaceHomeomorph_discMap, planePoint_one]
        rcases le_or_gt (z : ℂ).im 0 with h | h
        · rw [discPlane_of_im_nonpos h]
          linarith
        · simp only [discPlane, max_eq_right h.le]
          rw [div_le_iff₀ (by linarith)]
          linarith
  · rw [Surface.push, Surface.extend_of_notMem _ _ _ _ _ (himage ?_), Slide.map_bandMap]
    rw [proj_surfaceHomeomorph_bandMap, planePoint_one]
    have := bandPlane_im_neg (P.toEquiv (Sum.inl i) : ℕ) (P.toEquiv (Sum.inr i) : ℕ) w.2
    exact this.le.trans (by norm_num)

variable {r : ℕ}

section Collar

variable {S : Surface.{u} false} (c : Surface.plane.{u} false ⟶ S) (hc : Surface.IsProperAtEnd c)

/-- The components of a plane attached along a collar beside pushed planes. -/
def joinPlanesComponent (g : PlanesInto S r) : Fin (r + 1) → (Surface.plane.{u} false ⟶ S) :=
  Fin.cons (Surface.planeProd IncreasingMap.beyond IncreasingMap.id ≫ c) fun i =>
    g.1 i ≫ Surface.push c hc IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze

theorem pairwise_joinPlanesComponent (g : PlanesInto S r) :
    Pairwise (Function.onFun Disjoint fun i =>
      range (Surface.Hom.toContinuousMap (joinPlanesComponent c hc g i))) := by
  have hpush : ∀ j, Disjoint (range (Surface.Hom.toContinuousMap (joinPlanesComponent c hc g 0)))
      (range (Surface.Hom.toContinuousMap (joinPlanesComponent c hc g (Fin.succ j)))) := fun j => by
    rw [disjoint_range_iff]
    intro x y h
    refine Surface.forget_map_push_ne c hc IncreasingMap.fixesNonpos_squeeze
      (b := IncreasingMap.id)
      (fun a b => (IncreasingMap.squeeze_lt_beyond a b).ne)
      (Surface.Hom.toContinuousMap (g.1 j) y) x ?_
    exact h.symm
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact absurd rfl hij
    | succ j => exact hpush j
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (hpush i).symm
    | succ j =>
      change Disjoint (range (Surface.Hom.toContinuousMap (_ ≫ _)))
        (range (Surface.Hom.toContinuousMap (_ ≫ _)))
      rw [disjoint_range_iff]
      intro x y h
      exact (g.2 (fun e => hij (congrArg Fin.succ e))).ne_of_mem (mem_range_self x)
        (mem_range_self y) (Surface.injective_forget_false_map _ h)

/-- A plane attached along a collar beside pushed planes. -/
def joinPlanes (g : PlanesInto S r) : PlanesInto S (r + 1) :=
  ⟨joinPlanesComponent c hc g, pairwise_joinPlanesComponent c hc g⟩

theorem joinPlanes_zero (g : PlanesInto S r) :
    (joinPlanes c hc g).1 0 = Surface.planeProd IncreasingMap.beyond IncreasingMap.id ≫ c :=
  rfl

theorem joinPlanes_succ (g : PlanesInto S r) (i : Fin r) : (joinPlanes c hc g).1 i.succ =
    g.1 i ≫ Surface.push c hc IncreasingMap.squeeze IncreasingMap.fixesNonpos_squeeze :=
  rfl

end Collar

/-- Attaching along the collar is joining by the joint of the collar. -/
theorem planesDiscs_joinPlanes (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) r) :
    planesDiscs P (r + 1)
        (joinPlanes (GluingPattern.collarHom.{u} P) (GluingPattern.isProperAtEnd_collarHom P) g) =
      (collarJoint P).joinEmbedding (planesDiscs P r g) := by
  refine Canon.DiscEmbeddings.ext fun i z => (surfaceHomeomorph.{u} P).injective ?_
  rw [planesDiscs_apply]
  induction i using Fin.cases with
  | zero =>
    rw [joinPlanes_zero, Joint.joinEmbedding_zero]
    change _ = surfaceHomeomorph.{u} P ((ofPattern P).discMap
      ⟨collarBox.plane (spreadDisc z), _⟩)
    simp only [collarBox_plane]
    rw [surfaceHomeomorph_collarPoint]
    refine congrArg (Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P))
      ((ModelDisk.ofPlane_toPlane _).symm.trans (congrArg ModelDisk.ofPlane ?_))
    refine (Surface.toPlane_forget_map_planeProd _ _ _).trans (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [planePoint_zero, planePoint_one, PlaneMap.prod_apply_zero,
      PlaneMap.prod_apply_one, ModelDisk.toPlane_ofPlane]
  | succ i =>
    rw [joinPlanes_succ, Joint.joinEmbedding_succ]
    refine Eq.trans ?_ (surfaceHomeomorph_pressSlide P _).symm
    rw [planesDiscs_apply]
    rfl

/-- Two planes which run along the axis of the collar are steady. -/
theorem isSteady_planesDiscs_of_axis
    (g : PlanesInto (GluingPattern.markedInterval.surface.{u} P) 2)
    (h : ∀ i (x : ℝ), ∃ y : ℝ,
      Surface.Hom.toContinuousMap (g.1 i) (ModelDisk.ofPlane (planePoint (x : ℂ))) =
        Surface.Hom.toContinuousMap (GluingPattern.collarHom.{u} P)
          (ModelDisk.ofPlane (planePoint (y : ℂ)))) :
    IsSteady (ofPattern P) (planesDiscs P 2 g) := by
  have key : ∀ i (z : Canon.PlaneDisc), (z : ℂ).im = 0 →
      0 < ((ofPattern P).position ((planesDiscs P 2 g).1 (i, z))).im ∧
        ((ofPattern P).position ((planesDiscs P 2 g).1 (i, z))).re = -1 / 2 := fun i z hz => by
    obtain ⟨y, hy⟩ := h i (spreadDisc z).re
    have e : (planesDiscs P 2 g).1 (i, z) = (ofPattern P).discMap
        ⟨collarPoint (y : ℂ), collarPoint_mem _⟩ := by
      refine (surfaceHomeomorph.{u} P).injective ?_
      rw [planesDiscs_apply, surfaceHomeomorph_collarPoint, ← hy]
      exact congrArg (fun v => Surface.Hom.toContinuousMap (g.1 i)
        (ModelDisk.ofPlane (planePoint v))) (Complex.ext rfl (by simp [spreadDisc_im_eq_zero hz]))
    rw [e, Canon.GluingPattern.position_discMap]
    exact ⟨one_pos.trans (one_lt_collarPoint_im _), by simp [collarPoint]; ring⟩
  have hc : ∀ i, ((ofPattern P).position ((planesDiscs P 2 g).centres i)).re = -1 / 2 := fun i =>
    (key i Canon.planeDiscCentre (by simp [Canon.planeDiscCentre])).2
  exact ⟨fun i z hz _ => ⟨(key i z hz).1, by rw [hc i, (key i z hz).2]⟩, by rw [hc 0, hc 1]⟩

end FactorizationHomology.Bridge

end
