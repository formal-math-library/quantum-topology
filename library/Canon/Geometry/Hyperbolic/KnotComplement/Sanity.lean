/-
Tests for tubes of knots in the 3-sphere, their boundary tori, meridians, parallels and
longitudes.
-/
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Knot.Tame
import Canon.Lemmas.FundamentalGroup.TorusGenerators
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.FigureEightSolidTorus
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Lemmas.Knot.SolidTorusTwist
import Canon.Lemmas.Knot.TorusKnotLongitude
import Canon.Lemmas.Knot.TubeCoreComplement
import Canon.Lemmas.Knot.TubeNeighbourhood

/-!
# Tests: tubes, meridians and longitudes of knots in the 3-sphere

The examples are the standard tube of the unknot (the great circle `x₂ = x₃ = 0`), where every
point of the boundary torus, the meridian and the parallels are given by their coordinates, the
solid tori around the right-handed trefoil, whose parallels wind any number of times around the
knot, and a tube of the figure-eight knot, the example of the source.  The tests show that

* a map of the circle has a tube exactly when it is an embedded circle with tame image, and the
  tube is a tube of `Knot.IsTube`;
* the boundary torus is an embedded torus, the topological boundary of the solid torus;
* the meridian is a simple closed curve on the boundary torus which bounds a disc of the solid
  torus, is not null-homotopic on the torus, and whose class generates the infinite cyclic first
  homology group of the complement; a curve of the torus that bounds in the solid torus is a
  power of it, and its homology class does not depend on the tube, up to sign;
* a parallel can be pushed onto the knot inside the tube, and its class is that of the parallel
  `t ↦ T (e^{2πit}, 1)` times a power of the meridian;
* exactly one of the parallels `t ↦ T (z, zⁿ)` is a longitude, all longitudes have the same class
  in the knot group, the longitude of the unknot is null-homotopic, and the longitude of the
  trefoil is not.
-/

namespace KnotTube.TubeSanity

open Topology Metric
open scoped unitInterval

variable {f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-! ### Tubes -/

/-- Property. The image of the core circle of a tube of `f` is the image of `f`. -/
theorem image_core (T : KnotTube f) : T.toFun '' {p | (p.2 : ℂ) = 0} = Set.range f := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hw, rfl⟩
    have hw' : w = 0 := Subtype.ext hw
    exact ⟨z, by rw [hw']; exact (T.toFun_zero z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z, 0), rfl, T.toFun_zero z⟩

/-- Property (the same notion as `Knot.IsTube`). The parametrisation of a tube of the knot `f`
is a tube of the image of `f` in the sense of `Knot.IsTube`: its image is a neighbourhood of the
knot. -/
theorem isTube (T : KnotTube f) : Knot.IsTube (Set.range f) T.toFun :=
  Knot.IsTube.of_isEmbedding T.isEmbedding (image_core T)

/-- Property. A map of the circle with a tube is an embedded circle. -/
theorem isEmbedding_knot (T : KnotTube f) : IsEmbedding f := by
  have h1 : IsEmbedding fun z : Circle => (z, (0 : closedBall (0 : ℂ) 1)) :=
    isEmbedding_prodMkLeft 0
  have h2 : f = T.toFun ∘ fun z : Circle => (z, (0 : closedBall (0 : ℂ) 1)) :=
    funext fun z => (T.toFun_zero z).symm
  rw [h2]
  exact T.isEmbedding.comp h1

/-- Property (the same notion as `Knot.IsTame`). The maps of the circle with a tube are the
embedded circles whose image is a tame knot: every tube of the image can be reparametrised to
have the given map as its core. -/
theorem nonempty_iff_isEmbedding_and_isTame :
    Nonempty (KnotTube f) ↔ IsEmbedding f ∧ Knot.IsTame (Set.range f) := by
  constructor
  · rintro ⟨T⟩
    exact ⟨isEmbedding_knot T, T.toFun, isTube T⟩
  · rintro ⟨hf, ν, hν, hcore, -⟩
    have hc : IsEmbedding fun z : Circle => ν (z, (0 : closedBall (0 : ℂ) 1)) :=
      hν.comp (isEmbedding_prodMkLeft 0)
    have hr : Set.range (fun z : Circle => ν (z, (0 : closedBall (0 : ℂ) 1))) = Set.range f := by
      rw [← hcore]
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨(z, 0), rfl, rfl⟩
      · rintro ⟨⟨z, w⟩, hw, rfl⟩
        have hw' : w = 0 := Subtype.ext hw
        exact ⟨z, by rw [hw']⟩
    let φ : Circle ≃ₜ Circle :=
      hf.toHomeomorph.trans ((Homeomorph.setCongr hr.symm).trans hc.toHomeomorph.symm)
    have hφ : ∀ z, ν (φ z, 0) = f z := by
      intro z
      have h1 : (hc.toHomeomorph (φ z) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = f z := by
        show (hc.toHomeomorph (hc.toHomeomorph.symm _) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          = f z
        rw [Homeomorph.apply_symm_apply]
        rfl
      exact h1
    exact ⟨⟨ν ∘ Prod.map φ id, hν.comp (φ.isEmbedding.prodMap IsEmbedding.id),
      fun z => hφ z⟩⟩

/-- The unknot: the great circle `x₂ = x₃ = 0` of the 3-sphere, the curve `z ↦ (z, 0)` in the
coordinates `ℝ⁴ = ℂ × ℂ`. -/
noncomputable def unknot (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.sphereTube (z, 0)

/-- Value. The unknot is the curve `z ↦ (Re z, Im z, 0, 0)`. -/
theorem coe_unknot (z : Circle) :
    ((unknot z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(z : ℂ).re, (z : ℂ).im, 0, 0] := by
  ext i
  fin_cases i <;> simp [unknot, Knot.sphereTube, Knot.tubeRadius]

/-- Example (the unknot). The standard tube `(z, w) ↦ (√(1 - |w|² / 4) z, w / 2)` of the great
circle is a tube of the unknot. -/
noncomputable def unknotTube : KnotTube unknot where
  toFun := Knot.sphereTube
  isEmbedding :=
    (Knot.continuous_sphereTube.isClosedEmbedding Knot.injective_sphereTube).isEmbedding
  toFun_zero _ := rfl

/-- Example (the unknot). The unknot has a tube whose parametrisation is the standard tube of the
great circle. -/
theorem exists_toFun_eq_sphereTube : ∃ T : KnotTube unknot, T.toFun = Knot.sphereTube :=
  ⟨unknotTube, rfl⟩

/-- The right-handed trefoil `T(2, 3)`: the curve `t ↦ (e^{3it}, e^{2it}) / √2` on the Clifford
torus of the 3-sphere, parametrised as the core of the solid torus around it that is twisted `k`
times with respect to the Clifford torus. -/
noncomputable def trefoil (k : ℤ) (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.TorusKnotTube.solidTorus 2 3 (by decide) k (z, 0)

/-- Example (the trefoil). For every `k`, the solid torus around the right-handed trefoil that is
twisted `k` times with respect to the Clifford torus is a tube of the trefoil. -/
noncomputable def trefoilTube (k : ℤ) : KnotTube (trefoil k) where
  toFun := Knot.TorusKnotTube.solidTorus 2 3 (by decide) k
  isEmbedding := Knot.TorusKnotTube.isEmbedding_solidTorus 2 3 _ k
  toFun_zero _ := rfl

/-- Non-example. A constant map of the circle has no tube. -/
theorem isEmpty_const (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    IsEmpty (KnotTube fun _ : Circle => x) := by
  refine ⟨fun T => ?_⟩
  have h1 : (1 : Circle) = -1 := (isEmbedding_knot T).injective rfl
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at h2

/-- Non-example. The great circle run through twice, `z ↦ (z², 0)`, has no tube: a knot with a
tube is run through once. -/
theorem isEmpty_unknot_sq : IsEmpty (KnotTube fun z : Circle => unknot (z ^ 2)) := by
  refine ⟨fun T => ?_⟩
  have h1 : (1 : Circle) = -1 := (isEmbedding_knot T).injective (by
    show unknot (1 ^ 2) = unknot ((-1) ^ 2)
    rw [one_pow, neg_one_sq])
  have h2 : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) := congrArg _ h1
  norm_num at h2

/-- Property. A tube is a compact neighbourhood of the knot. -/
theorem range_toFun_mem_nhdsSet (T : KnotTube f) :
    Set.range T.toFun ∈ 𝓝ˢ (Set.range f) ∧ IsCompact (Set.range T.toFun) :=
  ⟨(isTube T).2.2, isCompact_range T.isEmbedding.continuous⟩

/-! ### The boundary torus -/

/-- Value. The boundary torus of a tube `T` at `(z, w)` is the point `T (z, w)`. -/
theorem coe_torus (T : KnotTube f) (p : Circle × Circle) :
    ((T.torus p : ↥(Set.range f)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.toFun (Knot.torusInclusion p) :=
  rfl

/-- Property (the same notion as `Knot.IsTube.boundaryTorus`). -/
theorem torus_eq_boundaryTorus (T : KnotTube f) : T.torus = (isTube T).boundaryTorus :=
  rfl

/-- Property. The boundary torus of a tube is an embedded torus. -/
theorem isEmbedding_torus (T : KnotTube f) : IsEmbedding T.torus := by
  refine (T.torus.continuous.isClosedEmbedding fun p q hpq => ?_).isEmbedding
  have h2 := T.isEmbedding.injective (congrArg Subtype.val hpq)
  have h3 : p.1 = q.1 := congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => x.1) h2
  have h4 : (p.2 : ℂ) = (q.2 : ℂ) :=
    congrArg (fun x : Circle × closedBall (0 : ℂ) 1 => (x.2 : ℂ)) h2
  exact Prod.ext h3 (Circle.ext h4)

/-- Property. The boundary torus does not meet the image of the open solid torus. -/
theorem torus_ne_of_norm_lt (T : KnotTube f) (p : Circle × Circle)
    (q : Circle × closedBall (0 : ℂ) 1) (hq : ‖(q.2 : ℂ)‖ < 1) :
    ((T.torus p : ↥(Set.range f)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≠ T.toFun q := by
  intro h1
  have h2 : Knot.torusInclusion p = q := T.isEmbedding.injective h1
  have h3 : ‖(q.2 : ℂ)‖ = 1 := by
    rw [← h2]
    exact Circle.norm_coe p.2
  linarith

/-- The open solid torus is dense in the solid torus. -/
theorem closure_open_solidTorus :
    closure {q : Circle × closedBall (0 : ℂ) 1 | ‖(q.2 : ℂ)‖ < 1} = Set.univ := by
  have h1 : {q : Circle × closedBall (0 : ℂ) 1 | ‖(q.2 : ℂ)‖ < 1} =
      Set.univ ×ˢ {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} := by
    ext q
    simp
  have h2 : closure {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} = Set.univ := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h3 : Subtype.val '' {w : closedBall (0 : ℂ) 1 | ‖(w : ℂ)‖ < 1} = ball (0 : ℂ) 1 := by
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩
        exact mem_ball_zero_iff.2 hw'
      · intro hw
        exact ⟨⟨w, ball_subset_closedBall hw⟩, mem_ball_zero_iff.1 hw, rfl⟩
    rw [h3, closure_ball (0 : ℂ) one_ne_zero]
    ext w
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact w.2
  rw [h1, closure_prod_eq, closure_univ, h2, Set.univ_prod_univ]

/-- Property (the boundary torus is the boundary of the solid torus). The image of the open solid
torus is open in the 3-sphere, and its topological boundary is the image of the boundary torus. -/
theorem frontier_image_open (T : KnotTube f) :
    IsOpen (T.toFun '' {q | ‖(q.2 : ℂ)‖ < 1}) ∧
      frontier (T.toFun '' {q | ‖(q.2 : ℂ)‖ < 1}) =
        Set.range fun p : Circle × Circle =>
          ((T.torus p : ↥(Set.range f)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have hc := T.isEmbedding.continuous
  have hi := T.isEmbedding.injective
  have hU : T.toFun '' {q | ‖(q.2 : ℂ)‖ < 1} = Set.range (Knot.TubeCore.openTube T.toFun) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : ‖(q.2 : ℂ)‖ < 1 := hq
      refine ⟨(q.1, (1 - ‖(q.2 : ℂ)‖)⁻¹ • (q.2 : ℂ)), ?_⟩
      show T.toFun (q.1, ⟨Knot.TubeCore.discSqueeze ((1 - ‖(q.2 : ℂ)‖)⁻¹ • (q.2 : ℂ)), _⟩) =
        T.toFun q
      congr 1
      exact Prod.ext rfl (Subtype.ext (Knot.TubeCore.discSqueeze_inv_smul hq'))
    · rintro ⟨q, rfl⟩
      exact ⟨_, Knot.TubeCore.norm_discSqueeze_lt_one q.2, rfl⟩
  have hopen : IsOpen (T.toFun '' {q | ‖(q.2 : ℂ)‖ < 1}) := by
    rw [hU]
    exact (Knot.TubeCore.isOpenEmbedding_openTube hc hi).isOpen_range
  refine ⟨hopen, ?_⟩
  have hcl : closure (T.toFun '' {q | ‖(q.2 : ℂ)‖ < 1}) = Set.range T.toFun := by
    apply subset_antisymm
    · exact closure_minimal (Set.image_subset_range _ _) (isCompact_range hc).isClosed
    · rintro _ ⟨q, rfl⟩
      have h1 := image_closure_subset_closure_image (s := {q : Circle × closedBall (0 : ℂ) 1 |
        ‖(q.2 : ℂ)‖ < 1}) hc
      rw [closure_open_solidTorus] at h1
      exact h1 ⟨q, Set.mem_univ _, rfl⟩
  rw [frontier, hcl, hopen.interior_eq]
  ext x
  constructor
  · rintro ⟨⟨q, rfl⟩, hx⟩
    have hq : ‖(q.2 : ℂ)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.1 q.2.2) (not_lt.1 fun hlt => hx ⟨q, hlt, rfl⟩)
    exact ⟨(q.1, ⟨(q.2 : ℂ), mem_sphere_zero_iff_norm.2 hq⟩), rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, rfl⟩, fun ⟨q, hq, hqp⟩ => torus_ne_of_norm_lt T p q hq hqp.symm⟩

/-- The radius `√(1 - |w|² / 4)` of the standard tube at a point `w` of the unit circle is
`√3 / 2`. -/
theorem tubeRadius_torusInclusion (p : Circle × Circle) :
    Knot.tubeRadius (Knot.torusInclusion p).2 = Real.sqrt 3 / 2 := by
  have h1 : ((Knot.torusInclusion p).2 : ℂ) = (p.2 : ℂ) := rfl
  unfold Knot.tubeRadius
  rw [h1, Knot.circle_re_sq_add_im_sq p.2, Real.sqrt_eq_iff_mul_self_eq (by norm_num)
    (by positivity)]
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  nlinarith

/-- Value (the unknot). The point `(z, w)` of the boundary torus of the standard tube of the
unknot is `(√3 z / 2, w / 2)` in the coordinates `ℝ⁴ = ℂ × ℂ`: the first factor of the torus runs
along the knot, the second around it, at the distance `1 / 2` from the plane of the knot. -/
theorem coe_torus_unknotTube (p : Circle × Circle) :
    (((unknotTube.torus p : ↥(Set.range unknot)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.sqrt 3 / 2 * (p.1 : ℂ).re, Real.sqrt 3 / 2 * (p.1 : ℂ).im, (p.2 : ℂ).re / 2,
        (p.2 : ℂ).im / 2] := by
  have h1 : ((Knot.torusInclusion p).2 : ℂ) = (p.2 : ℂ) := rfl
  have h2 : (Knot.torusInclusion p).1 = p.1 := rfl
  rw [coe_torus]
  show (Knot.sphereTube (Knot.torusInclusion p) : EuclideanSpace ℝ (Fin 4)) = _
  unfold Knot.sphereTube
  simp only [tubeRadius_torusInclusion, h1, h2]

/-! ### The meridian -/

/-- Value. At time `t` the meridian of a tube `T` is at the point `T (1, e^{2πit})` of the
boundary torus. -/
theorem meridian_apply (T : KnotTube f) (t : I) :
    T.meridian t = T.torus (1, Circle.exp (2 * Real.pi * t)) :=
  rfl

/-- The real part of `e^{ix}` is `cos x`. -/
theorem coe_exp_re (x : ℝ) : ((Circle.exp x : Circle) : ℂ).re = Real.cos x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `e^{ix}` is `sin x`. -/
theorem coe_exp_im (x : ℝ) : ((Circle.exp x : Circle) : ℂ).im = Real.sin x := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- Value (the unknot). The meridian of the standard tube of the unknot is the circle
`t ↦ (√3 / 2, 0, cos (2πt) / 2, sin (2πt) / 2)`, which runs once, counterclockwise, around the
knot in the plane `x₁ = 0`. -/
theorem coe_meridian_unknotTube (t : I) :
    (((unknotTube.meridian t : ↥(Set.range unknot)ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.sqrt 3 / 2, 0, Real.cos (2 * Real.pi * t) / 2, Real.sin (2 * Real.pi * t) / 2] := by
  rw [meridian_apply, coe_torus_unknotTube]
  simp only [coe_exp_re, coe_exp_im, Circle.coe_one, Complex.one_re, Complex.one_im, mul_one,
    mul_zero]

/-- Property (a simple closed curve). The meridian of a tube meets itself only at its two ends. -/
theorem meridian_eq_iff (T : KnotTube f) (s t : I) :
    T.meridian s = T.meridian t ↔ s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  constructor
  · intro h
    have h1 := (Prod.mk.inj ((isEmbedding_torus T).injective h)).2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    have hpi := Real.pi_pos
    have h2 : (s : ℝ) = t + m := by
      have h3 : 2 * Real.pi * ((s : ℝ) - t - m) = 0 := by linear_combination hm
      have h4 := (mul_eq_zero.1 h3).resolve_left (by positivity)
      linarith
    have hs0 := s.2.1
    have hs1 := s.2.2
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hl : -2 < m := by
      have : (-2 : ℝ) < m := by linarith
      exact_mod_cast this
    have hr : m < 2 := by
      have : (m : ℝ) < 2 := by linarith
      exact_mod_cast this
    have hm3 : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases hm3 with rfl | rfl | rfl
    · right; left
      push_cast at h2
      exact ⟨Subtype.ext (show (s : ℝ) = 0 by linarith), Subtype.ext (show (t : ℝ) = 1 by linarith)⟩
    · left
      exact Subtype.ext (by simpa using h2)
    · right; right
      push_cast at h2
      exact ⟨Subtype.ext (show (s : ℝ) = 1 by linarith), Subtype.ext (show (t : ℝ) = 0 by linarith)⟩
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [T.meridian.source, T.meridian.target]
    · rw [T.meridian.source, T.meridian.target]

/-- Property (the meridian bounds a disc in the solid torus). The meridian of a tube is the
boundary circle of an embedded disc in the tube, the meridian disc `T ({1} × D²)`. -/
theorem exists_disc_meridian (T : KnotTube f) :
    ∃ D : C(closedBall (0 : ℂ) 1, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Function.Injective D ∧ Set.range D ⊆ Set.range T.toFun ∧
        ∀ t : I, D (Knot.torusInclusion (1, Circle.exp (2 * Real.pi * t))).2 = T.meridian t :=
  ⟨⟨fun w => T.toFun (1, w), T.isEmbedding.continuous.comp (by fun_prop)⟩,
    fun w w' h => (Prod.mk.inj (T.isEmbedding.injective h)).2,
    by rintro _ ⟨w, rfl⟩; exact ⟨_, rfl⟩, fun _ => rfl⟩

/-- Property (the same notion as `Knot.IsTube.meridian`). The class of the meridian of a tube in
the knot group is the meridian of `Knot.IsTube.meridian` at the point `(1, 1)` of the torus. -/
theorem fromPath_meridian (T : KnotTube f) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian) =
      (isTube T).meridian (1, 1) := by
  have e : T.meridian =
      (Knot.torusMeridianLoop (1, 1)).map (isTube T).boundaryTorus.continuous := by
    refine Path.ext (funext fun t => ?_)
    show T.torus (1, Circle.exp (2 * Real.pi * t)) = T.torus (1, 1 * Circle.exp (2 * Real.pi * t))
    rw [one_mul]
  rw [e]
  rfl

/-- Property (the meridian generates the first homology group). The class of the meridian of a
tube generates the abelianised fundamental group of the knot complement. -/
theorem zpowers_abelianization_meridian (T : KnotTube f) :
    Subgroup.zpowers (Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian))) = ⊤ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  rw [fromPath_meridian]
  exact (isTube T).zpowers_abelianization_meridian (1, 1)

/-- Property (the first homology group is infinite cyclic). The powers of the class of the
meridian in the abelianised fundamental group of the knot complement are distinct. -/
theorem abelianization_meridian_zpow_injective (T : KnotTube f) :
    Function.Injective fun n : ℤ => Abelianization.of
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian)) ^ n := by
  intro a b hab
  refine (isTube T).zpow_abelianization_meridian_injective (1, 1) (a₁ := a) (a₂ := b) ?_
  rw [← fromPath_meridian]
  exact hab

/-- Property. The meridian of a tube has infinite order in the knot group: no multiple of it is
null-homotopic in the complement of the knot. -/
theorem meridian_zpow_ne_one (T : KnotTube f) {n : ℤ} (hn : n ≠ 0) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian) ^ n ≠ 1 := by
  intro h1
  refine hn (abelianization_meridian_zpow_injective T ?_)
  show Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian)) ^ n =
    Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian)) ^ (0 : ℤ)
  rw [← map_zpow, h1, map_one, zpow_zero]

/-- Property (the meridian does not depend on the tube, up to its orientation). For two tubes of
the same knot, a path of the knot complement between their base points carries the homology class
of the meridian of the first to the class of the meridian of the second or to its inverse. -/
theorem abelianization_meridian_eq_or_eq_inv (T T' : KnotTube f)
    (γ : Path (T.torus (1, 1)) (T'.torus (1, 1))) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian))) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T'.meridian)) ∨
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian))) =
      (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T'.meridian)))⁻¹ := by
  have h1 : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr
      (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian))) ∈
      Subgroup.zpowers (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T'.meridian))) := by
    rw [zpowers_abelianization_meridian T']
    exact Subgroup.mem_top _
  have h2 : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr.symm
      (Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T'.meridian))) ∈
      Subgroup.zpowers (Abelianization.of
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian))) := by
    rw [zpowers_abelianization_meridian T]
    exact Subgroup.mem_top _
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 h1
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h2
  have h3 := congrArg
    (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).abelianizationCongr.symm hm
  rw [MulEquiv.symm_apply_apply, map_zpow, ← hn, ← zpow_mul] at h3
  have h4 : n * m = 1 := abelianization_meridian_zpow_injective T (by
    show Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian)) ^
        (n * m) =
      Abelianization.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian)) ^
        (1 : ℤ)
    rw [h3, zpow_one])
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h4 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · left
    rw [← hm, zpow_one]
  · right
    rw [← hm, zpow_neg, zpow_one]

/-! ### Curves on the torus -/

/-- The power map `z ↦ zⁿ` of the circle fixes `1`. -/
theorem zpowMap_one (n : ℤ) : Circle.zpowMap n 1 = 1 :=
  one_zpow n

/-- The loop `t ↦ (e^{2πit}, g (e^{2πit}))` of the torus `S¹ × S¹`, the graph of a map `g` of the
circle to itself with `g 1 = 1`. -/
noncomputable def graphLoop (g : C(Circle, Circle)) (hg : g 1 = 1) :
    Path ((1 : Circle), (1 : Circle)) (1, 1) where
  toFun t := (Circle.exp (2 * Real.pi * t), g (Circle.exp (2 * Real.pi * t)))
  continuous_toFun := by fun_prop
  source' := by simp [hg]
  target' := by simp [hg]

/-- The loop `t ↦ (1, e^{2πit})` of the torus `S¹ × S¹`, which runs once around its second
factor. -/
noncomputable def fibreLoop : Path ((1 : Circle), (1 : Circle)) (1, 1) where
  toFun t := (1, Circle.exp (2 * Real.pi * t))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Value. A parallel of a tube is the image of the graph of `g` under the boundary torus. -/
theorem parallel_eq_map_graphLoop (T : KnotTube f) (g : C(Circle, Circle)) (hg : g 1 = 1) :
    T.parallel g hg = (graphLoop g hg).map T.torus.continuous :=
  Path.ext (funext fun _ => rfl)

/-- Value. The meridian of a tube is the image of the second factor of the torus under the
boundary torus. -/
theorem meridian_eq_map_fibreLoop (T : KnotTube f) :
    T.meridian = fibreLoop.map T.torus.continuous :=
  Path.ext (funext fun _ => rfl)

/-- The class of a loop of the torus is `[l] ^ a * [m] ^ b`, for the graph `l` of the constant
map and the loop `m` around the second factor, where `a` is the winding number of its first
coordinate. -/
theorem exists_fromPath_eq (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) :
    ∃ a b : ℤ, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (graphLoop (Circle.zpowMap 0) (zpowMap_one 0))) ^ a *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk fibreLoop) ^ b ∧
      Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (γ.map continuous_fst))) = Multiplicative.ofAdd a := by
  obtain ⟨a, b, hab⟩ := FundamentalGroup.torus_exists_eq_zpow_mul_zpow 1 1
    (graphLoop (Circle.zpowMap 0) (zpowMap_one 0)) fibreLoop
    (fun t => Prod.ext (one_mul _).symm (zpow_zero _)) (fun t => Prod.ext rfl (one_mul _).symm)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
  refine ⟨a, b, hab, ?_⟩
  have h1 := congrArg (fun α => Circle.fundamentalGroupEquiv 1
    (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ ((1 : Circle), (1 : Circle)) α)) hab
  simp only [map_mul, map_zpow] at h1
  have hl1 : Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩
      ((1 : Circle), (1 : Circle)) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (graphLoop (Circle.zpowMap 0) (zpowMap_one 0))))) =
      Multiplicative.ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff
      ((graphLoop (Circle.zpowMap 0) (zpowMap_one 0)).map continuous_fst)
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun _ => rfl) 1).2 (by simp)
  have hm1 : Circle.fundamentalGroupEquiv 1 (FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩
      ((1 : Circle), (1 : Circle))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk fibreLoop))) =
      Multiplicative.ofAdd 0 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff (fibreLoop.map continuous_fst)
      ⟨fun _ => 0, by fun_prop⟩ (fun t => Circle.exp_zero) 0).2 (by simp)
  rw [hl1, hm1] at h1
  refine h1.trans ?_
  simp [← ofAdd_zsmul]

/-! ### Parallels -/

/-- Value. At time `t` the parallel of a tube `T` given by `g` is at the point `T (z, g z)` of
the boundary torus, `z = e^{2πit}`. -/
theorem parallel_apply (T : KnotTube f) (g : C(Circle, Circle)) (hg : g 1 = 1) (t : I) :
    T.parallel g hg t =
      T.torus (Circle.exp (2 * Real.pi * t), g (Circle.exp (2 * Real.pi * t))) :=
  rfl

/-- Value (the unknot). On the standard tube of the unknot, the parallel given by `g` is the
curve `t ↦ (√3 z / 2, g z / 2)`, `z = e^{2πit}`, in the coordinates `ℝ⁴ = ℂ × ℂ`: it runs once
along the unknot `t ↦ (z, 0)`, in its direction. -/
theorem coe_parallel_unknotTube (g : C(Circle, Circle)) (hg : g 1 = 1) (t : I) :
    (((unknotTube.parallel g hg t : ↥(Set.range unknot)ᶜ) :
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.sqrt 3 / 2 * Real.cos (2 * Real.pi * t), Real.sqrt 3 / 2 * Real.sin (2 * Real.pi * t),
        (g (Circle.exp (2 * Real.pi * t)) : ℂ).re / 2,
        (g (Circle.exp (2 * Real.pi * t)) : ℂ).im / 2] := by
  rw [parallel_apply, coe_torus_unknotTube]
  simp only [coe_exp_re, coe_exp_im]

/-- Property (a parallel runs alongside the knot). A parallel of a tube can be pushed onto the
knot inside the tube: the curves `t ↦ T (z, (1 - s) g z)`, `z = e^{2πit}`, lead from the parallel
(`s = 0`) to the knot `t ↦ f (e^{2πit})` (`s = 1`). -/
theorem exists_homotopy_parallel_knot (T : KnotTube f) (g : C(Circle, Circle)) (hg : g 1 = 1) :
    ∃ H : C(I × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ t, H (0, t) = T.parallel g hg t) ∧ (∀ t, H (1, t) = f (Circle.exp (2 * Real.pi * t))) ∧
        ∀ s t, H (s, t) ∈ Set.range T.toFun := by
  have hmem : ∀ p : I × I, (((1 - (p.1 : ℝ) : ℝ) : ℂ)) * (g (Circle.exp (2 * Real.pi * p.2)) : ℂ) ∈
      closedBall (0 : ℂ) 1 := by
    intro p
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [p.1.2.1, p.1.2.2]
  refine ⟨⟨fun p => T.toFun (Circle.exp (2 * Real.pi * p.2), ⟨_, hmem p⟩),
    T.isEmbedding.continuous.comp ((by fun_prop : Continuous fun p : I × I =>
      Circle.exp (2 * Real.pi * p.2)).prodMk (Continuous.subtype_mk (by fun_prop) _))⟩, ?_, ?_, ?_⟩
  · intro t
    show T.toFun (_, _) = T.toFun (Knot.torusInclusion (_, _))
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    simp [Knot.torusInclusion]
  · intro t
    rw [← T.toFun_zero]
    show T.toFun _ = T.toFun _
    congr 1
    refine Prod.ext rfl (Subtype.ext ?_)
    simp
  · intro s t
    exact ⟨_, rfl⟩

/-- Property. Every parallel of a tube is, in the knot group, the parallel `t ↦ T (e^{2πit}, 1)`
times a power of the meridian. -/
theorem exists_fromPath_parallel_eq (T : KnotTube f) (g : C(Circle, Circle)) (hg : g 1 = 1) :
    ∃ n : ℤ, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallel g hg)) =
      FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap 0) (zpowMap_one 0))) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian) ^ n := by
  obtain ⟨a, n, hab, ha⟩ := exists_fromPath_eq (graphLoop g hg)
  have ha1 : Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((graphLoop g hg).map continuous_fst))) =
      Multiplicative.ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff ((graphLoop g hg).map continuous_fst)
      ⟨fun t => 2 * Real.pi * t, by fun_prop⟩ (fun _ => rfl) 1).2 (by simp)
  have h1 : a = 1 := (Multiplicative.ofAdd.injective (ha.symm.trans ha1))
  rw [h1, zpow_one] at hab
  refine ⟨n, ?_⟩
  have h2 := congrArg (FundamentalGroup.map T.torus (1, 1)) hab
  rw [map_mul, map_zpow] at h2
  exact h2

/-- Property (uniqueness of the meridian). A loop of the boundary torus that is null-homotopic in
the solid torus is, in the knot group, a power of the meridian. -/
theorem exists_fromPath_eq_meridian_zpow (T : KnotTube f)
    (γ : Path ((1 : Circle), (1 : Circle)) (1, 1))
    (hγ : (γ.map Knot.torusInclusion.continuous).Homotopic (Path.refl _)) :
    ∃ n : ℤ, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.map T.torus.continuous)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian) ^ n := by
  obtain ⟨a, n, hab, ha⟩ := exists_fromPath_eq γ
  have h0 : (γ.map continuous_fst).Homotopic (Path.refl 1) :=
    hγ.map ⟨Prod.fst, continuous_fst⟩
  have ha0 : Circle.fundamentalGroupEquiv 1 (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map continuous_fst))) = Multiplicative.ofAdd 0 := by
    rw [Path.Homotopic.Quotient.eq.2 h0]
    exact map_one _
  have h1 : a = 0 := (Multiplicative.ofAdd.injective (ha.symm.trans ha0))
  rw [h1, zpow_zero, one_mul] at hab
  refine ⟨n, ?_⟩
  have h2 := congrArg (FundamentalGroup.map T.torus (1, 1)) hab
  rw [map_zpow] at h2
  rw [meridian_eq_map_fibreLoop]
  exact h2

/-- Property (the meridian is not null-homotopic on the torus). A loop of the torus `S¹ × S¹`
which the boundary torus of a tube carries to the meridian is not null-homotopic. -/
theorem not_homotopic_refl_of_torus_eq_meridian (T : KnotTube f)
    (γ : Path ((1 : Circle), (1 : Circle)) (1, 1)) (hγ : ∀ t, T.torus (γ t) = T.meridian t) :
    ¬ γ.Homotopic (Path.refl (1, 1)) := by
  intro h
  have h1 : T.meridian = γ.map T.torus.continuous :=
    Path.ext (funext fun t => (hγ t).symm)
  have h2 := meridian_zpow_ne_one T (n := 1) one_ne_zero
  rw [zpow_one, h1] at h2
  apply h2
  have h3 : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 :=
    congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h)
  have h4 := congrArg (FundamentalGroup.map T.torus (1, 1)) h3
  rw [map_one] at h4
  exact h4

/-- Property. The parallel `t ↦ T (z, zⁿ)`, `z = e^{2πit}`, which winds `n` times around the
knot, has the class of the parallel `t ↦ T (z, 1)` times the `n`-th power of the meridian. -/
theorem fromPath_parallel_zpowMap (T : KnotTube f) (n : ℤ) :
    FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap n) (zpowMap_one n))) =
      FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap 0) (zpowMap_one 0))) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian) ^ n := by
  have key := FundamentalGroup.torus_eq_zpow_mul_zpow (f := T.torus) T.torus.continuous 1 1 1 n
    (T.parallel (Circle.zpowMap 0) (zpowMap_one 0)) T.meridian
    (T.parallel (Circle.zpowMap n) (zpowMap_one n))
    (fun t => by
      show T.torus (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * t) ^ (0 : ℤ)) =
        T.torus (1 * Circle.exp (2 * Real.pi * t), 1)
      rw [one_mul, zpow_zero])
    (fun t => by
      show T.torus (1, Circle.exp (2 * Real.pi * t)) =
        T.torus (1, 1 * Circle.exp (2 * Real.pi * t))
      rw [one_mul])
    (fun t => by
      show T.torus (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * t) ^ n) =
        T.torus (1 * Circle.exp (2 * Real.pi * (((1 : ℤ) : ℝ) * t)),
          1 * Circle.exp (2 * Real.pi * ((n : ℝ) * t)))
      have e : Circle.exp (2 * Real.pi * ((n : ℝ) * t)) = Circle.exp (2 * Real.pi * t) ^ n := by
        rw [← Circle.exp_intCast_mul]
        congr 1
        ring
      rw [one_mul, one_mul, e, Int.cast_one, one_mul])
  rw [zpow_one] at key
  exact key

/-- Property. The meridian and every parallel of a tube commute in the knot group: they lie on a
torus. -/
theorem commute_meridian_parallel (T : KnotTube f) (g : C(Circle, Circle)) (hg : g 1 = 1) :
    Commute (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk T.meridian))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallel g hg))) := by
  obtain ⟨n, hn⟩ := exists_fromPath_parallel_eq T g hg
  rw [hn]
  refine Commute.mul_right (Commute.symm ?_) (Commute.zpow_right (Commute.refl _) _)
  exact FundamentalGroup.torus_commute (f := T.torus) T.torus.continuous 1 1
    (T.parallel (Circle.zpowMap 0) (zpowMap_one 0)) T.meridian
    (fun t => by
      show T.torus (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * t) ^ (0 : ℤ)) =
        T.torus (1 * Circle.exp (2 * Real.pi * t), 1)
      rw [one_mul, zpow_zero])
    (fun t => by
      show T.torus (1, Circle.exp (2 * Real.pi * t)) =
        T.torus (1, 1 * Circle.exp (2 * Real.pi * t))
      rw [one_mul])

/-- Property (the same notion as `Knot.IsTube.parallel`). The class of the parallel
`t ↦ T (e^{2πit}, 1)` of a tube in the knot group is the parallel of `Knot.IsTube.parallel` at
the point `(1, 1)` of the torus. -/
theorem fromPath_parallel_zero (T : KnotTube f) :
    FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap 0) (zpowMap_one 0))) =
      (isTube T).parallel (1, 1) := by
  have e : T.parallel (Circle.zpowMap 0) (zpowMap_one 0) =
      (Knot.torusParallelLoop (1, 1)).map (isTube T).boundaryTorus.continuous := by
    refine Path.ext (funext fun t => ?_)
    show T.torus (Circle.exp (2 * Real.pi * t), Circle.exp (2 * Real.pi * t) ^ (0 : ℤ)) =
      T.torus (1 * Circle.exp (2 * Real.pi * t), 1)
    rw [one_mul, zpow_zero]
  rw [e]
  rfl

/-! ### Longitudes -/

/-- The parallel `t ↦ T (z, zⁿ)` of a tube is a longitude exactly when the product of the
parallel and the `n`-th power of the meridian of `Knot.IsTube` is trivial in the abelianised
knot group. -/
theorem isLongitude_zpowMap_iff (T : KnotTube f) (n : ℤ) :
    T.IsLongitude (Circle.zpowMap n) (zpowMap_one n) ↔
      Abelianization.of ((isTube T).parallel (1, 1) * (isTube T).meridian (1, 1) ^ n) = 1 := by
  unfold KnotTube.IsLongitude
  rw [fromPath_parallel_zpowMap, fromPath_parallel_zero, fromPath_meridian]
  exact Iff.rfl

/-- Property (existence and uniqueness of the longitude). Exactly one of the parallels
`t ↦ T (z, zⁿ)`, `z = e^{2πit}`, of a tube is a longitude. -/
theorem existsUnique_isLongitude_zpowMap (T : KnotTube f) :
    ∃! n : ℤ, T.IsLongitude (Circle.zpowMap n) (zpowMap_one n) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨n, hn⟩ := (isTube T).exists_abelianization_parallel_mul_meridian_zpow (1, 1)
  refine ⟨n, (isLongitude_zpowMap_iff T n).2 hn, fun m hm => ?_⟩
  have hm' := (isLongitude_zpowMap_iff T m).1 hm
  rw [map_mul, map_zpow] at hn hm'
  exact (isTube T).zpow_abelianization_meridian_injective (1, 1)
    (mul_left_cancel (hm'.trans hn.symm))

/-- Property (the longitude is unique up to homotopy). Any two longitudes of a tube have the same
class in the knot group. -/
theorem fromPath_parallel_eq_of_isLongitude (T : KnotTube f) (g g' : C(Circle, Circle))
    (hg : g 1 = 1) (hg' : g' 1 = 1) (h : T.IsLongitude g hg) (h' : T.IsLongitude g' hg') :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallel g hg)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.parallel g' hg')) := by
  obtain ⟨m, hm⟩ := exists_fromPath_parallel_eq T g hg
  obtain ⟨m', hm'⟩ := exists_fromPath_parallel_eq T g' hg'
  have h1 : Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.parallel g hg))) = 1 := h
  have h1' : Abelianization.of (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.parallel g' hg'))) = 1 := h'
  rw [hm, map_mul, map_zpow] at h1
  rw [hm', map_mul, map_zpow] at h1'
  have h2 : m = m' := abelianization_meridian_zpow_injective T (mul_left_cancel (h1.trans h1'.symm))
  rw [hm, hm', h2]

/-- Property (the same notion as `Knot.IsTube.longitude`). The parallel `t ↦ T (z, zⁿ)` of a
tube is a longitude exactly when its class in the knot group is the longitude of
`Knot.IsTube.longitude` at the point `(1, 1)` of the torus. -/
theorem isLongitude_zpowMap_iff_longitude_eq (T : KnotTube f) (n : ℤ) :
    T.IsLongitude (Circle.zpowMap n) (zpowMap_one n) ↔
      (isTube T).longitude (1, 1) = FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap n) (zpowMap_one n))) := by
  obtain ⟨m, hm, hu⟩ := existsUnique_isLongitude_zpowMap T
  have hex : ∃! k : ℤ,
      Abelianization.of ((isTube T).parallel (1, 1) * (isTube T).meridian (1, 1) ^ k) = 1 :=
    ⟨m, (isLongitude_zpowMap_iff T m).1 hm,
      fun k hk => hu k ((isLongitude_zpowMap_iff T k).2 hk)⟩
  have hc : Classical.choose hex.exists = m :=
    hu _ ((isLongitude_zpowMap_iff T _).2 (Classical.choose_spec hex.exists))
  have hl : (isTube T).longitude (1, 1) = FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap m) (zpowMap_one m))) := by
    unfold Knot.IsTube.longitude
    rw [dif_pos hex, hc, fromPath_parallel_zpowMap, fromPath_parallel_zero, fromPath_meridian]
    rfl
  constructor
  · intro h
    rw [hl, hu n h]
  · intro h
    have h2 : Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (T.parallel (Circle.zpowMap n) (zpowMap_one n)))) = 1 := by
      rw [← h, hl]
      exact hm
    exact h2

/-- The image of the unknot is the great circle `x₂ = x₃ = 0`. -/
theorem range_unknot : Set.range unknot = Sphere3.greatCircle := by
  rw [← image_core unknotTube]
  exact Knot.image_sphereTube_core

/-- A loop in the complement of the great circle that stays on the circle `w = 1` of the boundary
torus of the standard tube is null-homotopic. -/
theorem fromPath_eq_one_of_forall_sphereTube {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : K = Sphere3.greatCircle) {x : ↥Kᶜ} (γ : Path x x)
    (hγ : ∀ t : I, ∃ z : Circle, ((γ t : ↥Kᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.sphereTube (Knot.torusInclusion (z, 1))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = 1 := by
  subst hK
  apply (Sphere3.fundamentalGroupGreatCircleCompl x).injective
  rw [map_one]
  have key : Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map Sphere3.toCircle.continuous))) =
      Multiplicative.ofAdd 0 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff (γ.map Sphere3.toCircle.continuous)
      ⟨fun _ => 0, continuous_const⟩ (fun t => by
        obtain ⟨z, hz⟩ := hγ t
        show Circle.exp 0 = Sphere3.toCircle (γ t)
        rw [Knot.toCircle_eq_of_coe_eq_sphereTube (γ t) z 1 hz, Circle.exp_zero]) 0).2 (by simp)
  exact key

/-- Value (the unknot). The parallel `t ↦ (√3 e^{2πit} / 2, 1 / 2)` of the standard tube of the
unknot is null-homotopic in the complement of the unknot. -/
theorem fromPath_parallel_unknotTube :
    FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (unknotTube.parallel (Circle.zpowMap 0) (zpowMap_one 0))) = 1 :=
  fromPath_eq_one_of_forall_sphereTube range_unknot _ fun t =>
    ⟨Circle.exp (2 * Real.pi * t), by
      show Knot.sphereTube (Knot.torusInclusion (Circle.exp (2 * Real.pi * t),
        Circle.exp (2 * Real.pi * t) ^ (0 : ℤ))) = _
      rw [zpow_zero]⟩

/-- Example (the unknot). On the standard tube of the unknot, the parallel `t ↦ T (z, zⁿ)` is a
longitude exactly for `n = 0`: the longitude of the unknot is the curve
`t ↦ (√3 e^{2πit} / 2, 1 / 2)`, and the parallels that wind around the knot are not longitudes. -/
theorem isLongitude_unknotTube_iff (n : ℤ) :
    unknotTube.IsLongitude (Circle.zpowMap n) (zpowMap_one n) ↔ n = 0 := by
  have h0 : unknotTube.IsLongitude (Circle.zpowMap 0) (zpowMap_one 0) := by
    unfold KnotTube.IsLongitude
    rw [fromPath_parallel_unknotTube, map_one]
  constructor
  · intro h
    exact (existsUnique_isLongitude_zpowMap unknotTube).unique h h0
  · rintro rfl
    exact h0

/-- The image of the trefoil is the torus knot `T(2, 3)`. -/
theorem range_trefoil (k : ℤ) :
    Set.range (trefoil k) = (Knot.torusKnot 2 3 (by decide)).carrier := by
  rw [← image_core (trefoilTube k)]
  exact Knot.TorusKnotTube.image_solidTorus_core 2 3 _ k

/-- Example (the trefoil). On the solid torus around the right-handed trefoil that is twisted `k`
times with respect to the Clifford torus, the parallel `t ↦ T (z, zⁿ)` is a longitude exactly
for `n = -(6 + k)`: the parallel on the Clifford torus (`k = 0`) links the trefoil `2 · 3` times. -/
theorem isLongitude_trefoilTube_iff (k n : ℤ) :
    (trefoilTube k).IsLongitude (Circle.zpowMap n) (zpowMap_one n) ↔ n = -(6 + k) := by
  have key := Knot.TorusKnotTube.abelianization_parallel_mul_meridian_zpow_eq_one_iff
    (range_trefoil k) (trefoilTube k).meridian
    ((trefoilTube k).parallel (Circle.zpowMap 0) (zpowMap_one 0))
    (fun s => by
      show (trefoilTube k).toFun (Knot.torusInclusion (1, Circle.exp (2 * Real.pi * s)))
        = Knot.TorusKnotTube.solidTorus 2 3 _ k
          (1, Knot.TorusKnotTube.discInclusion (1 * Circle.exp (2 * Real.pi * s)))
      rw [one_mul]
      rfl)
    (fun s => by
      show (trefoilTube k).toFun (Knot.torusInclusion (Circle.exp (2 * Real.pi * s),
          Circle.exp (2 * Real.pi * s) ^ (0 : ℤ)))
        = Knot.TorusKnotTube.solidTorus 2 3 _ k
          (1 * Circle.exp (2 * Real.pi * s), Knot.TorusKnotTube.discInclusion 1)
      rw [one_mul, zpow_zero]
      rfl) n
  unfold KnotTube.IsLongitude
  rw [fromPath_parallel_zpowMap]
  exact key.trans (by constructor <;> intro h <;> omega)

/-- Example (a longitude that is not null-homotopic). On the solid torus around the trefoil that
is twisted `-6` times, the parallel `t ↦ T (e^{2πit}, 1)` is a longitude, and it is not
null-homotopic in the complement of the trefoil: a longitude is null-homologous, and need not
bound a disc. -/
theorem fromPath_parallel_trefoilTube_ne_one :
    (trefoilTube (-6)).IsLongitude (Circle.zpowMap 0) (zpowMap_one 0) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((trefoilTube (-6)).parallel (Circle.zpowMap 0) (zpowMap_one 0))) ≠ 1 := by
  refine ⟨(isLongitude_trefoilTube_iff (-6) 0).2 (by norm_num), ?_⟩
  exact Knot.TorusKnotTube.parallel_two_three_ne_one (range_trefoil (-6)) _ fun s => by
    show (trefoilTube (-6)).toFun (Knot.torusInclusion (Circle.exp (2 * Real.pi * s),
        Circle.exp (2 * Real.pi * s) ^ (0 : ℤ)))
      = Knot.TorusKnotTube.solidTorus 2 3 _ (-6)
        (1 * Circle.exp (2 * Real.pi * s), Knot.TorusKnotTube.discInclusion 1)
    rw [one_mul, zpow_zero]
    rfl

/-! ### The figure-eight knot -/

/-- The figure-eight knot: the closed 3-braid
`t ↦ ((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t)` of Euclidean 3-space, scaled by `1 / 4`
and lifted to the upper hemisphere of the 3-sphere. -/
noncomputable def figureEight (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Knot.FigureEightSolidTorus.tubePoint (z, 0)

/-- A power of `e^{it}` is `e^{int}`. -/
theorem coe_exp_pow (t : ℝ) (n : ℕ) :
    ((Circle.exp t : Circle) : ℂ) ^ n = ((Circle.exp (n * t) : Circle) : ℂ) := by
  rw [← Circle.coe_pow, ← Circle.exp_nsmul, nsmul_eq_mul]

/-- Value. The point `e^{it}` of the circle goes to the point of the upper hemisphere with the
first three coordinates `((2 + cos 2t) cos 3t, (2 + cos 2t) sin 3t, sin 4t) / 4`. -/
theorem coe_figureEight (t : ℝ) :
    (figureEight (Circle.exp t)).1 0 = (2 + Real.cos (2 * t)) * Real.cos (3 * t) / 4 ∧
      (figureEight (Circle.exp t)).1 1 = (2 + Real.cos (2 * t)) * Real.sin (3 * t) / 4 ∧
      (figureEight (Circle.exp t)).1 2 = Real.sin (4 * t) / 4 ∧
      0 ≤ (figureEight (Circle.exp t)).1 3 := by
  have h0 : ((0 : closedBall (0 : ℂ) 1) : ℂ) = 0 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (Knot.FigureEightSolidTorus.horizontal (Circle.exp t, 0)).re / 4 = _
    unfold Knot.FigureEightSolidTorus.horizontal Knot.FigureEightSolidTorus.radial
    simp only [h0, coe_exp_pow, Complex.re_ofReal_mul, coe_exp_re, Complex.zero_re]
    push_cast
    ring
  · show (Knot.FigureEightSolidTorus.horizontal (Circle.exp t, 0)).im / 4 = _
    unfold Knot.FigureEightSolidTorus.horizontal Knot.FigureEightSolidTorus.radial
    simp only [h0, coe_exp_pow, Complex.im_ofReal_mul, coe_exp_re, coe_exp_im, Complex.zero_re]
    push_cast
    ring
  · show Knot.FigureEightSolidTorus.height (Circle.exp t, 0) / 4 = _
    unfold Knot.FigureEightSolidTorus.height
    simp only [h0, coe_exp_pow, coe_exp_im, Complex.zero_im]
    push_cast
    ring
  · exact Real.sqrt_nonneg _

/-- Example (the figure-eight knot, the example of the source). The thickening of the figure-eight
knot by `1 / 4` in the radial and in the vertical direction is a tube of the figure-eight knot. -/
noncomputable def figureEightTube : KnotTube figureEight where
  toFun := Knot.FigureEightSolidTorus.tubePoint
  isEmbedding := (Knot.FigureEightSolidTorus.continuous_tubePoint.isClosedEmbedding
    Knot.FigureEightSolidTorus.tubePoint_injective).isEmbedding
  toFun_zero _ := rfl

/-- Example (the meridian and the longitude of the figure-eight knot). The meridian of the tube
of the figure-eight knot generates the abelianised knot group and has infinite order in the knot
group, and exactly one of the parallels `t ↦ T (z, zⁿ)` of the tube is a longitude. -/
theorem figureEightTube_meridian_longitude :
    Subgroup.zpowers (Abelianization.of (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk figureEightTube.meridian))) = ⊤ ∧
      (∀ n : ℤ, n ≠ 0 → FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk figureEightTube.meridian) ^ n ≠ 1) ∧
      ∃! n : ℤ, figureEightTube.IsLongitude (Circle.zpowMap n) (zpowMap_one n) :=
  ⟨zpowers_abelianization_meridian _, fun _ hn => meridian_zpow_ne_one _ hn,
    existsUnique_isLongitude_zpowMap _⟩

end KnotTube.TubeSanity
