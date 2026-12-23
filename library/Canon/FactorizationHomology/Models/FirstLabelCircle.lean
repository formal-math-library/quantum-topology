import Canon.FactorizationHomology.Models.FirstLabelChiral
import Canon.Lemmas.FactorizationHomology.FramedCircle
import Canon.Lemmas.FactorizationHomology.FramedManifoldEmbedding
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimitUnique
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The circle with coefficients in the monoid of first labels

On the circle an interval can be moved once around, so of two labelled intervals each is the
first one in some arc: the value at the circle is the quotient of the monoid `Option Bool` by
`a * b = b * a`, which has two elements, while the value at the interval is the monoid, with
three elements.

## Main definitions and results

* `FactorizationHomology.fullArc θ`: the circle without the point opposite to the angle `θ`.
* `FactorizationHomology.FirstLabel.circleValueEquiv`: the value at the circle.
* `FactorizationHomology.FirstLabel.cubeValueEquiv`: the value at the interval.
* `FactorizationHomology.isChiralHomology_iff_of_isChiralHomology`: in sets the objects that
  are the homology are those in bijection with one of them.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Topology
  InfinityCat
open scoped unitInterval ContDiff

noncomputable section

namespace FactorizationHomology

/-- A point of the framed circle as a complex number. -/
def circleToComplex (z : FramedManifold.circle.support) : ℂ :=
  ⟨(z : Inf 1).1 0, (z : Inf 1).2 0⟩

theorem continuous_circleToComplex : Continuous circleToComplex := by
  have h : circleToComplex = fun z : FramedManifold.circle.support =>
      Complex.equivRealProdCLM.symm ((z : Inf 1).1 0, (z : Inf 1).2 0) := by
    funext z
    apply Complex.ext <;> simp [circleToComplex]
  rw [h]
  fun_prop

/-- The point of the framed circle with the angle `a`. -/
def circlePoint (a : ℝ) : FramedManifold.circle.support :=
  ⟨toInf 1 1 (planePoint (Real.cos a) (Real.sin a)), by
    rw [support_circle]
    exact ⟨_, Real.cos_sq_add_sin_sq _, rfl⟩⟩

theorem continuous_circlePoint : Continuous circlePoint := by
  refine Continuous.subtype_mk ((continuous_toInf 1 1).comp ?_) _
  unfold planePoint
  fun_prop

theorem circleToComplex_circlePoint (a : ℝ) :
    circleToComplex (circlePoint a) = Complex.exp (a * Complex.I) := by
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, circleToComplex, circlePoint,
      toInf, planePoint, HigherBord.extendZero]

theorem exists_eq_circlePoint (z : FramedManifold.circle.support) (θ : ℝ) :
    z = circlePoint (θ + Complex.arg (circleToComplex z * Complex.exp (-θ * Complex.I))) := by
  have hz : z.1 ∈ toInf 1 1 '' planeCircle := support_circle ▸ z.2
  obtain ⟨q, hq, hqz⟩ := hz
  have hz' : circleToComplex z = ⟨q.1 0, q.2 0⟩ := by
    apply Complex.ext <;> simp [circleToComplex, ← hqz, toInf, HigherBord.extendZero]
  have hn : ‖circleToComplex z * Complex.exp (-θ * Complex.I)‖ = 1 := by
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, hz',
      Complex.norm_def, Complex.normSq_mk]
    rw [show q.1 0 * q.1 0 + q.2 0 * q.2 0 = 1 by
      rw [← pow_two, ← pow_two]; exact hq, Real.sqrt_one]
  have hval : circleToComplex z = circleToComplex
      (circlePoint (θ + Complex.arg (circleToComplex z * Complex.exp (-θ * Complex.I)))) := by
    have h := Complex.norm_mul_exp_arg_mul_I (circleToComplex z * Complex.exp (-θ * Complex.I))
    rw [hn, Complex.ofReal_one, one_mul] at h
    rw [circleToComplex_circlePoint, Complex.ofReal_add, add_mul, Complex.exp_add, h]
    rw [mul_comm, mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  refine Subtype.ext ?_
  rw [← hqz]
  refine congrArg (toInf 1 1) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
    obtain rfl : i = 0 := Subsingleton.elim _ _
  · have := congrArg Complex.re (hz'.symm.trans (hval.trans (circleToComplex_circlePoint _)))
    rw [Complex.exp_ofReal_mul_I_re] at this
    exact this
  · have := congrArg Complex.im (hz'.symm.trans (hval.trans (circleToComplex_circlePoint _)))
    rw [Complex.exp_ofReal_mul_I_im] at this
    exact this

/-- The arc of all angles but `θ + π`: the point `y` goes to the angle `θ + π y`. -/
def fullArcMap (θ : ℝ) : C(Fin 1 × Cube 1, FramedManifold.circle.support) :=
  ⟨fun p => circlePoint (θ + Real.pi * p.2.1 0), continuous_circlePoint.comp
    (continuous_const.add (continuous_const.mul
      ((continuous_apply 0).comp (continuous_subtype_val.comp continuous_snd))))⟩

theorem mul_exp_neg_fullArcMap (θ : ℝ) (p : Fin 1 × Cube 1) :
    circleToComplex (fullArcMap θ p) * Complex.exp (-θ * Complex.I) =
      Complex.exp ((Real.pi * p.2.1 0 : ℝ) * Complex.I) := by
  rw [fullArcMap, ContinuousMap.coe_mk, circleToComplex_circlePoint, ← Complex.exp_add]
  push_cast
  ring_nf

theorem arg_exp_pi_mul {y : ℝ} (hy : |y| < 1) :
    Complex.arg (Complex.exp ((Real.pi * y : ℝ) * Complex.I)) = Real.pi * y := by
  have h := abs_lt.1 hy
  rw [Complex.arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> nlinarith [Real.pi_pos]

/-- The range of the arc: the points whose angle is not `θ + π`. -/
theorem range_fullArcMap (θ : ℝ) : Set.range (fullArcMap θ) =
    {z | circleToComplex z * Complex.exp (-θ * Complex.I) ∈ Complex.slitPlane} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    rw [Set.mem_ofPred_eq, Complex.mem_slitPlane_iff_arg, mul_exp_neg_fullArcMap,
      arg_exp_pi_mul (p.2.2 0)]
    refine ⟨fun h => ?_, Complex.exp_ne_zero _⟩
    have := abs_lt.1 (p.2.2 0)
    nlinarith [Real.pi_pos]
  · intro hz
    obtain ⟨hne, -⟩ := Complex.mem_slitPlane_iff_arg.1 hz
    have h1 := Complex.neg_pi_lt_arg (circleToComplex z * Complex.exp (-θ * Complex.I))
    have h2 := lt_of_le_of_ne
      (Complex.arg_le_pi (circleToComplex z * Complex.exp (-θ * Complex.I))) hne
    refine ⟨(0, ⟨fun _ => Complex.arg (circleToComplex z * Complex.exp (-θ * Complex.I)) /
      Real.pi, fun _ => ?_⟩), ?_⟩
    · rw [abs_lt, lt_div_iff₀ Real.pi_pos, div_lt_one Real.pi_pos]
      exact ⟨by linarith, h2⟩
    · refine Eq.trans ?_ (exists_eq_circlePoint z θ).symm
      change circlePoint (θ + Real.pi * (_ / Real.pi)) = _
      rw [mul_div_cancel₀ _ Real.pi_ne_zero]

theorem isOpenEmbedding_fullArcMap (θ : ℝ) : IsOpenEmbedding (fullArcMap θ) := by
  let V : Set FramedManifold.circle.support :=
    {z | circleToComplex z * Complex.exp (-θ * Complex.I) ∈ Complex.slitPlane}
  have hV : IsOpen V :=
    Complex.isOpen_slitPlane.preimage (continuous_circleToComplex.mul continuous_const)
  have hmem : ∀ p, fullArcMap θ p ∈ V := fun p => (range_fullArcMap θ).le ⟨p, rfl⟩
  let inv : V → Fin 1 × Cube 1 := fun z => (0,
    ⟨fun _ => Complex.arg (circleToComplex z.1 * Complex.exp (-θ * Complex.I)) / Real.pi,
      fun _ => by
        obtain ⟨⟨c, y⟩, hy⟩ := (range_fullArcMap θ).ge z.2
        rw [← hy, mul_exp_neg_fullArcMap, arg_exp_pi_mul (y.2 0),
          mul_div_cancel_left₀ _ Real.pi_ne_zero]
        exact y.2 0⟩)
  have hleft : ∀ p, inv ⟨fullArcMap θ p, hmem p⟩ = p := fun p =>
    Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      change _ / Real.pi = _
      rw [mul_exp_neg_fullArcMap, arg_exp_pi_mul (p.2.2 0),
        mul_div_cancel_left₀ _ Real.pi_ne_zero]))
  let e : Fin 1 × Cube 1 ≃ₜ V :=
    { toFun := fun p => ⟨fullArcMap θ p, hmem p⟩
      invFun := inv
      left_inv := hleft
      right_inv := fun z => Subtype.ext (by
        obtain ⟨p, hp⟩ := (range_fullArcMap θ).ge z.2
        obtain rfl : z = ⟨fullArcMap θ p, hmem p⟩ := Subtype.ext hp.symm
        exact congrArg (fullArcMap θ) (hleft p))
      continuous_toFun := (fullArcMap θ).continuous.subtype_mk _
      continuous_invFun := continuous_const.prodMk (Continuous.subtype_mk (continuous_pi fun _ =>
        (continuous_iff_continuousAt.2 fun z : V =>
          ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg z.2)
            ((continuous_circleToComplex.comp continuous_subtype_val).mul
              continuous_const).continuousAt).div_const _) _) }
  exact hV.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

/-- The matrix `π ^ t` in dimension one. -/
def piPower (t : ℝ) : GLn 1 where
  val := RectMap.diagCLM fun _ => Real.pi ^ t
  inv := RectMap.diagCLM fun _ => Real.pi ^ (-t)
  val_inv := by
    rw [RectMap.diagCLM_mul]
    refine RectMap.diagCLM_eq_one fun i => ?_
    simp [← Real.rpow_add Real.pi_pos]
  inv_val := by
    rw [RectMap.diagCLM_mul]
    refine RectMap.diagCLM_eq_one fun i => ?_
    simp [← Real.rpow_add Real.pi_pos]

theorem continuous_piPower : Continuous piPower := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact RectMap.continuous_diagCLM.comp (continuous_pi fun _ =>
      continuous_const.rpow continuous_id fun _ => Or.inl Real.pi_ne_zero)
  · exact RectMap.continuous_diagCLM.comp (continuous_pi fun _ =>
      continuous_const.rpow continuous_neg fun _ => Or.inl Real.pi_ne_zero)

theorem isFramedEmbedding_fullArcMap (θ : ℝ) :
    IsFramedEmbedding FramedManifold.circle (fullArcMap θ)
      ⟨fun q => piPower q.2, continuous_piPower.comp (continuous_subtype_val.comp continuous_snd)⟩ := by
  refine ⟨isOpenEmbedding_fullArcMap θ, fun p => Units.ext ?_, fun c =>
    ⟨1, fun y => circleArcChart fun _ => θ + Real.pi * y 0, ?_, fun y => ⟨?_, fun v => ?_⟩⟩⟩
  · change RectMap.diagCLM (fun _ : Fin 1 => Real.pi ^ ((0 : I) : ℝ)) = 1
    exact RectMap.diagCLM_eq_one fun i => by simp
  · exact (contDiff_circleArcChart.comp (by fun_prop)).contDiffOn
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    rfl
  · let A : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) := Real.pi • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)
    have hd : HasFDerivAt (fun y : Fin 1 → ℝ => fun _ : Fin 1 => θ + Real.pi * y 0) A y.1 := by
      have h := (A.hasFDerivAt (x := y.1)).const_add fun _ : Fin 1 => θ
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => funext fun i => ?_)
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [A]
    have hF : DifferentiableAt ℝ circleArcChart (fun _ => θ + Real.pi * y.1 0) :=
      (contDiff_circleArcChart.differentiable (by simp)).differentiableAt
    have hcomp := hF.hasFDerivAt.comp y.1 hd
    rw [show fderiv ℝ (fun y : Fin 1 → ℝ => circleArcChart fun _ => θ + Real.pi * y 0) y.1 = _
      from hcomp.fderiv, ContinuousLinearMap.comp_apply, fderiv_circleArcChart]
    have hv : (piPower 1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) v = A v := by
      funext i
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [piPower, A]
    change (_, _, (piPower 1 : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) v) ∈ _
    rw [hv]
    exact mem_graph_circle (Real.cos_sq_add_sin_sq _) (A v)

/-- The circle without the point opposite to the angle `θ`, as a framed embedding of the
interval. -/
def fullArc (θ : ℝ) : Emb1 (Sum.inl 1 : Piece 1) (Sum.inr FramedManifold.circle) :=
  ⟨(fullArcMap θ, ⟨fun q => piPower q.2,
    continuous_piPower.comp (continuous_subtype_val.comp continuous_snd)⟩),
      isEmb1_inl_inr_iff.2 (isFramedEmbedding_fullArcMap θ)⟩

theorem continuous_fullArc : Continuous fullArc :=
  Emb1.continuous_iff.2 ⟨continuous_circlePoint.comp (continuous_fst.add (continuous_const.mul
      ((continuous_apply 0).comp
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))))),
    continuous_piPower.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))⟩

theorem joined_fullArc (θ θ' : ℝ) : Joined (fullArc θ) (fullArc θ') :=
  (PathConnectedSpace.joined θ θ').map continuous_fullArc

/-- Finitely many points of the circle lie in one full arc. -/
theorem exists_subset_range_fullArc {ι : Type*} [Finite ι]
    (z : ι → FramedManifold.circle.support) : ∃ θ, ∀ i, z i ∈ Set.range (fullArc θ).map := by
  obtain ⟨θ, hθ, hS⟩ := (Set.Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    ((Set.finite_range fun i => Real.arcsin (-(circleToComplex (z i)).im)).toFinset)
  refine ⟨θ, fun i => (range_fullArcMap θ).ge ?_⟩
  by_contra hne
  have h := exists_eq_circlePoint (z i) θ
  have harg : Complex.arg (circleToComplex (z i) * Complex.exp (-θ * Complex.I)) = Real.pi := by
    by_contra h'
    refine hne (Complex.mem_slitPlane_iff_arg.2 ⟨h', mul_ne_zero ?_ (Complex.exp_ne_zero _)⟩)
    rw [h, circleToComplex_circlePoint]
    exact Complex.exp_ne_zero _
  rw [harg] at h
  refine hS ((Set.Finite.mem_toFinset _).2 ⟨i, ?_⟩)
  have him : (circleToComplex (z i)).im = -Real.sin θ := by
    rw [h, circleToComplex_circlePoint, Complex.exp_ofReal_mul_I_im, Real.sin_add_pi]
  change Real.arcsin _ = θ
  rw [him, neg_neg]
  exact Real.arcsin_sin (by linarith [hθ.1, Real.pi_pos]) (by linarith [hθ.2, Real.two_le_pi])

/-- Each cube shrunk around its middle. -/
theorem exists_shrink {k : ℕ} {O : Set (Fin k × Cube 1)} (hO : IsOpen O)
    (h : ∀ i, (i, FirstLabel.middle) ∈ O) :
    ∃ j : Emb1 (Sum.inl k : Piece 1) (Sum.inl k),
      Set.range j.map ⊆ O ∧ ∀ i, (j.map (i, FirstLabel.middle)).1 = i := by
  have hball : ∀ i, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ y : Cube 1, ‖(y : Fin 1 → ℝ)‖ < δ → (i, y) ∈ O := by
    intro i
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (hO.preimage (Continuous.prodMk_right i))
      FirstLabel.middle (h i)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun y hy => hb ?_⟩
    change dist (y : Fin 1 → ℝ) (fun _ => (0 : ℝ)) < δ
    rw [show (fun _ : Fin 1 => (0 : ℝ)) = 0 from rfl, dist_zero_right]
    exact lt_of_lt_of_le hy (min_le_left _ _)
  choose δ hδ hδ1 hb using hball
  let ρ : Fin k → RectMap 1 := fun i => RectMap.homothety (δ i) 0 (hδ i) (by simpa using hδ1 i)
  have hrect : IsRectPair
      (⟨fun p => (p.1, (ρ p.1).apply p.2), continuous_prod_of_discrete_left.2 fun i =>
        continuous_const.prodMk (ρ i).continuous_apply'⟩ :
          C(Fin k × Cube 1, Fin k × Cube 1))
      ⟨fun q => (ρ q.1.1).twist (q.2 : ℝ), RectMap.continuous_twist.comp
        (((continuous_of_discreteTopology (f := ρ)).comp (continuous_fst.comp continuous_fst)).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩ := by
    refine isRectPair_iff.2 ⟨fun p q hpq => ?_, fun i => ⟨i, ρ i, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
    obtain ⟨i, y⟩ := p
    obtain ⟨i', y'⟩ := q
    obtain rfl : i = i' := (Prod.mk.inj hpq).1
    exact Prod.ext rfl ((ρ i).apply_injective (Prod.mk.inj hpq).2)
  refine ⟨⟨(_, _), hrect.isEmb1⟩, ?_, fun i => rfl⟩
  rintro _ ⟨⟨i, y⟩, rfl⟩
  refine hb i _ ((pi_norm_lt_iff (hδ i)).2 fun m => ?_)
  rw [RectMap.apply_homothety, add_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (hδ i)]
  exact mul_lt_of_lt_one_right (hδ i) (y.2 m)

namespace FirstLabel

/-- Every class on the circle is that of one label on one full arc. -/
theorem exists_eq_classOf_fullArc (q : Value (Sum.inr FramedManifold.circle)) :
    ∃ o : Option Bool, q = classOf (fullArc 0) fun _ => o := by
  refine Quot.inductionOn q fun ⟨k, g, c⟩ => ?_
  obtain ⟨θ, hθ⟩ := exists_subset_range_fullArc fun i => g.map (i, middle)
  obtain ⟨j, hj, hj1⟩ := exists_shrink
    ((fullArc θ).isOpenEmbedding_map.isOpen_range.preimage g.map.continuous) hθ
  have hr : Set.range (g.comp j).map ⊆ Set.range (fullArc θ).map := by
    rintro _ ⟨p, rfl⟩
    exact hj ⟨p, rfl⟩
  have hc : pushLabels j c = c := funext fun i => by
    conv_lhs => rw [← hj1 i]
    exact pushLabels_eq_of_only j c i fun i' hi' h => absurd (by rwa [hj1, hj1] at h) hi'
  let j' := Emb1.lift (fullArc θ).hasSmoothInverse_cubes (g.comp j) hr
  refine ⟨pushLabels j' c 0, ?_⟩
  calc classOf g c = classOf g (pushLabels j c) := by rw [hc]
    _ = classOf (g.comp j) c := (classOf_comp g j c).symm
    _ = classOf ((fullArc θ).comp j') c :=
        congrArg (fun e => classOf e c)
          (Emb1.comp_lift (fullArc θ).hasSmoothInverse_cubes (g.comp j) hr).symm
    _ = classOf (fullArc θ) (pushLabels j' c) := classOf_comp _ _ _
    _ = classOf (fullArc 0) (pushLabels j' c) := classOf_eq_of_joined (joined_fullArc θ 0) _
    _ = classOf (fullArc 0) fun _ => pushLabels j' c 0 :=
        congrArg (classOf (fullArc 0)) (funext fun d => by rw [Subsingleton.elim d 0])

/-- Two labels in either order give the same class on the circle. -/
theorem classOf_fullArc_eq (a b : Bool) :
    classOf (fullArc 0) (fun _ => some a) = classOf (fullArc 0) fun _ => some b := by
  have key : ∀ s : Bool, ∃ φ : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1),
      ∀ i y, φ.map (i, y) = (0, (RectMap.homothety (1 / 4)
        (if (i = 0) ↔ (s = true) then -(1 / 2) else 1 / 2) (by norm_num) (by
          split <;> norm_num [abs_of_pos]) : RectMap 1).apply y) ∧
      ∀ t : I, φ.path ((i, y), t) = piPower 0 * (RectMap.homothety (1 / 4)
        (if (i = 0) ↔ (s = true) then -(1 / 2) else 1 / 2) (by norm_num) (by
          split <;> norm_num [abs_of_pos]) : RectMap 1).twist t := by
    intro s
    let ρ : Fin 2 → RectMap 1 := fun i => RectMap.homothety (1 / 4)
        (if (i = 0) ↔ (s = true) then -(1 / 2) else 1 / 2) (by norm_num) (by
          split <;> norm_num [abs_of_pos])
    have hrect : IsRectPair
        (⟨fun p => ((0 : Fin 1), (ρ p.1).apply p.2), continuous_prod_of_discrete_left.2 fun i =>
          continuous_const.prodMk (ρ i).continuous_apply'⟩ :
            C(Fin 2 × Cube 1, Fin 1 × Cube 1))
        ⟨fun q => (ρ q.1.1).twist (q.2 : ℝ), RectMap.continuous_twist.comp
          (((continuous_of_discreteTopology (f := ρ)).comp
            (continuous_fst.comp continuous_fst)).prodMk
              (continuous_subtype_val.comp continuous_snd))⟩ := by
      refine isRectPair_iff.2 ⟨fun p q hpq => ?_, fun i => ⟨0, ρ i, fun _ => ⟨rfl, fun _ => rfl⟩⟩⟩
      obtain ⟨i, y⟩ := p
      obtain ⟨i', y'⟩ := q
      have h2 := congrFun (congrArg Subtype.val (Prod.mk.inj hpq).2) 0
      rw [RectMap.apply_homothety, RectMap.apply_homothety] at h2
      have hy := abs_lt.1 (y.2 0)
      have hy' := abs_lt.1 (y'.2 0)
      have hii : i = i' := by
        fin_cases i <;> fin_cases i' <;> cases s <;> simp at h2 ⊢ <;> linarith
      subst hii
      exact Prod.ext rfl ((ρ i).apply_injective (Prod.mk.inj hpq).2)
    refine ⟨⟨(_, _), hrect.isEmb1⟩, fun i y => ⟨rfl, fun t => ?_⟩⟩
    rw [show piPower 0 = 1 from Units.ext (RectMap.diagCLM_eq_one fun _ => by simp), one_mul]
    rfl
  choose φ hφ using key
  have hlabel : ∀ (s : Bool), pushLabels (φ s) ![some a, some b] =
      fun _ => some (if s then a else b) := fun s => funext fun d => by
    obtain rfl : d = 0 := Subsingleton.elim _ _
    have hr : ∀ i, received (φ s) ![some a, some b] 0 i = ![some a, some b] i := fun i =>
      if_pos (Subsingleton.elim _ _)
    refine (firstLabel_eq (p := if s then (0 : Fin 2) else 1) ⟨by rw [hr]; cases s <;> simp,
      fun i _ => ?_⟩ (isSeparated_received _ _ 0)).trans ((hr _).trans (by cases s <;> simp))
    simp only [place, (hφ s _ _).1, RectMap.apply_homothety, middle]
    cases s <;> fin_cases i <;> norm_num
  have hswap : (fullArc 0).comp (φ true) = (fullArc Real.pi).comp (φ false) := by
    refine Emb1.ext (ContinuousMap.ext fun ⟨i, y⟩ => ?_) (ContinuousMap.ext fun ⟨⟨i, y⟩, t⟩ => ?_)
    · change fullArcMap 0 ((φ true).map (i, y)) = fullArcMap Real.pi ((φ false).map (i, y))
      rw [(hφ true i y).1, (hφ false i y).1]
      simp only [fullArcMap, ContinuousMap.coe_mk, RectMap.apply_homothety]
      refine Subtype.ext (congrArg (toInf 1 1) ?_)
      simp only [zero_add]
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, true_iff, if_true, reduceCtorEq, if_false]
        rw [show Real.pi + Real.pi * (1 / 4 * y.1 0 + 1 / 2) =
          Real.pi * (1 / 4 * y.1 0 + -(1 / 2)) + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.sin_add_two_pi]
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, false_iff, not_true_eq_false, if_false,
          reduceCtorEq, if_true]
        rw [show Real.pi + Real.pi * (1 / 4 * y.1 0 + -(1 / 2)) =
          Real.pi * (1 / 4 * y.1 0 + 1 / 2) by ring]
    · rw [Emb1.comp_path_apply, Emb1.comp_path_apply, (hφ true i y).2 t, (hφ false i y).2 t]
      fin_cases i <;> rfl
  calc classOf (fullArc 0) (fun _ => some a) = classOf (fullArc 0) (pushLabels (φ true) ![some a, some b]) := by
        rw [hlabel true]; rfl
    _ = classOf ((fullArc 0).comp (φ true)) ![some a, some b] := (classOf_comp _ _ _).symm
    _ = classOf ((fullArc Real.pi).comp (φ false)) ![some a, some b] := by rw [hswap]
    _ = classOf (fullArc Real.pi) (pushLabels (φ false) ![some a, some b]) := classOf_comp _ _ _
    _ = classOf (fullArc Real.pi) (fun _ => some b) := by rw [hlabel false]; rfl
    _ = classOf (fullArc 0) (fun _ => some b) := classOf_eq_of_joined (joined_fullArc _ _) _

open scoped Classical in
/-- Whether some interval is labelled. -/
def anyLabel (k : ℕ) (c : Fin k → Option Bool) : Option Unit :=
  if ∃ i, c i ≠ none then some () else none

/-- Pushing forward keeps whether some interval is labelled. -/
theorem anyLabel_pushLabels {k l : ℕ} (φ : Emb1 (Sum.inl k : Piece 1) (Sum.inl l))
    (c : Fin k → Option Bool) : anyLabel l (pushLabels φ c) = anyLabel k c := by
  have h : (∃ d, pushLabels φ c d ≠ none) ↔ ∃ i, c i ≠ none := by
    constructor
    · rintro ⟨d, hd⟩
      by_contra hc
      refine hd (firstLabel_eq_none fun i => ?_)
      rw [received]
      split
      · exact not_not.1 fun hi => hc ⟨i, hi⟩
      · rfl
    · rintro ⟨i, hi⟩
      refine ⟨(φ.map (i, middle)).1, ?_⟩
      have hr : received φ c (φ.map (i, middle)).1 i ≠ none := by rwa [received, if_pos rfl]
      obtain ⟨p, hp⟩ := exists_isFirst (pos := place φ) hr
      rw [pushLabels, firstLabel_eq hp (isSeparated_received φ c _)]
      exact hp.1
  simp only [anyLabel, h]

/-- **The circle**: the classes on the circle are the monoid of first labels modulo
`a * b = b * a`, a set with two elements. -/
def circleValueEquiv : Value (Sum.inr FramedManifold.circle) ≃ Option Unit where
  toFun := Quot.lift (fun u => anyLabel u.1 u.2.2) fun u v ⟨φ, _, hc⟩ => by
    rw [hc, anyLabel_pushLabels]
  invFun o := classOf (fullArc 0) fun _ => o.map fun _ => true
  left_inv q := by
    obtain ⟨o, rfl⟩ := exists_eq_classOf_fullArc q
    change classOf (fullArc 0) (fun _ => (anyLabel 1 fun _ => o).map fun _ => true) = _
    rcases o with _ | b
    · simp [anyLabel]
    · simp only [anyLabel, ne_eq, reduceCtorEq, not_false_eq_true, exists_const, if_true,
        Option.map_some]
      exact classOf_fullArc_eq true b
  right_inv o := by
    change anyLabel 1 (fun _ => o.map fun _ => true) = o
    cases o <;> simp [anyLabel]

/-- **The interval**: the classes on the interval are the monoid. -/
def cubeValueEquiv : Value (Sum.inr (FramedManifold.cube 1)) ≃ Option Bool :=
  ({ toFun := valueMap (Emb1.manifoldToCube 1)
     invFun := valueMap (Emb1.cubeToManifold 1)
     left_inv := fun q => by
       rw [← valueMap_comp, Emb1.cubeToManifold_comp_manifoldToCube, valueMap_id]
     right_inv := fun c => by
       rw [← valueMap_comp, Emb1.manifoldToCube_comp_cubeToManifold, valueMap_id] } :
    Value (Sum.inr (FramedManifold.cube 1)) ≃ Value (Sum.inl 1)).trans (Equiv.funUnique (Fin 1) _)

/-- The set that the functor gives to a manifold is the set of classes. -/
theorem nerveEquiv_homologyMap (G : FramedManifold 1) :
    nerveEquiv (TypeProd.underlyingIso.inv.app _
      (homologyMap.app _ (IsChiralHomology.pieceVertex (Sum.inr G)))) = Value (Sum.inr G) := by
  have hE : IsChiralHomology.pieceVertex.{1} (Sum.inr G : Piece 1) = underlyingNerveIso.hom.app _
      ((CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm
        (⟨⟨Sum.inr G, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all 1)))) :=
    Subtype.ext (FrOp.vertex_family ((EmbClass.nerveMap (EmbClass.all 1)).app _
      ((CoherentNerve.ofNerve _).app (op ⦋0⦌) (nerveEquiv.symm
        (⟨⟨Sum.inr G, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all 1))))))
  rw [hE, ← CategoryTheory.comp_apply, ← NatTrans.comp_app, ← CategoryTheory.comp_apply,
    ← NatTrans.comp_app, show underlyingNerveIso.hom ≫ homologyMap ≫ TypeProd.underlyingIso.inv =
      nerveValue by simp [homologyMap]]
  exact (congrArg nerveEquiv
    (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_valueFunctor 0
      (nerveEquiv.symm (⟨⟨Sum.inr G, trivial⟩⟩ : EmbClass.Obj.{1} (EmbClass.all 1))))).trans rfl

end FirstLabel

/-- In sets, the objects that are the chiral homology of a manifold are exactly those in
bijection with one that is. -/
theorem isChiralHomology_iff_of_isChiralHomology {n : ℕ}
    {𝔸 : (cubeFamilies.{1} n : SSet.{1}) ⟶ nerve TypeProd} {G : FramedManifold n}
    {x₀ : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌}
    (h₀ : IsChiralHomology TypeProd.proj 𝔸 G x₀)
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsChiralHomology TypeProd.proj 𝔸 G x ↔
      Nonempty (nerveEquiv (TypeProd.underlyingIso.inv.app _ x) ≃
        nerveEquiv (TypeProd.underlyingIso.inv.app _ x₀)) := by
  obtain ⟨hq, h𝔸, c, hc, hcol⟩ := h₀
  have hcol' : IsColimitCocone (c ≫ TypeProd.underlyingIso.inv)
      (nerveEquiv.symm (nerveEquiv (TypeProd.underlyingIso.inv.app _ x₀))) := by
    exact (congrArg (IsColimitCocone _) (Equiv.symm_apply_apply nerveEquiv _)).mpr
      (hcol.comp_iso TypeProd.underlyingIso.symm)
  constructor
  · rintro ⟨-, -, h, hh, hx⟩
    have e : ι₀ ≫ h = ι₀ ≫ c := by
      rw [← cancel_mono (underlying TypeProd.proj).ι, Category.assoc, Category.assoc, hh, hc]
    have hx' : IsColimitCocone (h ≫ TypeProd.underlyingIso.inv)
        (nerveEquiv.symm (nerveEquiv (TypeProd.underlyingIso.inv.app _ x))) := by
      exact (congrArg (IsColimitCocone _) (Equiv.symm_apply_apply nerveEquiv _)).mpr
        (hx.comp_iso TypeProd.underlyingIso.symm)
    exact (IsColimitCocone.nonempty_iso_of_nerve hx' hcol'
      (by rw [← Category.assoc, ← Category.assoc, e])).map Iso.toEquiv
  · rintro ⟨e⟩
    obtain ⟨h, hh, hx⟩ := hcol'.exists_of_iso_nerve e.symm.toIso
    have hx' := hx.comp_iso TypeProd.underlyingIso
    replace hx' := (congrArg (IsColimitCocone _) ((congrArg (TypeProd.underlyingIso.hom.app _)
      (Equiv.symm_apply_apply nerveEquiv _)).trans
      (congrArg (fun φ : (underlying TypeProd.proj : SSet.{1}) ⟶ _ => φ.app _ x)
        TypeProd.underlyingIso.inv_hom_id))).mp hx'
    refine ⟨hq, h𝔸, _, ?_, hx'⟩
    rw [← hc, ← Category.assoc, ← Category.assoc, hh]
    simp

end FactorizationHomology
