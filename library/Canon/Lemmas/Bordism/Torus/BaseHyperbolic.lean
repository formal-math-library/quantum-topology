import Canon.Lemmas.Bordism.Torus.ProductMiddle
import Canon.Lemmas.Bordism.Torus.ProductComap

/-!
# The structure on a product with a hyperboloid

Over the product `B` of spheres, one factor of which is a circle, the hyperboloid
`x² + z² - y² = 1` times `B` gets a structure from one on `B × ℝ²`: the direction of the circle
and a tangent plane of the hyperboloid are sent to the circle and the plane, the circle through
the gradient `(x, -y, z)`.  On each of the halves `ε z > 0` the linear maps are joined to the
derivative of the projection to the plane, followed for `ε = -1` by the reflection of the circle.

## Main definitions

* `HigherBord.Torus.hyperboloid`: the product with the hyperboloid.
* `HigherBord.Torus.hyperLift`: the linear maps, with the path towards the projection.
* `HigherBord.Torus.hyperStr`: the structure on the product with the hyperboloid.

## Main results

* `HigherBord.Torus.isSubmanifold_hyperboloid`.
* `HigherBord.Torus.hyperLift_eq_zero`: the linear maps are injective on the tangent spaces.
-/

noncomputable section

open Bundle Set Function HigherCat HigherCat.TwoFold
open scoped ContDiff

namespace HigherBord.Torus

variable {κ : Type} [Fintype κ] {a : κ → ℕ}

/-- The ambient space of a product of spheres and space, with coordinates `(x, y, z)`. -/
abbrev SolidSpace (a : κ → ℕ) : Type := ((i : κ) → Fin (a i + 1) → ℝ) × (Fin 3 → ℝ)

/-- The quadratic form `x² + z² - y²`. -/
def hyperForm (p : Fin 3 → ℝ) : ℝ := p 0 ^ 2 + p 2 ^ 2 - p 1 ^ 2

/-- The product of the spheres with the hyperboloid `x² + z² - y² = 1`. -/
def hyperboloid (a : κ → ℕ) : Set (SolidSpace a) :=
  {v | v.1 ∈ sphereProd a ∧ hyperForm v.2 = 1}

/-- The projection to the product with the plane of `(x, y)`. -/
def hyperProj (a : κ → ℕ) : SolidSpace a →L[ℝ] PlaneSpace a :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.pi fun j : Fin (1 + 1) =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (Fin.castSucc j)).comp
      (ContinuousLinearMap.snd ℝ _ _))

omit [Fintype κ] in
/-- The projection in coordinates. -/
theorem hyperProj_apply (u : SolidSpace a) : hyperProj a u = (u.1, ![u.2 0, u.2 1]) :=
  Prod.ext rfl (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

section Circle

/-- A quarter turn of the first and the last coordinate. -/
def quarterTurn (m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] Fin (m + 1) → ℝ :=
  ContinuousLinearMap.pi fun j =>
    if j = 0 then -ContinuousLinearMap.proj (Fin.last m) else ContinuousLinearMap.proj 0

/-- On a circle the quarter turn is a unit tangent vector. -/
theorem quarterTurn_spec {m : ℕ} (hm : m = 1) (y : Fin (m + 1) → ℝ) :
    (∑ j, y j * quarterTurn m y j = 0) ∧
      ∑ j, quarterTurn m y j * quarterTurn m y j = ∑ j, y j ^ 2 := by
  subst hm
  simp [quarterTurn, Fin.sum_univ_two]
  constructor <;> ring

variable [DecidableEq κ] (i₀ : κ)

/-- The unit vector field of the circle factor `i₀`. -/
def circleField : ((i : κ) → Fin (a i + 1) → ℝ) →L[ℝ] ((i : κ) → Fin (a i + 1) → ℝ) :=
  (ContinuousLinearMap.single ℝ (fun i : κ => Fin (a i + 1) → ℝ) i₀).comp
    ((quarterTurn (a i₀)).comp (ContinuousLinearMap.proj i₀))

/-- The component of a vector along the circle. -/
def circleComp (x : (i : κ) → Fin (a i + 1) → ℝ) :
    ((i : κ) → Fin (a i + 1) → ℝ) →L[ℝ] ℝ :=
  ∑ j, quarterTurn (a i₀) (x i₀) j • (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (a i₀ + 1) => ℝ) j).comp (ContinuousLinearMap.proj i₀)

omit [Fintype κ] [DecidableEq κ] in
/-- The component depends continuously on the point. -/
theorem continuous_circleComp : Continuous (circleComp (a := a) i₀) :=
  continuous_finsetSum _ fun j _ => ((continuous_apply j).comp
    ((quarterTurn (a i₀)).continuous.comp (continuous_apply i₀))).smul continuous_const

variable {i₀}

omit [Fintype κ] in
/-- The field is tangent to the product of the spheres. -/
theorem sum_mul_circleField (ha : a i₀ = 1) (x : (i : κ) → Fin (a i + 1) → ℝ)
    (i : κ) : ∑ j, x i j * circleField i₀ x i j = 0 := by
  by_cases h : i = i₀
  · subst h
    simpa [circleField] using (quarterTurn_spec ha (x i)).1
  · simp [circleField, h]

omit [Fintype κ] in
/-- The component of the field is one. -/
theorem circleComp_circleField (ha : a i₀ = 1) {x : (i : κ) → Fin (a i + 1) → ℝ}
    (hx : x ∈ sphereProd a) : circleComp i₀ x (circleField i₀ x) = 1 := by
  simpa [circleComp, circleField] using ((quarterTurn_spec ha (x i₀)).2.trans (hx i₀))

/-- The linear maps at a point: `(β, w)` has the vector `W = w + c (x, -y, z)`, `c` the component
of `β` along the circle, and at time `p` the last coordinate of `(x, -y, z)` is moved to `ε` and
that of `w` and the other two are shrunk.  The image is `(β + (W₂ - c) J, (W₀, W₁))`. -/
def hyperLift (i₀ : κ) (ε p : ℝ) (v : SolidSpace a) : SolidSpace a →L[ℝ] PlaneSpace a :=
  hyperProj a +
    (((1 - p) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).comp
        (ContinuousLinearMap.snd ℝ _ _)) +
      ((1 - p) * v.2 2 + p * ε - 1) •
        (circleComp i₀ v.1).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
      ((circleField i₀ v.1, 0) : PlaneSpace a) +
    ((1 - p) • (circleComp i₀ v.1).comp (ContinuousLinearMap.fst ℝ _ _)).smulRight
      ((0, ![v.2 0, -v.2 1]) : PlaneSpace a)

variable (i₀) in
omit [Fintype κ] in
/-- The linear maps in coordinates. -/
theorem hyperLift_apply (ε p : ℝ) (v u : SolidSpace a) :
    hyperLift i₀ ε p v u =
      (u.1 + ((1 - p) * u.2 2 + ((1 - p) * v.2 2 + p * ε - 1) * circleComp i₀ v.1 u.1) •
          circleField i₀ v.1,
        ![u.2 0 + (1 - p) * circleComp i₀ v.1 u.1 * v.2 0,
          u.2 1 - (1 - p) * circleComp i₀ v.1 u.1 * v.2 1]) := by
  refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) <;>
    simp [hyperLift, hyperProj_apply, sub_eq_add_neg]

/-- The linear maps depend continuously on the time and the point. -/
theorem continuous_hyperLift (ε : ℝ) :
    Continuous fun z : ℝ × SolidSpace a => hyperLift i₀ ε z.1 z.2 := by
  have hx : Continuous fun z : ℝ × SolidSpace a => z.2.1 := continuous_snd.fst
  have hw : ∀ j, Continuous fun z : ℝ × SolidSpace a => z.2.2 j := fun j =>
    (continuous_apply j).comp continuous_snd.snd
  have hc := (continuous_circleComp (a := a) i₀).comp hx
  have h1 : Continuous fun z : ℝ × SolidSpace a => 1 - z.1 := continuous_const.sub continuous_fst
  have hsr := (ContinuousLinearMap.smulRightL ℝ (SolidSpace a) (PlaneSpace a)).continuous₂
  have hfield : Continuous fun z : ℝ × SolidSpace a =>
      ((circleField i₀ z.2.1, 0) : PlaneSpace a) :=
    ((circleField i₀).continuous.comp hx).prodMk continuous_const
  have hgrad : Continuous fun z : ℝ × SolidSpace a =>
      ((0, ![z.2.2 0, -z.2.2 1]) : PlaneSpace a) :=
    continuous_const.prodMk (continuous_pi (Fin.forall_fin_two.2 ⟨hw 0, (hw 1).neg⟩))
  unfold hyperLift
  exact (continuous_const.add (hsr.comp ((h1.smul continuous_const).add
    ((((h1.mul (hw 2)).add (continuous_fst.mul continuous_const)).sub continuous_const).smul
      (hc.clm_comp continuous_const)) |>.prodMk hfield))).add
    (hsr.comp ((h1.smul (hc.clm_comp continuous_const)).prodMk hgrad))

/-- The linear maps depend continuously on the point. -/
theorem continuous_hyperLift_apply (ε p : ℝ) : Continuous (hyperLift (a := a) i₀ ε p) := by
  have hp : Continuous fun v : SolidSpace a => ((p, v) : ℝ × SolidSpace a) := by fun_prop
  have h := Continuous.comp (continuous_hyperLift (a := a) (i₀ := i₀) ε) hp
  exact h

end Circle

/-- The equations of the product with the hyperboloid. -/
def hyperEquation (v : SolidSpace a) : Fin (Fintype.card κ + 1) → ℝ :=
  Fin.snoc (sphereEquation v) (hyperForm v.2 - 1)

/-- The quadratic form is smooth. -/
theorem contDiff_hyperForm : ContDiff ℝ ∞ hyperForm := by unfold hyperForm; fun_prop

/-- The derivative of the quadratic form. -/
theorem fderiv_hyperForm_apply (p w : Fin 3 → ℝ) :
    fderiv ℝ hyperForm p w = 2 * (p 0 * w 0 + p 2 * w 2 - p 1 * w 1) := by
  have h : ∀ j, HasFDerivAt (fun q : Fin 3 → ℝ => q j ^ 2)
      ((2 * p j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) p := fun j => by
    simpa using (hasFDerivAt_apply (𝕜 := ℝ) j p).pow 2
  rw [show fderiv ℝ hyperForm p = _ from (((h 0).add (h 2)).sub (h 1)).fderiv]
  simp
  ring

/-- The equations are smooth. -/
theorem contDiff_hyperEquation : ContDiff ℝ ∞ (hyperEquation (a := a)) := by
  refine contDiff_pi.2 fun q => ?_
  induction q using Fin.lastCases with
  | last =>
    simpa [hyperEquation] using (contDiff_hyperForm.comp contDiff_snd).sub contDiff_const
  | cast q => simpa [hyperEquation] using contDiff_pi.1 contDiff_sphereEquation q

/-- The derivative of the equations on a vector. -/
theorem fderiv_hyperEquation_apply (v u : SolidSpace a) :
    fderiv ℝ hyperEquation v u =
      Fin.snoc (fderiv ℝ sphereEquation v u) (fderiv ℝ hyperForm v.2 u.2) := by
  funext q
  have e := fderiv_apply (contDiff_hyperEquation.differentiable (by simp) v) q
  rw [show fderiv ℝ hyperEquation v u q =
    fderiv ℝ (fun w : SolidSpace a => hyperEquation w q) v u by rw [e]; rfl]
  induction q using Fin.lastCases with
  | last =>
    have h : HasFDerivAt (fun w : SolidSpace a => hyperForm w.2 - 1)
        ((fderiv ℝ hyperForm v.2).comp (ContinuousLinearMap.snd ℝ _ _)) v :=
      ((contDiff_hyperForm.differentiable (by simp) v.2).hasFDerivAt.comp v
        hasFDerivAt_snd).sub_const 1
    rw [show (fun w : SolidSpace a => hyperEquation w (Fin.last _)) =
      fun w => hyperForm w.2 - 1 from funext fun w => by simp [hyperEquation], h.fderiv]
    simp
  | cast q =>
    rw [show (fun w : SolidSpace a => hyperEquation w q.castSucc) =
      fun w => sphereEquation w q from funext fun w => by simp [hyperEquation],
      fderiv_apply (contDiff_sphereEquation.differentiable (by simp) v) q]
    simp [ContinuousLinearMap.comp_apply]

/-- The product with the hyperboloid is cut out by the equations. -/
theorem isLocalEquation_hyperEquation {v : SolidSpace a} (hv : v ∈ hyperboloid a) :
    IsLocalEquation (hyperboloid a) v hyperEquation := by
  refine ⟨contDiff_hyperEquation, fun y => ?_, univ, isOpen_univ, mem_univ _, ?_⟩
  · obtain ⟨u, hu⟩ := (isLocalEquation_sphereEquation (W := Fin 3 → ℝ) hv.1).2.1 (Fin.init y)
    refine ⟨(u.1, (y (Fin.last _) / 2) • v.2), ?_⟩
    rw [fderiv_hyperEquation_apply]
    conv_rhs => rw [← Fin.snoc_init_self y]
    congr 1
    · rw [← hu]
      funext q
      simp only [fderiv_sphereEquation_apply]
    · rw [fderiv_hyperForm_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      have h : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv.2
      linear_combination (y (Fin.last _)) * h
  · ext x
    simp only [mem_inter_iff, mem_univ, and_true, mem_preimage, mem_singleton_iff]
    refine ⟨fun h => funext fun q => ?_, fun h => ⟨fun i => ?_, ?_⟩⟩
    · induction q using Fin.lastCases with
      | last => simpa [hyperEquation] using sub_eq_zero.2 h.2
      | cast q => simpa [hyperEquation, sphereEquation] using sub_eq_zero.2 (h.1 _)
    · obtain ⟨q, rfl⟩ := (Fintype.equivFin κ).symm.surjective i
      have := congrFun h q.castSucc
      simpa [hyperEquation, sphereEquation, sub_eq_zero] using this
    · have := congrFun h (Fin.last _)
      simpa [hyperEquation, sub_eq_zero] using this

/-- **The product with the hyperboloid is a submanifold.** -/
theorem isSubmanifold_hyperboloid {n : ℕ} (hn : n = ∑ i, a i + 2) :
    IsSubmanifold n (hyperboloid a) := fun v hv => by
  refine ⟨_, hyperEquation, ?_, isLocalEquation_hyperEquation hv⟩
  simp [Module.finrank_pi_fintype, Finset.sum_add_distrib]
  omega

/-- The tangent vectors of the product with the hyperboloid. -/
theorem mem_tangentSpace_hyperboloid {v u : SolidSpace a} (hv : v ∈ hyperboloid a) :
    u ∈ tangentSpace (hyperboloid a) v ↔ (∀ i, ∑ j, v.1 i j * u.1 i j = 0) ∧
      v.2 0 * u.2 0 + v.2 2 * u.2 2 - v.2 1 * u.2 1 = 0 := by
  have : CompleteSpace (SolidSpace a) := FiniteDimensional.complete ℝ _
  rw [tangentSpace_eq_ker (isLocalEquation_hyperEquation hv) hv, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_hyperEquation_apply, fderiv_hyperForm_apply]
  refine ⟨fun h => ⟨fun i => ?_, ?_⟩, fun h => funext fun q => ?_⟩
  · obtain ⟨q, rfl⟩ := (Fintype.equivFin κ).symm.surjective i
    have := congrFun h q.castSucc
    simpa [fderiv_sphereEquation_apply] using this
  · simpa using congrFun h (Fin.last _)
  · induction q using Fin.lastCases with
    | last => simp [h.2]
    | cast q => simp [fderiv_sphereEquation_apply, h.1]

variable [DecidableEq κ] {i₀ : κ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- The linear maps send tangent vectors to tangent vectors. -/
theorem hyperLift_mem (ha : a i₀ = 1) (ε p : ℝ) {v : SolidSpace a} (hv : v ∈ hyperboloid a)
    {u : SolidSpace a} (hu : u ∈ tangentSpace (hyperboloid a) v) :
    hyperLift i₀ ε p v u ∈
      tangentSpace (sphereProd a ×ˢ (univ : Set (Fin (1 + 1) → ℝ))) (hyperProj a v) := by
  rw [hyperLift_apply, hyperProj_apply]
  refine (mem_tangentSpace_sphereProd (z := ((v.1, ![v.2 0, v.2 1]) : PlaneSpace a)) hv.1).2
    fun i => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (v.1 i _), ← Finset.mul_sum, sum_mul_circleField ha, mul_zero, add_zero]
  exact ((mem_tangentSpace_hyperboloid hv).1 hu).1 i

/-- **The linear maps are injective on the tangent spaces** at time `0`, and at every time where
`ε z` is positive. -/
theorem hyperLift_eq_zero (ha : a i₀ = 1) {ε p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {v : SolidSpace a}
    (hv : v ∈ hyperboloid a) (hpos : p = 0 ∨ 0 < ε * v.2 2) {u : SolidSpace a}
    (hu : u ∈ tangentSpace (hyperboloid a) v) (h : hyperLift i₀ ε p v u = 0) : u = 0 := by
  rw [hyperLift_apply, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have hc := congrArg (circleComp i₀ v.1) h1
  rw [map_add, map_smul, circleComp_circleField ha hv.1, smul_eq_mul, mul_one, map_zero] at hc
  have hx := congrFun h2 0
  have hy := congrFun h2 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hx hy
  obtain ⟨-, ht⟩ := (mem_tangentSpace_hyperboloid hv).1 hu
  have hq : v.2 0 ^ 2 + v.2 2 ^ 2 - v.2 1 ^ 2 = 1 := hv.2
  have hD : 0 < (1 - p) ^ 2 * (v.2 0 ^ 2 + v.2 1 ^ 2) + (1 - p) * v.2 2 ^ 2 + p * (ε * v.2 2) := by
    rcases hpos with rfl | hpos
    · simp only [sub_zero, one_pow, one_mul, zero_mul, add_zero]
      nlinarith [sq_nonneg (v.2 1)]
    · rcases hp.1.eq_or_lt with rfl | hp0
      · simp only [sub_zero, one_pow, one_mul, zero_mul, add_zero]
        nlinarith [sq_nonneg (v.2 1)]
      · exact add_pos_of_nonneg_of_pos
          (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.2 hp.2) (sq_nonneg _)))
          (mul_pos hp0 hpos)
  have hc0 : circleComp i₀ v.1 u.1 = 0 := by
    refine (mul_eq_zero.1 (?_ : ((1 - p) ^ 2 * (v.2 0 ^ 2 + v.2 1 ^ 2) + (1 - p) * v.2 2 ^ 2 +
      p * (ε * v.2 2)) * circleComp i₀ v.1 u.1 = 0)).resolve_left hD.ne'
    linear_combination v.2 2 * hc + (1 - p) * (v.2 0) * hx - (1 - p) * (v.2 1) * hy -
      (1 - p) * ht
  rw [hc0] at hc hx hy
  have hx0 : u.2 0 = 0 := by linear_combination hx
  have hy0 : u.2 1 = 0 := by linear_combination hy
  have hz0 : u.2 2 = 0 := by
    rcases hpos with rfl | hpos
    · linear_combination hc
    · refine (mul_eq_zero.1 (?_ : v.2 2 * u.2 2 = 0)).resolve_left
        (fun h0 => by rw [h0] at hpos; simp at hpos)
      linear_combination ht - v.2 0 * hx0 + v.2 1 * hy0
  refine Prod.ext ?_ (funext fun j => ?_)
  · rw [hc0, hz0] at h1
    simpa using h1
  · fin_cases j <;> assumption

/-- **The structure on the product with the hyperboloid.** -/
def hyperStr (ha : a i₀ = 1) (hn : n = ∑ i, a i + 2) (N : StructuredSubset F E n (PlaneSpace a))
    (hN : N.carrier = sphereProd a ×ˢ univ) : StructuredSubset F E n (SolidSpace a) :=
  N.comap (isSubmanifold_hyperboloid hn) (g := hyperProj a) (L := hyperLift i₀ 0 0)
    (fun v hv => hN ▸ ⟨by rw [hyperProj_apply]; exact hv.1, mem_univ _⟩)
    (fun v hv u hu => hN ▸ hyperLift_mem ha 0 0 hv hu)
    (fun v hv u hu h => hyperLift_eq_zero ha ⟨le_rfl, zero_le_one⟩ hv (Or.inl rfl) hu h)
    (hyperProj a).continuous.continuousOn (continuous_hyperLift_apply 0 0).continuousOn

end HigherBord.Torus
