/-
Products of increasing maps of the line as oriented embeddings of the plane, and the cells of
the ∞-category of oriented disks that they give.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.FactorizationHomology.SurfaceDisks
import Canon.Lemmas.FactorizationHomology.PlaneMap
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Embeddings of planes as rectangles

A smooth map of the line with positive derivative is a diffeomorphism onto an open interval,
and the product of two of them embeds the plane as an open rectangle with sides parallel to
the axes, preserving the orientation.  Convex combinations of such maps are again such maps, so
that two embeddings of this kind are joined by a straight isotopy.  Families of such
embeddings with disjoint images, and their straight isotopies, give edges and 2-simplices of
the ∞-category of oriented disks.

* `IncreasingMap`: smooth maps of the line with positive derivative; `IncreasingMap.id`,
  `IncreasingMap.comp`, `IncreasingMap.exp`, `IncreasingMap.negExp`, and the convex
  combinations `IncreasingMap.mix t a b`.
* `IncreasingMap.translate c`, `IncreasingMap.beyond`, `IncreasingMap.squeeze`: the
  translations, the map `x ↦ exp x + 2` and a map that is the identity on the nonpositive
  numbers and bounded above by `2`; `IncreasingMap.FixesNonpos`: the maps that are the identity
  on the nonpositive numbers.
* `Surface.planeProd a b`: the oriented embedding `(x, y) ↦ (a x, b y)` of the plane.
* `Disk2Op.planes n`: the family of `n` oriented planes; `Disk2Op.prodHom α a b h`: the
  morphism of families of planes with index map `α` and components `planeProd (a i) (b i)`;
  `Disk2Op.prodPath`: the straight path between two of them.
* `Disk2Op.edge f`, `Disk2Op.triangle f g γ`, `Disk2Op.homotopy γ`: the simplices of
  `Disk2Op or plain` given by morphisms of families of planes and paths of them.
-/

universe u

open scoped Manifold ContDiff Topology
open Module CategoryTheory Simplicial Opposite
open InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology

/-- The smooth maps of the real line whose derivative is positive everywhere: the
diffeomorphisms of the line onto open intervals that preserve the order. -/
def IncreasingMap : Type :=
  {a : ℝ → ℝ // ContDiff ℝ ∞ a ∧ ∀ x, 0 < deriv a x}

namespace IncreasingMap

instance : CoeFun IncreasingMap fun _ => ℝ → ℝ := ⟨Subtype.val⟩

@[ext] theorem ext {a b : IncreasingMap} (h : ∀ x, a x = b x) : a = b :=
  Subtype.ext (funext h)

theorem contDiff (a : IncreasingMap) : ContDiff ℝ ∞ a := a.2.1

theorem deriv_pos (a : IncreasingMap) (x : ℝ) : 0 < deriv a x := a.2.2 x

theorem differentiable (a : IncreasingMap) : Differentiable ℝ a :=
  a.contDiff.differentiable (by simp)

theorem hasDerivAt (a : IncreasingMap) (x : ℝ) : HasDerivAt a (deriv a x) x :=
  (a.differentiable x).hasDerivAt

theorem strictMono (a : IncreasingMap) : StrictMono a :=
  strictMono_of_deriv_pos a.deriv_pos

theorem injective (a : IncreasingMap) : Function.Injective a :=
  a.strictMono.injective

theorem id_mem : ContDiff ℝ ∞ (id : ℝ → ℝ) ∧ ∀ x, 0 < deriv (id : ℝ → ℝ) x :=
  ⟨contDiff_id, fun x => by
    rw [deriv_id]
    exact one_pos⟩

/-- The identity of the line. -/
protected def id : IncreasingMap :=
  ⟨id, id_mem⟩

theorem comp_mem (a b : IncreasingMap) :
    ContDiff ℝ ∞ (b ∘ a) ∧ ∀ x, 0 < deriv (b ∘ a) x :=
  ⟨b.contDiff.comp a.contDiff, fun x => by
    rw [(((b.hasDerivAt (a x)).comp x (a.hasDerivAt x)).deriv)]
    exact mul_pos (b.deriv_pos _) (a.deriv_pos _)⟩

/-- The composite `b ∘ a` of two increasing maps. -/
def comp (a b : IncreasingMap) : IncreasingMap :=
  ⟨b ∘ a, comp_mem a b⟩

theorem exp_mem : ContDiff ℝ ∞ Real.exp ∧ ∀ x, 0 < deriv Real.exp x :=
  ⟨Real.contDiff_exp, fun x => by
    rw [Real.deriv_exp]
    exact Real.exp_pos x⟩

/-- The exponential map, a diffeomorphism of the line onto the positive half-line. -/
def exp : IncreasingMap :=
  ⟨Real.exp, exp_mem⟩

theorem negExp_mem :
    ContDiff ℝ ∞ (fun x : ℝ => -Real.exp (-x)) ∧
      ∀ x, 0 < deriv (fun x : ℝ => -Real.exp (-x)) x :=
  ⟨(Real.contDiff_exp.comp contDiff_neg).neg, fun x => by
    have h : HasDerivAt (fun x : ℝ => -Real.exp (-x)) (-(Real.exp (-x) * -1)) x :=
      ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg
    rw [h.deriv]
    have := Real.exp_pos (-x)
    linarith⟩

/-- The map `x ↦ -exp (-x)`, a diffeomorphism of the line onto the negative half-line. -/
def negExp : IncreasingMap :=
  ⟨fun x => -Real.exp (-x), negExp_mem⟩

theorem mix_mem (t : unitInterval) (a b : IncreasingMap) :
    ContDiff ℝ ∞ (fun x : ℝ => (1 - (t : ℝ)) * a x + (t : ℝ) * b x) ∧
      ∀ x, 0 < deriv (fun x : ℝ => (1 - (t : ℝ)) * a x + (t : ℝ) * b x) x :=
  ⟨(contDiff_const.mul a.contDiff).add (contDiff_const.mul b.contDiff), fun x => by
    have h : HasDerivAt (fun x : ℝ => (1 - (t : ℝ)) * a x + (t : ℝ) * b x)
        ((1 - (t : ℝ)) * deriv a x + (t : ℝ) * deriv b x) x :=
      ((a.hasDerivAt x).const_mul _).add ((b.hasDerivAt x).const_mul _)
    rw [h.deriv]
    have h0 := t.2.1
    have h1 := t.2.2
    have ha := a.deriv_pos x
    have hb := b.deriv_pos x
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      simpa using ha
    · have : 0 ≤ (1 - (t : ℝ)) * deriv a x := mul_nonneg (by linarith) ha.le
      have : 0 < (t : ℝ) * deriv b x := mul_pos h hb
      linarith⟩

/-- The convex combination `(1 - t) a + t b` of two increasing maps, for `t` in the unit
interval: the point at the time `t` of the straight path from `a` to `b`. -/
def mix (t : unitInterval) (a b : IncreasingMap) : IncreasingMap :=
  ⟨fun x => (1 - (t : ℝ)) * a x + (t : ℝ) * b x, mix_mem t a b⟩

@[simp] theorem id_apply (x : ℝ) : IncreasingMap.id x = x := rfl

@[simp] theorem comp_apply (a b : IncreasingMap) (x : ℝ) : a.comp b x = b (a x) := rfl

@[simp] theorem exp_apply (x : ℝ) : exp x = Real.exp x := rfl

@[simp] theorem negExp_apply (x : ℝ) : negExp x = -Real.exp (-x) := rfl

@[simp] theorem mix_apply (t : unitInterval) (a b : IncreasingMap) (x : ℝ) :
    mix t a b x = (1 - (t : ℝ)) * a x + (t : ℝ) * b x := rfl

theorem mix_zero (a b : IncreasingMap) : mix 0 a b = a := by
  ext x
  simp

theorem mix_one (a b : IncreasingMap) : mix 1 a b = b := by
  ext x
  simp

theorem exp_pos (x : ℝ) : 0 < exp x := Real.exp_pos x

theorem negExp_neg (x : ℝ) : negExp x < 0 := by
  have := Real.exp_pos (-x)
  simp only [negExp_apply]
  linarith

/-- A convex combination of values below two bounds is below the combination of the bounds. -/
theorem mix_lt {t : unitInterval} {a b : IncreasingMap} {x A B : ℝ} (ha : a x < A)
    (hb : b x < B) :
    mix t a b x < (1 - (t : ℝ)) * A + (t : ℝ) * B := by
  have h0 := t.2.1
  have h1 := t.2.2
  rw [mix_apply]
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using ha
  · have : (1 - (t : ℝ)) * a x ≤ (1 - (t : ℝ)) * A :=
      mul_le_mul_of_nonneg_left ha.le (by linarith)
    have : (t : ℝ) * b x < (t : ℝ) * B := mul_lt_mul_of_pos_left hb h
    linarith

/-- A convex combination of values above two bounds is above the combination of the bounds. -/
theorem lt_mix {t : unitInterval} {a b : IncreasingMap} {x A B : ℝ} (ha : A < a x)
    (hb : B < b x) :
    (1 - (t : ℝ)) * A + (t : ℝ) * B < mix t a b x := by
  have h0 := t.2.1
  have h1 := t.2.2
  rw [mix_apply]
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    simpa using ha
  · have : (1 - (t : ℝ)) * A ≤ (1 - (t : ℝ)) * a x :=
      mul_le_mul_of_nonneg_left ha.le (by linarith)
    have : (t : ℝ) * B < (t : ℝ) * b x := mul_lt_mul_of_pos_left hb h
    linarith

theorem negExp_comp_negExp_lt (x : ℝ) : negExp.comp negExp x < -1 := by
  have h : 0 < Real.exp (-x) := Real.exp_pos _
  have h1 : 1 < Real.exp (Real.exp (-x)) := Real.one_lt_exp_iff.2 h
  simp only [comp_apply, negExp_apply, neg_neg]
  linarith

theorem exp_comp_negExp_gt (x : ℝ) : -1 < exp.comp negExp x := by
  have h : 0 < Real.exp x := Real.exp_pos _
  have h1 : Real.exp (-Real.exp x) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  simp only [comp_apply, negExp_apply, exp_apply]
  linarith

theorem exp_comp_negExp_lt (x : ℝ) : exp.comp negExp x < 0 :=
  negExp_neg _

theorem negExp_comp_exp_gt (x : ℝ) : 0 < negExp.comp exp x :=
  exp_pos _

theorem negExp_comp_exp_lt (x : ℝ) : negExp.comp exp x < 1 := by
  have h : 0 < Real.exp (-x) := Real.exp_pos _
  simp only [comp_apply, negExp_apply, exp_apply]
  exact Real.exp_lt_one_iff.2 (by linarith)

theorem exp_comp_exp_gt (x : ℝ) : 1 < exp.comp exp x :=
  Real.one_lt_exp_iff.2 (Real.exp_pos x)

theorem id_comp (a : IncreasingMap) : IncreasingMap.id.comp a = a :=
  rfl

theorem comp_id (a : IncreasingMap) : a.comp IncreasingMap.id = a :=
  rfl

/-- The convex combinations of two increasing maps depend continuously on the time and the
point. -/
theorem continuous_mix (a b : IncreasingMap) :
    Continuous fun q : unitInterval × ℝ => mix q.1 a b q.2 := by
  have ha := a.contDiff.continuous
  have hb := b.contDiff.continuous
  simp only [mix_apply]
  fun_prop

theorem translate_mem (c : ℝ) :
    ContDiff ℝ ∞ (fun x : ℝ => x + c) ∧ ∀ x, 0 < deriv (fun x : ℝ => x + c) x :=
  ⟨contDiff_id.add contDiff_const, fun x => by
    rw [deriv_add_const, deriv_id'']
    exact one_pos⟩

/-- The translation `x ↦ x + c` of the line. -/
def translate (c : ℝ) : IncreasingMap :=
  ⟨fun x => x + c, translate_mem c⟩

@[simp] theorem translate_apply (c x : ℝ) : translate c x = x + c := rfl

theorem deriv_smoothTransition_nonneg (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
  Real.smoothTransition.monotone.deriv_nonneg

theorem deriv_smoothTransition_of_neg {x : ℝ} (h : x < 0) : deriv Real.smoothTransition x = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds h] with y hy
    exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

theorem deriv_smoothTransition_of_one_lt {x : ℝ} (h : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

theorem squeeze_mem :
    ContDiff ℝ ∞ (fun x : ℝ => (1 - Real.smoothTransition x) * x +
      Real.smoothTransition x * (2 - Real.exp (-x))) ∧
      ∀ x, 0 < deriv (fun x : ℝ => (1 - Real.smoothTransition x) * x +
        Real.smoothTransition x * (2 - Real.exp (-x))) x := by
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have he : ContDiff ℝ ∞ (fun x : ℝ => Real.exp (-x)) := Real.contDiff_exp.comp contDiff_neg
  refine ⟨((contDiff_const.sub hs).mul contDiff_id).add (hs.mul (contDiff_const.sub he)),
    fun x => ?_⟩
  have hsd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hs.differentiable (by simp) x).hasDerivAt
  have hed : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have h : HasDerivAt (fun x : ℝ => (1 - Real.smoothTransition x) * x +
      Real.smoothTransition x * (2 - Real.exp (-x)))
      ((0 - deriv Real.smoothTransition x) * x + (1 - Real.smoothTransition x) * 1 +
        (deriv Real.smoothTransition x * (2 - Real.exp (-x)) +
          Real.smoothTransition x * (0 - Real.exp (-x) * -1))) x :=
    (((hasDerivAt_const x (1 : ℝ)).sub hsd).mul (hasDerivAt_id x)).add
      (hsd.mul ((hasDerivAt_const x (2 : ℝ)).sub hed))
  rw [h.deriv]
  have h0 := Real.smoothTransition.nonneg x
  have h1 := Real.smoothTransition.le_one x
  have hd := deriv_smoothTransition_nonneg x
  have hexp := Real.exp_pos (-x)
  have key : 0 ≤ deriv Real.smoothTransition x * (2 - Real.exp (-x) - x) := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [deriv_smoothTransition_of_neg hx, zero_mul]
    · rcases lt_or_ge 1 x with hx' | hx'
      · rw [deriv_smoothTransition_of_one_lt hx', zero_mul]
      · have : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
        exact mul_nonneg hd (by linarith)
  have key2 : 0 < (1 - Real.smoothTransition x) + Real.smoothTransition x * Real.exp (-x) := by
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      norm_num
    · have : 0 < Real.smoothTransition x * Real.exp (-x) := mul_pos h hexp
      linarith
  nlinarith [key, key2]

/-- The squeeze map: an increasing map of the line that is the identity on the half-line of
nonpositive numbers and takes its values below `2`; it is `x ↦ 2 - exp (-x)` from `1` on. -/
def squeeze : IncreasingMap :=
  ⟨fun x => (1 - Real.smoothTransition x) * x + Real.smoothTransition x * (2 - Real.exp (-x)),
    squeeze_mem⟩

theorem squeeze_of_nonpos {x : ℝ} (h : x ≤ 0) : squeeze x = x := by
  change (1 - Real.smoothTransition x) * x + Real.smoothTransition x * (2 - Real.exp (-x)) = x
  rw [Real.smoothTransition.zero_of_nonpos h]
  ring

theorem squeeze_lt (x : ℝ) : squeeze x < 2 := by
  change (1 - Real.smoothTransition x) * x + Real.smoothTransition x * (2 - Real.exp (-x)) < 2
  have h0 := Real.smoothTransition.nonneg x
  have h1 := Real.smoothTransition.le_one x
  have hexp := Real.exp_pos (-x)
  rcases lt_or_ge x 2 with hx | hx
  · rcases eq_or_lt_of_le h0 with h | h
    · rw [← h]
      linarith
    · have : Real.smoothTransition x * (2 - Real.exp (-x)) < Real.smoothTransition x * 2 :=
        mul_lt_mul_of_pos_left (by linarith) h
      have : (1 - Real.smoothTransition x) * x ≤ (1 - Real.smoothTransition x) * 2 :=
        mul_le_mul_of_nonneg_left hx.le (by linarith)
      linarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    linarith

/-- The map `x ↦ exp x + 2`, a diffeomorphism of the line onto the half-line beyond `2`. -/
def beyond : IncreasingMap :=
  exp.comp (translate 2)

theorem two_lt_beyond (x : ℝ) : 2 < beyond x := by
  have := Real.exp_pos x
  change 2 < Real.exp x + 2
  linarith

/-- An increasing map *fixes the nonpositive numbers* when it is the identity on them. -/
def FixesNonpos (β : IncreasingMap) : Prop :=
  ∀ x, x ≤ 0 → β x = x

theorem fixesNonpos_id : FixesNonpos IncreasingMap.id :=
  fun _ _ => rfl

theorem fixesNonpos_squeeze : FixesNonpos squeeze :=
  fun _ h => squeeze_of_nonpos h

theorem FixesNonpos.comp {β β' : IncreasingMap} (h : FixesNonpos β) (h' : FixesNonpos β') :
    FixesNonpos (β.comp β') := fun x hx => by
  rw [comp_apply, h x hx, h' x hx]

theorem FixesNonpos.mix {β β' : IncreasingMap} (h : FixesNonpos β) (h' : FixesNonpos β')
    (t : unitInterval) : FixesNonpos (mix t β β') := fun x hx => by
  rw [mix_apply, h x hx, h' x hx]
  ring

theorem squeeze_lt_beyond (x y : ℝ) : squeeze x < beyond y :=
  (squeeze_lt x).trans (two_lt_beyond y)

theorem negExp_comp_beyond_lt (x : ℝ) : negExp.comp beyond x < 3 := by
  have h : Real.exp (negExp x) < 1 := Real.exp_lt_one_iff.2 (negExp_neg x)
  change Real.exp (negExp x) + 2 < 3
  linarith

theorem lt_exp_comp_beyond (x : ℝ) : 3 < exp.comp beyond x := by
  have h : 1 < Real.exp (exp x) := Real.one_lt_exp_iff.2 (exp_pos x)
  change 3 < Real.exp (exp x) + 2
  linarith

/-- If the convex combinations of two pairs of increasing maps are ordered at every time, so
are the first maps of the pairs. -/
theorem lt_of_mix_lt_mix₀ {β β' a a' : IncreasingMap}
    (h : ∀ (t : unitInterval) (x y : ℝ), mix t β β' x < mix t a a' y) (x y : ℝ) :
    β x < a y := by
  have h0 := h 0 x y
  rwa [mix_zero, mix_zero] at h0

/-- If the convex combinations of two pairs of increasing maps are ordered at every time, so
are the second maps of the pairs. -/
theorem lt_of_mix_lt_mix₁ {β β' a a' : IncreasingMap}
    (h : ∀ (t : unitInterval) (x y : ℝ), mix t β β' x < mix t a a' y) (x y : ℝ) :
    β' x < a' y := by
  have h1 := h 1 x y
  rwa [mix_one, mix_one] at h1

end IncreasingMap

namespace Surface

/-- The oriented embedding of the plane in itself that applies the increasing map `a` to the
first coordinate and the increasing map `b` to the second: a diffeomorphism onto an open
rectangle with sides parallel to the axes. -/
def planeProd (a b : IncreasingMap) : Surface.plane.{u} false ⟶ Surface.plane.{u} false :=
  planeHom (PlaneMap.prod a b) (PlaneMap.contDiff_prod a.contDiff b.contDiff)
    (PlaneMap.injective_prod a.injective b.injective) fun p => by
      rw [PlaneMap.det_fderiv_prod a.differentiable b.differentiable]
      exact mul_pos (a.deriv_pos _) (b.deriv_pos _)

theorem planeProd_id : planeProd.{u} IncreasingMap.id IncreasingMap.id = 𝟙 _ :=
  (planeHom_congr PlaneMap.prod_id _ _ _ contDiff_id Function.injective_id
    PlaneMap.det_fderiv_id_pos).trans (planeHom_id _ _ _)

theorem planeProd_comp (a b a' b' : IncreasingMap) :
    planeProd.{u} a b ≫ planeProd a' b' = planeProd (a.comp a') (b.comp b') :=
  rfl

theorem toPlane_forget_map_planeProd (a b : IncreasingMap) (x : Surface.plane.{u} false) :
    ModelDisk.toPlane ((Surface.forget false).map (planeProd.{u} a b) x) =
      PlaneMap.prod a b (ModelDisk.toPlane x) :=
  rfl

theorem injective_forget_map_planeProd (a b : IncreasingMap) :
    Function.Injective ((Surface.forget false).map (planeProd.{u} a b)) :=
  injective_forget_map_planeHom _ _ _ _

/-- Two product embeddings whose first coordinates take different values have disjoint
images. -/
theorem disjoint_range_planeProd_of_fst {a b a' b' : IncreasingMap} (h : ∀ x y, a x ≠ a' y) :
    Disjoint (Set.range ((Surface.forget false).map (planeProd.{u} a b)))
      (Set.range ((Surface.forget false).map (planeProd.{u} a' b'))) :=
  disjoint_range_forget_map_planeHom _ _ _ _ _ _ fun _ _ hpq =>
    h _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hpq)

/-- Two product embeddings whose second coordinates take different values have disjoint
images. -/
theorem disjoint_range_planeProd_of_snd {a b a' b' : IncreasingMap} (h : ∀ x y, b x ≠ b' y) :
    Disjoint (Set.range ((Surface.forget false).map (planeProd.{u} a b)))
      (Set.range ((Surface.forget false).map (planeProd.{u} a' b'))) :=
  disjoint_range_forget_map_planeHom _ _ _ _ _ _ fun _ _ hpq =>
    h _ _ (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hpq)

/-- A family of product embeddings whose coordinate maps depend continuously on a parameter is
continuous. -/
theorem continuous_planeProd {T : Type*} [TopologicalSpace T] (a b : T → IncreasingMap)
    (ha : Continuous fun q : T × ℝ => a q.1 q.2)
    (hb : Continuous fun q : T × ℝ => b q.1 q.2) :
    Continuous fun t => planeProd.{u} (a t) (b t) := by
  refine continuous_planeHom (fun t => PlaneMap.prod (a t) (b t)) _ _ _ ?_
  unfold PlaneMap.prod
  have h0 : Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => a q.1 (q.2 0) :=
    ha.comp (continuous_fst.prodMk
      ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_snd))
  have h1 : Continuous fun q : T × EuclideanSpace ℝ (Fin 2) => b q.1 (q.2 1) :=
    hb.comp (continuous_fst.prodMk
      ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous.comp
        continuous_snd))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

end Surface

namespace Disk2Op

/-- Two elements `i < i'` of `Fin 2` are `0` and `1`. -/
theorem fin_two_lt {i i' : Fin 2} (h : i < i') : i = 0 ∧ i' = 1 := by
  omega

/-- Two elements `i < i'` of `Fin 3` are `0` and `1`, or `0` and `2`, or `1` and `2`. -/
theorem fin_three_lt {i i' : Fin 3} (h : i < i') :
    (i = 0 ∧ i' = 1) ∨ (i = 0 ∧ i' = 2) ∨ (i = 1 ∧ i' = 2) := by
  omega

/-- The family of `n` copies of the oriented plane. -/
abbrev planes (n : ℕ) : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) :=
  Fam.copies _ _ n (Surface.plane.{u} false)

/-- The morphism from `m` planes to `n` planes that embeds the `i`-th plane in the `α i`-th
plane by the product of the increasing maps `a i` and `b i`; two planes that go to the same
plane are kept apart by their first or by their second coordinates. -/
def prodHom {m n : ℕ} (α : Fin m → Fin n) (a b : Fin m → IncreasingMap)
    (h : ∀ i i', i < i' → α i = α i' →
      (∀ x y, a i x ≠ a i' y) ∨ ∀ x y, b i x ≠ b i' y) :
    planes.{u} m ⟶ planes.{u} n :=
  Fam.Hom.ofCopies α (fun i => Surface.planeProd (a i) (b i))
    (fun i => Surface.injective_forget_map_planeProd _ _) fun i i' hii' hα => by
      rcases lt_or_gt_of_ne hii' with hlt | hlt
      · exact (h i i' hlt hα).elim Surface.disjoint_range_planeProd_of_fst
          Surface.disjoint_range_planeProd_of_snd
      · exact ((h i' i hlt hα.symm).elim Surface.disjoint_range_planeProd_of_fst
          Surface.disjoint_range_planeProd_of_snd).symm

theorem prodHom_congr {m n : ℕ} {α : Fin m → Fin n} {a b a' b' : Fin m → IncreasingMap}
    (ha : a = a') (hb : b = b') (h h') :
    prodHom.{u} α a b h = prodHom α a' b' h' := by
  subst ha hb
  rfl

theorem prodHom_comp {l m n : ℕ} (α : Fin l → Fin m) (a b : Fin l → IncreasingMap)
    (β : Fin m → Fin n) (a' b' : Fin m → IncreasingMap) (h h' h'') :
    prodHom.{u} α a b h ≫ prodHom β a' b' h' =
      prodHom (β ∘ α) (fun i => (a i).comp (a' (α i))) (fun i => (b i).comp (b' (α i))) h'' :=
  rfl

theorem prodHom_id {n : ℕ} (h) :
    prodHom.{u} (id : Fin n → Fin n) (fun _ => IncreasingMap.id) (fun _ => IncreasingMap.id) h =
      𝟙 _ :=
  (Fam.Hom.ofCopies_congr rfl (funext fun _ => Surface.planeProd_id) _ _ (fun _ => by
    rw [(Surface.forget false).map_id]
    exact Function.injective_id) (fun i i' hii' hα => absurd hα hii')).trans
      (Fam.Hom.ofCopies_id _ _)

/-- If the convex combinations of two pairs of increasing maps take different values at every
time, so do the first maps of the pairs. -/
theorem prodPath_aux₀ {m n : ℕ} {α : Fin m → Fin n} {a b a' b' : Fin m → IncreasingMap}
    (h : ∀ (t : unitInterval) (i i' : Fin m), i < i' → α i = α i' →
      (∀ x y, IncreasingMap.mix t (a i) (a' i) x ≠ IncreasingMap.mix t (a i') (a' i') y) ∨
        ∀ x y, IncreasingMap.mix t (b i) (b' i) x ≠ IncreasingMap.mix t (b i') (b' i') y)
    (i i' : Fin m) (hii' : i < i') (hα : α i = α i') :
    (∀ x y, a i x ≠ a i' y) ∨ ∀ x y, b i x ≠ b i' y := by
  have h0 := h 0 i i' hii' hα
  simpa only [IncreasingMap.mix_zero] using h0

/-- If the convex combinations of two pairs of increasing maps take different values at every
time, so do the second maps of the pairs. -/
theorem prodPath_aux₁ {m n : ℕ} {α : Fin m → Fin n} {a b a' b' : Fin m → IncreasingMap}
    (h : ∀ (t : unitInterval) (i i' : Fin m), i < i' → α i = α i' →
      (∀ x y, IncreasingMap.mix t (a i) (a' i) x ≠ IncreasingMap.mix t (a i') (a' i') y) ∨
        ∀ x y, IncreasingMap.mix t (b i) (b' i) x ≠ IncreasingMap.mix t (b i') (b' i') y)
    (i i' : Fin m) (hii' : i < i') (hα : α i = α i') :
    (∀ x y, a' i x ≠ a' i' y) ∨ ∀ x y, b' i x ≠ b' i' y := by
  have h1 := h 1 i i' hii' hα
  simpa only [IncreasingMap.mix_one] using h1

/-- The straight path between two morphisms of families of planes given by products of
increasing maps, with the same index map: at the time `t` the coordinate maps are the convex
combinations of those of the two ends; at every time the planes that go to the same plane are
kept apart. -/
def prodPath {m n : ℕ} (α : Fin m → Fin n) (a b a' b' : Fin m → IncreasingMap)
    (h : ∀ (t : unitInterval) (i i' : Fin m), i < i' → α i = α i' →
      (∀ x y, IncreasingMap.mix t (a i) (a' i) x ≠ IncreasingMap.mix t (a i') (a' i') y) ∨
        ∀ x y, IncreasingMap.mix t (b i) (b' i) x ≠ IncreasingMap.mix t (b i') (b' i') y) :
    Path (prodHom.{u} α a b (prodPath_aux₀ h)) (prodHom.{u} α a' b' (prodPath_aux₁ h)) where
  toFun t := prodHom α (fun i => IncreasingMap.mix t (a i) (a' i))
    (fun i => IncreasingMap.mix t (b i) (b' i)) (h t)
  continuous_toFun := by
    refine Fam.Hom.continuous_ofCopies α _ _ _ fun i => ?_
    exact Surface.continuous_planeProd _ _ (IncreasingMap.continuous_mix _ _)
      (IncreasingMap.continuous_mix _ _)
  source' := prodHom_congr (funext fun i => IncreasingMap.mix_zero _ _)
    (funext fun i => IncreasingMap.mix_zero _ _) _ _
  target' := prodHom_congr (funext fun i => IncreasingMap.mix_one _ _)
    (funext fun i => IncreasingMap.mix_one _ _) _ _

/-- The plane is a disjoint union of model disks: of one plane. -/
theorem isDiskUnion_plane : Surface.IsDiskUnion false (Surface.plane.{u} false) := by
  refine ⟨1, fun _ => ∅, fun _ => 𝟙 _, fun _ => Finset.mem_singleton_self _,
    fun _ => trivial,
    fun a b hab => absurd (Subsingleton.elim a b) hab, ?_⟩
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨0, x, rfl⟩

/-- A vertex of the ∞-category of surfaces whose family consists of planes is a vertex of the
∞-category of disks. -/
theorem mem_of_family_eq {S : (Mfld2Op.{u} false).1 _⦋0⦌} {n : ℕ} (h : family S = planes.{u} n) :
    S ∈ {S : (Mfld2Op.{u} false).1 _⦋0⦌ |
      ∀ i, Surface.IsDiskUnion false ((family S).2 i)} := by
  intro i
  have key : ∀ (X : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false)),
      X = planes.{u} n → ∀ i, Surface.IsDiskUnion false (X.2 i) := by
    rintro X rfl i
    exact isDiskUnion_plane
  exact key _ h i

/-- The edge of the ∞-category of disks given by a morphism between families of planes. -/
def edge {m n : ℕ} (f : planes.{u} m ⟶ planes.{u} n) :
    (Disk2Op.{u} false false : SSet.{u + 1}) _⦋1⦌ :=
  ⟨OperadicNerve.edge f, fun v =>
    (family_map_edge f v).elim mem_of_family_eq mem_of_family_eq⟩

/-- The 2-simplex of the ∞-category of disks given by two composable morphisms `f` and `g`
between families of planes and a path `γ` from a morphism `h` to their composite: its edges
are `f`, `g` and `h`. -/
def triangle {l m n : ℕ} (f : planes.{u} l ⟶ planes.{u} m) (g : planes.{u} m ⟶ planes.{u} n)
    {h : planes.{u} l ⟶ planes.{u} n} (γ : Path h (f ≫ g)) :
    (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  ⟨OperadicNerve.triangle f g γ, fun v =>
    (family_map_triangle f g γ v).elim mem_of_family_eq fun h' =>
      h'.elim mem_of_family_eq mem_of_family_eq⟩

/-- The 2-simplex of the ∞-category of disks given by a path `γ` from a morphism `e` between
families of planes to a morphism `h`: its first edge is `h`, its second edge is an identity
and its third edge is `e`. -/
def homotopy {m n : ℕ} {e h : planes.{u} m ⟶ planes.{u} n} (γ : Path e h) :
    (Disk2Op.{u} false false : SSet.{u + 1}) _⦋2⦌ :=
  triangle h (𝟙 _) (γ.cast rfl (Category.comp_id h))

end Disk2Op

end FactorizationHomology
