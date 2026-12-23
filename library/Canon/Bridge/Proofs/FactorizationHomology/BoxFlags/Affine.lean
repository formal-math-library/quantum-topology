import Canon.Lemmas.FactorizationHomology.BoxOperad.Box
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Positive diagonal affine maps and boxes

The maps `x ↦ (s_i x_i + t_i)` with all `s_i` positive form a group with a topology, convex in
the coefficients.  It acts on boxes and on pairs of ends, preserving inclusions, and every box is
the image of the cube under exactly one of them, its parametrisation.

## Main definitions

* `FactorizationHomology.BoxMap n`: the group, with `BoxMap.onEnds` and `BoxMap.onBox`.
* `FactorizationHomology.BoxMap.ofBox`: the parametrisation of a box.

## Main results

* `FactorizationHomology.BoxMap.continuous_mul`, `FactorizationHomology.BoxMap.continuous_inv`
* `FactorizationHomology.BoxMap.lerp`: the segment between two maps.
-/

open Set Topology InfinityCat
open scoped unitInterval

noncomputable section

namespace FactorizationHomology

/-- A map `x ↦ (s_i x_i + t_i)` of `ℝⁿ` with positive factors, by its coefficients. -/
def BoxMap (n : ℕ) : Type :=
  {c : (Fin n → ℝ) × (Fin n → ℝ) // ∀ i, 0 < c.1 i}

namespace BoxMap

variable {n : ℕ}

/-- The factors. -/
def scale (g : BoxMap n) : Fin n → ℝ := g.1.1

/-- The translations. -/
def shift (g : BoxMap n) : Fin n → ℝ := g.1.2

theorem scale_pos (g : BoxMap n) (i : Fin n) : 0 < g.scale i := g.2 i

@[ext]
theorem ext {g h : BoxMap n} (h₁ : g.scale = h.scale) (h₂ : g.shift = h.shift) : g = h :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The map with given coefficients. -/
def mk (s t : Fin n → ℝ) (h : ∀ i, 0 < s i) : BoxMap n := ⟨(s, t), h⟩

@[simp] theorem scale_mk (s t : Fin n → ℝ) (h) : (mk s t h).scale = s := rfl

@[simp] theorem shift_mk (s t : Fin n → ℝ) (h) : (mk s t h).shift = t := rfl

/-- The map of points. -/
def toFun (g : BoxMap n) (x : Fin n → ℝ) : Fin n → ℝ := fun i => g.scale i * x i + g.shift i

instance : Group (BoxMap n) where
  mul g h := mk (fun i => g.scale i * h.scale i) (fun i => g.scale i * h.shift i + g.shift i)
    fun i => mul_pos (g.scale_pos i) (h.scale_pos i)
  one := mk (fun _ => 1) (fun _ => 0) fun _ => one_pos
  inv g := mk (fun i => (g.scale i)⁻¹) (fun i => -((g.scale i)⁻¹ * g.shift i))
    fun i => inv_pos.2 (g.scale_pos i)
  mul_assoc g h k := ext (funext fun i => mul_assoc _ _ _) (funext fun i => by
    change g.scale i * h.scale i * k.shift i + (g.scale i * h.shift i + g.shift i) =
      g.scale i * (h.scale i * k.shift i + h.shift i) + g.shift i
    ring)
  one_mul g := ext (funext fun i => one_mul _) (funext fun i => by
    change 1 * g.shift i + 0 = g.shift i
    ring)
  mul_one g := ext (funext fun i => mul_one _) (funext fun i => by
    change g.scale i * 0 + g.shift i = g.shift i
    ring)
  inv_mul_cancel g := ext (funext fun i => inv_mul_cancel₀ (g.scale_pos i).ne')
    (funext fun i => by
      change (g.scale i)⁻¹ * g.shift i + -((g.scale i)⁻¹ * g.shift i) = 0
      ring)

@[simp] theorem scale_one : (1 : BoxMap n).scale = fun _ => 1 := rfl

@[simp] theorem shift_one : (1 : BoxMap n).shift = fun _ => 0 := rfl

@[simp] theorem scale_mul (g h : BoxMap n) :
    (g * h).scale = fun i => g.scale i * h.scale i := rfl

@[simp] theorem shift_mul (g h : BoxMap n) :
    (g * h).shift = fun i => g.scale i * h.shift i + g.shift i := rfl

@[simp] theorem scale_inv (g : BoxMap n) : g⁻¹.scale = fun i => (g.scale i)⁻¹ := rfl

@[simp] theorem shift_inv (g : BoxMap n) :
    g⁻¹.shift = fun i => -((g.scale i)⁻¹ * g.shift i) := rfl

theorem toFun_mul (g h : BoxMap n) (x : Fin n → ℝ) : (g * h).toFun x = g.toFun (h.toFun x) :=
  funext fun i => by simp only [toFun, scale_mul, shift_mul]; ring

theorem toFun_one (x : Fin n → ℝ) : (1 : BoxMap n).toFun x = x :=
  funext fun i => by simp [toFun]

theorem toFun_injective (g : BoxMap n) : Function.Injective g.toFun := fun x y h => by
  simpa [← toFun_mul, toFun_one] using congrArg g⁻¹.toFun h

instance : TopologicalSpace (BoxMap n) :=
  instTopologicalSpaceSubtype

theorem continuous_scale : Continuous (scale (n := n)) :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_shift : Continuous (shift (n := n)) :=
  continuous_snd.comp continuous_subtype_val

/-- A map into the group is continuous when its coefficients are. -/
theorem continuous_of_coeff {X : Type*} [TopologicalSpace X] {f : X → BoxMap n}
    (h₁ : Continuous fun x => (f x).scale) (h₂ : Continuous fun x => (f x).shift) :
    Continuous f :=
  (h₁.prodMk h₂).subtype_mk fun x => (f x).2

theorem continuous_mul : Continuous fun p : BoxMap n × BoxMap n => p.1 * p.2 := by
  have hs₁ := (continuous_scale (n := n)).comp (continuous_fst (X := BoxMap n) (Y := BoxMap n))
  have hs₂ := (continuous_scale (n := n)).comp (continuous_snd (X := BoxMap n) (Y := BoxMap n))
  have ht₁ := (continuous_shift (n := n)).comp (continuous_fst (X := BoxMap n) (Y := BoxMap n))
  have ht₂ := (continuous_shift (n := n)).comp (continuous_snd (X := BoxMap n) (Y := BoxMap n))
  exact continuous_of_coeff
    (continuous_pi fun i => ((continuous_apply i).comp hs₁).mul ((continuous_apply i).comp hs₂))
    (continuous_pi fun i => (((continuous_apply i).comp hs₁).mul
      ((continuous_apply i).comp ht₂)).add ((continuous_apply i).comp ht₁))

theorem continuous_inv : Continuous fun g : BoxMap n => g⁻¹ :=
  have hs : ∀ i, Continuous fun g : BoxMap n => (g.scale i)⁻¹ := fun i =>
    ((continuous_apply i).comp continuous_scale).inv₀ fun g => (g.scale_pos i).ne'
  continuous_of_coeff (continuous_pi hs)
    (continuous_pi fun i => ((hs i).mul ((continuous_apply i).comp continuous_shift)).neg)

/-- A positive convex combination of positive numbers. -/
theorem combination_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (s : I) :
    0 < (1 - (s : ℝ)) * a + (s : ℝ) * b :=
  (convex_Ioi (0 : ℝ)) ha hb (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)

/-- The segment between two maps. -/
def lerp (g h : BoxMap n) (s : I) : BoxMap n :=
  mk (fun i => (1 - (s : ℝ)) * g.scale i + (s : ℝ) * h.scale i)
    (fun i => (1 - (s : ℝ)) * g.shift i + (s : ℝ) * h.shift i)
    fun i => combination_pos (g.scale_pos i) (h.scale_pos i) s

@[simp] theorem lerp_zero (g h : BoxMap n) : lerp g h 0 = g := by
  ext i <;> simp [lerp]

@[simp] theorem lerp_one (g h : BoxMap n) : lerp g h 1 = h := by
  ext i <;> simp [lerp]

theorem continuous_lerp :
    Continuous fun p : I × (BoxMap n × BoxMap n) => lerp p.2.1 p.2.2 p.1 := by
  have hr : Continuous fun p : I × (BoxMap n × BoxMap n) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hg : Continuous fun p : I × (BoxMap n × BoxMap n) => p.2.1 :=
    continuous_fst.comp continuous_snd
  have hh : Continuous fun p : I × (BoxMap n × BoxMap n) => p.2.2 :=
    continuous_snd.comp continuous_snd
  have key : ∀ (c : BoxMap n → Fin n → ℝ), Continuous c →
      Continuous fun p : I × (BoxMap n × BoxMap n) => fun i =>
        (1 - (p.1 : ℝ)) * c p.2.1 i + (p.1 : ℝ) * c p.2.2 i := fun c hc =>
    continuous_pi fun i => ((continuous_const.sub hr).mul
      ((continuous_apply i).comp (hc.comp hg))).add
        (hr.mul ((continuous_apply i).comp (hc.comp hh)))
  exact continuous_of_coeff (key scale continuous_scale) (key shift continuous_shift)

/-- The action on a pair of ends. -/
def onEnds (g : BoxMap n) (e : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (g.toFun e.1, g.toFun e.2)

theorem onEnds_mul (g h : BoxMap n) (e) : (g * h).onEnds e = g.onEnds (h.onEnds e) := by
  simp [onEnds, toFun_mul]

@[simp] theorem onEnds_one (e : (Fin n → ℝ) × (Fin n → ℝ)) : (1 : BoxMap n).onEnds e = e := by
  simp [onEnds, toFun_one]

theorem continuous_onEnds :
    Continuous fun p : BoxMap n × ((Fin n → ℝ) × (Fin n → ℝ)) => p.1.onEnds p.2 := by
  have key : Continuous fun p : BoxMap n × (Fin n → ℝ) => p.1.toFun p.2 :=
    continuous_pi fun i => (((continuous_apply i).comp (continuous_scale.comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).add
        ((continuous_apply i).comp (continuous_shift.comp continuous_fst))
  exact (key.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (key.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

theorem toFun_le_iff (g : BoxMap n) {x y : Fin n → ℝ} (i : Fin n) :
    g.toFun x i ≤ g.toFun y i ↔ x i ≤ y i := by
  simp [toFun, g.scale_pos i]

theorem toFun_lt_iff (g : BoxMap n) {x y : Fin n → ℝ} (i : Fin n) :
    g.toFun x i < g.toFun y i ↔ x i < y i := by
  simp [toFun, g.scale_pos i]

/-- The image of a box. -/
def onBox (g : BoxMap n) (z : RnBox n) : RnBox n :=
  .ofEnds (g.toFun z.lo) (g.toFun z.hi) fun i => (g.toFun_lt_iff i).2 (z.lo_lt_hi i)

@[simp] theorem lo_onBox (g : BoxMap n) (z : RnBox n) : (g.onBox z).lo = g.toFun z.lo :=
  RnBox.lo_ofEnds _ _ _

@[simp] theorem hi_onBox (g : BoxMap n) (z : RnBox n) : (g.onBox z).hi = g.toFun z.hi :=
  RnBox.hi_ofEnds _ _ _

theorem onBox_mul (g h : BoxMap n) (z : RnBox n) : (g * h).onBox z = g.onBox (h.onBox z) :=
  RnBox.ext_ends (by simp [toFun_mul]) (by simp [toFun_mul])

@[simp] theorem onBox_one (z : RnBox n) : (1 : BoxMap n).onBox z = z :=
  RnBox.ext_ends (by simp [toFun_one]) (by simp [toFun_one])

theorem onBox_le_iff (g : BoxMap n) {z z' : RnBox n} : g.onBox z ≤ g.onBox z' ↔ z ≤ z' := by
  simp [RnBox.le_iff, toFun_le_iff]

theorem mem_set_onBox (g : BoxMap n) {z : RnBox n} {x : Fin n → ℝ} :
    g.toFun x ∈ (g.onBox z).set ↔ x ∈ z.set := by
  simp [RnBox.mem_set, toFun_lt_iff]

theorem image_set (g : BoxMap n) (z : RnBox n) : g.toFun '' z.set = (g.onBox z).set := by
  refine Subset.antisymm (Set.image_subset_iff.2 fun x hx => (g.mem_set_onBox (z := z)).2 hx)
    fun y hy => ?_
  have e : g.toFun (g⁻¹.toFun y) = y := by rw [← toFun_mul, mul_inv_cancel, toFun_one]
  exact ⟨g⁻¹.toFun y, g.mem_set_onBox.1 (e.symm ▸ hy), e⟩

theorem disjoint_onBox_iff (g : BoxMap n) {z z' : RnBox n} :
    Disjoint (g.onBox z).set (g.onBox z').set ↔ Disjoint z.set z'.set := by
  rw [← image_set, ← image_set, Set.disjoint_image_iff g.toFun_injective]

/-- The parametrisation of the box between two points. -/
def ofEndsMap (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) : BoxMap n :=
  mk (fun i => (h i - l i) / 2) (fun i => (l i + h i) / 2) fun i => by linarith [hlh i]

/-- The parametrisation of a box. -/
def ofBox (z : RnBox n) : BoxMap n :=
  mk z.radius z.center z.radius_pos

variable (n) in
/-- The cube as a box of `ℝⁿ`. -/
def cube : RnBox n := ⟨0, 1, fun _ => one_pos⟩

theorem lo_cube : (cube n).lo = fun _ => -1 := funext fun _ => by simp [cube, RnBox.lo]

theorem hi_cube : (cube n).hi = fun _ => 1 := funext fun _ => by simp [cube, RnBox.hi]

theorem onBox_cube (z : RnBox n) : (ofBox z).onBox (cube n) = z :=
  RnBox.ext_ends
    (funext fun i => by
      rw [lo_onBox]
      simp [toFun, cube, ofBox, RnBox.lo]
      ring)
    (funext fun i => by
      rw [hi_onBox]
      simp [toFun, cube, ofBox, RnBox.hi]
      ring)

theorem ofBox_onBox_cube (g : BoxMap n) : ofBox (g.onBox (cube n)) = g := by
  refine ext (funext fun i => ?_) (funext fun i => ?_) <;>
    · simp only [ofBox, onBox, RnBox.ofEnds, scale_mk, shift_mk, lo_cube, hi_cube, toFun]
      ring

theorem ofBox_onBox (g : BoxMap n) (z : RnBox n) : ofBox (g.onBox z) = g * ofBox z := by
  conv_lhs => rw [← onBox_cube z, ← onBox_mul, ofBox_onBox_cube]

theorem ofEndsMap_eq_ofBox (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) :
    ofEndsMap l h hlh = ofBox (RnBox.ofEnds l h hlh) :=
  rfl

theorem ofBox_emb {a b : RnBox n} (h : a ≤ b) :
    (ofBox b)⁻¹ * ofBox a = mk (RnBox.emb h).scale (RnBox.emb h).shift (RnBox.emb h).scale_pos :=
  ext (funext fun i => by simp [ofBox, RnBox.scale_emb, div_eq_inv_mul])
    (funext fun i => by simp [ofBox, RnBox.shift_emb, div_eq_inv_mul]; ring)

end BoxMap

end FactorizationHomology
