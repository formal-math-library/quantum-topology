/-
Bounded open boxes in Euclidean space, each parametrised by the cube.
-/
import Canon.Lemmas.FactorizationHomology.BoxOperad.Box.Core
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Mathlib.Topology.Sets.Opens

/-!
# Boxes in Euclidean space

A box in `ℝⁿ` is given by its centre and its positive half sides; it is the image of the open cube
under the rectilinear map with these coefficients.  Boxes are ordered by inclusion, and the
inclusion of a box in a larger one is, in the parametrisations by the cube, a rectilinear embedding
of the cube in itself.

## Main definitions and results

* `FactorizationHomology.RnBox.openSet`: a box as an open subset; the structure and its set of
  points are in `Box/Core.lean`.
* `FactorizationHomology.RnBox.le_iff`: inclusion in coordinates.
* `FactorizationHomology.RnBox.emb`: the rectilinear embedding of an inclusion, functorial in it.
* `FactorizationHomology.RnBox.ofRectEmb`: a box in the cube, as a box of `ℝⁿ`.
* `FactorizationHomology.RnBox.exists_mem_subset`: boxes form a basis of the topology.
-/

universe u

open CategoryTheory TopologicalSpace
open InfinityCat

noncomputable section

namespace FactorizationHomology

namespace RnBox

variable {n : ℕ}

/-- The lower end of a box is below its upper end. -/
theorem lo_lt_hi (a : RnBox n) (i : Fin n) : a.lo i < a.hi i := by
  have := a.radius_pos i
  simp only [lo, hi]; linarith

/-- A box is determined by its ends. -/
@[ext]
theorem ext_ends {a b : RnBox n} (h₁ : a.lo = b.lo) (h₂ : a.hi = b.hi) : a = b := by
  rcases a with ⟨c, r, hr⟩
  rcases b with ⟨c', r', hr'⟩
  have key : ∀ i, c i = c' i ∧ r i = r' i := fun i => by
    have e₁ := congrFun h₁ i
    have e₂ := congrFun h₂ i
    simp only [lo, hi] at e₁ e₂
    constructor <;> linarith
  obtain rfl : c = c' := funext fun i => (key i).1
  obtain rfl : r = r' := funext fun i => (key i).2
  rfl

/-- The box with given ends. -/
def ofEnds (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) : RnBox n where
  center i := (l i + h i) / 2
  radius i := (h i - l i) / 2
  radius_pos i := by linarith [hlh i]

/-- The lower end of the box with given ends. -/
@[simp] theorem lo_ofEnds (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) :
    (ofEnds l h hlh).lo = l := funext fun i => by simp only [lo, ofEnds]; ring

/-- The upper end of the box with given ends. -/
@[simp] theorem hi_ofEnds (l h : Fin n → ℝ) (hlh : ∀ i, l i < h i) :
    (ofEnds l h hlh).hi = h := funext fun i => by simp only [hi, ofEnds]; ring

/-- The centre of a box lies in it. -/
theorem center_mem (a : RnBox n) : a.center ∈ a.set :=
  mem_set.2 fun i => by
    have := a.radius_pos i
    simp only [lo, hi]; constructor <;> linarith

/-- A box is connected. -/
theorem isPreconnected_set (a : RnBox n) : _root_.IsPreconnected a.set :=
  a.convex_set.isPreconnected

/-- Boxes are ordered by inclusion of their coordinate intervals. -/
instance : PartialOrder (RnBox n) where
  le a b := ∀ i, b.lo i ≤ a.lo i ∧ a.hi i ≤ b.hi i
  le_refl _ _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h h' i := ⟨(h' i).1.trans (h i).1, (h i).2.trans (h' i).2⟩
  le_antisymm _ _ h h' := ext_ends (funext fun i => (h' i).1.antisymm (h i).1)
    (funext fun i => (h i).2.antisymm (h' i).2)

/-- Inclusion of boxes in coordinates. -/
theorem le_iff {a b : RnBox n} : a ≤ b ↔ ∀ i, b.lo i ≤ a.lo i ∧ a.hi i ≤ b.hi i :=
  Iff.rfl

/-- One box lies in another exactly when its set of points does. -/
theorem set_subset_iff {a b : RnBox n} : a.set ⊆ b.set ↔ a ≤ b := by
  refine ⟨fun h i => ?_, fun h x hx => mem_set.2 fun i =>
    ⟨(h i).1.trans_lt (mem_set.1 hx i).1, (mem_set.1 hx i).2.trans_le (h i).2⟩⟩
  have hIoo : Set.Ioo (a.lo i) (a.hi i) ⊆ Set.Ioo (b.lo i) (b.hi i) := fun t ht => by
    have hu : Function.update a.center i t ∈ a.set := mem_set.2 fun j => by
      by_cases hj : j = i
      · subst hj; simpa using ht
      · rw [Function.update_of_ne hj]; exact mem_set.1 a.center_mem j
    simpa using mem_set.1 (h hu) i
  exact (Set.Ioo_subset_Ioo_iff (a.lo_lt_hi i)).1 hIoo

/-- A larger box has the larger set of points. -/
theorem set_mono {a b : RnBox n} (h : a ≤ b) : a.set ⊆ b.set :=
  set_subset_iff.2 h

/-- Boxes with the same points are equal. -/
theorem set_injective : Function.Injective (set : RnBox n → _) := fun _ _ h =>
  le_antisymm (set_subset_iff.1 h.le) (set_subset_iff.1 h.ge)

/-- The smallest box containing two boxes makes boxes a semilattice. -/
instance : SemilatticeSup (RnBox n) where
  sup a b := ofEnds (fun i => min (a.lo i) (b.lo i)) (fun i => max (a.hi i) (b.hi i))
    fun i => (min_le_left _ _).trans_lt ((a.lo_lt_hi i).trans_le (le_max_left _ _))
  le_sup_left a b i := by simp
  le_sup_right a b i := by simp
  sup_le a b c h h' i := by simp [(h i).1, (h i).2, (h' i).1, (h' i).2]

/-- There is a box: the cube. -/
instance : Nonempty (RnBox n) := ⟨⟨0, 1, fun _ => one_pos⟩⟩

/-- A box as an open subset of `ℝⁿ`, in any universe. -/
def openSet (a : RnBox n) : Opens (ULift.{u} (Fin n → ℝ)) :=
  ⟨ULift.down ⁻¹' a.set, a.isOpen_set.preimage continuous_uliftDown⟩

/-- Membership in a box read as an open subset. -/
@[simp] theorem mem_openSet {a : RnBox n} {x : ULift.{u} (Fin n → ℝ)} :
    x ∈ a.openSet ↔ x.down ∈ a.set :=
  Iff.rfl

/-- The rectilinear embedding of the cube in itself that is an inclusion of boxes read in their
parametrisations. -/
def emb {a b : RnBox n} (h : a ≤ b) : RectEmb n :=
  RectEmb.ofCoeff (fun i => a.radius i / b.radius i)
    (fun i => (a.center i - b.center i) / b.radius i)
    (fun i => div_pos (a.radius_pos i) (b.radius_pos i)) fun i => by
      have hb := b.radius_pos i
      have h1 := (h i).1
      have h2 := (h i).2
      simp only [lo, hi] at h1 h2
      rw [← sub_div, le_div_iff₀ hb, ← add_div, div_le_iff₀ hb]
      constructor <;> linarith

/-- The scaling of the embedding of an inclusion of boxes. -/
theorem scale_emb {a b : RnBox n} (h : a ≤ b) :
    (emb h).scale = fun i => a.radius i / b.radius i := rfl

/-- The translation of the embedding of an inclusion of boxes. -/
theorem shift_emb {a b : RnBox n} (h : a ≤ b) :
    (emb h).shift = fun i => (a.center i - b.center i) / b.radius i := rfl

/-- The embedding of a box in itself is the identity. -/
@[simp] theorem emb_refl (a : RnBox n) : emb (le_refl a) = RectEmb.id n :=
  RectEmb.ext (funext fun i => div_self (a.radius_pos i).ne')
    (funext fun i => (congrArg (· / a.radius i) (sub_self _)).trans (zero_div _))

/-- The embeddings of composable inclusions compose to that of the composite inclusion. -/
theorem emb_comp {a b c : RnBox n} (h : a ≤ b) (h' : b ≤ c) :
    (emb h').comp (emb h) = emb (h.trans h') := by
  refine RectEmb.ext (funext fun i => ?_) (funext fun i => ?_)
  · change b.radius i / c.radius i * (a.radius i / b.radius i) = a.radius i / c.radius i
    field_simp [(b.radius_pos i).ne', (c.radius_pos i).ne']
  · change b.radius i / c.radius i * ((a.center i - b.center i) / b.radius i) +
        (b.center i - c.center i) / c.radius i = (a.center i - c.center i) / c.radius i
    field_simp [(b.radius_pos i).ne', (c.radius_pos i).ne']
    ring

/-- The parametrisation of a box by the cube. -/
def param (a : RnBox n) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => a.radius i * x i + a.center i

/-- The image of the cube under the parametrisation of a box is the box. -/
theorem image_param (a : RnBox n) : a.param '' openCube n = a.set := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine mem_set.2 fun i => ?_
    have hxi := mem_openCube_iff.1 hx i
    have h1 := mul_lt_mul_of_pos_left hxi.1 (a.radius_pos i)
    have h2 := mul_lt_mul_of_pos_left hxi.2 (a.radius_pos i)
    simp only [param, lo, hi]
    constructor <;> linarith
  · intro hy
    refine ⟨fun i => (y i - a.center i) / a.radius i, mem_openCube_iff.2 fun i => ?_,
      funext fun i => by simp only [param]; field_simp [(a.radius_pos i).ne']; ring⟩
    have h := mem_set.1 hy i
    simp only [lo, hi] at h
    rw [lt_div_iff₀ (a.radius_pos i), div_lt_iff₀ (a.radius_pos i)]
    constructor <;> linarith

/-- The parametrisation of a box is injective. -/
theorem param_injective (a : RnBox n) : Function.Injective a.param := fun _ _ h =>
  funext fun i => mul_left_cancel₀ (a.radius_pos i).ne' (add_right_cancel (congrFun h i))

/-- The parametrisation of a box is that of a larger one after the embedding of the inclusion. -/
theorem param_emb {a b : RnBox n} (h : a ≤ b) (x : Fin n → ℝ) :
    b.param ((emb h).toFun x) = a.param x :=
  funext fun i => by
    change b.radius i * (a.radius i / b.radius i * x i +
      (a.center i - b.center i) / b.radius i) + b.center i = a.radius i * x i + a.center i
    field_simp [(b.radius_pos i).ne']
    ring

/-- The little cube of an inclusion of boxes goes onto the smaller box. -/
theorem image_emb {a b : RnBox n} (h : a ≤ b) : b.param '' (emb h).image = a.set := by
  rw [← a.image_param, RectEmb.image, ← Set.image_comp]
  exact Set.image_congr fun x _ => param_emb h x

/-- Two inclusions in one box have disjoint little cubes exactly when the boxes are disjoint. -/
theorem disjoint_emb_iff {a a' b : RnBox n} (h : a ≤ b) (h' : a' ≤ b) :
    Disjoint (emb h).image (emb h').image ↔ Disjoint a.set a'.set := by
  rw [← image_emb h, ← image_emb h', Set.disjoint_image_iff b.param_injective]

/-- A box in the cube, given by its rectilinear parametrisation, as a box in `ℝⁿ`. -/
def ofRectEmb (c : RectEmb n) : RnBox n where
  center := c.shift
  radius := c.scale
  radius_pos := c.scale_pos

/-- The points of a box in the cube are the image of its parametrisation. -/
theorem set_ofRectEmb (c : RectEmb n) : (ofRectEmb c).set = c.image :=
  c.image_eq.symm

/-- A box of a box in the cube lies in it. -/
theorem ofRectEmb_comp_le (c e : RectEmb n) : ofRectEmb (c.comp e) ≤ ofRectEmb c :=
  set_subset_iff.1 (by
    rw [set_ofRectEmb, set_ofRectEmb]
    exact RectEmb.image_comp_subset c e)

/-- The embedding of a smaller box in the cube is the rectilinear embedding composed with it. -/
theorem emb_ofRectEmb_comp (c e : RectEmb n) (h : ofRectEmb (c.comp e) ≤ ofRectEmb c) :
    emb h = e :=
  RectEmb.ext (funext fun i => by
      change c.scale i * e.scale i / c.scale i = e.scale i
      field_simp [(c.scale_pos i).ne'])
    (funext fun i => by
      change (c.scale i * e.shift i + c.shift i - c.shift i) / c.scale i = e.shift i
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (c.scale_pos i).ne'])

/-- Around every point, boxes lie in every open neighbourhood. -/
theorem exists_mem_subset {U : Set (Fin n → ℝ)} (hU : IsOpen U) {x : Fin n → ℝ} (hx : x ∈ U) :
    ∃ a : RnBox n, a.center = x ∧ a.set ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  refine ⟨⟨x, fun _ => ε / 2, fun _ => half_pos hε⟩, rfl, fun y hy => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  have h := mem_set.1 hy i
  simp only [lo, hi] at h
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end RnBox

end FactorizationHomology

end
