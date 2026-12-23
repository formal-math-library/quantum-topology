/-
The square of the triangulated Fermat surface with the action of `ℤ/N` of weights `(1, b)`.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Atlas
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The action on the square of the Fermat surface

The element `j` of `ℤ/N` acts by the rotations by `j` and by `b j`.  It is smooth, keeps the
orientation, and for invertible `b` an element other than the identity fixes only the pairs of
vertices of the last colour, near which it multiplies the coordinates by roots of unity.

## Main definitions

* `Knot.CassonGordon.SquareSurface N b`: the square with this action.
* `Knot.CassonGordon.SquareSurface.orientation`, `chainOrientation`: its orientation.

## Main results

* `Knot.CassonGordon.SquareSurface.smul_mapsOrientation`, `contMDiff_smul`.
* `Knot.CassonGordon.SquareSurface.eq_cornerPoint_of_smul_eq`: the fixed points.
* `Knot.CassonGordon.SquareSurface.chartAt_smul`: the action near them.
-/

open Set Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.CassonGordon

namespace CyclicSurface

variable {N : ℕ}

/-- The vertex `x` of the last colour. -/
def lastVertex (x : ZMod N) : CyclicSurface N :=
  point ((-x, 0), false) ⟨Pi.single 2 1, fun k => by fin_cases k <;> simp, by simp⟩

/-- The weights of a last vertex. -/
theorem lastVertex_apply (x : ZMod N) (k : Fin 3) (y : ZMod N) :
    (lastVertex x).1 k y = if k = 2 ∧ y = x then 1 else 0 := by
  rw [lastVertex, point_apply]
  fin_cases k <;> simp [Triangle.vertex, Triangle.level]

/-- A last vertex lies in the star of that vertex. -/
theorem lastVertex_mem_star (x : ZMod N) : lastVertex x ∈ star 2 x :=
  show (0 : ℝ) < (lastVertex x).1 2 x by simp [lastVertex_apply]

/-- The rotations fix the last vertices. -/
theorem rotate_lastVertex (j x : ZMod N) : rotate j (lastVertex x) = lastVertex x := by
  refine Subtype.ext (funext fun k => funext fun y => ?_)
  show (lastVertex x).1 k (y - ![-j, j, - -j - j] k) = (lastVertex x).1 k y
  rw [lastVertex_apply, lastVertex_apply]
  fin_cases k <;> simp

/-- The rotation by zero is the identity. -/
theorem rotate_zero : rotate (0 : ZMod N) = Homeomorph.refl _ := by
  rw [rotate, neg_zero, translate_zero]

/-- **A nontrivial rotation fixes only the last vertices.** -/
theorem eq_lastVertex_of_rotate_eq {j : ZMod N} (hj : j ≠ 0) {p : CyclicSurface N}
    (h : rotate j p = p) : ∃ x, p = lastVertex x := by
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  have h0 := eq_zero_of_rotate_eq hj h 0 (by decide) (t.vertex 0)
  have h1 := eq_zero_of_rotate_eq hj h 1 (by decide) (t.vertex 1)
  simp only [point_apply, if_true] at h0 h1
  refine ⟨t.vertex 2, Subtype.ext (funext fun k => funext fun y => ?_)⟩
  have hs := l.2.2
  rw [Fin.sum_univ_three, h0, h1, zero_add, zero_add] at hs
  rw [lastVertex_apply]
  show (if y = t.vertex k then l.1 k else 0) = _
  fin_cases k <;> simp [h0, h1, hs]

variable [Fact (1 < N)]

/-- At a last vertex the preferred chart is that of the vertex. -/
theorem chartAt_lastVertex (x : ZMod N) : chartAt ℂ (lastVertex x) = chart 2 x := by
  have hc : colour (lastVertex x) = 2 := by simp [colour, weight, lastVertex_apply]
  have hx : centre (lastVertex x) = x := by
    have h := mem_star_centre (lastVertex x)
    rw [hc] at h
    by_contra hne
    exact Set.disjoint_left.1 (disjoint_star 2 hne) h (lastVertex_mem_star x)
  rw [chartAt_eq, hc, hx]

/-- Near a last vertex a rotation multiplies the coordinate by a root of unity. -/
theorem chartAt_lastVertex_rotate (j x : ZMod N) {q : CyclicSurface N}
    (hq : q ∈ (chartAt ℂ (lastVertex x)).source) :
    chartAt ℂ (lastVertex x) (rotate j q) = rootPower j * chartAt ℂ (lastVertex x) q := by
  have h := chartAt_translate (-j) j (lastVertex x) hq
  rw [show translate (-j) j (lastVertex x) = lastVertex x from rotate_lastVertex j x] at h
  have hc : colour (lastVertex x) = 2 := by simp [colour, weight, lastVertex_apply]
  rw [hc] at h
  exact h.trans (by simp)

end CyclicSurface

/-- The square of the surface, with the action of `ℤ/N` of weights `(1, b)`. -/
def SquareSurface (N : ℕ) (_b : ZMod N) : Type := CyclicSurface N × CyclicSurface N

namespace SquareSurface

variable {N : ℕ} {b : ZMod N}

instance : TopologicalSpace (SquareSurface N b) :=
  inferInstanceAs (TopologicalSpace (CyclicSurface N × CyclicSurface N))

instance : T2Space (SquareSurface N b) :=
  inferInstanceAs (T2Space (CyclicSurface N × CyclicSurface N))

instance [NeZero N] : CompactSpace (SquareSurface N b) :=
  inferInstanceAs (CompactSpace (CyclicSurface N × CyclicSurface N))

instance [NeZero N] [Fact (1 < N)] : ChartedSpace (ModelProd ℂ ℂ) (SquareSurface N b) :=
  inferInstanceAs (ChartedSpace (ModelProd ℂ ℂ) (CyclicSurface N × CyclicSurface N))

instance [NeZero N] [Fact (1 < N)] :
    IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (SquareSurface N b) :=
  inferInstanceAs (IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ (CyclicSurface N × CyclicSurface N))

/-- The action. -/
instance : MulAction (Multiplicative (ZMod N)) (SquareSurface N b) where
  smul g p := (CyclicSurface.rotate g.toAdd p.1, CyclicSurface.rotate (b * g.toAdd) p.2)
  one_smul p := by
    show (CyclicSurface.rotate (0 : ZMod N) p.1, CyclicSurface.rotate (b * 0) p.2) = p
    rw [mul_zero, CyclicSurface.rotate_zero]
    rfl
  mul_smul g h p := by
    show (CyclicSurface.rotate (g.toAdd + h.toAdd) p.1,
      CyclicSurface.rotate (b * (g.toAdd + h.toAdd)) p.2) = _
    rw [mul_add, add_comm g.toAdd, add_comm (b * g.toAdd), CyclicSurface.rotate_add,
      CyclicSurface.rotate_add]
    rfl

/-- The value of the action. -/
theorem smul_def (g : Multiplicative (ZMod N)) (p : SquareSurface N b) :
    g • p = (CyclicSurface.rotate g.toAdd p.1, CyclicSurface.rotate (b * g.toAdd) p.2) :=
  rfl

instance : ContinuousConstSMul (Multiplicative (ZMod N)) (SquareSurface N b) :=
  ⟨fun g => ((CyclicSurface.rotate g.toAdd).continuous.prodMap
    (CyclicSurface.rotate (b * g.toAdd)).continuous :)⟩

/-- The pair of last vertices `(x, y)`. -/
def cornerPoint (x y : ZMod N) : SquareSurface N b :=
  (CyclicSurface.lastVertex x, CyclicSurface.lastVertex y)

/-- **The fixed points of a nontrivial element.** -/
theorem eq_cornerPoint_of_smul_eq (hb : IsUnit b) {g : Multiplicative (ZMod N)} (hg : g ≠ 1)
    {p : SquareSurface N b} (h : g • p = p) : ∃ x y, p = cornerPoint x y := by
  have hj : g.toAdd ≠ 0 := fun e => hg (Multiplicative.toAdd.injective e)
  rw [smul_def] at h
  obtain ⟨x, hx⟩ := CyclicSurface.eq_lastVertex_of_rotate_eq hj (congrArg Prod.fst h)
  obtain ⟨y, hy⟩ := CyclicSurface.eq_lastVertex_of_rotate_eq
    (fun e => hj (hb.mul_right_eq_zero.1 e)) (congrArg Prod.snd h)
  exact ⟨x, y, Prod.ext hx hy⟩

variable [NeZero N] [Fact (1 < N)]

/-- The orientation of the square, first factor first. -/
def orientation : Manifold.Orientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (SquareSurface N b) :=
  CyclicSurface.orientation.prod CyclicSurface.orientation

/-- The orientation on chains of degree four. -/
def chainOrientation (z : singularChain (SquareSurface N b) 4) (p : SquareSurface N b) : Prop :=
  Manifold.IsLocalCycleAt orientation z p

/-- The square is oriented on chains. -/
theorem isOrientation_chainOrientation :
    IsOrientation (chainOrientation (N := N) (b := b)) :=
  Manifold.isOrientation_isLocalCycleAt orientation
    (by rw [Module.finrank_prod, Complex.finrank_real_complex]) (by norm_num) fun p =>
      BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (x := p)

/-- The action is smooth. -/
theorem contMDiff_smul (g : Multiplicative (ZMod N)) :
    ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      fun p : SquareSurface N b => g • p :=
  (CyclicSurface.contMDiff_rotate _).prodMap (CyclicSurface.contMDiff_rotate _)

/-- The action preserves the orientation. -/
theorem preserves_smul (g : Multiplicative (ZMod N)) :
    (orientation (N := N) (b := b)).Preserves orientation fun p => g • p :=
  (CyclicSurface.preserves_rotate _).prodMap (CyclicSurface.preserves_rotate _)
    ((CyclicSurface.contMDiff_rotate _).mdifferentiable (by simp))
    ((CyclicSurface.contMDiff_rotate _).mdifferentiable (by simp))

/-- **The action carries the orientation on chains to itself.** -/
theorem smul_mapsOrientation (g : Multiplicative (ZMod N)) :
    MapsOrientation ((Homeomorph.smul g : SquareSurface N b ≃ₜ SquareSurface N b) :
      C(SquareSurface N b, SquareSurface N b)) chainOrientation chainOrientation :=
  fun z p hz => Manifold.IsLocalCycleAt.push
    (by rw [Module.finrank_prod, Complex.finrank_real_complex]) _
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (x := p))
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)))
    ((contMDiff_smul g).mdifferentiable (by simp) p) (preserves_smul g p)
    (fun _ h => (Homeomorph.smul g).injective h) hz

/-- **The action near a fixed point** multiplies the coordinates by roots of unity. -/
theorem chartAt_smul (g : Multiplicative (ZMod N)) (x y : ZMod N) {p : SquareSurface N b}
    (hp : p ∈ (chartAt (ModelProd ℂ ℂ) (cornerPoint x y : SquareSurface N b)).source) :
    chartAt (ModelProd ℂ ℂ) (cornerPoint x y : SquareSurface N b) (g • p) =
      (CyclicSurface.rootPower g.toAdd *
          (chartAt (ModelProd ℂ ℂ) (cornerPoint x y : SquareSurface N b) p).1,
        CyclicSurface.rootPower (b * g.toAdd) *
          (chartAt (ModelProd ℂ ℂ) (cornerPoint x y : SquareSurface N b) p).2) :=
  Prod.ext (CyclicSurface.chartAt_lastVertex_rotate _ x hp.1)
    (CyclicSurface.chartAt_lastVertex_rotate _ y hp.2)

end SquareSurface

end Knot.CassonGordon
