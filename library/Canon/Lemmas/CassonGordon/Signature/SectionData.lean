/-
An equivariant function with a tube around its zeros, and the capped manifold.
-/
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.OrientationPush
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.UnitInterval

/-!
# Equivariant sections with tubes, pushes and caps

Data for the free-action theorem.  A group `G`, embedded in the circle by `χ`, acts on `M`.

## Main definitions

* `AlgebraicTopology.TubedSection`: a function which transforms by `χ`, with its zero set in
  a tube on which it is the projection to the disc.
* `AlgebraicTopology.TubedSection.Push`: a motion of the phase which moves a neighbourhood of
  an orbit off the orbit, carried out on the points with nonzero value.
* `AlgebraicTopology.TubedSection.Cap`: a closed manifold made of the points with nonzero value
  and of the product of a filling of the zero set with the circle.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace AlgebraicTopology

variable {G : Type} [CommGroup G] (χ : G →* Circle) (M : Type) [TopologicalSpace M]
  [MulAction G M] (F : Type) [TopologicalSpace F] [MulAction G F]

/-- A function to `ℂ` transforming by `χ`, with a tube around its zeros on which it is the
projection to the unit disc. -/
structure TubedSection where
  /-- The function. -/
  fn : C(M, ℂ)
  /-- It transforms by `χ`. -/
  fn_smul : ∀ (g : G) x, fn (g • x) = (χ g : ℂ) * fn x
  /-- The tube. -/
  tube : C(F × Metric.ball (0 : ℂ) 1, M)
  /-- The tube is openly embedded. -/
  isOpenEmbedding_tube : IsOpenEmbedding tube
  /-- On the tube the function is the projection. -/
  fn_tube : ∀ p, fn (tube p) = (p.2 : ℂ)
  /-- The tube is the preimage of the open unit disc. -/
  range_tube : range tube = {x | ‖fn x‖ < 1}
  /-- The action on the tube. -/
  tube_smul : ∀ (g : G) x (z z' : Metric.ball (0 : ℂ) 1), (z' : ℂ) = (χ g : ℂ) * z →
    g • tube (x, z) = tube (g • x, z')

variable {χ M F}

namespace TubedSection

variable (S : TubedSection χ M F)

/-- The points at which the section is not zero. -/
abbrev Punctured : Type := {x : M // S.fn x ≠ 0}

/-- The points with nonzero value are invariant. -/
theorem smul_ne_zero (g : G) (y : S.Punctured) : S.fn (g • (y : M)) ≠ 0 := by
  rw [S.fn_smul]
  exact mul_ne_zero (Circle.coe_ne_zero _) y.2

/-- The inclusion of the points with nonzero value. -/
def incl : C(S.Punctured, M) := ⟨Subtype.val, continuous_subtype_val⟩

/-- A nonzero value divided by its norm lies on the circle. -/
theorem div_norm_mem_circle (y : S.Punctured) :
    S.fn (y : M) / (‖S.fn (y : M)‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
    div_self (norm_ne_zero_iff.2 y.2)]

/-- The phase of a nonzero value. -/
def phase : C(S.Punctured, Circle) :=
  ⟨fun y => ⟨_, S.div_norm_mem_circle y⟩, Continuous.subtype_mk (Continuous.div₀
    (S.fn.continuous.comp continuous_subtype_val)
    (Complex.continuous_ofReal.comp (S.fn.continuous.comp continuous_subtype_val).norm)
    fun y => by simpa using y.2) _⟩

/-- A polar point lies in the unit disc. -/
theorem polar_mem_ball (r : Ioo (0 : ℝ) 1) (θ : Circle) :
    ((r : ℝ) : ℂ) * (θ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg r.2.1.le]
  exact r.2.2

omit [MulAction G F] in
/-- A polar point is a point with nonzero value. -/
theorem polar_ne_zero (r : Ioo (0 : ℝ) 1) (θ : Circle) :
    ((r : ℝ) : ℂ) * (θ : ℂ) ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.2 r.2.1.ne') (Circle.coe_ne_zero θ)

/-- Polar coordinates of the disc bundle. -/
def polarCoords : C(F × Ioo (0 : ℝ) 1 × Circle, F × Metric.ball (0 : ℂ) 1) :=
  ⟨fun p => (p.1, ⟨_, polar_mem_ball p.2.1 p.2.2⟩),
    continuous_fst.prodMk (Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))) _)⟩

/-- The tube point with polar coordinates has a nonzero value. -/
theorem tube_polarCoords_ne_zero (p : F × Ioo (0 : ℝ) 1 × Circle) :
    S.fn (S.tube (polarCoords p)) ≠ 0 := by
  rw [S.fn_tube]
  exact polar_ne_zero p.2.1 p.2.2

/-- The polar point of the tube with coordinates `x`, `r`, `θ`. -/
def polar : C(F × Ioo (0 : ℝ) 1 × Circle, S.Punctured) :=
  ⟨fun p => ⟨S.tube (polarCoords p), S.tube_polarCoords_ne_zero p⟩,
    Continuous.subtype_mk (S.tube.continuous.comp polarCoords.continuous) _⟩

/-- A motion of the phase, carried out on the points with nonzero value, which moves a
neighbourhood of the orbit of `c` off that orbit. -/
structure Push where
  /-- A point of the circle. -/
  c : Circle
  /-- A neighbourhood of its orbit. -/
  nhd : Set Circle
  /-- It is open. -/
  isOpen_nhd : IsOpen nhd
  /-- It contains the orbit. -/
  mem_nhd : ∀ g : G, χ g * c ∈ nhd
  /-- The motion of the circle. -/
  rot : C(I × Circle, Circle)
  /-- It starts at the identity. -/
  rot_zero : ∀ θ, rot (0, θ) = θ
  /-- It moves the neighbourhood off the orbit. -/
  rot_one : ∀ θ ∈ nhd, ∀ g : G, rot (1, θ) ≠ χ g * c
  /-- The motion of the points. -/
  move : C(I × S.Punctured, S.Punctured)
  /-- It starts at the identity. -/
  move_zero : ∀ y, move (0, y) = y
  /-- It covers the motion of the circle. -/
  phase_move : ∀ t y, S.phase (move (t, y)) = rot (t, S.phase y)
  /-- On the tube it is the motion of the angle. -/
  move_polar : ∀ t x r θ, move (t, S.polar (x, r, θ)) = S.polar (x, r, rot (t, θ))

variable [ContinuousConstSMul G M] (O : singularChain M 4 → M → Prop)

/-- A capped manifold: the points with nonzero value and `H × Circle`, glued along the polar
coordinates of the tube by a collar of the filling `H`. -/
structure Cap (H M' : Type) [TopologicalSpace H] [MulAction G H] [TopologicalSpace M']
    [MulAction G M'] [ContinuousConstSMul G M'] where
  /-- The collar, with the end of `H` at radius `1`. -/
  collar : C(F × Ioo (0 : ℝ) 1, H)
  /-- The collar is openly embedded. -/
  isOpenEmbedding_collar : IsOpenEmbedding collar
  /-- The outer part of the collar is closed. -/
  isClosed_collar : ∀ r, IsClosed (collar '' (univ ×ˢ Ici r))
  /-- The orientation of the capped manifold. -/
  orientation : singularChain M' 4 → M' → Prop
  /-- It is an orientation. -/
  isOrientation : IsOrientation orientation
  /-- The action keeps it. -/
  mapsOrientation_smul : ∀ g : G,
    MapsOrientation ((Homeomorph.smul g : M' ≃ₜ M') : C(M', M')) orientation orientation
  /-- The map to the circle. -/
  angle : C(M', Circle)
  /-- It transforms by `χ`. -/
  angle_smul : ∀ (g : G) x, angle (g • x) = χ g * angle x
  /-- The part with nonzero values. -/
  body : C(S.Punctured, M')
  /-- It is openly embedded. -/
  isOpenEmbedding_body : IsOpenEmbedding body
  /-- It is equivariant. -/
  body_smul : ∀ (g : G) (y : S.Punctured), g • body y = body ⟨g • (y : M), S.smul_ne_zero g y⟩
  /-- It keeps the orientation. -/
  mapsOrientation_body : MapsOrientation body (pullbackOrientation S.incl O) orientation
  /-- On it the map to the circle is the phase. -/
  angle_body : ∀ y, angle (body y) = S.phase y
  /-- The cap. -/
  cap : C(H × Circle, M')
  /-- It is openly embedded. -/
  isOpenEmbedding_cap : IsOpenEmbedding cap
  /-- The action on the cap. -/
  cap_smul : ∀ (g : G) h θ, g • cap (h, θ) = cap (g • h, χ g * θ)
  /-- On it the map to the circle is the projection. -/
  angle_cap : ∀ p, angle (cap p) = p.2
  /-- The two parts cover. -/
  range_union : range body ∪ range cap = univ
  /-- They are glued along the collar. -/
  cap_collar : ∀ x r θ, cap (collar (x, r), θ) = body (S.polar (x, r, θ))
  /-- They meet only there. -/
  exists_collar_of_eq : ∀ y h θ, body y = cap (h, θ) → ∃ x r, h = collar (x, r)

end TubedSection

end AlgebraicTopology
