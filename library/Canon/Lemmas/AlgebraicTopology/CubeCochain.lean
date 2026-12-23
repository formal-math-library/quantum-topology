/-
The square of a singular cocycle of degree two on a cube, and spheres turned round a circle.
-/
import Canon.Lemmas.Manifold.TorusCubeCup

/-!
# Cochains on squares and cubes

A square is cut into two triangles by its diagonal, a cube into six tetrahedra.  The sums of the
values of a singular cochain on them, read through a continuous map of a real vector space,
satisfy the formulas for the boundary of a cube of one dimension more.  If the cup square of a
2-cocycle `x` is the coboundary of a cochain `u`, the values of `u` on the eight walls of a cube of
dimension four add up to the products of the values of `x` on opposite squares.

This is applied to a sphere which turns once round its axis while a circle is run through.  If the
turning can be undone by a homotopy, four walls of the cube of the homotopy cancel in pairs and
four contribute nothing, and the products of `x` are its square on the sphere.  So `x` has the value
zero on a sphere with this property, for coefficients in `ℤ/2`.

## Main definitions

* `AlgebraicTopology.squareValue`, `AlgebraicTopology.cubeValue`: the values on squares and cubes.

## Main results

* `AlgebraicTopology.squareValue_boundary`, `AlgebraicTopology.cubeValue_boundary`: boundaries.
* `AlgebraicTopology.squareValue_eq_zero_of_twist`: the twisted sphere.
-/

open CategoryTheory Simplicial Opposite SingularSimplex

universe u

noncomputable section

namespace AlgebraicTopology

variable {T : Type u} [TopologicalSpace T] {R : Type*} [CommRing R]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {E' : Type*} [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
  [ContinuousAdd E'] [ContinuousSMul ℝ E'] {g : C(E, T)} {g' : C(E', T)} {o a b c : E}
  {o' a' b' c' : E'} {x : singularCochain T R 2} {u : singularCochain T R 3}

/-! ### Values on simplices -/

/-- A cocycle on the faces of an affine tetrahedron. -/
theorem cocycle_affineSimplex (hx : singularCoboundary R T R 2 x = 0) (a b c d : E) :
    x (affineSimplex g ![b, c, d]) - x (affineSimplex g ![a, c, d]) +
      x (affineSimplex g ![a, b, d]) - x (affineSimplex g ![a, b, c]) = 0 := by
  have h := congrFun hx (affineSimplex g ![a, b, c, d])
  have e₀ : ![a, b, c, d] ∘ (0 : Fin 4).succAbove = ![b, c, d] := by funext i; fin_cases i <;> rfl
  have e₁ : ![a, b, c, d] ∘ (1 : Fin 4).succAbove = ![a, c, d] := by funext i; fin_cases i <;> rfl
  have e₂ : ![a, b, c, d] ∘ (2 : Fin 4).succAbove = ![a, b, d] := by funext i; fin_cases i <;> rfl
  have e₃ : ![a, b, c, d] ∘ (3 : Fin 4).succAbove = ![a, b, c] := by funext i; fin_cases i <;> rfl
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_four, δ_affineSimplex, δ_affineSimplex,
    δ_affineSimplex, δ_affineSimplex, e₀, e₁, e₂, e₃] at h
  norm_num at h
  linear_combination h

/-- A cochain whose coboundary is the square of `x` on the faces of an affine 4-simplex. -/
theorem square_affineSimplex
    (hu : singularCoboundary R T R 3 u = cochainCup (LinearMap.mul R R) 2 2 x x) (a b c d e : E) :
    u (affineSimplex g ![b, c, d, e]) - u (affineSimplex g ![a, c, d, e]) +
        u (affineSimplex g ![a, b, d, e]) - u (affineSimplex g ![a, b, c, e]) +
          u (affineSimplex g ![a, b, c, d]) =
      x (affineSimplex g ![a, b, c]) * x (affineSimplex g ![c, d, e]) := by
  have h := congrFun hu (affineSimplex g ![a, b, c, d, e])
  have e₀ : ![a, b, c, d, e] ∘ (0 : Fin 5).succAbove = ![b, c, d, e] := by
    funext i; fin_cases i <;> rfl
  have e₁ : ![a, b, c, d, e] ∘ (1 : Fin 5).succAbove = ![a, c, d, e] := by
    funext i; fin_cases i <;> rfl
  have e₂ : ![a, b, c, d, e] ∘ (2 : Fin 5).succAbove = ![a, b, d, e] := by
    funext i; fin_cases i <;> rfl
  have e₃ : ![a, b, c, d, e] ∘ (3 : Fin 5).succAbove = ![a, b, c, e] := by
    funext i; fin_cases i <;> rfl
  have e₄ : ![a, b, c, d, e] ∘ (4 : Fin 5).succAbove = ![a, b, c, d] := by
    funext i; fin_cases i <;> rfl
  have f₁ : ![a, b, c, d, e] ∘ (frontFace 2 (2 + 2)).toOrderHom = ![a, b, c] := by
    funext i; fin_cases i <;> rfl
  have f₂ : ![a, b, c, d, e] ∘ (backFace 2 (2 + 2)).toOrderHom = ![c, d, e] := by
    funext i; fin_cases i <;> rfl
  rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_five, δ_affineSimplex, δ_affineSimplex,
    δ_affineSimplex, δ_affineSimplex, δ_affineSimplex, cochainCup_apply,
    SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex, LinearMap.mul_apply',
    e₀, e₁, e₂, e₃, e₄, f₁, f₂] at h
  norm_num at h
  linear_combination h

/-- Affine simplices on which two maps agree are equal. -/
theorem affineSimplex_congr {n : ℕ} {p : Fin (n + 1) → E} {p' : Fin (n + 1) → E'}
    (h : ∀ s : stdSimplex ℝ (Fin (n + 1)), g (∑ i, s i • p i) = g' (∑ i, s i • p' i)) :
    affineSimplex g p = affineSimplex g' p' :=
  congrArg ofMap (ContinuousMap.ext h)

/-- The triangle of two sides of a parallelogram. -/
theorem affineSimplex_congr₂ (h : ∀ p q : ℝ, g (o + p • a + q • b) = g' (o' + p • a' + q • b')) :
    affineSimplex g ![o, o + a, o + a + b] = affineSimplex g' ![o', o' + a', o' + a' + b'] := by
  refine affineSimplex_congr fun s => ?_
  have hs : s 0 + s 1 + s 2 = 1 := (Fin.sum_univ_three _).symm.trans s.2.2
  have e : ∑ i, s i • (![o, o + a, o + a + b] : Fin 3 → E) i =
      o + (s 1 + s 2) • a + s 2 • b := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    linear_combination (norm := module) hs • o
  have e' : ∑ i, s i • (![o', o' + a', o' + a' + b'] : Fin 3 → E') i =
      o' + (s 1 + s 2) • a' + s 2 • b' := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    linear_combination (norm := module) hs • o'
  rw [e, e', h]

/-- The tetrahedron of three sides of a parallelepiped. -/
theorem affineSimplex_congr₃
    (h : ∀ p q r : ℝ, g (o + p • a + q • b + r • c) = g' (o' + p • a' + q • b' + r • c')) :
    affineSimplex g ![o, o + a, o + a + b, o + a + b + c] =
      affineSimplex g' ![o', o' + a', o' + a' + b', o' + a' + b' + c'] := by
  refine affineSimplex_congr fun s => ?_
  have hs : s 0 + s 1 + s 2 + s 3 = 1 := (Fin.sum_univ_four _).symm.trans s.2.2
  have e : ∑ i, s i • (![o, o + a, o + a + b, o + a + b + c] : Fin 4 → E) i =
      o + (s 1 + s 2 + s 3) • a + (s 2 + s 3) • b + s 3 • c := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    linear_combination (norm := module) hs • o
  have e' : ∑ i, s i • (![o', o' + a', o' + a' + b', o' + a' + b' + c'] : Fin 4 → E') i =
      o' + (s 1 + s 2 + s 3) • a' + (s 2 + s 3) • b' + s 3 • c' := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val]
    linear_combination (norm := module) hs • o'
  rw [e, e', h]

/-! ### Squares and cubes -/

/-- The value of a cochain on the parallelogram with sides `a`, `b` at `o`, cut into two triangles
and read through `g`. -/
def squareValue (x : singularCochain T R 2) (g : C(E, T)) (o a b : E) : R :=
  x (affineSimplex g ![o, o + a, o + a + b]) - x (affineSimplex g ![o, o + b, o + b + a])

/-- The value of a cochain on the parallelepiped with sides `a`, `b`, `c` at `o`, cut into six
tetrahedra and read through `g`. -/
def cubeValue (u : singularCochain T R 3) (g : C(E, T)) (o a b c : E) : R :=
  u (affineSimplex g ![o, o + a, o + a + b, o + a + b + c]) -
    u (affineSimplex g ![o, o + a, o + a + c, o + a + c + b]) -
    u (affineSimplex g ![o, o + b, o + b + a, o + b + a + c]) +
    u (affineSimplex g ![o, o + b, o + b + c, o + b + c + a]) +
    u (affineSimplex g ![o, o + c, o + c + a, o + c + a + b]) -
    u (affineSimplex g ![o, o + c, o + c + b, o + c + b + a])

/-- Squares on which two maps agree have the same value. -/
theorem squareValue_congr (h : ∀ p q : ℝ, g (o + p • a + q • b) = g' (o' + p • a' + q • b')) :
    squareValue x g o a b = squareValue x g' o' a' b' := by
  have h' : ∀ p q : ℝ, g (o + p • b + q • a) = g' (o' + p • b' + q • a') := fun p q => by
    rw [add_right_comm, h, add_right_comm]
  rw [squareValue, squareValue, affineSimplex_congr₂ h, affineSimplex_congr₂ h']

/-- Cubes on which two maps agree have the same value. -/
theorem cubeValue_congr
    (h : ∀ p q r : ℝ, g (o + p • a + q • b + r • c) = g' (o' + p • a' + q • b' + r • c')) :
    cubeValue u g o a b c = cubeValue u g' o' a' b' c' := by
  have h₁ : ∀ p q r : ℝ, g (o + p • a + q • c + r • b) = g' (o' + p • a' + q • c' + r • b') :=
    fun p q r => by rw [add_right_comm, h, add_right_comm]
  have h₂ : ∀ p q r : ℝ, g (o + p • b + q • a + r • c) = g' (o' + p • b' + q • a' + r • c') :=
    fun p q r => by rw [add_right_comm o, h, add_right_comm o']
  have h₃ : ∀ p q r : ℝ, g (o + p • b + q • c + r • a) = g' (o' + p • b' + q • c' + r • a') :=
    fun p q r => by rw [add_right_comm, h₂, add_right_comm]
  have h₄ : ∀ p q r : ℝ, g (o + p • c + q • a + r • b) = g' (o' + p • c' + q • a' + r • b') :=
    fun p q r => by rw [add_right_comm o, h₁, add_right_comm o']
  have h₅ : ∀ p q r : ℝ, g (o + p • c + q • b + r • a) = g' (o' + p • c' + q • b' + r • a') :=
    fun p q r => by rw [add_right_comm, h₄, add_right_comm]
  rw [cubeValue, cubeValue, affineSimplex_congr₃ h, affineSimplex_congr₃ h₁,
    affineSimplex_congr₃ h₂, affineSimplex_congr₃ h₃, affineSimplex_congr₃ h₄,
    affineSimplex_congr₃ h₅]

/-- The value of a cocycle on the boundary of a cube. -/
theorem squareValue_boundary (hx : singularCoboundary R T R 2 x = 0) (o a b c : E) :
    squareValue x g (o + a) b c - squareValue x g o b c -
        (squareValue x g (o + b) a c - squareValue x g o a c) +
      (squareValue x g (o + c) a b - squareValue x g o a b) = 0 := by
  have r₁ := fun x : E => add_right_comm x b a
  have r₂ := fun x : E => add_right_comm x c a
  have r₃ := fun x : E => add_right_comm x c b
  have h := fun p q r => cocycle_affineSimplex (g := g) hx p q r (o + a + b + c)
  simp only [squareValue, r₁, r₂, r₃]
  linear_combination h o (o + a) (o + a + b) - h o (o + a) (o + a + c) - h o (o + b) (o + a + b) +
    h o (o + b) (o + b + c) + h o (o + c) (o + a + c) - h o (o + c) (o + b + c)

/-- **The square of a cocycle on a cube of dimension four.**  If `u` has the square of `x` as
coboundary, its value on the boundary of the cube is the sum of the products of the values of `x`
on the squares at the first corner and on the opposite squares at the last one. -/
theorem cubeValue_boundary
    (hu : singularCoboundary R T R 3 u = cochainCup (LinearMap.mul R R) 2 2 x x) (o a b c d : E) :
    cubeValue u g (o + a) b c d - cubeValue u g o b c d -
        (cubeValue u g (o + b) a c d - cubeValue u g o a c d) +
        (cubeValue u g (o + c) a b d - cubeValue u g o a b d) -
        (cubeValue u g (o + d) a b c - cubeValue u g o a b c) =
      squareValue x g o a b * squareValue x g (o + a + b) c d -
        squareValue x g o a c * squareValue x g (o + a + c) b d +
        squareValue x g o a d * squareValue x g (o + a + d) b c +
        squareValue x g o b c * squareValue x g (o + b + c) a d -
        squareValue x g o b d * squareValue x g (o + b + d) a c +
        squareValue x g o c d * squareValue x g (o + c + d) a b := by
  have r₁ := fun x : E => add_right_comm x b a
  have r₂ := fun x : E => add_right_comm x c a
  have r₃ := fun x : E => add_right_comm x c b
  have r₄ := fun x : E => add_right_comm x d a
  have r₅ := fun x : E => add_right_comm x d b
  have r₆ := fun x : E => add_right_comm x d c
  have h := fun p q r s => square_affineSimplex (g := g) hu p q r s (o + a + b + c + d)
  simp only [squareValue, cubeValue, r₁, r₂, r₃, r₄, r₅, r₆]
  linear_combination
    h o (o + a) (o + a + b) (o + a + b + c) - h o (o + a) (o + a + b) (o + a + b + d)
    - h o (o + a) (o + a + c) (o + a + b + c) + h o (o + a) (o + a + c) (o + a + c + d)
    + h o (o + a) (o + a + d) (o + a + b + d) - h o (o + a) (o + a + d) (o + a + c + d)
    - h o (o + b) (o + a + b) (o + a + b + c) + h o (o + b) (o + a + b) (o + a + b + d)
    + h o (o + b) (o + b + c) (o + a + b + c) - h o (o + b) (o + b + c) (o + b + c + d)
    - h o (o + b) (o + b + d) (o + a + b + d) + h o (o + b) (o + b + d) (o + b + c + d)
    + h o (o + c) (o + a + c) (o + a + b + c) - h o (o + c) (o + a + c) (o + a + c + d)
    - h o (o + c) (o + b + c) (o + a + b + c) + h o (o + c) (o + b + c) (o + b + c + d)
    + h o (o + c) (o + c + d) (o + a + c + d) - h o (o + c) (o + c + d) (o + b + c + d)
    - h o (o + d) (o + a + d) (o + a + b + d) + h o (o + d) (o + a + d) (o + a + c + d)
    + h o (o + d) (o + b + d) (o + a + b + d) - h o (o + d) (o + b + d) (o + b + c + d)
    - h o (o + d) (o + c + d) (o + a + c + d) + h o (o + d) (o + c + d) (o + b + c + d)

/-- A square with a side of length zero. -/
theorem squareValue_zero_right (hx : singularCoboundary R T R 2 x = 0) (h : g (o + a) = g o) :
    squareValue x g o a 0 = 0 := by
  have h₁ := cocycle_affineSimplex (g := g) hx o (o + a) (o + a) (o + a)
  have h₂ := cocycle_affineSimplex (g := g) hx o o o (o + a)
  have h₃ := affineSimplex_congr₂ (g := g) (g' := g) (o := o + a) (a := 0) (b := 0) (o' := o)
    (a' := 0) (b' := 0) fun p q => by simpa using h
  simp only [add_zero] at h₃
  rw [h₃] at h₁
  simp only [squareValue, add_zero]
  linear_combination -h₁ - h₂

/-- A square with opposite sides exchanged. -/
theorem squareValue_swap : squareValue x g o b a = -squareValue x g o a b := by
  simp only [squareValue, neg_sub]

/-- A cube which depends on the sum of two coordinates only. -/
theorem cubeValue_eq_zero_of_symm
    (h : ∀ p q r : ℝ, g (o + p • a + q • b + r • c) = g (o + p • a + r • b + q • c)) :
    cubeValue u g o a b c = 0 := by
  have h₁ : ∀ p q r : ℝ, g (o + p • a + q • b + r • c) = g (o + p • a + q • c + r • b) :=
    fun p q r => by rw [h, add_right_comm]
  have h₂ : ∀ p q r : ℝ, g (o + p • b + q • a + r • c) = g (o + p • c + q • a + r • b) :=
    fun p q r => by rw [add_right_comm o, h, add_right_comm, add_right_comm o]
  have h₃ : ∀ p q r : ℝ, g (o + p • b + q • c + r • a) = g (o + p • c + q • b + r • a) :=
    fun p q r => by rw [add_right_comm, h₂, add_right_comm]
  rw [cubeValue, affineSimplex_congr₃ h₁, affineSimplex_congr₃ h₂, affineSimplex_congr₃ h₃]
  ring

/-- A cube with a side of length zero over a square with equal opposite sides, in characteristic
two. -/
theorem cubeValue_zero_left (h2 : (2 : R) = 0) (hx : singularCoboundary R T R 2 x = 0)
    (hu : singularCoboundary R T R 3 u = cochainCup (LinearMap.mul R R) 2 2 x x)
    (hb : ∀ p : ℝ, g (o + c + p • b) = g (o + p • b))
    (hc : ∀ p : ℝ, g (o + b + p • c) = g (o + p • c)) : cubeValue u g o 0 b c = 0 := by
  have r := fun x : E => add_right_comm x c b
  -- simplices on one side and at one corner
  have side : ∀ {v w v' : E}, (∀ p : ℝ, g (v + p • w) = g (v' + p • w)) →
      affineSimplex g ![v, v, v, v + w] = affineSimplex g ![v', v', v', v' + w] ∧
        affineSimplex g ![v, v + w, v + w, v + w] =
          affineSimplex g ![v', v' + w, v' + w, v' + w] := fun {v w v'} h => by
    have h₁ := affineSimplex_congr₃ (g := g) (g' := g) (o := v) (a := 0) (b := 0) (c := w)
      (o' := v') (a' := 0) (b' := 0) (c' := w) fun p q r => by simpa using h r
    have h₂ := affineSimplex_congr₃ (g := g) (g' := g) (o := v) (a := w) (b := 0) (c := 0)
      (o' := v') (a' := w) (b' := 0) (c' := 0) fun p q r => by simpa using h p
    simp only [add_zero] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have corner : ∀ {v : E}, g v = g o → affineSimplex g ![v, v, v] = affineSimplex g ![o, o, o] :=
    fun {v} h => by
      have h₁ := affineSimplex_congr₂ (g := g) (g' := g) (o := v) (a := 0) (b := 0) (o' := o)
        (a' := 0) (b' := 0) fun p q => by simpa using h
      simpa only [add_zero] using h₁
  have hb₀ : g (o + c) = g o := by simpa using hb 0
  have hc₀ : g (o + b) = g o := by simpa using hc 0
  have hw := corner (v := o + b + c) (by rw [← r]; simpa [hc₀] using hb 1)
  -- the three tetrahedra over one triangle
  have D : ∀ v, g v = g o → u (affineSimplex g ![o, o, v, o + b + c]) -
        u (affineSimplex g ![o, v, v, o + b + c]) +
          u (affineSimplex g ![o, v, o + b + c, o + b + c]) =
      u (affineSimplex g ![o, o, o, o + b + c]) +
          u (affineSimplex g ![o, o + b + c, o + b + c, o + b + c]) -
        (u (affineSimplex g ![o, o, o, v]) + u (affineSimplex g ![o, v, v, v])) -
        (u (affineSimplex g ![v, v, v, o + b + c]) +
          u (affineSimplex g ![v, o + b + c, o + b + c, o + b + c])) +
        x (affineSimplex g ![o, o, o]) ^ 2 := fun v hv => by
    have e₁ := square_affineSimplex (g := g) hu o o o v (o + b + c)
    have e₂ := square_affineSimplex (g := g) hu o v v v (o + b + c)
    have e₃ := square_affineSimplex (g := g) hu o v (o + b + c) (o + b + c) (o + b + c)
    have d₁ := cocycle_affineSimplex (g := g) hx o v v v
    have d₂ := cocycle_affineSimplex (g := g) hx v v v (o + b + c)
    rw [corner hv] at d₁ d₂
    rw [hw] at e₃
    linear_combination e₁ + e₂ + e₃ + x (affineSimplex g ![o, v, o + b + c]) *
      x (affineSimplex g ![o, o, o]) * h2 - x (affineSimplex g ![v, v, o + b + c]) * d₁ +
        x (affineSimplex g ![o, o, o]) * d₂
  have s₁ := congrArg u (side hb).1
  have s₂ := congrArg u (side hb).2
  have s₃ := congrArg u (side hc).1
  have s₄ := congrArg u (side hc).2
  simp only [cubeValue, add_zero, r] at s₁ s₂ ⊢
  linear_combination D (o + b) hc₀ - D (o + c) hb₀ + s₁ + s₂ - s₃ - s₄

/-! ### The twisted sphere -/

/-- **A twisted sphere sees no class with exact square.**  Let the map `A` of the plane be periodic
in the second coordinate and constant, with one value, on the lines `0` and `1` of the first one, so
that on the unit square it is a map of a sphere.  If the map `(t, a + b)` of the sphere and a circle
is homotopic to the map `(t, a)` through maps with the same periods, a cocycle `x` over `ℤ/2` whose
square is a coboundary has the value zero on the square of `A`. -/
theorem squareValue_eq_zero_of_twist {x : singularCochain T (ZMod 2) 2}
    {u : singularCochain T (ZMod 2) 3} (hx : singularCoboundary (ZMod 2) T (ZMod 2) 2 x = 0)
    (hu : singularCoboundary (ZMod 2) T (ZMod 2) 3 u =
      cochainCup (LinearMap.mul (ZMod 2) (ZMod 2)) 2 2 x x) {A : C(ℝ × ℝ, T)}
    {g : C(ℝ × ℝ × ℝ × ℝ, T)} (hA : A (1, 0) = A (0, 0))
    (hr₀ : ∀ t a b, g (t, a, 0, b) = A (t, a)) (hr₁ : ∀ t a b, g (t, a, 1, b) = A (t, a + b))
    (ht₀ : ∀ a r b, g (0, a, r, b) = g (0, 0, r, b))
    (ht₁ : ∀ a r b, g (1, a, r, b) = g (1, 0, r, b))
    (ha : ∀ t r b, g (t, 1, r, b) = g (t, 0, r, b))
    (hb : ∀ t a r, g (t, a, r, 1) = g (t, a, r, 0)) :
    squareValue x A 0 (1, 0) (0, 1) = 0 := by
  have hA₀ : ∀ a, A (0, a) = A (0, 0) := fun a => by rw [← hr₀ 0 a 0, ht₀, hr₀]
  have hA₁ : ∀ a, A (1, a) = A (0, 0) := fun a => by rw [← hr₀ 1 a 0, ht₁, hr₀, hA]
  have h2 : (2 : ZMod 2) = 0 := rfl
  have K := cubeValue_boundary (g := g) hu 0 (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1)
  have S := squareValue_boundary (g := g) hx 0 (1, 0, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1)
  -- the walls of the cube
  have k₁ : cubeValue u g (0 + (1, 0, 0, 0)) (0, 1, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1) = 0 :=
    (cubeValue_congr (g' := g) (o' := (1, 0, 0, 0)) (a' := 0) (b' := (0, 0, 1, 0))
      (c' := (0, 0, 0, 1)) fun p q r => by simp [ht₁]).trans
      (cubeValue_zero_left h2 hx hu (fun p => by simp [hb]) fun p => by simp [hr₀, hr₁, hA₁])
  have k₂ : cubeValue u g 0 (0, 1, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1) = 0 :=
    (cubeValue_congr (g' := g) (o' := 0) (a' := 0) (b' := (0, 0, 1, 0)) (c' := (0, 0, 0, 1))
      fun p q r => by simp [ht₀]).trans
      (cubeValue_zero_left h2 hx hu (fun p => by simp [hb]) fun p => by simp [hr₀, hr₁, hA₀])
  have k₃ : cubeValue u g (0 + (0, 1, 0, 0)) (1, 0, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1) =
      cubeValue u g 0 (1, 0, 0, 0) (0, 0, 1, 0) (0, 0, 0, 1) :=
    cubeValue_congr fun p q r => by simp [ha]
  have k₄ : cubeValue u g (0 + (0, 0, 1, 0)) (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 0, 1) = 0 :=
    cubeValue_eq_zero_of_symm fun p q r => by simp [hr₁, add_comm]
  have k₅ : cubeValue u g 0 (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 0, 1) = 0 := by
    have h := cubeValue_zero_left (g := g) (o := 0) (b := (1, 0, 0, 0)) (c := (0, 1, 0, 0)) h2 hx
      hu (fun p => by simp [ha]) fun p => by simp [hr₀, hA₀, hA₁]
    refine (cubeValue_congr (g' := g) (o' := 0) (a' := (1, 0, 0, 0)) (b' := (0, 1, 0, 0)) (c' := 0)
      fun p q r => by simp [hr₀]).trans (Eq.trans ?_ h)
    simp only [cubeValue]
    ring
  have k₆ : cubeValue u g (0 + (0, 0, 0, 1)) (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) =
      cubeValue u g 0 (1, 0, 0, 0) (0, 1, 0, 0) (0, 0, 1, 0) :=
    cubeValue_congr fun p q r => by simp [hb]
  -- the squares
  have s₁ : squareValue x g 0 (1, 0, 0, 0) (0, 1, 0, 0) = squareValue x A 0 (1, 0) (0, 1) :=
    squareValue_congr fun p q => by simp [hr₀]
  have s₂ : squareValue x g (0 + (0, 0, 1, 0) + (0, 0, 0, 1)) (1, 0, 0, 0) (0, 1, 0, 0) =
      squareValue x A 0 (1, 0) (0, 1) :=
    squareValue_congr fun p q => by simp [hb, hr₁]
  have s₃ : squareValue x g (0 + (0, 0, 1, 0)) (1, 0, 0, 0) (0, 0, 0, 1) =
      squareValue x A 0 (1, 0) (0, 1) :=
    squareValue_congr fun p q => by simp [hr₁]
  have s₄ : squareValue x g (0 + (1, 0, 0, 0) + (0, 1, 0, 0)) (0, 0, 1, 0) (0, 0, 0, 1) =
      squareValue x g (0 + (1, 0, 0, 0)) (0, 0, 1, 0) (0, 0, 0, 1) :=
    squareValue_congr fun p q => by simp [ht₁]
  have s₅ : squareValue x g (0 + (0, 0, 0, 1)) (1, 0, 0, 0) (0, 0, 1, 0) =
      squareValue x g 0 (1, 0, 0, 0) (0, 0, 1, 0) :=
    squareValue_congr fun p q => by simp [hb]
  have s₆ : squareValue x g (0 + (1, 0, 0, 0) + (0, 0, 1, 0)) (0, 1, 0, 0) (0, 0, 0, 1) = 0 :=
    (squareValue_congr (g' := A) (o' := 0) (a' := 0) (b' := 0)
      fun p q => by simp [Prod.zero_eq_mk, hr₁, hA₁]).trans (squareValue_zero_right hx (by simp))
  have s₇ : squareValue x g 0 (1, 0, 0, 0) (0, 0, 0, 1) = 0 :=
    (squareValue_congr (g' := g) (o' := 0) (a' := (1, 0, 0, 0)) (b' := 0)
      fun p q => by simp [hr₀]).trans
      (squareValue_zero_right hx (by simp [Prod.zero_eq_mk, hr₀, hA]))
  have s₈ : squareValue x g 0 (0, 1, 0, 0) (0, 0, 1, 0) = 0 := by
    rw [squareValue_swap, neg_eq_zero]
    exact (squareValue_congr (g' := g) (o' := 0) (a' := (0, 0, 1, 0)) (b' := 0)
      fun p q => by simp [ht₀]).trans
      (squareValue_zero_right hx (by simp [Prod.zero_eq_mk, hr₀, hr₁]))
  have s₉ : squareValue x g 0 (0, 1, 0, 0) (0, 0, 0, 1) = 0 :=
    (squareValue_congr (g' := A) (o' := 0) (a' := 0) (b' := 0)
      fun p q => by simp [Prod.zero_eq_mk, hr₀, hA₀]).trans (squareValue_zero_right hx (by simp))
  rw [k₁, k₂, k₃, k₄, k₅, k₆, s₁, s₂, s₄, s₆, s₇, s₈, s₉] at K
  rw [s₃, s₅, s₇] at S
  have key : ∀ q s n : ZMod 2, q * s + n * q = 0 → s - n - q = 0 → q = 0 := by decide
  exact key _ (squareValue x g (0 + (1, 0, 0, 0)) (0, 0, 1, 0) (0, 0, 0, 1))
    (squareValue x g 0 (0, 0, 1, 0) (0, 0, 0, 1)) (by linear_combination -K)
    (by linear_combination S)

end AlgebraicTopology
