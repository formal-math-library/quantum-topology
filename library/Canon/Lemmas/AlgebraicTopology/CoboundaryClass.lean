/-
The class of the coboundary of a function in the first relative cohomology of a pair.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Lemmas.AlgebraicTopology.RelativeMap
import Canon.Lemmas.AlgebraicTopology.RelativePath

/-!
# The coboundary class of a function

Let `S` be a subset of a space `X` in which two points joined by a path of `S` are equal, such
as a finite set of closed points.  The coboundary of every function `g : X → A`, seen as a
`0`-cochain, vanishes on the singular simplices of `S`, so it is a relative cocycle of the pair
`(X, S)`.  Its class in `H^1(X, S; A)` is the image of the restriction of `g` to `S` under the
connecting homomorphism `H^0(S; A) → H^1(X, S; A)`: it takes the value `0` on every loop and
the value `g y - g x` on every path from a point `x` of `S` to a point `y` of `S`.

## Main definitions and results

* `AlgebraicTopology.functionCochain`: the `0`-cochain of a function.
* `AlgebraicTopology.relativeCohomology.coboundaryClass`: the class of its coboundary.
* `AlgebraicTopology.relativeCohomology.evalLoop_coboundaryClass`,
  `AlgebraicTopology.relativeCohomology.evalPath_coboundaryClass`: its values on loops and on
  paths between points of `S`.
* `AlgebraicTopology.relativeCohomology.map_coboundaryClass`: its pull-back is the coboundary
  class of the composed function.
* `AlgebraicTopology.relativeCohomology.coboundaryClass_eq_zero`: it vanishes when the function
  is constant along paths.
* `AlgebraicTopology.relativeCohomology.evalPath_eq_add_evalLoop`: the values of a class on two
  paths with the same ends differ by its value on the loop which they form.
-/

universe u v w

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- The singular `0`-cochain of a function on `X`: its value on the simplex at a point is the
value of the function at the point. -/
noncomputable def functionCochain (g : X → A) : singularCochain X A 0 :=
  fun v => g (SingularSimplex.toMap v default)

variable {A} in
omit [AddCommGroup A] in
/-- The cochain of a function takes, on the simplex at a point, the value of the function. -/
theorem functionCochain_vertexAt (g : X → A) (x : X) :
    functionCochain A g (SingularSimplex.vertexAt x) = g x := by
  rw [functionCochain, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
  rfl

variable {A} in
/-- The pull-back of the cochain of a function is the cochain of the composed function. -/
theorem singularCochainMap_functionCochain (f : C(X, Y)) (g : Y → A) :
    singularCochainMap R A 0 f (functionCochain A g) = functionCochain A (g ∘ f) := by
  funext v
  rfl

variable {A} in
/-- The coboundary of the cochain of a function is a relative cocycle of every pair `(X, S)` in
which two points of `S` joined by a path of `S` are equal. -/
theorem singularCoboundary_functionCochain_mem {S : Set X}
    (hS : ∀ x y : S, Joined x y → x = y) (g : X → A) :
    singularCoboundary R X A 0 (functionCochain A g) ∈ relativeCocycles R X A S 1 :=
  ⟨LinearMap.mem_ker.2 (singularCochainMap_restrict_singularCoboundary_zero R hS _),
    mem_singularCocycles_iff.2 (singularCoboundary_sq_apply R X A 0 _)⟩

namespace relativeCohomology

variable {A}

/-- The **coboundary class** of a function `g : X → A` in `H^1(X, S; A)`, for a subset `S` in
which two points joined by a path of `S` are equal: the class of the coboundary of `g`, which
is the image of the restriction of `g` to `S` under the connecting homomorphism of the pair. -/
noncomputable def coboundaryClass {S : Set X} (hS : ∀ x y : S, Joined x y → x = y)
    (g : X → A) : relativeCohomology R X A S 1 :=
  Submodule.Quotient.mk ⟨_, singularCoboundary_functionCochain_mem R hS g⟩

/-- The coboundary class of a function vanishes on every loop. -/
theorem evalLoop_coboundaryClass {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) (g : X → A)
    {x : X} (γ : Path x x) : evalLoop R A S γ (coboundaryClass R hS g) = 0 := by
  rw [coboundaryClass, evalLoop_mk]
  change singularCoboundary R X A 0 (functionCochain A g) (SingularSimplex.ofPath γ) = 0
  rw [singularCoboundary_zero_ofPath, sub_self]

/-- The value of the coboundary class of a function `g` on a path from a point `x` of `S` to a
point `y` of `S` is `g y - g x`. -/
theorem evalPath_coboundaryClass {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) (g : X → A)
    {x y : X} (hx : x ∈ S) (hy : y ∈ S) (γ : Path x y) :
    evalPath R A S hx hy γ (coboundaryClass R hS g) = g y - g x := by
  rw [coboundaryClass, evalPath_mk]
  change singularCoboundary R X A 0 (functionCochain A g) (SingularSimplex.ofPath γ) = _
  rw [singularCoboundary_zero_ofPath, functionCochain_vertexAt, functionCochain_vertexAt]

/-- The pull-back of the coboundary class of a function along a map of pairs is the coboundary
class of the composed function. -/
theorem map_coboundaryClass {S : Set X} {T : Set Y} (hS : ∀ x y : S, Joined x y → x = y)
    (hT : ∀ x y : T, Joined x y → x = y) (f : C(X, Y)) (hf : Set.MapsTo f S T) (g : Y → A) :
    map R A 1 f hf (coboundaryClass R hT g) = coboundaryClass R hS (g ∘ f) := by
  rw [coboundaryClass, map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change singularCochainMap R A 1 f (singularCoboundary R Y A 0 (functionCochain A g)) =
    singularCoboundary R X A 0 (functionCochain A (g ∘ f))
  rw [singularCochainMap_singularCoboundary, singularCochainMap_functionCochain]

/-- The coboundary class of a function which takes the same value at any two points joined by
a path is zero. -/
theorem coboundaryClass_eq_zero {S : Set X} (hS : ∀ x y : S, Joined x y → x = y) {g : X → A}
    (hg : ∀ x y : X, Joined x y → g x = g y) : coboundaryClass R hS g = 0 := by
  have h0 : singularCoboundary R X A 0 (functionCochain A g) = 0 :=
    mem_singularCocycles_iff.1 <| (mem_singularCocycles_zero_iff (R := R)).2 fun x y hxy => by
      rw [functionCochain_vertexAt, functionCochain_vertexAt, hg x y hxy]
  rw [coboundaryClass, Submodule.Quotient.mk_eq_zero]
  change singularCoboundary R X A 0 (functionCochain A g) ∈ relativeCoboundaries R X A S 1
  rw [h0]
  exact Submodule.zero_mem _

variable {R}

/-- The values of a relative class on two paths with the same ends in `S` differ by the value
of the class on the loop formed by the first path followed by the second one reversed. -/
theorem evalPath_eq_add_evalLoop (S : Set X) {x y : X} (hx : x ∈ S) (hy : y ∈ S)
    (γ δ : Path x y) (c : relativeCohomology R X A S 1) :
    evalPath R A S hx hy γ c = evalPath R A S hx hy δ c + evalLoop R A S (γ.trans δ.symm) c := by
  induction c using Submodule.Quotient.induction_on with
  | H φ =>
    have hφ := relativeCocycles_mem_oneCocycles S φ
    change (φ : singularCochain X A 1) (SingularSimplex.ofPath γ) =
      (φ : singularCochain X A 1) (SingularSimplex.ofPath δ) +
        (φ : singularCochain X A 1) (SingularSimplex.ofPath (γ.trans δ.symm))
    rw [SingularCochain.map_ofPath_trans hφ, SingularCochain.map_ofPath_symm hφ]
    abel

end relativeCohomology

end AlgebraicTopology
