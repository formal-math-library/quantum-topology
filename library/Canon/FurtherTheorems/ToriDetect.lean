/-
The framed torus that detects invertibility of once-extended field theories.
-/
import Canon.HigherCat.InvertibleTheory
import Canon.Lemmas.FurtherTheorems.ToriDetect.StructuredTorus
import Mathlib.Analysis.Complex.Isometry

/-!
# The framed torus that detects invertibility

A `d`-framing of the torus of dimension `d - 1` trivialises the sum of its tangent bundle and a
line. A point `x` of `X` and a frame of the fibre of `E` over `x` turn such a framing into an
`(X, E)`-structure. This file defines the torus with the structure that comes from the framing which
bounds along the first circle and is the one of a Lie group along the others, as a 1-morphism of the
once-extended bordisms of dimension `d`. It also says when a field theory has an invertible value
there for each component of `X`.

## Main definitions

* `FurtherTheorems.ToriDetect.framedTorus F x b`: the torus with this structure.
* `FurtherTheorems.ToriDetect.HasInvertibleFramedTorusValues Z`: the values of `Z` there are invertible.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord

noncomputable section

namespace FurtherTheorems.ToriDetect

variable {k m : ℕ}

/-- The framing `θ₊₁ × θ_Lie` of the torus `(S¹)^(k+1)` at the points with first coordinate `z`: an
isomorphism from the tangent space plus a line to `ℂ × ℝ^k`. A tangent vector is given by its speeds
`w` along the circles and a vector of the line by its speed `s`.

On the first circle and the line it is the framing of the circle as the boundary of the unit disc in
`ℂ`: the tangent vector `w₀ i z` goes to itself and the unit vector of the line to the inward normal
`-z`. On each other circle it is the framing of a Lie group, the speed. -/
def torusFraming (z : Circle) : ((Fin (k + 1) → ℝ) × ℝ) ≃ₗ[ℝ] ℂ × (Fin k → ℝ) :=
  LinearEquiv.trans
    { toFun := fun u => (u.1 0 * Complex.I - u.2, fun i => u.1 i.succ)
      map_add' := fun u v => Prod.ext (by simp; ring) rfl
      map_smul' := fun c u => Prod.ext (by simp; ring) rfl
      invFun := fun v => (Fin.cons v.1.im v.2, -v.1.re)
      left_inv := fun u => Prod.ext (funext (Fin.cases (by simp) (by simp))) (by simp)
      right_inv := fun v => Prod.ext (by apply Complex.ext <;> simp) (by simp) }
    ((rotation z).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ (Fin k → ℝ)))

/-- The framing depends continuously on the point. -/
theorem continuous_torusFraming :
    Continuous fun q : (Fin (k + 1) → Circle) × ((Fin (k + 1) → ℝ) × ℝ) =>
      torusFraming (q.1 0) q.2 :=
  Continuous.prodMk (f := fun q : (Fin (k + 1) → Circle) × ((Fin (k + 1) → ℝ) × ℝ) =>
    (q.1 0 : ℂ) * (q.2.1 0 * Complex.I - q.2.2)) (by fun_prop)
    (by fun_prop : Continuous fun q : (Fin (k + 1) → Circle) × ((Fin (k + 1) → ℝ) × ℝ) =>
      fun i : Fin k => q.2.1 i.succ)

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The torus `(S¹)^m` as a 1-morphism of the bordisms of dimension `1 + m` from the empty manifold
to itself, with a structure that lies over the point `x` and is given by isomorphisms `g z` from the
tangent spaces at the points `z`, plus a line, to the fibre over `x`.

The manifold is `(S¹)^m × (-1, 1)` in `ℂ^m × ℝ²`, at the value `0` of the first direction, where the
intervals are `[-2, -1]` and `[1, 2]`; in the second direction the interval is `[-1, 1]`. The tangent
vector with the speeds `w` along the circles is the vector of `ℂ^m` with the components `w_j i z_j`. -/
def structuredTorus (x : X) (g : (Fin m → Circle) → (((Fin m → ℝ) × ℝ) ≃ₗ[ℝ] E x))
    (hg : Continuous fun q : (Fin m → Circle) × ((Fin m → ℝ) × ℝ) => g q.1 q.2) :
    ((((PBordStrGamma F E (1 + m) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌ :=
  ⟨(Torus.lieCuts, fun _ =>
    {q | ∃ (z : Fin m → Circle) (t : Set.Ioo (-1 : ℝ) 1) (w : Fin m → ℝ) (s : ℝ),
      q = (((extendZero (m + m) (realCoords fun i => z i), ![0, (t : ℝ)], ExtSimplex.vertex 0),
        (extendZero (m + m) (realCoords fun i => w i * Complex.I * z i), ![0, s])),
        TotalSpace.mk' F x (g z (w, s)))}),
    ⟨m + m, fun _ => ⟨(torusModel (fun _ => planeCoords) contDiff_const
        (fun _ => planeCoords_injective) (fun _ => x) continuous_const (fun _ => g)
        ((FiberBundle.totalSpaceMk_isInducing F E x).continuous.comp
          (hg.comp continuous_snd))).strSimplex Torus.lieCuts (fun _ => 0) contDiff_const
      (fun _ => (0 : Set.Icc (0 : ℝ) 1).2) (fits_torusModel_lieCuts 0), rfl,
      (Model.graphInf_strSimplex _ _ _ _).trans (graph_torusModel 0)⟩⟩,
    Subsingleton.pairwise⟩

/-- **The torus that detects invertibility**, `(T^(k+1), x_*(θ₊₁ × θ_Lie))`, as a 1-morphism of the
bordisms of dimension `1 + (k + 1)` from the empty manifold to itself. It is the torus `(S¹)^(k+1)`
with the product of the framing that bounds on the first circle and the framings of a Lie group on
the others. The frame `b` of the fibre of `E` over the point `x` of `X` carries this framing to an
`(X, E)`-structure, whose map to `X` is constant.

See more: schommer-pries-tori-detect-invertibility p.4
See more: schommer-pries-tori-detect-invertibility p.19
See more: schommer-pries-tori-detect-invertibility p.17
Convention: θ₊₁ takes the line to the inward normal of the disc, as for an incoming boundary (p. 19); x_* is taken for one frame b over x, the choice of a point of EO(d) that the source makes for it. -/
def framedTorus (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x) :
    ((((PBordStrGamma F E (1 + (k + 1)) (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))))) _⦋0⦌ :=
  structuredTorus F x (fun z => (torusFraming (z 0)).trans b.toLinearEquiv)
    (b.continuous.comp continuous_torusFraming)

variable {F}

/-- The once-extended field theory `Z`, a symmetric monoidal functor on the bordisms of dimension
`1 + (k + 1)` with an `(X, E)`-structure cut along two directions, has **invertible values at the
framed tori**: for each component of `X`, the value of `Z` at the torus `(T^(k+1), x_*(θ₊₁ × θ_Lie))`
for a point `x` of the component is an invertible 1-morphism, one with an inverse up to invertible
2-morphisms. So a single structure on the torus is asked for each component.

See more: schommer-pries-tori-detect-invertibility p.28
See more: schommer-pries-tori-detect-invertibility p.4
Convention: one point x and one frame over x in each path component, the least that the condition for each [x] ∈ π₀X can ask; category number 2. -/
def HasInvertibleFramedTorusValues {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
    (Z : (symmMonoidalFun (PBordStrGamma F E (1 + (k + 1)) (1 + 1)) C).Obj) : Prop :=
  ∀ c : ZerothHomotopy X, ∃ (x : X) (b : (ℂ × (Fin k → ℝ)) ≃L[ℝ] E x),
    ZerothHomotopy.mk x = c ∧ IsInvertible ((C.obj (1 : ℕ)).cellLine 1)
      ((symmMonoidalFun.evalAt C _ (framedTorus F x b)).app (op ⦋0⦌) Z)

end FurtherTheorems.ToriDetect
