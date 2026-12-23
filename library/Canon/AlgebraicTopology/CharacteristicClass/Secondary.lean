import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil
import Canon.AlgebraicTopology.ComplexOriented.ComplexCobordism
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

open Bundle Module TopPair CategoryTheory Opposite SequentialPrespectrum
open scoped Manifold ContDiff

noncomputable section

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
  [∀ x : M, Fact (finrank ℝ (TangentSpace I x) = 2)]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (o : ∀ x : M, Orientation ℝ (TangentSpace I x) (Fin 2))

/-- The Gauss–Bonnet `2`-form `Ω₁₂` of an oriented Riemannian surface: for the Levi-Civita
connection `cov` (metric, torsion-free), `Ω₁₂(v, w) = ⟨K(v, w) e₁, e₂⟩`, the `(1, 2)` entry of
the curvature matrix (`K(v, w) eᵢ = Σⱼ Ωᵢⱼ(v, w) eⱼ`) in the oriented orthonormal frame `e₁, e₂`
of `T_x M`; `K(v, w)` is the curvature tensor on extensions of `v, w, e₁`. The surface and its
metric are smooth (the usual setting): at lower regularity `hmet`, `htor` do not pin `cov` on
the section `cov (extend e₁) (Y ·)` that the curvature differentiates again.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Example 4.2.14.
Catalogue: ht-def-gaussian-curvature. -/
def gaussBonnetForm
    (hmet : IsMetricCompatible (I := I) (M := M) (F := E) (V := TangentSpace I) (by exact cov))
    (htor : cov.torsion = 0) (x : M) (v w : TangentSpace I x) : ℝ :=
  inner ℝ (cov.extDerivOneForm
      (cov (FiberBundle.extend E (x := x) ((o x).finOrthonormalBasis two_pos Fact.out 0)))
      (FiberBundle.extend E (x := x) v) (FiberBundle.extend E (x := x) w) x)
    ((o x).finOrthonormalBasis two_pos Fact.out 1)

/-- The Gaussian curvature `K` of an oriented Riemannian surface: the function with
`Ω₁₂ = K dA`, `dA = -θ₁ ∧ θ₂ = -ω` the oriented area form (Milnor–Stasheff's sign), read off on
the oriented orthonormal frame: `K(x) = Ω₁₂(e₁, e₂) / dA(e₁, e₂)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Example 4.2.14.
Catalogue: ht-def-gaussian-curvature. -/
def gaussianCurvature
    (hmet : IsMetricCompatible (I := I) (M := M) (F := E) (V := TangentSpace I) (by exact cov))
    (htor : cov.torsion = 0) (x : M) : ℝ :=
  cov.gaussBonnetForm o hmet htor x ((o x).finOrthonormalBasis two_pos Fact.out 0)
      ((o x).finOrthonormalBasis two_pos Fact.out 1) /
    -(o x).areaForm ((o x).finOrthonormalBasis two_pos Fact.out 0)
      ((o x).finOrthonormalBasis two_pos Fact.out 1)

end CovariantDerivative

namespace DeRham

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A transversely oriented codimension-one foliation of `M`, through a defining form: a smooth
nowhere-zero `1`-form `θ` (the foliation is `ker θ`) with a smooth `1`-form `η` such that
`dθ = θ ∧ η` (Frobenius integrability `θ ∧ dθ = 0`, with the choice of `η` recorded), where
`(θ ∧ η)(v₀, v₁) = θ(v₀) η(v₁) - θ(v₁) η(v₀)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1, Theorem 3.2.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
structure CodimOneFoliation where
  /-- The defining `1`-form `θ`. -/
  form : smoothForms I M 1
  /-- `θ` vanishes nowhere. -/
  form_ne_zero (x : M) : form.1 x ≠ 0
  /-- The `1`-form `η` with `dθ = θ ∧ η`. -/
  connForm : smoothForms I M 1
  /-- `dθ = θ ∧ η`. -/
  extDeriv_form : extDerivOn I M 1 form = fun x => ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (form.1 x)).smulRight
      (connForm.1 x))

variable {I M}

/-- The Godbillon–Vey form `η ∧ dη` of a codimension-one foliation `dθ = θ ∧ η`, the `3`-form
`(η ∧ dη)(v₀, v₁, v₂) = Σᵢ (-1)ⁱ η(vᵢ) dη(v₀, …, v̂ᵢ, …, v₂)`.
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1, Theorem 3.2.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
def CodimOneFoliation.godbillonVeyForm (F : CodimOneFoliation I M) :
    M → E [⋀^Fin 3]→L[ℝ] ℝ :=
  fun x => ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm (F.connForm.1 x)).smulRight
      (extDerivOn I M 1 F.connForm x))

open scoped Classical in
/-- The Godbillon–Vey class `gv = [η ∧ dη] ∈ H³_{DR}(M)`, the secondary characteristic class of a
codimension-one foliation (the primary forms vanish by integrability);
Original citation: Milnor, Stasheff, Characteristic Classes.
See more: Hurder–Langevin, Dynamics and the Godbillon-Vey class of C^1 foliations, arXiv:1403.0494,
§3.1, Theorem 3.2.
Catalogue: ht-def-secondary-characteristic-classes-from-differential-forms. -/
def CodimOneFoliation.godbillonVeyClass (F : CodimOneFoliation I M) : cohomology I M 3 :=
  if h : F.godbillonVeyForm ∈ closedForms I M 3 then
    ⟨(exactForms I M 3).mkQ _, Submodule.mem_map_of_mem h⟩
  else 0

end DeRham
