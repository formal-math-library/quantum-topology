/-
Morse functions, pseudo-gradients and splittings.
-/
import Canon.Manifold.Morse
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Morse functions, pseudo-gradients and splittings

Pseudo-gradients of Morse functions, with their normal form at the critical points, and functions
whose zero level separates the critical points of low index from the others transversely to such a
field.

## Main definitions

* `Export.Manifold.IsMorseFunction n f`: a smooth function with non-degenerate critical points only;
* `Export.Manifold.IsPseudoGradient n f X`: `f` increases along `X` away from the critical points,
  and near each of them `X` is the Euclidean gradient of `f` in a Morse chart;
* `Export.Manifold.IsSplitting f X h`: the zero level of `h` is transverse to `X` and separates the
  critical points of index at most one from those of index at least two.
-/

open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Export.Manifold

variable (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A **Morse function** on a smooth manifold without boundary is a smooth real function all of
whose critical points are non-degenerate.

See more: standard textbooks -/
structure IsMorseFunction [IsManifold (𝓡 n) ∞ M] (f : M → ℝ) : Prop where
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f
  /-- Every critical point is non-degenerate. -/
  nondegenerate : ∀ p, IsCriticalPoint (𝓡 n) f p → IsNondegenerateCriticalPointB (𝓡 n) f p

/-- A **pseudo-gradient** adapted to a Morse function `f` is a smooth vector field `X` along which
`f` increases at every point that is not critical and which has the normal form of a gradient at
each critical point `p`: on the domain of some smooth chart centred at `p`, with coordinates
`yᵢ`, the function is `f p + ∑ εᵢ yᵢ²` with every `εᵢ = ±1` and the field has the components
`2 εᵢ yᵢ`, those of the gradient of that sum for the standard inner product.

See more: juhasz-tqft-via-surgery p.11 ; juhasz-tqft-via-surgery p.12 ; standard
Convention: Definition 2.10 without boundary for the cobordism, not oriented, so charts carry no orientation (negating a coordinate makes one positive); signs `εᵢ` in any order (permuting coordinates orders them). No sutures, no auxiliary metric. `f` increases along `X` (Audin–Damian: `-X`). -/
structure IsPseudoGradient [IsManifold (𝓡 n) ∞ M] (f : M → ℝ)
    (X : ∀ x : M, TangentSpace (𝓡 n) x) : Prop where
  /-- The function is a Morse function. -/
  isMorseFunction : IsMorseFunction n f
  /-- The field is smooth. -/
  contMDiff_field :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)
  /-- The function increases along the field away from the critical points. -/
  pos : ∀ x, ¬IsCriticalPoint (𝓡 n) f x → (0 : ℝ) < mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x (X x)
  /-- Near a critical point the field is the Euclidean gradient of `f` in a Morse chart. -/
  normal_form : ∀ p, IsCriticalPoint (𝓡 n) f p →
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M, ∃ ε : Fin n → ℝ,
      p ∈ e.source ∧ e p = 0 ∧ (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ x ∈ e.source,
        f x = f p + ∑ i, ε i * e x i ^ 2 ∧
          mfderiv (𝓡 n) (𝓡 n) e x (X x) = WithLp.toLp 2 fun i => 2 * ε i * e x i

variable {n} in
/-- A pseudo-gradient vanishes at the critical points: its components in a Morse chart are zero
at the centre, and the differential of a chart is injective. -/
theorem IsPseudoGradient.eq_zero [IsManifold (𝓡 n) ∞ M] {f : M → ℝ}
    {X : ∀ x : M, TangentSpace (𝓡 n) x} (h : IsPseudoGradient n f X) (p : M)
    (hp : IsCriticalPoint (𝓡 n) f p) : X p = 0 := by
  obtain ⟨e, he, ε, hpe, hep, -, hform⟩ := h.normal_form p hp
  have hd : e.MDifferentiable (𝓡 n) (𝓡 n) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
  refine hd.mfderiv_injective hpe (((hform p hpe).2.trans ?_).trans (map_zero _).symm)
  exact (congrArg (WithLp.toLp 2) (funext fun i => by simp [hep])).trans (WithLp.toLp_zero 2)

/-- A **splitting** of a pseudo-gradient `X` of a Morse function `f` on a smooth three-manifold is
a surface that separates the pair `(f, X)`, given by a defining function `h`: the field `X` is
transverse to the zero level of `h`, crossing it from the negative to the positive side; the
critical points of index at most one lie on the negative side and those of index at least two on
the positive side. The zero level is then a regular level, met at most once by each orbit.

See more: jtz-naturality-mapping-class p.41 ; jtz-naturality-mapping-class p.42
Original citation: Milnor, Lectures on the h-Cobordism Theorem.
See more: Juhász, Thurston, Zemke, Naturality and mapping class groups in Heegaard Floer homology,
arXiv:1210.4996, Definition 6.3 ; jtz-naturality-mapping-class p.40 ; standard
Convention: `Σ = {h = 0}`, `M₋ = {h ≤ 0}`, `M₊ = {h ≥ 0}`. `X` crosses `Σ` towards `M₊` only: `v` is the outward normal of `M₋` (p.41) and `Σ` positively transverse (p.42); were a component crossed backwards (nested spheres), the lemma that a flow line meets `Σ` exactly once would be false. No boundary, hence no sutures; `f` is Morse, so the low points are those of index 0, 1; `X` is a pseudo-gradient. `Σ` may be empty. -/
structure IsSplitting {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (f : M → ℝ) (X : ∀ x : M, TangentSpace (𝓡 3) x) (h : M → ℝ) : Prop where
  /-- The field is a pseudo-gradient of the function that is split. -/
  isPseudoGradient : IsPseudoGradient 3 f X
  /-- The function is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h
  /-- The field is transverse to the zero level and points to the positive side. -/
  pos : ∀ x, h x = 0 → (0 : ℝ) < mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x (X x)
  /-- The critical points of index at most one are on the negative side. -/
  neg_of_index_le_one : ∀ p, IsCriticalPoint (𝓡 3) f p → morseIndexB (𝓡 3) f p ≤ 1 → h p < 0
  /-- The critical points of index at least two are on the positive side. -/
  pos_of_two_le_index : ∀ p, IsCriticalPoint (𝓡 3) f p → 2 ≤ morseIndexB (𝓡 3) f p → 0 < h p

end Export.Manifold
