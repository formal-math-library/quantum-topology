/-
Generators and admissibility of a diagram with analytic data for a Spin^c structure.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.HeegaardFloer.SpinAdmissible
import Canon.HeegaardFloer.SpinClass

/-!
# Diagrams with analytic data and a `Spin^c` structure

## Main definitions

* `HeegaardFloer.AnalyticDiagram.spinGenerators D s`: the generators `x` with `s_z(x) = s`.
* `HeegaardFloer.AnalyticDiagram.IsAdmissibleFor D f s`: the admissibility for `s` that the
  flavour `f` needs.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The set `S` of the *generators of the* `Spin^c` *structure* `s`: the points `x` of
`T_α ∩ T_β` with `s_z(x) = s`, for some numbering of the tuple `x`.

See more: ozsvath-szabo-holomorphic-disks p.33
Convention: a generator with no class, or with the class `s` for one numbering, is in the set exactly in the second case; that each generator has one class is not used. -/
def spinGenerators (s : Manifold.VectorFieldClass (𝓡 3) M) : Set D.Generator :=
  {x | ∃ p : Fin (D.genus + 1 - 1) → D.Surface, SymmetricProductSpace.mk p = x.1 ∧
    IsGeneratorSpinClass D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) (D.inclusion ∘ p) s}

/-- The diagram is *admissible for the `Spin^c` structure `s` as the flavour `f` asks*: weakly for
hat and `+`, and strongly for `-` and `∞`, the flavours with a negative level.

See more: ozsvath-szabo-holomorphic-disks p.37 ; ozsvath-szabo-holomorphic-disks p.40
Convention: the flavours with a negative level are `-` and `∞`. -/
def IsAdmissibleFor (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  ((-1 : ℤ) ∈ f.levels →
      IsStronglyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s) ∧
    ((-1 : ℤ) ∉ f.levels →
      IsWeaklyAdmissible o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) (D.inclusion D.basepoint) s)

end HeegaardFloer.AnalyticDiagram
