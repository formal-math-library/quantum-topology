import Mathlib.Algebra.GroupWithZero.Action.End
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Gauge groups and orbifolds for singular instantons

The adjoint action of `SO(3) = SU(2)/{±1}` on `SU(2)`, the determinant-1 gauge group of an
`SO(3)`-bundle, and four-dimensional orbifolds with cone angle `π` along a surface.
-/

open scoped ContDiff

namespace InstantonFloer

abbrev SU2 := Matrix.specialUnitaryGroup (Fin 2) ℂ

instance : ContinuousInv SU2 :=
  ⟨by
    have : Continuous fun A : SU2 => (⟨star (A : Matrix (Fin 2) (Fin 2) ℂ), (star A).2⟩ : SU2) :=
      continuous_subtype_val.star.subtype_mk _
    exact this⟩

abbrev PU2 := SU2 ⧸ Subgroup.center SU2

def adSU2 : PU2 →* MulAut SU2 :=
  QuotientGroup.lift _ MulAut.conj fun z hz => MonoidHom.mem_ker.2 <| MulEquiv.ext fun h => by
    simp only [MulAut.conj_apply, ← Subgroup.mem_center_iff.1 hz h, mul_inv_cancel_right,
      MulAut.one_apply]

instance : MulDistribMulAction PU2 SU2 := MulDistribMulAction.compHom SU2 adSU2

@[simp] theorem smul_SU2_def (k : PU2) (h : SU2) : k • h = adSU2 k h := rfl

variable (P : Type) [TopologicalSpace P] [MulAction PU2 P]

/-- The determinant-1 gauge group `G(P)` of a principal `SO(3)`-bundle with total space `P`: the
continuous maps `g : P → SU(2)` with `g (k • q) = k g(q) k⁻¹` for every `k` in
`SO(3) = SU(2)/{±1}`, a group under pointwise multiplication.  Such a map gives the section of
the bundle of groups `P ×_{SO(3)} SU(2)` over the orbit space that takes the orbit of `q` to the
class of `(q, g q)`.  For a principal bundle, that is a free action whose translation map is
continuous, this is a bijection with all continuous sections of that bundle.

See more: standard textbooks
Convention: a section of P ×_{SO(3)} SU(2) is given as the equivariant map P → SU(2) it corresponds to; the bundle is given by its total space P, on which SO(3) = SU(2)/{±1} acts on the left (k • q is q·k⁻¹ for a right action), the base being the orbit space; freeness and local triviality are not asked, and without them the maps are the definition. -/
def detOneGaugeGroup : Subgroup (P → SU2) where
  carrier := {g | Continuous g ∧ ∀ (k : PU2) q, g (k • q) = adSU2 k (g q)}
  one_mem' := ⟨continuous_const, fun k _ => (map_one (adSU2 k)).symm⟩
  mul_mem' hf hg := ⟨hf.1.mul hg.1, fun k q => by simp only [Pi.mul_apply, hf.2, hg.2, map_mul]⟩
  inv_mem' hf := ⟨hf.1.inv, fun k q => by simp only [Pi.inv_apply, hf.2, map_inv]⟩

/-- The space `X` as a four-dimensional Riemannian orbifold with cone angle `π` along `S`, given by
its charts.  Every point `x` of `X` is the centre of a chart `ℂ × ℂ → X`, on which there is a
smooth Riemannian metric.

* For `x` off `S` the chart is an open embedding that misses `S`, so that off `S` the space is a
  smooth manifold with a Riemannian metric.
* For `x` on `S` the chart is open and identifies `(a, w)` with `(a, -w)` and nothing else, the
  points of `S` have `w = 0`, and the metric is invariant under this reflection.
* Two points of charts over one point of `X` have neighbourhoods that a smooth isometry over `X`
  identifies.

On a smooth manifold `Manifold.IsConeAnglePiMetric` is the condition for the metric off `S`.

See more: kronheimer-mrowka-unknot-detector p.20
Convention: `X` may be any space and `S` any subset with such charts; in the source `X` is a closed oriented 4-manifold and `S` a closed surface. -/
structure ConeAngleOrbifold (X : Type) [TopologicalSpace X] (S : Set X) where
  /-- The chart with centre `x`. -/
  chart : X → ℂ × ℂ → X
  continuous_chart : ∀ x, Continuous (chart x)
  isOpenMap_chart : ∀ x, IsOpenMap (chart x)
  chart_zero : ∀ x, chart x 0 = x
  injective_chart : ∀ x ∉ S, Function.Injective (chart x)
  chart_notMem : ∀ x ∉ S, ∀ q, chart x q ∉ S
  chart_eq_iff : ∀ x ∈ S, ∀ q q', chart x q = chart x q' ↔ q.1 = q'.1 ∧ q.2 ^ 2 = q'.2 ^ 2
  chart_mem_iff : ∀ x ∈ S, ∀ q, chart x q ∈ S ↔ q.2 = 0
  /-- The metric on the chart with centre `x`. -/
  metric : X → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℝ
  contDiff_metric : ∀ x, ContDiff ℝ ∞ (metric x)
  metric_symm : ∀ x q v w, metric x q v w = metric x q w v
  metric_pos : ∀ x q v, v ≠ 0 → 0 < metric x q v v
  metric_invariant : ∀ x ∈ S, ∀ q v w,
    metric x (q.1, -q.2) (v.1, -v.2) (w.1, -w.2) = metric x q v w
  exists_transition : ∀ x y q q', chart x q = chart y q' → ∃ U ∈ nhds q,
    ∃ φ : ℂ × ℂ → ℂ × ℂ, ∃ φ' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, φ q = q' ∧ ContDiffOn ℝ ∞ φ U ∧
      ∀ r ∈ U, chart y (φ r) = chart x r ∧ HasFDerivAt φ (φ' r) r ∧
        ∀ v w, metric y (φ r) (φ' r v) (φ' r w) = metric x r v w

end InstantonFloer
