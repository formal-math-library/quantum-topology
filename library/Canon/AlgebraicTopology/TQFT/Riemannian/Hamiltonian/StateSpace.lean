import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.CompactOpen

open MeasureTheory ComplexConjugate
open scoped InnerProductSpace

noncomputable section

universe u

namespace HamiltonianQFT

/-- `Ω(S)`, the space of continuous real-valued functions on `S`. These are the classical fields
on the circle `S`. It carries the compact-open topology, which for compact `S` is the topology of
uniform convergence.
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85).
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
def FieldSpace (S : Type u) [TopologicalSpace S] : Type u :=
  C(S, ℝ)

namespace FieldSpace

variable (S : Type u) [TopologicalSpace S]

/-- The compact-open topology on the fields `Ω(S)` (the print names none).
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85),
pdf pp. 385–386.

Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
instance instTopologicalSpace : TopologicalSpace (FieldSpace S) :=
  inferInstanceAs (TopologicalSpace C(S, ℝ))

/-- A field `ω ∈ Ω(S)` is a continuous map `S → ℝ`.
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85),
pdf pp. 385–386.

Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
instance instFunLike : FunLike (FieldSpace S) S ℝ :=
  inferInstanceAs (FunLike C(S, ℝ) S ℝ)

/-- The measurable structure on `Ω(S)` in which a measure on the fields lives: the Borel
σ-algebra of the compact-open topology (the print does not name one).
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85),
pdf pp. 385–386.

Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
instance instMeasurableSpace : MeasurableSpace (FieldSpace S) :=
  borel (FieldSpace S)

/-- The σ-algebra on `Ω(S)` is the Borel one.
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85),
pdf pp. 385–386.

Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
instance instBorelSpace : BorelSpace (FieldSpace S) :=
  ⟨rfl⟩

/-- Evaluating a field at a point `x ∈ S` is continuous on `Ω(S)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85),
pdf pp. 385–386.

Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem continuous_eval (x : S) : Continuous fun ω : FieldSpace S => ω x :=
  continuous_eval_const (F := C(S, ℝ)) x

/-- Evaluating a field at a point `x ∈ S` is measurable on `Ω(S)`.
See more: Witten, Physics and geometry, Proc. ICM 1986, pp. 289–290, prose before (85),
pdf pp. 385–386.

Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem measurable_eval (x : S) : Measurable fun ω : FieldSpace S => ω x :=
  (continuous_eval S x).measurable

end FieldSpace

/-- `H_S`, the Hilbert space of the theory on the circle `S`. It consists of the
square-integrable complex-valued functions `ψ` on `Ω(S)`, `∫_{Ω(S)} |ψ|² < ∞` (85), for a
measure `μ` on `Ω(S)`.
In the source, `μ` is the measure induced, formally, by a Riemannian structure on `S`. That
measure is not constructed here, since the source itself proceeds formally, and `μ` is an
arbitrary measure. As in every `L²` space, elements are classes of functions up to `μ`-null sets.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85).
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
abbrev HilbertSpace (S : Type u) [TopologicalSpace S] (μ : Measure (FieldSpace S)) : Type u :=
  Lp ℂ 2 μ

namespace HilbertSpace

variable {S : Type u} [TopologicalSpace S] {μ : Measure (FieldSpace S)}

/-- (85): every `ψ ∈ H_S` has `∫_{Ω(S)} |ψ|² < ∞`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (85), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem integrable_norm_sq (ψ : HilbertSpace S μ) :
    Integrable (fun ω => ‖ψ ω‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).1 (Lp.memLp ψ)

/-- (86): the inner product of `H_S` is `⟨ψ₂|ψ₁⟩ = ∫_{Ω(S)} ψ̄₂ ψ₁`, antilinear in `ψ₂`.
See more: Witten, Physics and geometry, Proc. ICM 1986, p. 290, prose, (86), pdf p. 386.
Catalogue: qt-def-hilbert-space-of-a-quantum-field-theory. -/
theorem inner_eq_integral (ψ₂ ψ₁ : HilbertSpace S μ) :
    ⟪ψ₂, ψ₁⟫_ℂ = ∫ ω, conj (ψ₂ ω) * ψ₁ ω ∂μ := by
  rw [L2.inner_def]
  simp only [RCLike.inner_apply']

end HilbertSpace

end HamiltonianQFT
