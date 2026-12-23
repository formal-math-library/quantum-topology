import Canon.Geometry.Manifold.Bordism.CobordismCategory
import Canon.Geometry.Manifold.Bordism.OrientedDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

universe u

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
local notation "t₀" => (Subtype.mk 0 (Iff.mpr left_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)
local notation "t₁" => (Subtype.mk 1 (Iff.mpr right_mem_Icc zero_le_one) : Icc (0 : ℝ) 1)

def Diffeomorph.PseudoIsotopic {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
    (h h' : Diffeomorph I I M M' ∞) : Prop :=
  ∃ g : Diffeomorph (I.prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (M × Icc (0 : ℝ) 1) (M' × Icc (0 : ℝ) 1) ∞,
    ∀ x, g (x, t₀) = (h x, t₀) ∧ g (x, t₁) = (h' x, t₁)

namespace ClosedOrientedManifold

variable {n : ℕ}

def Cobordism.IsMappingCylinder {M M' : ClosedOrientedManifold.{u} n}
    (h : Diffeomorph (𝓡 n) (𝓡 n) M M' ∞) (W : Cobordism M M') : Prop :=
  ∃ φ : Diffeomorph (𝓑 n) (𝓑 n) (M × Icc (0 : ℝ) 1) W.W ∞,
    ∀ x, φ (x, t₀) = W.inclIn x ∧ φ (x, t₁) = W.inclOut (h x)

end ClosedOrientedManifold
