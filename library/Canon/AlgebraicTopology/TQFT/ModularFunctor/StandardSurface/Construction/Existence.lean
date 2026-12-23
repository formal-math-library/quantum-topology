import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Complex
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Links
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Circle
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Realisation
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Isotopy
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Model
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Flatten
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Cells
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Stars
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Collars
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Family

/-!
# Existence of the charted punctured spheres

The existence part of the construction, assembled: for every `n ≥ 1` an extended surface with
`n` boundary circles, zero form and full Lagrangian, charted onto the plane model
`Raw.modelSurface n` compatibly with its boundary parametrisations (`exists_chart`). The files
beneath do not refer to the structure `ModularFunctor.StandardSurface`, whose terms are built
from this theorem.
-/

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction

theorem CxEx_h : CxEx := cxEx
theorem LinkPL_h : LinkPL := linkPL
theorem LinkEnum_h : LinkEnum := linkEnum
theorem CxMfd_h : CxMfd := cxMfd LinkPL_h LinkEnum_h
theorem CircLaws_h : CircLaws := circLaws
theorem HexEx_h : HexEx := hexEx
theorem RealEx_h : RealEx := realEx CxEx_h CxMfd_h CircLaws_h HexEx_h
theorem RealFacts_h : RealFacts := realFacts
theorem KnGood_h : KnGood := knGood
theorem IsoLaws_h : IsoLaws := isoLaws
theorem ConeFacts_h : ConeFacts := coneFacts
theorem StarDisc_h : StarDisc := starDisc RealFacts_h
theorem CollarEx_h : CollarEx := collarEx RealFacts_h KnGood_h

namespace Raw

/-- The plane model is covered by its two half cores and its polar collars. -/
theorem ModelCover_h : ModelCover := modelCover

/-- Where the polar collars of the plane model meet its half cores. -/
theorem PortFacts_h : PortFacts := portFacts

/-- Each half of the core of the plane model is a half disc, flattened along the real axis. -/
theorem Flatten_h : Flatten := flatten

/-- Each half of the core of the plane model is a closed disc, with its boundary marked. -/
theorem HalfCell_h : HalfCell := halfCell Flatten_h ConeFacts_h

/-- The triangulation `Kn n` is realised by an extended surface charted onto the plane model. -/
theorem ChartEx_h : ChartEx :=
  chartEx RealEx_h RealFacts_h KnGood_h CircLaws_h IsoLaws_h ModelCover_h PortFacts_h HalfCell_h
    StarDisc_h CollarEx_h

end Raw

/-- For every `n ≥ 1` there are an extended surface `Y` with zero form and full Lagrangian, an
identification `κ` of the standard PL circle with the unit circle that takes the `k`-th vertex to
`exp (2 π i k / 3)` and the reflection to complex conjugation, a homeomorphism `e` of `Y` onto the
plane model `Raw.modelSurface n`, and a numbering `ν` of the boundary circles of `Y` by `Fin n`,
such that `e` takes the `j`-th boundary parametrisation to `Raw.modelParam n j ∘ κ`. -/
theorem exists_chart (n : ℕ) (hn : 0 < n) : ∃ (Y : ExtendedSurface) (κ : stdPLCircle ≃ Circle)
    (e : Y.carrier ≃ₜ Raw.modelSurface n) (ν : Fin n ≃ Y.boundaryIndex),
    (∀ (x : stdPLCircle) (k : Fin (2 + 1)), (x : Fin (2 + 1) →₀ ℝ) = Finsupp.single k 1 →
      κ x = Circle.exp (2 * π * (k : ℕ) / 3)) ∧
    (∀ t : stdPLCircle, (κ (stdPLCircle.reflect t) : ℂ) = conj (κ t : ℂ)) ∧
    (∀ j t, (e (Y.param (ν j) t) : ℂ) = Raw.modelParam n j (κ t)) ∧
    Y.form = 0 ∧ Y.lagrangian = ⊤ := by
  obtain ⟨Y, R, e, hf, hl, hp, -, -⟩ := Raw.ChartEx_h n hn
  obtain ⟨κ₀, hκ⟩ := CircLaws_h.1
  refine ⟨Y, κ₀, e, R.idx, fun x k hx => ?_, fun t => ?_, fun j t => ?_, hf, hl⟩
  · rw [hκ, circ, CircLaws_h.2.2.1 x k hx]
  · rw [hκ, hκ, CircLaws_h.2.2.2 t, Circle.coe_inv_eq_conj]
  · rw [hκ]; exact hp j t

end StandardSurfaceConstruction

end
