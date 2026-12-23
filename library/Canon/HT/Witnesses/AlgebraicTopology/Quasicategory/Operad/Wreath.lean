import Canon.AlgebraicTopology.Quasicategory.Operad.Wreath
import Canon.AlgebraicTopology.Quasicategory.Operad.Wreath.Sanity

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Wreath

/-- The object `(⟨1⟩, ⟨2⟩)` of the topological category `W` modelling `E₁⊗ ≀ E₂⊗`
(HA Construction 5.1.2.10): two blocks, of sizes `1` and `2`. -/
def wreathObj : _root_.Operad.WreathModel 1 2 := ⟨2, ![1, 2]⟩

/-- The object `(⟨3⟩, ρ)` of `E_2 = tE⊗₁ ×_{Fin∗} J_2` (HA Notation 5.1.3.4), with the
injection `ρ : ⟨2⟩° ↪ ⟨3⟩°`, `0 ↦ 0`, `1 ↦ 2`. -/
def markedObj : _root_.Operad.LittleCubesTensor.Marked 1 2 :=
  ⟨3, ⟨![0, 2], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩⟩

/-- The object `((⟨1⟩, ⟨2⟩), ρ)` of `W_2` for `E₁ ≀ E₁` (HA Notation 5.1.3.4), with the marking
`ρ(0) = (0, 0)`, `ρ(1) = (1, 1)` (one marked point in each block). -/
def wMarkedObj : _root_.Operad.WreathModel.Marked 1 1 2 :=
  ⟨⟨2, ![1, 2]⟩, ![⟨0, ⟨0, Nat.one_pos⟩⟩, ⟨1, ⟨1, Nat.one_lt_two⟩⟩], fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all⟩

end HT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Wreath

