/-
The combination theorem in one median graph.
-/
import Canon.Lemmas.CubeComplex.Combination.Main
import Canon.Lemmas.CubeComplex.ExactCover.Main

/-!
# Combination in a median graph

Core families have exact covers, so having separable quasiconvex subgroups admits combinations
in every word-hyperbolic group acting properly and cofinitely on a median graph.

## Main results

* `CubeComplex.Agol.hasCombinations`
-/

open MulAction CubeComplex.HalfspaceSystem

universe u

namespace CubeComplex.ExactCover

/-- Core families have exact covers. -/
theorem IsCoreFamily.hasExactCovers {G V P α : Type u} [Group G] [MulAction G V] [MulAction G P]
    [MulAction G α] {X : HalfspaceSystem V P} {C : α → Set V} (hC : IsCoreFamily G X C) :
    HasExactCovers (G := G) X C := by
  obtain ⟨J₀, hJ₀, h⟩ := hC.exists_exact_cover
  refine ⟨J₀, hJ₀, fun J hJ hle => ?_⟩
  obtain ⟨E₀, hE₀, -, h'⟩ := h J hJ hle
  refine ⟨E₀, hE₀, fun E hE hle' => ?_⟩
  obtain ⟨U, hUn, hUf, hU⟩ := h' E hE hle'
  exact ⟨U, hUn, hUf, fun a => (hU a).1⟩

end CubeComplex.ExactCover

namespace CubeComplex.Agol

variable {G V P : Type u} [Group G] [MulAction G V] [MulAction G P] {X : HalfspaceSystem V P}
  [Finite (orbitRel.Quotient G V)]

/-- **Combination theorem.** In a word-hyperbolic group acting properly and cofinitely on a median
graph, having separable quasiconvex subgroups admits combinations. -/
theorem hasCombinations
    (hstep : ∀ (g : G) {v p w}, X.Step v p w → X.Step (g • v) (g • p) (g • w))
    (hnext : ∀ v, {p | ∃ w, X.Step v p w}.Finite)
    (hstab : ∀ v : V, (stabilizer G v : Set G).Finite) (hG : Group.IsWordHyperbolic G) :
    HasCombinations X (fun H : Subgroup G => Group.HasSeparableQuasiconvexSubgroups H) :=
  hasCombinations_of_exactCovers hstep hnext hstab hG fun hC => hC.hasExactCovers

end CubeComplex.Agol
