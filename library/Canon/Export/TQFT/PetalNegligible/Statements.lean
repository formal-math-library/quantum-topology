/-
Negligible morphisms give zero vectors of petals: statement.
-/
import Canon.Export.Skein.BoxInsertion
import Canon.Export.TQFT.StandardStateSpace
import Canon.TemperleyLieb.MarkovTrace
import Canon.TemperleyLieb.Algebra
import Mathlib.GroupTheory.OrderOfElement

/-!
# Negligible Temperley–Lieb morphisms closed by petals
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

universe u

/-- **Negligible morphisms give zero state vectors.**  Let `A⁴` have order `r ≥ 2` in a field `K`
in which `r ≠ 0` and let `δ = -A² - A⁻²` be nonzero.  In the standard handlebody of genus `g` let
the diagrams from `0` to `N` points be drawn below a row of `N` points of a box and completed by
one tangle outside, for instance by petals, `a i` of them round the `i`-th handle, each meeting
the row twice.  Then for a morphism `x` from `0` to `N` and a negligible endomorphism `z` of `N`
the skein of `x` followed by `z` has vector zero in the state space of the surface of genus `g`.

Catalogue: qt-thm-w-export-mkq-petalvector-comp-eq-zero
Convention: a petal strand meets the row twice, so colours `a` give `N = 2 (a 1 + … + a g)` points; any tangle outside and any `N`, petals being a case; a combination gives the combination of vectors, blackboard framing in the box; `V_r`: skein module of the handlebody in space modulo the pairing radical. -/
theorem petal_vector_comp_negligible_eq_zero {K : Type u} [Field K] {A : Kˣ} {δ : K}
    (hδA : δ = -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2) (hδ : δ ≠ 0) {r : ℕ} (hr : 2 ≤ r)
    (hA : orderOf (A ^ 4) = r) (hrK : (r : K) ≠ 0) {g N : ℕ}
    {o : Manifold.Orientation (𝓡 3) (standardHandlebodies [g])}
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) Subtype.val)
    {φ : EuclideanSpace ℝ (Fin 3) → standardHandlebodies [g]} {y : Fin N → ℝ}
    {L : TemperleyLiebB.Diagram 0 N → Skein.FramedLink (𝓡 3) (standardHandlebodies [g])}
    (hL : IsBoxInsertion o φ (Fin.elim0 : Fin 0 → ℝ) y L)
    (x : TemperleyLiebB.Diagram 0 N →₀ K) {z : TemperleyLiebB.TL K δ N}
    (hz : TemperleyLiebB.IsNegligible K δ (a := N) (b := N) z) :
    Finsupp.linearCombination K (fun D => StandardStateSpace.ofLink K A (L D))
        (TemperleyLiebB.compose δ x ((TemperleyLiebB.TL.basis K δ N).repr z)) = 0 :=
  sorry

end Export
