/-
Cut paths that bisect tetravalent vertices of B2 webs.
-/
import Canon.Lemmas.AdditionalLemmas.B2Clasp.Basis

/-!
# Cut paths through tetravalent vertices

In the webs of the source, which have tetravalent vertices too, a path around a clasp may bisect
`k'` such vertices.  If it also crosses `n` strands `1` and `k` strands `2`, then it has the weight
`nλ₁ + (k + k')λ₂`.  Such paths make no further webs vanish: the webs that they cut off from a clasp
span the same space as the trivalent webs that a path across strands only cuts off
(`AdditionalLemmas.B2Clasp.span_cutPath_eq_span_weight`).
-/

open CategoryTheory MonoidalCategory FurtherNotions.B2Clasp Skein.B2

namespace AdditionalLemmas.B2Clasp

/-- The weight of a path: `nλ₁ + (k + k')λ₂` for `n` strands `1`, `k` strands `2` and `k'` bisected
vertices. -/
theorem pathWeight_eq (p : List (Option Strand)) :
    pathWeight p = ![p.count (some .single), p.count (some .double) + p.count none] := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    have h0 := congrFun ih 0
    have h1 := congrFun ih 1
    ext i
    fin_cases i <;> rcases c with _ | _ | _ <;>
      simp_all [pathWeight, weight] <;> omega

variable {K : Type} [Field K] (q : Kˣ) [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- **Paths across strands suffice.**  Let `s` be a clasp between the ends `A` and `B`.  The webs
with tetravalent vertices in which a path of weight `nλ₁ + (k + k')λ₂`, not greater than or equal to
that of `s`, cuts off the clasp span the same space as the trivalent webs in which a path does so
that crosses strands only, which read a word `t` of too small a weight. -/
theorem span_cutPath_eq_span_weight (A s B : List Strand) :
    Submodule.span K {x | ∃ c p, HasCutPath A s B p c ∧
        ¬ WeightLE (weight s) ![p.count (some .single), p.count (some .double) + p.count none] ∧
          x = expandClass q c} =
      Submodule.span K {x | ∃ (t : List Strand)
        (y : 𝟙_ (Spider q) ⟶ ofWord q A ⊗ ofWord q t ⊗ ofWord q B) (z : ofWord q t ⟶ ofWord q s),
          ¬ WeightLE (weight s) (weight t) ∧ x = y ≫ ofWord q A ◁ (z ▷ ofWord q B)} := by
  refine le_antisymm (Submodule.span_le.2 ?_) ((cutOff_eq_span q).le.trans (Submodule.span_mono ?_))
  · rintro _ ⟨c, p, hp, hs, rfl⟩
    exact expandClass_mem_cutOff q hp (pathWeight_eq p ▸ hs)
  · rintro _ ⟨c, ⟨p, hp, hs⟩, rfl⟩
    exact ⟨c.1, p, hp, pathWeight_eq p ▸ hs, rfl⟩

end AdditionalLemmas.B2Clasp
