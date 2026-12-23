import Canon.Bordism.Higher.ChiralFieldTheory.Proofs

/-!
# Algebras over the little cubes have iterated algebras

For `n ≥ 1` every algebra over the little `n`-cubes in a good symmetric monoidal infinity-category
has an iterated algebra, an algebra with `n` compatible multiplications: the value at the point of
the framed field theory of topological chiral homology.

## Main results

* `FactorizationHomology.Iterated.exists_isIteratedAlgebraOf_of_isSymMonFunctor`
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

namespace FactorizationHomology.Iterated

variable {n : ℕ} {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {p : C ⟶ NDelta.{u + 1} n}
  {t : C ⟶ V}

/-- For `n ≥ 1` every algebra over the little `n`-cubes has an iterated algebra. -/
theorem exists_isIteratedAlgebraOf_of_isSymMonFunctor (hq : IsGood q) (ht : IsCutPullback q p t)
    (hn : 0 < n) {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V}
    (h : IsSymMonFunctor (cubeFamilies.proj n) q 𝔸) : ∃ A, IsIteratedAlgebraOf q p t 𝔸 A := by
  obtain ⟨_, -, _, -, -, H⟩ :=
    HigherBord.exists_chiralFieldTheory_of_isDeltaAlg_proved n q hq p t ht
  obtain ⟨⟨F, hF, hFA⟩, H⟩ := H 𝔸 h
  obtain ⟨_, π, _, hπ, -, hA, -⟩ := H F hF hFA
  obtain ⟨r, hr⟩ := (hπ (1 : ℕ) (op fun _ => ⦋0⦌)).2 (ULift.up (HigherBord.PBordFrGamma.point n))
  obtain ⟨A, _, hA, -⟩ := hA r hr
  exact ⟨A, hA hn⟩

end FactorizationHomology.Iterated
