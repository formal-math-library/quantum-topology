/-
The cups and caps between two blocks of strands that make up Rickard complexes.
-/
import Canon.Lemmas.FoamCategories.Rickard.Terms

/-!
# Cups and caps between two thick strands

For a sign `ε`, a node `i` and exponents `a`, `b` with `ε ⟨h_i, λ⟩ = b - a`, the two 2-morphisms
of `KacMoody.U` that join the products of divided powers with exponents `(a, b)` and
`(a + 1, b + 1)` in a Rickard complex, as 2-morphisms between the words of thin strands that the
idempotents of the divided powers fix.

* `FoamCat.blocksCup`: a cup whose two ends join the two thick strands.
* `FoamCat.blocksCap`: a thin strand split off each thick strand, the two closed by a cap.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory KacMoody

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (ε : ℤˣ) (i : I) (lam : X) (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)

/-- The 2-morphism from the thick strands `(ε, i)^(a) (-ε, i)^(b) 1_λ` to the thick strands
`(ε, i)^(a + 1) (-ε, i)^(b + 1) 1_λ` given by a cup between the two, for
`ε ⟨h_i, λ⟩ = b - a`: the idempotents of the blocks of thin strands, the cup on two new strands
between the blocks, and the idempotents of the longer blocks. Its mate between the left adjoints is
the cap `FoamCat.blocksCap` at `s_i λ`, with the exponents exchanged
(`FoamCat.conjugateEquiv_blocksCap`). Two such cups in a row compose to zero
(`FoamCat.blocksCup_comp_blocksCup`). The cup is `η_i` for `ε = -1` and `η'_i` divided by the bubble
parameter of the region to its right for `ε = 1`.

See more: queffelec-rose-athfraksl-n-foam p.58
Convention: thick strands are blocks of thin strands cut down by the idempotents `U.divIdem`; the scalar on `η'_i` is the normalisation of Cautis and Lauda; stated for both signs and any exponents with `ε ⟨h_i, λ⟩ = b - a`, in any datum of `KacMoody.U`. -/
def blocksCup :
    U.word k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) ⟶
      U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
        (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) :=
  U.divIdem k α h Q c _ _ _ _ ≫
    (PresentedBicategory.cell _ _
      ((cupScale c ε i (PresentedBicategory.wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        cupDiagram k α lam ε i a b)
      (id (Submodule.smul_mem _ _ (by
        simpa only [U.obj, U.word, divHom, PresentedBicategory.homMk_val,
          PresentedBicategory.as_mk, plainWord_twoBlock] using
          cupDiagram_mem_cells (k := k) (α := α) lam ε i a b))) :
      U.word k α h Q c _ _ _ _ ⟶ U.word k α h Q c _ _ _ _) ≫
    U.divIdem k α h Q c _ _ _ _

/-- The 2-morphism from the thick strands `(ε, i)^(a + 1) (-ε, i)^(b + 1) 1_λ` to the thick
strands `(ε, i)^(a) (-ε, i)^(b) 1_λ` that splits a thin strand off each and closes the two by a
cap, for `ε ⟨h_i, λ⟩ = b - a`. At `s_i λ`, with the exponents exchanged, it is the mate of
`FoamCat.blocksCup` at `λ` under the adjunctions of nested cups and caps
`FoamCat.reflectAdjunction`: `FoamCat.conjugateEquiv_blocksCap`. A splitter from `m + 1` thin
strands to `m` and one is written as the crossing of all `m + 1` followed by the staircase of dots
of the `m`; between the idempotents this is the same as carrying the one across the `m`
(`FoamCat.blocksCap_eq_innerPass`). So on the longer blocks of thin strands there are their
idempotents and these crossings, then the cap on the two strands next to each other, then the
staircases and the idempotents of the shorter blocks. The cap is `ε_i` for `ε = 1` and `ε'_i`
multiplied by the bubble parameter of the region to its right for `ε = -1`.

See more: queffelec-rose-athfraksl-n-foam p.59
Convention: it is the differential `d*` of the inverse complex; thick strands are blocks of thin strands cut down by the idempotents `U.divIdem`; the scalar on `ε'_i` is the normalisation of Cautis and Lauda; stated for both signs and any exponents with `ε ⟨h_i, λ⟩ = b - a`, in any datum of `KacMoody.U`. -/
def blocksCap :
    U.word k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
        (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ⟶
      U.word k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) :=
  U.divIdem k α h Q c _ _ _ _ ≫
    (PresentedBicategory.cell _ _
      ((capScale c ε i (PresentedBicategory.wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        capDiagram k α lam ε i a b)
      (id (Submodule.smul_mem _ _ (by
        simpa only [U.obj, U.word, divHom, PresentedBicategory.homMk_val,
          PresentedBicategory.as_mk, plainWord_twoBlock] using
          capDiagram_mem_cells (k := k) (α := α) lam ε i a b))) :
      U.word k α h Q c _ _ _ _ ⟶ U.word k α h Q c _ _ _ _) ≫
    U.divIdem k α h Q c _ _ _ _

end FoamCat

end
