/-
Baxter's TQ relation of sl₂.
-/
import Canon.GarsideBaxter.CategoryO.Proofs.Prefundamental
import Canon.GarsideBaxter.CategoryO.Statements
import Canon.Lemmas.GarsideBaxter.Baxter.SlTwoRelation
import Canon.QuantumGroup.CartanSlTwo

/-!
# Baxter's TQ relation for `sl₂`

The evaluation module at `a` restricts to `V_a`, and the relation follows from that between the
q-characters by the injectivity of `χ_q`.

## Main statements

* `GarsideBaxter.Borel.baxterTQ_slTwo_proved`
-/

namespace GarsideBaxter

open QuantumGroup QuantumGroup.QuantumAffine QuantumGroup.QuantumAffine.Borel
open scoped ModuleCat

namespace Borel

/-- **Baxter's TQ relation for `sl₂`.**

Route: as in Frenkel–Hernandez, both sides have one q-character and `χ_q` is injective
(`Baxter.threeTerm_slTwo`, `QChar.qCharacterHom_injective`). The q-characters of the `L^+_b` are
those of `qCharacter_prefundamental_proved`, that of a one-dimensional module is its highest
ℓ-weight (`Baxter.finrank_eq_one_of_constant`, `Baxter.qCharacter_of_finrank_eq_one`), and the
products are those of the factors (`QChar.qCharacter_of_isTensorProduct`,
`QChar.grothendieckClass_tensorProduct`). The q-character of the restriction of `V_a` is computed
from that of the evaluation module (`Baxter.qCharacter_restrict`,
`Baxter.qCharacter_twoDimensional_slTwo`), in place of the classification of the simple modules
of the quantum affine algebra; simple modules of rational highest ℓ-weight are objects by
`IsSimpleOfLWeight.isCategoryO`. -/
theorem baxterTQ_slTwo_proved (q : ℂˣ) (hq : ¬ IsOfFinOrder q) (a : ℂˣ) :
    (∃ V : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V ∧ Module.finrank ℂ V = 2 ∧
        IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
          (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
            prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1))) ∧
    (∀ b : ℂˣ, ∃ L : ModuleCat.{0} (borel CartanDatum.slTwo q),
      IsCategoryO CartanDatum.slTwo q L ∧
        IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 b 1)) ∧
    (∀ y : Fin 1 → ℤ, ∃ M : ModuleCat.{0} (borel CartanDatum.slTwo q),
      IsCategoryO CartanDatum.slTwo q M ∧ Module.finrank ℂ M = 1 ∧
        IsSimpleOfLWeight CartanDatum.slTwo q M
          (constantLWeight (weightCharacter CartanDatum.slTwo q y))) ∧
    ∀ V : TypeOneModule CartanDatum.slTwo q,
      IsSimpleModule (QuantumAffine CartanDatum.slTwo q) V → Module.finrank ℂ V = 2 →
      IsHighestLWeight CartanDatum.slTwo q (restrict CartanDatum.slTwo q V)
        (constantLWeight (weightCharacter CartanDatum.slTwo q 1) *
          prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1 * prefundamentalLWeight 0 a (-1)) →
      IsCategoryO CartanDatum.slTwo q (restrict CartanDatum.slTwo q V) ∧
      ∀ L L₁ L₂ P N : ModuleCat.{0} (borel CartanDatum.slTwo q),
        IsSimpleOfLWeight CartanDatum.slTwo q L (prefundamentalLWeight 0 a 1) →
        IsSimpleOfLWeight CartanDatum.slTwo q L₁ (prefundamentalLWeight 0 (a * (q ^ 2)⁻¹) 1) →
        IsSimpleOfLWeight CartanDatum.slTwo q L₂ (prefundamentalLWeight 0 (a * q ^ 2) 1) →
        IsSimpleOfLWeight CartanDatum.slTwo q P
          (constantLWeight (weightCharacter CartanDatum.slTwo q 1)) →
        IsSimpleOfLWeight CartanDatum.slTwo q N
          (constantLWeight (weightCharacter CartanDatum.slTwo q (-1))) →
        grothendieckMul CartanDatum.slTwo q
            (grothendieckClass CartanDatum.slTwo q (restrict CartanDatum.slTwo q V))
            (grothendieckClass CartanDatum.slTwo q L) =
          grothendieckMul CartanDatum.slTwo q (grothendieckClass CartanDatum.slTwo q P)
              (grothendieckClass CartanDatum.slTwo q L₁) +
            grothendieckMul CartanDatum.slTwo q (grothendieckClass CartanDatum.slTwo q N)
              (grothendieckClass CartanDatum.slTwo q L₂) := by
  have hfin : CartanDatum.slTwo.IsFiniteType := CartanDatum.isFiniteType_typeA 1
  have hind := Baxter.isIndecomposable_slTwo
  have hgcd : Finset.univ.gcd CartanDatum.slTwo.d = 1 := by decide
  have hpre := qCharacter_prefundamental_proved CartanDatum.slTwo q hfin hind hgcd hq 0
  refine ⟨Baxter.exists_twoDimensional_slTwo hq a, fun b => (hpre b).1,
    fun y => Baxter.exists_constant_finrank_one hfin hind hq _, fun V hVs _ hV =>
      ⟨Baxter.isCategoryO_restrict V, fun L L₁ L₂ P N hL hL₁ hL₂ hP hN => ?_⟩⟩
  refine Baxter.threeTerm_slTwo hq (fun b L hO hL => ?_) a V hV hL hL₁ hL₂
    hP hN
  obtain ⟨-, h₁, h₂, -, -⟩ := (hpre b).2.2 L hO hL
  exact ⟨h₁, h₂⟩

end Borel

end GarsideBaxter
