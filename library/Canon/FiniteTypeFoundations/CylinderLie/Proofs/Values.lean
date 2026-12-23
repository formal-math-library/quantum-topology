/-
The inputs of the Lie algebra of homology cylinders that come from the functor of the values.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.CylinderLie.Homology
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LagClass
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ValueGroupLike

/-!
# The values of homology cylinders

Homology cylinders are Lagrangian, their two ends agree on homology and their stacking is the
composition. So existence, uniqueness and composition of the values of Lagrangian q-cobordisms
give those of homology cylinders, their unit and their shape.

## Main results

* `CylinderLie.values_of_cylinders`: the inputs of the clauses that the values give.
-/

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g : ℕ}

/-- **The inputs from the properties of the values**: every cylinder has one value, that of
the unit is the identity, stacking goes to composition and a value has the shape of a group-like
series with the struts of the identity. -/
theorem values_of_cylinders
    {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)} (hA : StrandChord.IsAssociator ℚ Φ)
    (hΦ : StrandChord.IsGroupLike Φ) (hlink : ReadsLinking Φ)
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y)) :
    (∀ x : Cylinder g,
      ∃! z, IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z) ∧
    IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (1 : Cylinder g).1 (TsA.id ℚ g) ∧
    (∀ (x y : Cylinder g) u v,
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 u →
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) y.1 v →
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) (x * y).1 (TsA.comp u v)) ∧
    ∀ (x : Cylinder g) z,
      IsLMOValue Φ (leftBracketedWord g) (leftBracketedWord g) x.1 z →
      z.1 = (TsA.id ℚ g).1 * JacobiSeries.yPart ℚ _ z.1 ∧
      ∃ y, JacobiSeries.connectedPart ℚ _ y = y ∧
        y ∈ JacobiSeries.iFilter ℚ (Fin g ⊕ Fin g) 1 ∧
        JacobiSeries.yPart ℚ _ z.1 = GradedCompletion.exp y :=
  let toClass : Cylinder g → LagrangianClass g g := lagClass
  have hw : (leftBracketedWord g).length = g := length_word g
  ⟨fun x => by
      obtain ⟨z, hz⟩ := hex hw hw (toClass x)
      exact ⟨z, hz, fun z' hz' => huniq hw hw (toClass x) z' z hz' hz⟩,
    isLMOValue_identity hA hΦ hlink hex huniq hcomp hw,
    fun x y u v hu hv => hcomp hw hw hw (toClass y) (toClass x) v u hv hu,
    fun x z hz => by
      obtain ⟨M, hM, hcyl⟩ := x.2
      rw [← hM] at hz
      exact eq_id_mul_yPart_of_isLMOValue hA hΦ hlink hcyl.2.2 hz⟩

end FiniteTypeFoundations.CylinderLie

end
