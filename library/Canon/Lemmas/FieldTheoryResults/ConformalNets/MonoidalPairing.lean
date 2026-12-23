/-
Duality of finite nets read in a monoidal category.
-/
import Canon.ConformalNet.Dual
import Canon.Lemmas.ConformalNet.Coercions
import Canon.Lemmas.FieldTheoryResults.Dualizability.PairingRead
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Duality of finite nets read in a monoidal category

Suppose that finite nets have objects and defects have morphisms in a monoidal category, fusion
composing, identity defects becoming identities and related defects becoming equal, and that the
objects of tensor products are compared with the tensor products of objects, naturally in
defects and compatibly with the associator and the unitors. Then two defects `r` and `s` whose
zigzags are fusions related to identity defects become the evaluation and the coevaluation of an
exact pairing.

## Main results

* `FieldTheoryResults.ConformalNets.exists_exactPairing_of_zigzags`
-/

open CategoryTheory MonoidalCategory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

universe v u

variable {W : Type u} [Category.{v} W] [MonoidalCategory W] {pt : FiniteNet → W}
  {one : ∀ {a b : FiniteNet}, Defect a b → (pt a ⟶ pt b)}
  {R : ∀ {a b : FiniteNet}, Defect a b → Defect a b → Prop}
  (e : 𝟙_ W ≅ pt FiniteNet.trivial)
  (m : ∀ {a b T : FiniteNet}, Net.TensorProduct a.net b.net T.net → (pt a ⊗ pt b ≅ pt T))

/-- **Zigzags of defects give an exact pairing.** The comparisons with tensor products are `m`;
the hypotheses are the laws they and the morphisms of defects satisfy. -/
theorem exists_exactPairing_of_zigzags
    (hid : ∀ a : FiniteNet, one (Defect.identity a) = 𝟙 (pt a))
    (hcomp : ∀ {a b c : FiniteNet} (D : Defect a b) (E : Defect b c) (F : Defect a c),
      BicolouredNet.Fusion D.net E.net F.net → one D ≫ one E = one F)
    (hR : ∀ {a b : FiniteNet} (D E : Defect a b), R D E → one D = one E)
    (hnat : ∀ {a a' b b' P Q : FiniteNet} (τ : Net.TensorProduct a.net a'.net P.net)
      (σ : Net.TensorProduct b.net b'.net Q.net) (D : Defect a b) (E : Defect a' b')
      (F : Defect P Q), BicolouredNet.TensorProduct τ σ D.net E.net F.net →
        (one D ⊗ₘ one E) ≫ (m σ).hom = (m τ).hom ≫ one F)
    (hassoc : ∀ {a b c T U P : FiniteNet} (τ : Net.TensorProduct a.net b.net T.net)
      (σ : Net.TensorProduct b.net c.net U.net) (π : Net.TensorProduct T.net c.net P.net)
      (π' : Net.TensorProduct a.net U.net P.net), τ.IsAssociated σ π π' →
        (m τ).hom ▷ pt c ≫ (m π).hom =
          (α_ (pt a) (pt b) (pt c)).hom ≫ pt a ◁ (m σ).hom ≫ (m π').hom)
    (hright : ∀ (a : FiniteNet) (ρ : Net.TensorProduct a.net FiniteNet.trivial.net a.net),
      (∀ I x, ρ.iso I x = leftFactor _ x) → pt a ◁ e.hom ≫ (m ρ).hom = (ρ_ (pt a)).hom)
    (hleft : ∀ (a : FiniteNet) (κ : Net.TensorProduct FiniteNet.trivial.net a.net a.net),
      (∀ I x, κ.iso I x = rightFactor _ x) → e.hom ▷ pt a ≫ (m κ).hom = (λ_ (pt a)).hom)
    {a b T T' : FiniteNet} (τ : Net.TensorProduct a.net b.net T.net)
    (τ' : Net.TensorProduct b.net a.net T'.net) (r : Defect T FiniteNet.trivial)
    (s : Defect FiniteNet.trivial T')
    (ha : ∃ (P : FiniteNet) (ρ : Net.TensorProduct a.net FiniteNet.trivial.net a.net)
      (κ : Net.TensorProduct FiniteNet.trivial.net a.net a.net)
      (π : Net.TensorProduct T.net a.net P.net) (π' : Net.TensorProduct a.net T'.net P.net)
      (X : Defect a P) (Y : Defect P a) (F : Defect a a)
      (_ : BicolouredNet.TensorProduct ρ π' (Defect.identity a).net s.net X.net)
      (_ : BicolouredNet.TensorProduct π κ r.net (Defect.identity a).net Y.net)
      (_ : BicolouredNet.Fusion X.net Y.net F.net),
      (∀ I x, ρ.iso I x = leftFactor _ x) ∧ (∀ I x, κ.iso I x = rightFactor _ x) ∧
        τ.IsAssociated τ' π π' ∧ R F (Defect.identity a))
    (hb : ∃ (P : FiniteNet) (κ : Net.TensorProduct FiniteNet.trivial.net b.net b.net)
      (ρ : Net.TensorProduct b.net FiniteNet.trivial.net b.net)
      (π : Net.TensorProduct T'.net b.net P.net) (π' : Net.TensorProduct b.net T.net P.net)
      (X : Defect b P) (Y : Defect P b) (F : Defect b b)
      (_ : BicolouredNet.TensorProduct κ π s.net (Defect.identity b).net X.net)
      (_ : BicolouredNet.TensorProduct π' ρ (Defect.identity b).net r.net Y.net)
      (_ : BicolouredNet.Fusion X.net Y.net F.net),
      (∀ I x, κ.iso I x = rightFactor _ x) ∧ (∀ I x, ρ.iso I x = leftFactor _ x) ∧
        τ'.IsAssociated τ π π' ∧ R F (Defect.identity b)) :
    ∃ p : ExactPairing (pt b) (pt a),
      p.coevaluation' = e.hom ≫ one s ≫ (m τ').inv ∧
        p.evaluation' = (m τ).hom ≫ one r ≫ e.inv := by
  refine exists_exactPairing_of_comparisons e (m τ) (m τ') (one r) (one s) ?_ ?_
  · obtain ⟨P, ρ, κ, π, π', X, Y, F, hX, hY, hF, hρ, hκ, hass, hRF⟩ := ha
    refine ⟨pt P, m ρ, m κ, m π, m π', one X, one Y, hright a ρ hρ, hleft a κ hκ,
      hassoc τ τ' π π' hass, ?_, ?_, by rw [hcomp X Y F hF, hR F _ hRF, hid]⟩
    · simpa [hid, id_tensorHom] using hnat ρ π' _ _ X hX
    · simpa [hid, tensorHom_id] using hnat π κ _ _ Y hY
  · obtain ⟨P, κ, ρ, π, π', X, Y, F, hX, hY, hF, hκ, hρ, hass, hRF⟩ := hb
    refine ⟨pt P, m κ, m ρ, m π, m π', one X, one Y, hleft b κ hκ, hright b ρ hρ,
      hassoc τ' τ π π' hass, ?_, ?_, by rw [hcomp X Y F hF, hR F _ hRF, hid]⟩
    · simpa [hid, tensorHom_id] using hnat κ π _ _ X hX
    · simpa [hid, id_tensorHom] using hnat π' ρ _ _ Y hY

end FieldTheoryResults.ConformalNets
