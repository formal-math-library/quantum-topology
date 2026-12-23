import Canon.FiniteTypeFoundations.Cobordism.Parenthesized
import Canon.FiniteTypeFoundations.JacobiCategory.Category
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorAssembly

/-!
# A functor given by the values of the LMO invariant on tensor products

As the values of the normalised LMO invariant multiply, a functor which sends every morphism of
`LCob_q` to its value takes tensor products of morphisms to tensor products.

## Main results

* `FiniteTypeFoundations.map_tensorHom_of_isLMOValue`: the functor is tensor-preserving.
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory

variable {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}

/-- **A functor given by the values preserves tensor products.** -/
theorem map_tensorHom_of_isLMOValue (F : LCobQ ⥤ TsACat ℚ)
    (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
    (hT : ∀ a b : LCobQ, F.obj (LCobQ.tensor a b) = F.obj a ⊗ F.obj b)
    (hval : ∀ (w v : LCobQ) (M : w ⟶ v)
      (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
        (NonAssocWord.length (v : NonAssocWord Unit))),
      IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
        F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm)
    {a a' b b' : LCobQ} (u : a ⟶ a') (v : b ⟶ b') :
    F.map (LCobQ.tensorHom u v) =
      eqToHom (hT a b) ≫ (F.map u ⊗ₘ F.map v) ≫ eqToHom (hT a' b').symm := by
  have key : ∀ {X X' Y Y' P Q : TsACat ℚ} (z : X ⟶ X') (z' : Y ⟶ Y') {A A' B B' : TsACat ℚ}
      (hA : A = X) (hA' : X' = A') (hB : B = Y) (hB' : Y' = B') (h₁ : P = X ⊗ Y)
      (h₂ : X' ⊗ Y' = Q) (hP : P = A ⊗ B) (hQ : A' ⊗ B' = Q),
      eqToHom h₁ ≫ (z ⊗ₘ z') ≫ eqToHom h₂ = eqToHom hP ≫
        ((eqToHom hA ≫ z ≫ eqToHom hA') ⊗ₘ (eqToHom hB ≫ z' ≫ eqToHom hB')) ≫ eqToHom hQ := by
    intro X X' Y Y' P Q z z' A A' B B' hA hA' hB hB' h₁ h₂ hP hQ
    subst hA hA' hB hB'
    simp
  have round : ∀ {A X A' X' : TsACat ℚ} (hA : A = X) (hA' : A' = X') (x : A ⟶ A'),
      x = eqToHom hA ≫ (eqToHom hA.symm ≫ x ≫ eqToHom hA') ≫ eqToHom hA'.symm := by
    intro A X A' X' hA hA' x
    subst hA hA'
    simp
  have map_eq : ∀ (p q : LCobQ) {g f : ℕ} (hg : g = NonAssocWord.length (p : NonAssocWord Unit))
      (hf : f = NonAssocWord.length (q : NonAssocWord Unit)) (c : LagrangianClass g f)
      (z : topSubstantial ℚ g f), IsLMOValue Φ p q c.1 z →
      F.map (X := p) (Y := q) (cast (congrArg₂ LagrangianClass hg hf) c) =
        eqToHom ((hF p).trans hg.symm) ≫ z ≫ eqToHom (hf.trans (hF q).symm) := by
    intro p q g f hg hf c z h
    subst hg hf
    exact (hval p q c z).1 h
  obtain ⟨z, hu⟩ : ∃ z : topSubstantial ℚ (NonAssocWord.length (a : NonAssocWord Unit))
      (NonAssocWord.length (a' : NonAssocWord Unit)),
      F.map u = eqToHom (hF a) ≫ z ≫ eqToHom (hF a').symm :=
    ⟨_, round (hF a) (hF a') _⟩
  obtain ⟨z', hv⟩ : ∃ z' : topSubstantial ℚ (NonAssocWord.length (b : NonAssocWord Unit))
      (NonAssocWord.length (b' : NonAssocWord Unit)),
      F.map v = eqToHom (hF b) ≫ z' ≫ eqToHom (hF b').symm :=
    ⟨_, round (hF b) (hF b') _⟩
  have h := map_eq (LCobQ.tensor a b) (LCobQ.tensor a' b') (LCobQ.length_tensor a b).symm
    (LCobQ.length_tensor a' b').symm _ _
    (IsLMOValue.tensor_class ((hval a a' u z).2 hu) ((hval b b' v z').2 hv))
  rw [hu, hv]
  exact h.trans (key z z' (hF a) (hF a').symm (hF b) (hF b').symm _ _ (hT a b) (hT a' b').symm)

end FiniteTypeFoundations

end
