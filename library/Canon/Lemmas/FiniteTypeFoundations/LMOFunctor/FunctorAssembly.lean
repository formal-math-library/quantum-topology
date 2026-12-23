import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TensorMap

/-!
# The LMO functor from the properties of the values

When every class of Lagrangian q-cobordisms has exactly one value of the normalised invariant and
the values compose, the values form a functor as soon as the identities have the identities as
values, and it preserves tensor products.

## Main results

* `FiniteTypeFoundations.exists_functor_of_isLMOValue`.
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory MonoidalCategory

/-- **The functor of the values**, with its two properties. -/
theorem exists_functor_of_isLMOValue {Φ : StrandChord.CompletedChordAlgebra ℚ (Fin 3)}
    (hex : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z)
    (huniq : ∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z')
    (hid : ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g))
    (hcomp : ∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y)) :
    ∃ (F : LCobQ ⥤ TsACat ℚ)
      (hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit))
      (hT : ∀ a b : LCobQ, F.obj (LCobQ.tensor a b) = F.obj a ⊗ F.obj b),
      (∀ (w v : LCobQ) (M : w ⟶ v)
          (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
            (NonAssocWord.length (v : NonAssocWord Unit))),
        IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
          F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm) ∧
      ∀ (a a' b b' : LCobQ) (u : a ⟶ a') (v : b ⟶ b'),
        F.map (LCobQ.tensorHom u v) =
          eqToHom (hT a b) ≫ (F.map u ⊗ₘ F.map v) ≫ eqToHom (hT a' b').symm := by
  choose val hval using fun (a b : LCobQ) (M : a ⟶ b) =>
    hex (w := LCobQObj.word a) (v := LCobQObj.word b) rfl rfl M
  let F : LCobQ ⥤ TsACat ℚ :=
    { obj := fun a => TsAObj.of (k := ℚ) (LCobQObj.word a).length
      map := fun {a b} M => val a b M
      map_id := fun a => huniq rfl rfl _ _ _ (hval a a (𝟙 a)) (hid rfl)
      map_comp := fun {a b c} M N => huniq rfl rfl _ _ _ (hval a c (M ≫ N))
        (hcomp rfl rfl rfl M N _ _ (hval a b M) (hval b c N)) }
  have hF : ∀ w : LCobQ, F.obj w = NonAssocWord.length (w : NonAssocWord Unit) := fun _ => rfl
  have hchar : ∀ (w v : LCobQ) (M : w ⟶ v)
      (z : topSubstantial ℚ (NonAssocWord.length (w : NonAssocWord Unit))
        (NonAssocWord.length (v : NonAssocWord Unit))),
      IsLMOValue Φ (w : NonAssocWord Unit) (v : NonAssocWord Unit) (Subtype.val M) z ↔
        F.map M = eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm := by
    intro w v M z
    have e : eqToHom (hF w) ≫ z ≫ eqToHom (hF v).symm = z :=
      (Category.id_comp (X := F.obj w) (Y := F.obj v) _).trans
        (Category.comp_id (X := F.obj w) (Y := F.obj v) z)
    exact ⟨fun h => (huniq rfl rfl _ _ _ (hval w v M) h).trans e.symm,
      fun h => h.trans e ▸ hval w v M⟩
  have hT : ∀ a b : LCobQ, F.obj (LCobQ.tensor a b) = F.obj a ⊗ F.obj b :=
    fun a b => TsAObj.ext (k := ℚ) (LCobQ.length_tensor a b)
  exact ⟨F, hF, hT, hchar, fun _ _ _ _ u v =>
    map_tensorHom_of_isLMOValue F hF hT hchar u v⟩

end FiniteTypeFoundations

end
