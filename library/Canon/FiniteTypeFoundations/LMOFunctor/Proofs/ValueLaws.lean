/-
The laws of the normalised values, read from the functor which they form.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Functor

/-!
# The laws of the values

Since the values form a functor, every Lagrangian class has exactly one, the value of a composite
is the composite of the values and that of a product is the identity.

## Main results

* `FiniteTypeFoundations.lmoValueLaws`
-/

noncomputable section

namespace FiniteTypeFoundations

open CategoryTheory StrandChord

/-- **Values exist, are unique, compose and are the identities on products.** -/
theorem lmoValueLaws {Φ : CompletedChordAlgebra ℚ (Fin 3)} (hA : IsAssociator ℚ Φ)
    (hΦ : IsGroupLike Φ) :
    (∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ c : LagrangianClass g f, ∃ z : TsA ℚ g f, IsLMOValue Φ w v c.1 z) ∧
    (∀ {g f : ℕ} {w v : NonAssocWord Unit}, w.length = g → v.length = f →
      ∀ (c : LagrangianClass g f) (z z' : TsA ℚ g f),
        IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z') ∧
    (∀ {g h f : ℕ} {w x v : NonAssocWord Unit},
      w.length = g → x.length = h → v.length = f →
      ∀ (c : LagrangianClass g h) (d : LagrangianClass h f) (y : TsA ℚ g h) (z : TsA ℚ h f),
        IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
        IsLMOValue Φ w v (LagrangianClass.comp c d).1 (TsA.comp z y)) ∧
    ∀ {g : ℕ} {w : NonAssocWord Unit}, w.length = g →
      IsLMOValue Φ w w (CobordismClass.mk (Cobordism.identity g)) (TsA.id ℚ g) := by
  obtain ⟨F, hF, -, hchar, -, -⟩ := exists_lmoFunctor_proved.2 Φ hA hΦ
  have k₁ : ∀ {A A' B B' : TsACat ℚ} (e : A = A') (e' : B = B') (u : A ⟶ B),
      u = eqToHom e ≫ (eqToHom e.symm ≫ u ≫ eqToHom e') ≫ eqToHom e'.symm := by
    rintro A _ B _ rfl rfl u; simp
  have k₂ : ∀ {A A' B B' : TsACat ℚ} (e : A = A') (e' : B' = B) (u u' : A' ⟶ B'),
      eqToHom e ≫ u ≫ eqToHom e' = eqToHom e ≫ u' ≫ eqToHom e' → u = u' := by
    rintro A _ _ B rfl rfl u u' h; simpa using h
  have k₃ : ∀ {A A' B B' C C' : TsACat ℚ} (e : A = A') (e' : B = B') (e'' : C = C')
      (u : A' ⟶ B') (u' : B' ⟶ C'), (eqToHom e ≫ u ≫ eqToHom e'.symm) ≫
        (eqToHom e' ≫ u' ≫ eqToHom e''.symm) = eqToHom e ≫ (u ≫ u') ≫ eqToHom e''.symm := by
    rintro A _ B _ C _ rfl rfl rfl u u'; simp
  have hex : ∀ (w v : LCobQ) (c : w ⟶ v), ∃ z, IsLMOValue Φ w v c.1 z := fun w v c =>
    ⟨eqToHom (hF w).symm ≫ F.map c ≫ eqToHom (hF v), (hchar w v c _).2 (k₁ (hF w) (hF v) (F.map c))⟩
  have huniq : ∀ (w v : LCobQ) (c : w ⟶ v) z z',
      IsLMOValue Φ w v c.1 z → IsLMOValue Φ w v c.1 z' → z = z' := fun w v c z z' hz hz' => by
    have h := ((hchar w v c z).1 hz).symm.trans ((hchar w v c z').1 hz')
    exact k₂ _ _ z z' h
  have hcomp : ∀ (w x v : LCobQ) (c : w ⟶ x) (d : x ⟶ v) y z,
      IsLMOValue Φ w x c.1 y → IsLMOValue Φ x v d.1 z →
      IsLMOValue Φ w v (c ≫ d).1 (TsA.comp z y) := fun w x v c d y z hy hz => by
    refine (hchar w v (c ≫ d) _).2 ?_
    rw [F.map_comp, (hchar w x c y).1 hy, (hchar x v d z).1 hz]
    exact k₃ (hF w) (hF x) (hF v) y z
  refine ⟨fun {g f w v} hw hv c => ?_, fun {g f w v} hw hv c z z' hz hz' => ?_,
    fun {g h f w x v} hw hx hv c d y z hy hz => ?_, fun {g w} hw => ?_⟩
  · subst hw hv
    exact hex w v c
  · subst hw hv
    exact huniq w v c z z' hz hz'
  · subst hw hx hv
    exact hcomp w x v c d y z hy hz
  · subst hw
    refine (hchar w w (LagrangianClass.mk (Cobordism.identity _)
      (Cobordism.isLagrangian_identity _)) _).2 ?_
    refine (F.map_id w).trans ?_
    exact ((congrArg (eqToHom (hF w) ≫ ·) (Category.id_comp _)).trans
      (eqToHom_trans (hF w) (hF w).symm)).symm

end FiniteTypeFoundations

end
