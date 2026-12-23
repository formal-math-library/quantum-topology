import Canon.Lemmas.CategoryTheory.Monoidal.BaseChangeProjectionDual

/-!
# Transposes at tensor products with a dualisable object

Let `ba ≅ g r ⊗ n` and `cv ≅ f r ⊗ c`, let `ba ⟶ b` be universal as `r` varies, `η` universal
out of `p c` into `q n ⊗ -` and `κ` universal into `q b ⊗ x`.  A map `l : p cv ⟶ q ba ⊗ x` given
by the base change and `η` then has invertible transpose after the map to `b`, when the exchange
and projection maps are invertible (Ben-Zvi, Francis and Nadler, proof of Theorem 4.14).

## Main results

* `CategoryTheory.Adjunction.isIso_transpose_of_unit_baseChange`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C]
  {T : Type u₄} [Category.{v₄} T] [MonoidalCategory T]
  {g : A ⥤ C} {g' : C ⥤ A} (adjg : g ⊣ g') {f : A ⥤ B}
  {p : B ⥤ T} [p.Monoidal] {p' : T ⥤ B} (adjp : p ⊣ p') {q : C ⥤ T} [q.Monoidal]
  (e : f ⋙ p ⟶ g ⋙ q) {n n' : C}

include adjg adjp in
/-- **The transpose at a tensor product with a dualisable object is invertible.** -/
theorem isIso_transpose_of_unit_baseChange [ExactPairing n n'] {r : A} {b ba : C} {c cv r' : B}
    {x : T} (aB : ba ≅ g.obj r ⊗ n) (ε : ba ⟶ b)
    (h₀ : ∀ V, Function.Bijective fun z : V ⟶ r => g.map z ▷ n ≫ aB.inv ≫ ε)
    (η : p.obj c ⟶ q.obj n ⊗ x)
    (hη : ∀ y, Function.Bijective fun z : x ⟶ y => η ≫ q.obj n ◁ z)
    (κ : p.obj r' ⟶ q.obj b ⊗ x) (hκ : ∀ V, Function.Bijective fun z : V ⟶ r' => p.map z ≫ κ)
    (aC : cv ≅ f.obj r ⊗ c) (l : p.obj cv ⟶ q.obj ba ⊗ x)
    (hl : l ≫ (q.map aB.hom ≫ δ q (g.obj r) n) ▷ x ≫ (α_ _ _ _).hom =
      p.map aC.hom ≫ δ p (f.obj r) c ≫ (e.app r ⊗ₘ η))
    (d : cv ⟶ r') (hd : p.map d ≫ κ = l ≫ q.map ε ▷ x)
    [IsIso (exchangeMap adjg adjp e (b ⊗ n'))]
    [IsIso (adjp.projectionMapRight (q.obj (b ⊗ n')) c)] : IsIso d := by
  have h : IsIso (aC.inv ≫ d) := by
    refine isIso_of_universal_unit_baseChange (n' := n') adjg adjp e (aB.inv ≫ ε) h₀ η hη κ hκ _ ?_
    have hl' : l = p.map aC.hom ≫ δ p (f.obj r) c ≫ (e.app r ⊗ₘ η) ≫ (α_ _ _ _).inv ≫
        μ q (g.obj r) n ▷ x ≫ q.map aB.inv ▷ x := by
      rw [← reassoc_of% hl]
      dsimp only [Functor.comp_obj]
      rw [Iso.hom_inv_id_assoc, comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc (δ q _ _), Functor.Monoidal.δ_μ, id_whiskerRight_assoc,
        ← comp_whiskerRight, ← Functor.map_comp, Iso.hom_inv_id, q.map_id, id_whiskerRight,
        Category.comp_id]
    simp only [Functor.map_comp, Category.assoc, hd, hl', comp_whiskerRight,
      Iso.map_inv_hom_id_assoc]
  rw [show d = aC.hom ≫ aC.inv ≫ d from (aC.hom_inv_id_assoc d).symm]
  infer_instance

end CategoryTheory.Adjunction
