import Canon.CategoryTheory.Enriched.FunctorCategory.Widening.FunctorCategory

universe w u u₁

open CategoryTheory MonoidalCategory Opposite

namespace EnrichedWidening

section Printed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {D : Type w} [EnrichedCategory V D] {M : Type u₁} [EnrichedCategory V M]

/-- Over a closed symmetric `V`, a family `σ d : A → M(Fd, Gd)` is a `V`-wedge (a point of the
presheaf that the enriched end represents) exactly when it equalizes the two maps of Riehl's
(7.3.3) at every pair `(d, d')`: the top one, composing in the second coordinate with
`D(d, d')`, and the bottom one, precomposing in the first, both curried into
`V(D(d, d'), M(Fd, Gd'))`. -/
theorem enrichedWedge_iff_equalizes (F G : EnrichedFunctor V D M) (A : V)
    (σ : ∀ d : D, A ⟶ (F.obj d ⟶[V] G.obj d)) :
    (∃ τ : GradedNatTrans ((Center.ofBraided V).obj A) F G, τ.app = σ) ↔
      ∀ d d' : D,
        σ d ≫ MonoidalClosed.curry ((β_ (d ⟶[V] d') _).hom ≫ _ ◁ G.map d d' ≫
          eComp V (F.obj d) (G.obj d) (G.obj d')) =
        σ d' ≫ MonoidalClosed.curry (F.map d d' ▷ _ ≫
          eComp V (F.obj d) (F.obj d') (G.obj d')) := by
  have key : ∀ d d' : D,
      (σ d ≫ MonoidalClosed.curry ((β_ (d ⟶[V] d') _).hom ≫ _ ◁ G.map d d' ≫
          eComp V (F.obj d) (G.obj d) (G.obj d')) =
        σ d' ≫ MonoidalClosed.curry (F.map d d' ▷ _ ≫
          eComp V (F.obj d) (F.obj d') (G.obj d'))) ↔
      ((β_ A (d ⟶[V] d')).hom ≫ (F.map d d' ⊗ₘ σ d') ≫ eComp V _ _ _ =
        (σ d ⊗ₘ G.map d d') ≫ eComp V _ _ _) := by
    intro d d'
    rw [← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_left,
      MonoidalClosed.curry_injective.eq_iff, BraidedCategory.braiding_naturality_right_assoc,
      whisker_exchange_assoc, ← tensorHom_def_assoc, ← tensorHom_def_assoc,
      SymmetricCategory.braiding_swap_eq_inv_braiding, Iso.inv_comp_eq, eq_comm]
  constructor
  · rintro ⟨τ, rfl⟩ d d'
    exact (key d d').2 (τ.naturality d d')
  · intro h
    exact ⟨⟨σ, fun d d' => (key d d').1 (h d d')⟩, rfl⟩

end Printed

section Wider

attribute [local instance] unitHoms

/-- The enriched end of any two `NatAdd`-functors of `unitHoms` exists, though the base `NatAdd`
is not closed, a case the print does not cover. -/
theorem hasEnrichedEnd_outside_print (F G : EnrichedFunctor NatAdd Bool Bool) :
    IsEmpty (MonoidalClosed NatAdd) ∧ HasEnrichedEnd F G :=
  ⟨natAdd_not_closed, hasEnrichedEnd_natAdd F G⟩

end Wider

end EnrichedWidening
