import Canon.AlgebraicTopology.Quasicategory.Cosmos.Arrow
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra MonoidalClosed InfinityCosmos

namespace ArrowCheck

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- In `SSet`, `curry` of the left unitor, `Y ⟶ [𝟙, Y]`, is an isomorphism. -/
theorem isIso_curry_leftUnitor (Y : SSet.{v}) : IsIso (curry (λ_ Y).hom) :=
  ⟨⟨(λ_ _).inv ≫ (ihom.ev (𝟙_ SSet.{v})).app Y, by
      rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
        whiskerLeft_curry_ihom_ev_app, Iso.inv_hom_id], by
      rw [← curry_natural_left, leftUnitor_naturality, Iso.hom_inv_id_assoc,
        ← uncurry_id_eq_ev, curry_uncurry]⟩⟩

/-- The cotensor comparison of the enriched identity `𝟙 ⟶ C(A, A)` is `curry` of the left
unitor. -/
theorem cotensorComparison_eId (A m : C) :
    cotensorComparison SSet.{v} (eId SSet.{v} A) m = curry (λ_ (m ⟶[SSet.{v}] A)).hom := by
  have h : (β_ (𝟙_ SSet.{v}) (m ⟶[SSet.{v}] A)).hom =
      (λ_ (m ⟶[SSet.{v}] A)).hom ≫ (ρ_ (m ⟶[SSet.{v}] A)).inv := by
    rw [← braiding_rightUnitor, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [cotensorComparison, h, Category.assoc, e_comp_id, Category.comp_id]

/-- `A` with the enriched identity as counit is a cotensor of `A` by the unit `𝟙` of `SSet`. -/
noncomputable def unitCotensor (A : C) : Cotensor (𝟙_ SSet.{v}) A where
  obj := A
  counit := eId SSet.{v} A
  isIso_comparison m := by
    rw [cotensorComparison_eId]
    exact isIso_curry_leftUnitor _

/-- An enriched terminal object `T` (every `C(X, T)` terminal) is a cotensor of itself by any
simplicial set `K`. -/
noncomputable def terminalCotensor {T : C} (hT : ∀ X : C, IsTerminal (X ⟶[SSet.{v}] T))
    (K : SSet.{v}) : Cotensor K T where
  obj := T
  counit := (hT T).from K
  isIso_comparison m :=
    have h2 : IsTerminal ((ihom K).obj (m ⟶[SSet.{v}] T)) := (hT m).isTerminalObj (ihom K) _
    ⟨⟨(hT m).from _, (hT m).hom_ext _ _, h2.hom_ext _ _⟩⟩

/-- An ∞-cosmos has an enriched terminal object (the empty enriched product). -/
theorem exists_enrichedTerminal [CategoryWithFibrations C] [InfinityCosmos C] :
    ∃ T : C, ∀ X : C, Nonempty (IsTerminal (X ⟶[SSet.{v}] T)) := by
  obtain ⟨c, hc⟩ := InfinityCosmos.exists_product (C := C) PEmpty (Functor.empty C)
  exact ⟨c.pt, fun X =>
    ⟨isLimitEquivIsTerminalOfIsEmpty _ _ (Limits.Cone.IsConicalLimit.isLimit_eCoyoneda hc X).some⟩⟩

/-- An enriched terminal object is terminal in the underlying category. -/
noncomputable def isTerminal_of_enriched {T : C} (hT : ∀ X : C, IsTerminal (X ⟶[SSet.{v}] T)) :
    IsTerminal T :=
  IsTerminal.ofUniqueHom (fun X => (eHomEquiv SSet.{v}).symm ((hT X).from _)) fun X m =>
    (eHomEquiv SSet.{v}).injective (by rw [Equiv.apply_symm_apply]; exact (hT X).hom_ext _ _)

/-- The vertex `j` of `Δ[1]` as a map out of the unit `𝟙` of `SSet`. -/
noncomputable def vertex (j : Fin 2) : 𝟙_ SSet.{v} ⟶ Δ[1] :=
  (SSet.unitHomEquiv _).symm (SSet.stdSimplex.obj₀Equiv.symm j)

/-- The vertex `j` of `Δ[1]`, a map out of the unit `𝟙` of `SSet`, is a monomorphism. -/
theorem mono_vertex (j : Fin 2) : Mono (vertex.{v} j) :=
  haveI : IsSplitMono (vertex.{v} j) := IsSplitMono.mk' ⟨toUnit _, toUnit_unique _ _⟩
  inferInstance

/-- Whiskering the enriched identity of `Y` by `r : X ⟶ Y` names `r`. -/
theorem eId_comp_eHomWhiskerRight {X Y : C} (r : X ⟶ Y) :
    eId SSet.{v} Y ≫ eHomWhiskerRight SSet.{v} r Y = eHomEquiv SSet.{v} r := by
  conv_rhs => rw [← Category.comp_id r, eHomEquiv_comp, eHomEquiv_id]
  rw [eHomWhiskerRight, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc]

/-- The counit of an arrow object at the vertex `j` names the evaluation `ev j`. -/
theorem vertex_comp_counit {A : C} (P : ArrowObject A) (j : Fin 2) :
    vertex j ≫ P.counit = eHomEquiv SSet.{v} (P.ev j) := by
  apply (SSet.unitHomEquiv _).injective
  have h : (vertex.{v} j).app (op ⦋0⦌) PUnit.unit = SSet.stdSimplex.obj₀Equiv.symm j :=
    (SSet.unitHomEquiv (Δ[1] : SSet.{v})).apply_symm_apply (SSet.stdSimplex.obj₀Equiv.symm j)
  change P.counit.app _ ((vertex j).app _ PUnit.unit) = (homEquiv' P.obj A) (P.ev j)
  rw [h, ArrowObject.ev, Equiv.apply_symm_apply]

end ArrowCheck
