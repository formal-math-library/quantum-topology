import Canon.AlgebraicTopology.Quasicategory.Enriched.Equivalence

/-!
# Change of enrichment along a lax monoidal functor

A lax monoidal functor `F : V ⟶ W` sends a V-∞-category `C` to the W-∞-category `F_* C` with the
same objects and the algebra `F ∘ C`. So `V ↦ Alg_cat(V)` is a functor on monoidal ∞-categories
and lax monoidal functors. It classifies two fibrations, with the same fibres `Alg_cat(V)`:

* the Cartesian fibration `Alg_cat,co ⟶ (Mon^lax)ᵒᵖ`, whose arrows `(V, C) ⟶ (W, D)` are a lax
  monoidal functor `F : W ⟶ V` with a V-functor `C ⟶ F_* D`: these are
  `SSet.MonoidalCategoricalAlgebra.Hom`;
* the coCartesian fibration `Alg_cat ⟶ Mon^lax`, whose arrows `(V, C) ⟶ (W, D)` are a lax monoidal
  functor `F : V ⟶ W` with a W-functor `F_* C ⟶ D`.

## Main definitions

* `ComplementaryLemmas.changeOfEnrichment`: the W-∞-category `F_* C`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

noncomputable section

namespace ComplementaryLemmas

variable {V W : SSet.{u}} {p : V ⟶ deltaOpNerve.{u}} {q : W ⟶ deltaOpNerve.{u}}

/-- The functor `Δ_Sᵒᵖ ⟶ V` of a V-∞-category lies over `Δᵒᵖ`. -/
theorem toHom_proj (C : CategoricalAlgebraOnSpace p) : C.toHom ≫ p = operatorsOnSpace C.obj := by
  have hc := congrArg (fun φ => yonedaEquiv.symm C.alg.1 ≫ φ) (Limits.pullback.condition
    (f := (ihom (operatorsOn C.obj)).map p) (g := SSet.const (X := Δ[0])
      (yonedaEquiv (MonoidalClosed.curry (fst (operatorsOn C.obj) Δ[0] ≫
        operatorsOnSpace C.obj)))))
  simp only [← Category.assoc, SSet.yonedaEquiv_symm_comp, comp_const] at hc
  rw [CategoricalAlgebraOnSpace.toHom, relativeFunctorSpace.toHom, homOfVertex, Category.assoc,
    ← MonoidalClosed.uncurry_natural_right, SSet.yonedaEquiv_symm_comp, hc,
    ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The functor `Δ_Sᵒᵖ ⟶ V` of a V-∞-category keeps the coCartesian edges over inert maps. -/
theorem isPlanarInertEdge_toHom (C : CategoricalAlgebraOnSpace p) {e : (operatorsOn C.obj) _⦋1⦌}
    (he : IsPlanarInertEdge (operatorsOnSpace C.obj) e) :
    IsPlanarInertEdge p (C.toHom.app _ e) := by
  have hx := C.alg.2
  simp only [planarOperadAlgebras, edgePreservingFunctors, Subcomplex.largestWith,
    Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB _ hxB e he

/-- The W-∞-category `F_* C` of a V-∞-category `C` and a lax monoidal functor `F : V ⟶ W`: it has
the objects of `C`, and its algebra is the composite of `F` with the algebra of `C`. As for
`SSet.CategoricalAlgebraOnSpace`, the projections of `V` and `W` to `Δᵒᵖ` may be any maps.

See more: gepner-haugseng-enriched p.42 -/
def changeOfEnrichment (F : V ⟶ W) (hF : IsGeneralizedOperadMap p q F)
    (C : CategoricalAlgebraOnSpace p) : CategoricalAlgebraOnSpace q where
  obj := C.obj
  kan := C.kan
  alg := enrichedCategoriesOn.ofHom C.obj (C.toHom ≫ F)
    (by rw [Category.assoc, hF.1, toHom_proj]) fun e he => ⟨by
      have h : q.app _ (F.app _ (C.toHom.app _ e)) = p.app _ (C.toHom.app _ e) := by
        rw [← NatTrans.comp_app_apply, hF.1]
      rw [NatTrans.comp_app_apply, h]
      exact (isPlanarInertEdge_toHom C he).1, hF.2 _ (isPlanarInertEdge_toHom C he)⟩

end ComplementaryLemmas
