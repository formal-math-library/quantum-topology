import Canon.CategoryTheory.Omega.Basic.Opposite

universe u

namespace SSet.OppositeSanity

open CategoryTheory Limits Simplicial Opposite

/-- The functor of `C^○` is `C` precomposed with the reversal of `Δᵒᵖ_S`. Catches an opposite
whose functor is not the reversed one. Catalogue: ht-con-opposite-enriched-category. -/
theorem op_functor {V : SSet.{u}} {p : V ⟶ SSet.deltaOpNerve.{u}} {S : Type u}
    (C : SSet.CategoricalAlgebra p S) : C.op.functor = C.opFunctor :=
  SSet.OmegaOpposite.toHom_vertexOfHom C.opFunctor (SSet.OmegaOpposite.opFunctor_comp_monoidalRev C)

/-- `Mor_{C^○}(x, y) = Mor_C(y, x)`, for the algebra `C^○` over `V^rev`. Catches an opposite that
keeps `Mor` unreversed. Catalogue: ht-con-opposite-enriched-category. -/
theorem op_mor {V : SSet.{u}} {p : V ⟶ SSet.deltaOpNerve.{u}} {S : Type u}
    (C : SSet.CategoricalAlgebra p S) (x y : S) : C.op.mor x y = C.mor y x := by
  have h : (![x, y] : Fin 2 → S) ∘ Fin.rev = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [SSet.CategoricalAlgebra.mor, SSet.CategoricalAlgebra.mor, op_functor]
  change C.functor.app _ ((nerveMap (SSet.deltaOpOver.revFunctor S)).app _
    (SSet.deltaOpOver.vertex 1 ![x, y])) = C.functor.app _ (SSet.deltaOpOver.vertex 1 ![y, x])
  congr 1
  exact ComposableArrows.ext₀ (Sigma.ext rfl (heq_of_eq h))

/-- Catalogue:
ht-con-opposite-enriched-category. -/
theorem op_composition {V : SSet.{u}} {p : V ⟶ SSet.deltaOpNerve.{u}} {S : Type u}
    (C : SSet.CategoricalAlgebra p S) (x y z : S) :
    C.op.composition x y z = C.composition z y x := by
  have h3 : (![x, y, z] : Fin 3 → S) ∘ Fin.rev = ![z, y, x] := by
    funext i; fin_cases i <;> rfl
  have h2 : (![x, z] : Fin 2 → S) ∘ Fin.rev = ![z, x] := by
    funext i; fin_cases i <;> rfl
  rw [SSet.CategoricalAlgebra.composition, SSet.CategoricalAlgebra.composition, op_functor]
  change C.functor.app _ ((nerveMap (SSet.deltaOpOver.revFunctor S)).app _
    (SSet.deltaOpOver.compositionEdge x y z)) =
      C.functor.app _ (SSet.deltaOpOver.compositionEdge z y x)
  congr 1
  refine ComposableArrows.ext₁ (Sigma.ext rfl (heq_of_eq h3)) (Sigma.ext rfl (heq_of_eq h2)) ?_
  apply CategoryOfElements.ext
  rw [CategoryOfElements.comp_val, CategoryOfElements.comp_val]
  erw [SSet.OmegaOpposite.eqToHom_fst, SSet.OmegaOpposite.eqToHom_fst, eqToHom_refl,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  refine Quiver.Hom.unop_inj ?_
  ext i : 3
  fin_cases i <;> rfl

/-- `(C^○)^○` has the functor of `C`. Catches an
opposite whose reversal is not an involution. Catalogue: ht-con-opposite-enriched-category. -/
theorem op_op_functor {V : SSet.{u}} {p : V ⟶ SSet.deltaOpNerve.{u}} {S : Type u}
    (C : SSet.CategoricalAlgebra p S) : C.op.op.functor = C.functor := by
  rw [op_functor, SSet.CategoricalAlgebra.opFunctor, op_functor, SSet.CategoricalAlgebra.opFunctor,
    ← Category.assoc]
  change nerveMap (SSet.deltaOpOver.revFunctor S ⋙ SSet.deltaOpOver.revFunctor S) ≫ C.functor = _
  rw [SSet.OmegaOpposite.revFunctor_comp_self]
  exact Category.id_comp _

/-- There is a categorical algebra whose opposite has another functor: over the terminal
`V = N(Δᵒᵖ)` with one object, the functor of `C` is the projection, that of `C^○` the projection
followed by `N(revᵒᵖ)`, and they differ on the edge over `δ₀ : [0] → [1]`. Catches an opposite
that returns `C` itself over `V`. Catalogue: ht-con-opposite-enriched-category. -/
theorem exists_op_functor_ne :
    ∃ C : SSet.CategoricalAlgebra (𝟙 SSet.deltaOpNerve.{u}) PUnit.{u + 1},
      C.op.functor ≠ C.functor := by
  have htop : SSet.categoricalAlgebras (𝟙 SSet.deltaOpNerve.{u}) PUnit.{u + 1} = ⊤ :=
    eq_top_iff.2 (le_sSup fun _ _ _ _ _ _ τ _ sq =>
      ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id _ }⟩⟩)
  obtain ⟨C, hC⟩ : ∃ C : SSet.CategoricalAlgebra (𝟙 SSet.deltaOpNerve.{u}) PUnit.{u + 1},
      C.functor = SSet.deltaOpOver.proj PUnit.{u + 1} :=
    ⟨⟨SSet.OmegaOpposite.vertexOfHom (SSet.deltaOpOver.proj PUnit.{u + 1}) (Category.comp_id _),
      by rw [htop]; trivial⟩, SSet.OmegaOpposite.toHom_vertexOfHom _ (Category.comp_id _)⟩
  refine ⟨C, fun h' => ?_⟩
  have h : C.opFunctor = C.functor := (SSet.OmegaOpposite.toHom_vertexOfHom C.opFunctor
    (SSet.OmegaOpposite.opFunctor_comp_monoidalRev C)).symm.trans h'
  rw [SSet.CategoricalAlgebra.opFunctor, hC, SSet.OmegaOpposite.revFunctor_proj] at h
  let e : (SSet.deltaOpOver PUnit.{u + 1}) _⦋1⦌ :=
    ComposableArrows.mk₁
      (X₀ := (⟨op ⦋1⦌, fun _ => PUnit.unit⟩ : (SSet.objectTuples PUnit).Elements))
      (X₁ := ⟨op ⦋0⦌, fun _ => PUnit.unit⟩) ⟨(SimplexCategory.δ 0).op, rfl⟩
  have h0 := congrArg (fun F => (((F.app _ e).down.hom.unop.toOrderHom 0 : Fin _) : ℕ)) h
  exact absurd h0 (by change ¬ ((0 : ℕ) = 1); omega)

end SSet.OppositeSanity

#print axioms SSet.OppositeSanity.op_composition
#print axioms SSet.isIso_categoricalAlgebrasOp
#print axioms SSet.categoricalAlgebrasOp_functor

