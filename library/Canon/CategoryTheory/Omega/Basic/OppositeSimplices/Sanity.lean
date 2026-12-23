import Canon.CategoryTheory.Omega.Basic.OppositeSimplices

universe u

noncomputable section

namespace SSet.OppositeSimplicesSanity

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

/-- The vertex of `Fun_S(A, C)` named by a functor `F : A → C` over `S`. -/
def vertexOfFunctor {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C)
    (hF : F ≫ q = f) : (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _),
      Equiv.symm_apply_apply, ← curry_natural_right, Category.assoc, hF]))

/-- Over `p = 𝟙 N(Δᵒᵖ)` every functor over `N(Δᵒᵖ)` is a categorical algebra. -/
theorem categoricalAlgebras_id_eq_top (S : Type u) :
    categoricalAlgebras (𝟙 deltaOpNerve.{u}) S = ⊤ :=
  eq_top_iff.2 (le_sSup fun _ _ _ _ _ _ τ _ sq =>
    ⟨⟨{ l := τ, fac_left := by simpa using sq.w.symm, fac_right := Category.comp_id _ }⟩⟩)

/-- The enriched category over `p = 𝟙 N(Δᵒᵖ)` whose functor is the projection. -/
def terminalAlgebra (S : Type u) : CategoricalAlgebra (𝟙 deltaOpNerve.{u}) S :=
  ⟨vertexOfFunctor (deltaOpOver.proj S) (Category.comp_id _), by
    rw [categoricalAlgebras_id_eq_top]
    trivial⟩

/-- The edge `([1]; 0, 1) → ([0]; 1)` of `Δᵒᵖ_{Fin 2}`, over the face `δ₀`. -/
def faceZeroEdge : (deltaOpOver (Fin 2)) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := ⟨op ⦋1⦌, ![0, 1]⟩) (X₁ := ⟨op ⦋0⦌, ![1]⟩)
    ⟨(SimplexCategory.δ 0).op, by funext i; fin_cases i; rfl⟩

/-- Postcomposing a named functor with `q` names the composite. -/
theorem homOfVertex_map {A X Y : SSet.{u}} (q : X ⟶ Y) (w : ((ihom A).obj X) _⦋0⦌) :
    homOfVertex (((ihom A).map q).app _ w) = homOfVertex w ≫ q := by
  have hy : ∀ {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌),
      yonedaEquiv.symm (F.app _ x) = yonedaEquiv.symm x ≫ F := fun F x => by
    rw [Equiv.symm_apply_eq, yonedaEquiv_comp, Equiv.apply_symm_apply]
  simp only [homOfVertex, hy]
  rw [uncurry_natural_right, Category.assoc]

/-- The functor named by a vertex of `Fun_S(A, C)` lies over `S`. -/
theorem toHom_comp {A B C : SSet.{u}} {f : A ⟶ B} {q : C ⟶ B}
    (v : (relativeFunctorSpace f q) _⦋0⦌) : relativeFunctorSpace.toHom v ≫ q = f := by
  unfold relativeFunctorSpace.toHom
  rw [← homOfVertex_map, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
  have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := by
    ext i
    fin_cases i
    rfl
  simp only [const_app, h0, op_id, Functor.map_id_apply, homOfVertex]
  change lift (𝟙 A) (stdSimplex.isTerminalObj₀.from A) ≫
    uncurry (yonedaEquiv.symm (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) = f
  rw [Equiv.symm_apply_apply, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Read in `Fun(Δᵒᵖ_S, V)`, the involution is precomposition with the reversal. -/
theorem opMap_fst {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u) :
    categoricalAlgebras.opMap p S ≫ (categoricalAlgebras (monoidalRev p) S).ι ≫
        pullback.fst _ _ =
      (categoricalAlgebras p S).ι ≫ pullback.fst _ _ ≫
        (pre (nerveMap (deltaOpOver.revFunctor S))).app V := by
  show (categoricalAlgebras p S).ι ≫ categoricalAlgebras.functorSpaceOp p S ≫
    pullback.fst _ _ = _
  unfold categoricalAlgebras.functorSpaceOp
  rw [pullback.lift_fst]

/-- Agreement with the standing vertex-level opposite: on vertices the involution gives
`CategoricalAlgebra.opFunctor`. Catches an involution without the reversal, or one that does not
extend the vertex-level opposite. -/
theorem functor_opMap {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u}) (S : Type u)
    (C : CategoricalAlgebra p S) :
    CategoricalAlgebra.functor ((categoricalAlgebras.opMap p S).app _ C) = C.opFunctor := by
  unfold CategoricalAlgebra.opFunctor
  change homOfVertex ((categoricalAlgebras.opMap p S ≫ (categoricalAlgebras (monoidalRev p) S).ι ≫
    pullback.fst _ _).app _ C) = _
  rw [opMap_fst]
  simp only [NatTrans.comp_app_apply]
  exact homOfVertex_precomp _ _

/-- Inhabitant: the opposite of the terminal algebra with two objects, an enriched category over
`V^rev` for `V = N(Δᵒᵖ)`. Catches a map that leaves `Alg_{Δᵒᵖ_S}(V^rev)` or lands over `V`. -/
def terminalAlgebraOp : CategoricalAlgebra (monoidalRev (𝟙 deltaOpNerve.{0})) (Fin 2) :=
  (categoricalAlgebras.opMap _ _).app _ (terminalAlgebra _)

/-- Inhabitant: the functor space vertex named by the reversed projection `Δᵒᵖ_{Fin 2} → N(Δᵒᵖ)`.
Catches a map of functor spaces that does not land over `V^rev`. -/
def terminalFunctorOp :
    (relativeFunctorSpace (deltaOpOver.proj (Fin 2)) (monoidalRev (𝟙 deltaOpNerve.{0}))) _⦋0⦌ :=
  (categoricalAlgebras.functorSpaceOp _ _).app _ (terminalAlgebra _).1

/-- Degenerate case: over the empty set of objects the involution is the only map that reads as
precomposition with the reversal. Catches a uniqueness that fails on the trivial case. -/
theorem opMap_unique_empty {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u})
    (F : (categoricalAlgebras p PEmpty.{u + 1} : SSet.{u}) ⟶
      (categoricalAlgebras (monoidalRev p) PEmpty.{u + 1} : SSet.{u}))
    (hF : F ≫ (categoricalAlgebras (monoidalRev p) PEmpty.{u + 1}).ι ≫ pullback.fst _ _ =
      (categoricalAlgebras p PEmpty.{u + 1}).ι ≫ pullback.fst _ _ ≫
        (pre (nerveMap (deltaOpOver.revFunctor PEmpty.{u + 1}))).app V) :
    F = categoricalAlgebras.opMap p PEmpty.{u + 1} := by
  rw [← cancel_mono (categoricalAlgebras (monoidalRev p) PEmpty.{u + 1}).ι]
  apply pullback.hom_ext
  · simpa only [Category.assoc] using hF.trans (opMap_fst p _).symm
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- The first claim of the source at the inhabitant: `Mor_{C○}(0, 1) = Mor_C(1, 0)` for the
terminal algebra with two objects. Catches an opposite that keeps the morphism objects. -/
theorem mor_terminalAlgebraOp : terminalAlgebraOp.mor 0 1 = (terminalAlgebra (Fin 2)).mor 1 0 := by
  unfold terminalAlgebraOp CategoricalAlgebra.mor
  rw [functor_opMap]
  unfold CategoricalAlgebra.opFunctor
  rw [NatTrans.comp_app_apply]
  congr 1
  erw [nerveMap_app_mk₀]
  congr 1
  change (⟨op ⦋1⦌, ![0, 1] ∘ Fin.rev⟩ : (objectTuples (Fin 2)).Elements) = ⟨op ⦋1⦌, ![1, 0]⟩
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The first claim of the source for every `V`: `Mor_{C○}(0, 1) = Mor_C(1, 0)` for an enriched
category with two objects. Catches an opposite that keeps the morphism objects in their order. -/
theorem mor_opMap_zero_one {V : SSet.{u}} (p : V ⟶ deltaOpNerve.{u})
    (C : CategoricalAlgebra p (ULift.{u} (Fin 2))) :
    CategoricalAlgebra.mor ((categoricalAlgebras.opMap p _).app _ C) ⟨0⟩ ⟨1⟩ =
      C.mor ⟨1⟩ ⟨0⟩ := by
  unfold CategoricalAlgebra.mor
  rw [functor_opMap]
  unfold CategoricalAlgebra.opFunctor
  rw [NatTrans.comp_app_apply]
  congr 1
  erw [nerveMap_app_mk₀]
  congr 1
  change (⟨op ⦋1⦌, ![⟨0⟩, ⟨1⟩] ∘ Fin.rev⟩ : (objectTuples (ULift.{u} (Fin 2))).Elements) =
    ⟨op ⦋1⦌, ![⟨1⟩, ⟨0⟩]⟩
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Separation: the opposite of the terminal algebra with two objects has a functor other than
the algebra's own. Catches an involution without the reversal. -/
theorem functor_terminalAlgebraOp_ne :
    CategoricalAlgebra.functor terminalAlgebraOp ≠
      CategoricalAlgebra.functor (terminalAlgebra (Fin 2)) := by
  intro h
  have h3 := toHom_comp (terminalAlgebra (Fin 2)).1
  change CategoricalAlgebra.functor (terminalAlgebra (Fin 2)) ≫ 𝟙 _ = _ at h3
  rw [Category.comp_id] at h3
  unfold terminalAlgebraOp at h
  rw [functor_opMap, CategoricalAlgebra.opFunctor, h3, deltaOpOver.revFunctor_proj] at h
  have h4 : ((SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2))).toOrderHom 0 : ℕ) =
      ((SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 : ℕ) :=
    congrArg (fun g => ((g.app (op ⦋1⦌) faceZeroEdge).down.hom.unop.toOrderHom 0 : ℕ)) h
  rw [SimplexCategory.rev_map_apply] at h4
  exact absurd h4 (by decide)

end SSet.OppositeSimplicesSanity

