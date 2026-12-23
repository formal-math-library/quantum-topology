import Canon.AlgebraicTopology.Quasicategory.Fundamental
import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.AlgebraicTopology.KTheory.Waldhausen.Theory
import Canon.CategoryTheory.InfinityTwo.Functor
import Canon.AlgebraicTopology.Quasicategory.Slice

/-!
# Adjointable squares, and simplicial sets over `Δ¹ × A`

Left and right adjointable squares in a bicategory; the functor from simplicial sets over `Δ¹ × A`
to maps of simplicial sets over `A`, and its left adjoint; coCartesian fibrations with the maps that
preserve coCartesian edges.

For quasi-categories the full notions of adjointability are `InfinityCat.IsLeftAdjointable`,
`InfinityCat.IsRightAdjointable` and, for the squares of a coCartesian fibration,
`InfinityCat.IsLeftAdjointableAlong` and `InfinityCat.IsRightAdjointableAlong`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b c d : B}

/-- A square of 1-morphisms that commutes up to `α : G ≫ V ≅ U ≫ G'` is left adjointable if `G` and
`G'` have left adjoints `F` and `F'` and the mate `V ≫ F' ⟶ F ≫ U` of `α` is invertible. -/
def IsLeftAdjointableSquare {G : a ⟶ b} {U : a ⟶ c} {V : b ⟶ d} {G' : c ⟶ d}
    (α : G ≫ V ≅ U ≫ G') : Prop :=
  ∃ (F : b ⟶ a) (F' : d ⟶ c) (adj : F ⊣ G) (adj' : F' ⊣ G'),
    IsIso ((mateEquiv adj adj').symm α.hom)

/-- A square of 1-morphisms that commutes up to `α : G ≫ V ≅ U ≫ G'` is right adjointable if `G` and
`G'` have right adjoints `H` and `H'` and the mate `H ≫ U ⟶ V ≫ H'` of the inverse of `α` is
invertible. -/
def IsRightAdjointableSquare {G : a ⟶ b} {U : a ⟶ c} {V : b ⟶ d} {G' : c ⟶ d}
    (α : G ≫ V ≅ U ≫ G') : Prop :=
  ∃ (H : b ⟶ a) (H' : d ⟶ c) (adj : G ⊣ H) (adj' : G' ⊣ H'), IsIso (mateEquiv adj adj' α.inv)

end CategoryTheory.Bicategory

namespace SSet

/-- Every diagram in `X` whose shape has fewer than `κ` nondegenerate simplices has a colimit
cocone. -/
def IsCardinalCocomplete (κ : Cardinal.{w}) (X : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) (p : K ⟶ X),
    Cardinal.lift.{w} (Cardinal.mk (Σ n : ℕ, K.nonDegenerate n)) < Cardinal.lift.{u} κ →
      ∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c

/-- The inclusion of `A` in `Δ¹ × A` over the vertex `ε` of `Δ¹`. -/
noncomputable def endpointSection (A : SSet.{u}) (ε : Fin 2) : A ⟶ Δ[1] ⊗ A :=
  lift (const (stdSimplex.obj₀Equiv.symm ε)) (𝟙 A)

/-- The natural map `Z^{Δ¹} ⟶ Z` that evaluates at the vertex `ε` of `Δ¹`. -/
noncomputable def evalEndpoint (ε : Fin 2) : ihom (Δ[1] : SSet.{u}) ⟶ 𝟭 SSet.{u} where
  app Z := evalAt Z (stdSimplex.obj₀Equiv.symm ε)
  naturality Z Z' h := by
    simp only [Functor.id_obj, Functor.id_map, evalAt, Category.assoc]
    rw [← ihom.ev_naturality, ← Category.assoc, ← Category.assoc, lift_whiskerLeft, comp_lift,
      comp_const, Category.comp_id, Category.id_comp]

/-- The functor `p_*` for the projection `p : Δ¹ × A ⟶ A`: it sends `W` to the pullback of
`W^{Δ¹} ⟶ (Δ¹ × A)^{Δ¹}` along the map from `A` that transposes the identity. -/
noncomputable def projPushforward (A : SSet.{u}) : Over (Δ[1] ⊗ A) ⥤ Over A :=
  Over.post (ihom Δ[1]) ⋙ Over.pullback (curry (𝟙 (Δ[1] ⊗ A)))

/-- Evaluation at the vertex `ε` of `Δ¹`, from `p_* W` to the part of `W` over `{ε} × A`. -/
noncomputable def tStarApp (A : SSet.{u}) (ε : Fin 2) (W : Over (Δ[1] ⊗ A)) :
    (projPushforward A).obj W ⟶ (Over.pullback (endpointSection A ε)).obj W :=
  Over.homMk (pullback.lift (pullback.fst ((Over.post (ihom Δ[1])).obj W).hom (curry (𝟙 _)) ≫
    (evalEndpoint ε).app W.left) (pullback.snd _ _) (by
      have n := (evalEndpoint.{u} ε).naturality W.hom
      simp only [Functor.id_obj, Functor.id_map] at n
      have e : curry (𝟙 (Δ[1] ⊗ A)) ≫ (evalEndpoint ε).app (Δ[1] ⊗ A) = endpointSection A ε := by
        dsimp only [evalEndpoint, evalAt, endpointSection]
        rw [← Category.assoc, comp_lift, comp_const, Category.comp_id,
          ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc, ← uncurry_eq,
          uncurry_curry, Category.comp_id]
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·) n.symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (evalEndpoint ε).app (Δ[1] ⊗ A))
          pullback.condition).trans ((Category.assoc _ _ _).trans
            (congrArg (pullback.snd _ _ ≫ ·) e))))))) (pullback.lift_snd _ _ _)

/-- The functor that sends a simplicial set `W` over `Δ¹ × A` to the map over `A` from `p_* W` to
the part of `W` over `{1} × A`, evaluation at `1`. -/
noncomputable def tStar (A : SSet.{u}) : Over (Δ[1] ⊗ A) ⥤ Arrow (Over A) where
  obj W := Arrow.mk (tStarApp A 1 W)
  map {W W'} g := Arrow.homMk ((projPushforward A).map g)
    ((Over.pullback (endpointSection A 1)).map g) (by
      ext : 1
      apply pullback.hom_ext
      · refine (Category.assoc _ _ _).trans ?_
        refine (whisker_eq _ (pullback.lift_fst _ _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (eq_whisker (pullback.lift_fst _ _ _) _).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (whisker_eq _ ((evalEndpoint _).naturality g.left)).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).trans ?_)
        refine (whisker_eq _ (pullback.lift_fst _ _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (eq_whisker (pullback.lift_fst _ _ _) _).trans ?_
        exact Category.assoc _ _ _
      · refine (Category.assoc _ _ _).trans ?_
        refine (whisker_eq _ (pullback.lift_snd _ _ _)).trans ?_
        refine (pullback.lift_snd _ _ _).trans ?_
        refine Eq.symm ((Category.assoc _ _ _).trans ?_)
        refine (whisker_eq _ (pullback.lift_snd _ _ _)).trans ?_
        exact pullback.lift_snd _ _ _)

/-- A left adjoint of `tStar A`. -/
structure ArrowSliceAdjunction (A : SSet.{u}) where
  /-- The left adjoint. -/
  tShriek : Arrow (Over A) ⥤ Over (Δ[1] ⊗ A)
  /-- The adjunction. -/
  adj : tShriek ⊣ tStar A

/-- The projection from the slice of `Δ¹` over its vertex `ε` to `Δ¹`. -/
noncomputable def intervalSliceProj (ε : Fin 2) : nerve (Over (ULift.up.{u} ε)) ⟶ Δ[1] :=
  nerveMap (Over.forget _) ≫ (stdSimplex.isoNerve 1).inv

/-- The pullback of `W` to the slice of `Δ¹` over its vertex `ε`, as a simplicial set over `A`. -/
noncomputable def overEndpoint {A : SSet.{u}} (W : Over (Δ[1] ⊗ A)) (ε : Fin 2) : Over A :=
  Over.mk (pullback.snd W.hom (intervalSliceProj ε ▷ A) ≫ snd _ _)

/-- The category of coCartesian fibrations over quasi-categories and commutative squares. -/
abbrev CocartArrow : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : Arrow SSet.{u} =>
    F.right.Quasicategory ∧ IsCocartesianFibration F.hom

/-- The commutative squares between coCartesian fibrations that send coCartesian edges to
coCartesian edges. -/
def CocartArrow.strict : MorphismProperty CocartArrow.{u} := fun F₁ F₂ φ =>
  ∀ e, IsCocartesianEdge F₁.obj.hom e → IsCocartesianEdge F₂.obj.hom (φ.hom.left.app _ e)

instance : CocartArrow.strict.{u}.IsMultiplicative where
  id_mem _ _ he := he
  comp_mem _ _ hf hg e he := hg _ (hf e he)

/-- The category of coCartesian fibrations over quasi-categories and the squares that send
coCartesian edges to coCartesian edges. -/
abbrev CocartArrowStrict : Type (u + 1) := WideSubcategory CocartArrow.strict.{u}

namespace CatValuedFunctor

variable {S : SSet.{u}}

/-- The functor that `M` gives for an edge always has a left adjoint. -/
def IsLeftAdjointable (M : CatValuedFunctor S) : Prop :=
  ∀ e : S _⦋1⦌, Bicategory.IsRightAdjoint (M.map e)

/-- The functor that `M` gives for an edge always has a right adjoint. -/
def IsRightAdjointable (M : CatValuedFunctor S) : Prop :=
  ∀ e : S _⦋1⦌, Bicategory.IsLeftAdjoint (M.map e)

end CatValuedFunctor

end SSet
