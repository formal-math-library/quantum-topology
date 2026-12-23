import Canon.HigherFusion.GappedBoundary.Proofs.WalkingAdjunction.MixedValues

/-!
# Maps into mapping spaces out of discrete spaces, by their values

A map into the space of maps out of a discrete space is a natural family of values, one at each
simplex. The values are those of restriction to the simplex.

## Main definitions

* `HigherFusion.valueEquiv`: the correspondence with natural families of values.
-/

open Canon Canon.SimplicialSpace
open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (lift)
open SSet.Subcomplex (homOfLE range)

namespace HigherFusion

variable {V W : SSet.{0}} {A B : SSet.{0}} {X Y : SimplicialSpace.{0}}

/-- The maps from a simplicial set into the levels of a simplicial space. -/
abbrev levelMaps (V : SSet.{0}) (X : SimplicialSpace.{0}) : SSet.{0} :=
  X ⋙ coyoneda.obj (op V)

/-- The value at a simplex of a map into a mapping space out of a discrete space. -/
noncomputable def valueAt (ψ : V ⟶ mapSpace (discreteSpace A) X) {n : SimplexCategoryᵒᵖ}
    (x : A.obj n) : V ⟶ X.obj n :=
  ψ ≫ mapSpace.precomp (discreteSpaceMap (SSet.yonedaEquiv.symm x : Δ[n.unop.len] ⟶ A)) X ≫
    (evalStd n.unop X).hom

theorem valueAt_apply (ψ : V ⟶ mapSpace (discreteSpace A) X) {n : SimplexCategoryᵒᵖ}
    (x : A.obj n) (m : SimplexCategoryᵒᵖ) (v : V.obj m) :
    (valueAt ψ x).app m v = ((mapSpace.homEquiv ψ).app n).app m (x, v) := by
  change ((ψ.app m v).app n).app m
      ((SSet.yonedaEquiv.symm x : Δ[n.unop.len] ⟶ A).app n (SSet.stdSimplex.objEquiv.symm (𝟙 _)),
        mapSpace.idSimplex m) = ((ψ.app m v).app n).app m (x, mapSpace.idSimplex m)
  exact congrArg (fun y ↦ ((ψ.app m v).app n).app m (y, mapSpace.idSimplex m))
    (SSet.yonedaEquiv.apply_symm_apply x)

/-- Values are natural in the simplex. -/
theorem valueAt_map (ψ : V ⟶ mapSpace (discreteSpace A) X) {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) (x : A.obj n) : valueAt ψ (A.map θ x) = valueAt ψ x ≫ X.map θ := by
  have e : (SSet.yonedaEquiv.symm (A.map θ x) : Δ[m.unop.len] ⟶ A) =
      SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm x :=
    (SSet.yonedaEquiv_symm_naturality_left θ.unop x).symm
  have h : discreteSpaceMap (SSet.yonedaEquiv.symm (A.map θ x) : Δ[m.unop.len] ⟶ A) =
      discreteSpaceMap (SSet.stdSimplex.map θ.unop) ≫
        discreteSpaceMap (SSet.yonedaEquiv.symm x) :=
    (congrArg discreteSpaceMap e).trans (Functor.whiskerRight_comp _ _ _)
  refine ((congrArg (fun t ↦ ψ ≫ mapSpace.precomp t X ≫ (evalStd m.unop X).hom) h).trans ?_).trans
    (Category.assoc _ _ _).symm
  refine congrArg (ψ ≫ ·) ?_
  exact ((congrArg (· ≫ _) (mapSpace.precomp_comp _ _ X)).trans (Category.assoc _ _ _)).trans
    ((congrArg (_ ≫ ·) (evalStd_naturality θ.unop X)).trans (Category.assoc _ _ _).symm)

/-- Values of a restricted map. -/
theorem valueAt_precomp (ψ : V ⟶ mapSpace (discreteSpace B) X) (f : A ⟶ B)
    {n : SimplexCategoryᵒᵖ} (x : A.obj n) :
    valueAt (ψ ≫ mapSpace.precomp (discreteSpaceMap f) X) x = valueAt ψ (f.app n x) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  rw [valueAt_apply, valueAt_apply]
  rfl

/-- Values of a composite with a map of simplicial spaces. -/
theorem valueAt_postcomp (ψ : V ⟶ mapSpace (discreteSpace A) X) (G : X ⟶ Y)
    {n : SimplexCategoryᵒᵖ} (x : A.obj n) :
    valueAt (ψ ≫ mapSpace.postcomp (discreteSpace A) G) x = valueAt ψ x ≫ G.app n := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
  rw [NatTrans.comp_app_apply, valueAt_apply, valueAt_apply]
  rfl

/-- Values are natural in the parameters. -/
theorem valueAt_comp (i : W ⟶ V) (ψ : V ⟶ mapSpace (discreteSpace A) X)
    {n : SimplexCategoryᵒᵖ} (x : A.obj n) : valueAt (i ≫ ψ) x = i ≫ valueAt ψ x :=
  Category.assoc _ _ _

/-- A map into a mapping space out of a discrete space is a natural family of values. -/
noncomputable def valueEquiv :
    (V ⟶ mapSpace (discreteSpace A) X) ≃ (A ⟶ levelMaps V X) where
  toFun ψ :=
    { app := fun n ↦ ↾fun x ↦ valueAt ψ x
      naturality := fun n m θ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ valueAt_map ψ θ x }
  invFun φ := mapSpace.homEquiv.symm
    { app := fun n ↦
        { app := fun m ↦ ↾fun p : A.obj n × V.obj m ↦ ((φ.app n p.1 : V ⟶ X.obj n)).app m p.2
          naturality := fun m m' a ↦ by
            ext ⟨x, v⟩
            exact NatTrans.naturality_apply (φ.app n x : V ⟶ X.obj n) a v }
      naturality := fun n n' θ ↦ by
        refine SSet.hom_ext fun m ↦ ?_
        ext ⟨x, v⟩
        exact congrArg (fun t : V ⟶ X.obj n' ↦ t.app m v) (NatTrans.naturality_apply φ θ x) }
  left_inv ψ := by
    refine mapSpace.homEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    refine NatTrans.ext (funext fun n ↦ SSet.hom_ext fun m ↦ ?_)
    ext ⟨x, v⟩
    exact valueAt_apply ψ x m v
  right_inv φ := by
    ext n x
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun v ↦ ?_
    refine (valueAt_apply _ x m v).trans ?_
    rw [Equiv.apply_symm_apply]
    rfl

theorem valueEquiv_apply (ψ : V ⟶ mapSpace (discreteSpace A) X) {n : SimplexCategoryᵒᵖ}
    (x : A.obj n) : (valueEquiv ψ).app n x = valueAt ψ x :=
  rfl

/-- The values of the map with given values. -/
theorem valueAt_valueEquiv_symm (φ : A ⟶ levelMaps V X) {n : SimplexCategoryᵒᵖ} (x : A.obj n) :
    valueAt (valueEquiv.symm φ) x = φ.app n x := by
  rw [← valueEquiv_apply, Equiv.apply_symm_apply]

end HigherFusion
