import Canon.HigherCat.Gamma.Witnesses.IsoNerveArrow
import Canon.HigherCat.Adjoints.Sanity
import Canon.HigherCat.Duals

/-!
# The bar construction of a symmetric monoidal category in Segal's form

For a functor `G` from Segal's category `Γ` to categories, the symmetric monoidal 1-fold Segal
space `HigherCat.gammaNerve G` has a delooping, whose bisimplicial space of 1-morphisms and
2-morphisms is the bar construction `HigherCat.gammaBar G`: its level `a` is the
classification diagram of the category `G⟨a⟩`, with the simplicial operators acting through
`Γ`. The objects of `G⟨1⟩` are its 1-morphisms, their tensor product is the composition, and
a dual of an object is an adjoint of it there.

## Main statements

* `HigherCat.cellsDeloopingSpaceIso`: the bisimplicial space of 1-morphisms of the delooping
  of a functor from `Γ` to simplicial spaces is the functor restricted to the simplex category.
* `HigherCat.gammaBar_map_app_isoNervePoint`, `HigherCat.map_gammaBar_map_isoNerveArrow`: the
  simplicial operators of the bar construction act on objects and on arrows of the homotopy
  categories through the functors `G` assigns to maps of pointed sets.
* `HigherCat.hasDuals_gammaNerve_iff`: `gammaNerve G` has duals exactly when every 1-morphism
  of the bar construction has both adjoints.
* `HigherCat.exists_isAdjointPair_gammaBar_of_hasDuals`: a natural transformation from a
  functor with duals to `gammaNerve G` sends every object to a 1-morphism of the bar
  construction that has a right adjoint.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The two simplicial directions of the bisimplicial space of 1-morphisms and 2-morphisms of
the delooping of a functor `B` from Segal's category to simplicial spaces act as the functor
`B`, restricted along the functor from the simplex category to Segal's category, and as the
simplicial operators of its values. -/
theorem cells_deloopingSpace_map_app (B : SegalGamma ⥤ SimplicialObject SSet.{u})
    {a a' b b' : SimplexCategoryᵒᵖ} (h : a ⟶ a') (g : b ⟶ b') :
    (((deloopingSpace (B ⋙ NUpleSimplicialSpace.ofSimplicial)).cells 1).map h).app b ≫
      ((((deloopingSpace (B ⋙ NUpleSimplicialSpace.ofSimplicial)).cells 1).obj a').map g) =
      ((SegalGamma.ofSimplex ⋙ B).map h).app b ≫ ((SegalGamma.ofSimplex ⋙ B).obj a').map g := by
  let T : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
    (prodOpEquiv SimplexCategory).inverse ⋙ (cellIndexFunctor 1 2).op ⋙
      deloopingSpace (B ⋙ NUpleSimplicialSpace.ofSimplicial)
  have e : Prod.mkHom h (𝟙 b) ≫ Prod.mkHom (𝟙 a') g = Prod.mkHom h g := by
    rw [prod_comp]
    exact congrArg₂ Prod.mkHom (Category.comp_id h) (Category.id_comp g)
  change T.map (Prod.mkHom h (𝟙 b)) ≫ T.map (Prod.mkHom (𝟙 a') g) = _
  rw [← T.map_comp, e]
  rfl

/-- The bisimplicial space of 1-morphisms and 2-morphisms of the delooping of a functor `B`
from Segal's category to simplicial spaces is `B` restricted to the simplex category: its
level `(a, b)` is the space `B⟨a⟩_b`, and the isomorphism is the identity on every level. -/
def cellsDeloopingSpaceIso (B : SegalGamma ⥤ SimplicialObject SSet.{u}) :
    (deloopingSpace (B ⋙ NUpleSimplicialSpace.ofSimplicial)).cells 1 ≅
      SegalGamma.ofSimplex ⋙ B :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
      intro b b' g
      have h := cells_deloopingSpace_map_app B (𝟙 a) g
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
      exact (Category.comp_id _).trans
        ((Category.id_comp _).symm.trans (h.trans (Category.id_comp _))) |>.trans
        (Category.id_comp _).symm)) (by
    intro a a' h
    refine NatTrans.ext (funext fun b => ?_)
    have h' := cells_deloopingSpace_map_app B h (𝟙 b)
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h'
    exact (Category.comp_id _).trans
      ((Category.comp_id _).symm.trans (h'.trans (Category.comp_id _))) |>.trans
      (Category.id_comp _).symm)

/-- The bar construction of a functor `G` from Segal's category to categories: the
bisimplicial space whose level `a` is the classification diagram of the category `G⟨a⟩`. Its
first direction composes the objects of `G⟨1⟩` by the tensor product and its second direction
composes morphisms. -/
def gammaBar (G : SegalGamma ⥤ Cat.{v, u}) : SimplicialObject (SimplicialObject SSet.{max u v}) :=
  SegalGamma.ofSimplex ⋙ G ⋙ isoNerveFunctor

/-- Duals are carried along natural transformations into the nerve of a functor `G` from
Segal's category to categories: if `D` has duals and `F` is a natural transformation from `D`
to `gammaNerve G`, the image of every object of `D` is a 1-morphism of the bar construction of
`G` that has a right adjoint there. -/
theorem exists_isAdjointPair_gammaBar_of_hasDuals
    {D : SegalGamma ⥤ NUpleSimplicialSpace.{max u v} 1} (hD : HasDuals D)
    (G : SegalGamma ⥤ Cat.{v, u}) (F : D ⟶ gammaNerve G) (d : (D.obj (1 : ℕ)).Obj) :
    ∃ g, AdmitsAdjoints.IsAdjointPair (gammaBar G)
      (((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d) g := by
  have hK : (fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ) = zeroIndex 1 := by
    funext j
    fin_cases j
    rfl
  let p : op (zeroIndex 1) ⟶ op (fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ) :=
    eqToHom (congrArg op hK.symm)
  let f : ((((deloopingSpace D).cells 1) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
    ((D.obj (1 : ℕ)).map p).app (op ⦋0⦌) d
  obtain ⟨g, hg⟩ := (hD.1 f).2
  let Ψ : (deloopingSpace D).cells 1 ⟶ gammaBar G :=
    cellsMap 1 ((deloopingSpaceFunctor 1).map F) ≫
      (cellsDeloopingSpaceIso (G ⋙ isoNerveFunctor)).hom
  have h := hg.map Ψ
  have h1 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
      ((F.app (1 : ℕ)).app
        (op fun j : Fin 1 => (cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌) j.succ)).app (op ⦋0⦌) f := rfl
  have h2 := congrArg (fun t => t.app (op ⦋0⦌) d) ((F.app (1 : ℕ)).naturality p)
  have h3 : ((gammaNerve G).obj (1 : ℕ)).map p = 𝟙 _ :=
    (eqToHom_map ((gammaNerve G).obj (1 : ℕ)) _).trans (eqToHom_refl _ _)
  have h4 : ((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) f =
      ((F.app (1 : ℕ)).app (op (zeroIndex 1))).app (op ⦋0⦌) d := by
    refine h1.trans (h2.trans ?_)
    rw [h3]
    rfl
  rw [h4] at h
  exact ⟨_, h⟩

/-- The nerve of a functor `G` from Segal's category to categories has duals exactly when
every 1-morphism of the bar construction of `G`, an object of `G⟨1⟩`, has a left and a right
adjoint there. -/
theorem hasDuals_gammaNerve_iff (G : SegalGamma ⥤ Cat.{v, u}) :
    HasDuals (gammaNerve G) ↔ ∀ f : (((gammaBar G) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      (∃ g, AdmitsAdjoints.IsAdjointPair (gammaBar G) g f) ∧
        ∃ g, AdmitsAdjoints.IsAdjointPair (gammaBar G) f g :=
  (and_iff_left (hasAdjoints_of_le_one _ le_rfl)).trans
    (admitsAdjoints_iff_of_iso (cellsDeloopingSpaceIso (G ⋙ isoNerveFunctor)))

section Bar

variable (G : SegalGamma ⥤ Cat.{v, u})

/-- A simplicial operator of the bar construction of `G` sends the point of an object of
`G⟨a⟩` to the point of its image under the functor that `G` assigns to the induced map of
pointed sets. -/
theorem gammaBar_map_app_isoNervePoint {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b)
    (Ω : G.obj (SegalGamma.ofSimplex.obj a)) :
    (((gammaBar G).map θ).app (op ⦋0⦌)).app (op ⦋0⦌) (isoNervePoint Ω) =
      isoNervePoint ((G.map (SegalGamma.ofSimplex.map θ)).toFunctor.obj Ω) :=
  isoNerveMap_app_isoNervePoint _ Ω

/-- A simplicial operator of the bar construction of `G` sends the arrow of a morphism of
`G⟨a⟩` to the arrow of its image under the functor that `G` assigns to the induced map of
pointed sets. -/
theorem map_gammaBar_map_isoNerveArrow {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b)
    {A B : G.obj (SegalGamma.ofSimplex.obj a)} (f : A ⟶ B) :
    HoArrow.map ((gammaBar G).map θ) (isoNerveArrow f) =
      isoNerveArrow ((G.map (SegalGamma.ofSimplex.map θ)).toFunctor.map f) :=
  map_isoNerveMap_isoNerveArrow _ f

end Bar

end HigherCat
