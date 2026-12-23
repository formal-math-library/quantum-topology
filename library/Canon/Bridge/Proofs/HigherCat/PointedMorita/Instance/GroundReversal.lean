import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaDiagram

/-!
# The partner on the ground diagram of cells of composite algebras

At the level `0` of the second direction of the cells of degree `j` every index in the place of
that direction is `⦋0⦌`, so reversing this place is a map of the ground diagram to itself,
natural in finite pointed sets, in the first direction and in maps of ambients. It is the
operation sending an algebra to its partner, on objects, on chains of morphisms and on paths.

## Main definitions and results

* `HigherCat.Bridge.groundReversal`
* `HigherCat.Bridge.groundReversal_naturality`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open GammaFibred (ground)

variable (j N : ℕ)

/-- The place of the second direction of the cells of degree `j`. -/
def secondDirection : Fin N → Bool := fun i ↦ decide ((i : ℕ) = j)

/-- The index in the place of the second direction, at the level `0` of that direction. -/
theorem cellIndexFunctor_obj_of_secondDirection {a : SimplexCategory} {i : Fin N}
    (h : secondDirection j N i = true) :
    ((cellIndexFunctor j N).obj (a, ⦋0⦌)) i = ⦋0⦌ := by
  have hi : (i : ℕ) = j := of_decide_eq_true h
  simp [cellIndexFunctor, hi]

/-- At the level `0` of the second direction reversal of its place fixes every map of indices. -/
theorem revHom_secondDirection_map {a a' : SimplexCategory} (θ : a' ⟶ a) :
    Canon.MultiSimplex.revHom (secondDirection j N)
        ((cellIndexFunctor j N).map (Prod.mkHom θ (𝟙 ⦋0⦌) : (a', ⦋0⦌) ⟶ (a, ⦋0⦌))) =
      (cellIndexFunctor j N).map (Prod.mkHom θ (𝟙 ⦋0⦌) : (a', ⦋0⦌) ⟶ (a, ⦋0⦌)) := by
  funext i
  by_cases h : secondDirection j N i = true
  · have e := cellIndexFunctor_obj_of_secondDirection j N (a := a) h
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext ?_))
    have hlt : ∀ y : Fin (((cellIndexFunctor j N).obj (a, ⦋0⦌) i).len + 1), (y : ℕ) = 0 :=
      fun y ↦ by
        have := y.isLt
        simp only [e, SimplexCategory.len_mk] at this
        omega
    exact (hlt _).trans (hlt _).symm
  · exact Canon.MultiSimplex.revHom_neg _ _ h

variable {j} {N}

/-- A `Γ`-space isomorphic to itself with the second place reversed maps the level `0` of its
cells in the second direction to itself. -/
noncomputable def groundRevMap (A : Canon.GammaSpace.{u} N)
    (R : (𝟭 Canon.SegalGamma).prod (Canon.MultiSimplex.reverse (secondDirection j N)).op ⋙ A ≅
      A) :
    ground (ofGammaSpace A ⋙ cellsFunctor j N) ⟶ ground (ofGammaSpace A ⋙ cellsFunctor j N) :=
  let c (m : SegalGamma) (a : SimplexCategoryᵒᵖ) :
      Canon.SegalGamma × (Fin N → SimplexCategory)ᵒᵖ :=
    (toCanonGamma.obj m, op ((cellIndexFunctor j N).obj (a.unop, ⦋0⦌)))
  { app := fun m ↦
      { app := fun a ↦ (Functor.const _).map (R.hom.app (c m a))
        naturality := fun a a' θ ↦ NatTrans.ext (funext fun _ ↦ by
          have h := R.hom.naturality (Prod.mkHom (𝟙 _)
            ((cellIndexFunctor j N).map
              (Prod.mkHom θ.unop (𝟙 _) : (a'.unop, ⦋0⦌) ⟶ (a.unop, ⦋0⦌))).op :
            c m a ⟶ c m a')
          refine Eq.trans (congrArg (· ≫ R.hom.app _) ?_) h
          exact congrArg A.map (Prod.ext rfl (congrArg Quiver.Hom.op
            (revHom_secondDirection_map j N θ.unop).symm))) }
    naturality := fun m m' f ↦ NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun _ ↦ by
      have h := R.hom.naturality (Prod.mkHom (toCanonGamma.map f) (𝟙 _) : c m a ⟶ c m' a)
      refine Eq.trans (congrArg (· ≫ R.hom.app _) ?_) h
      exact congrArg A.map (Prod.ext rfl (congrArg Quiver.Hom.op
        (Canon.MultiSimplex.revHom_id _ _).symm)))) }

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ}

/-- **The partner**: reversal of the second place, on the ground diagram of cells. -/
noncomputable def groundReversal (hj : j < n) :
    ground (moritaCells S n j) ⟶ ground (moritaCells S n j) :=
  groundRevMap (S.moritaGamma n) (S.revMoritaGamma (secondDirection j (n + 1))
    (decide_eq_false (Nat.ne_of_gt hj)))

variable {S} {S' : Canon.SymmetricMonoidalQuasicategory.{u}}

open Canon.SymmetricMonoidalQuasicategory (gridDiagramMap revMoritaGamma_naturality)

/-- **The partner commutes with maps of diagrams**, such as restriction along a map of shapes. -/
theorem groundReversal_naturality (η : S.diagram ⟶ S'.diagram) (hj : j < n)
    (h : ∀ ⦃p : Canon.SegalGamma⦄ ⦃v : Canon.MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : Canon.NerveSection (Canon.moritaProjection v q) ((S.gridDiagram n).obj p)),
        Canon.IsMoritaFamily (S.gridDiagram n) s →
          Canon.IsMoritaFamily (S'.gridDiagram n) (s.push ((gridDiagramMap S S' η n).app p))) :
    Functor.whiskerRight (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))
          ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
            ((evaluation _ _).obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)) ≫
        groundReversal S' hj =
      groundReversal S hj ≫
        Functor.whiskerRight (gammaCellsMap j (Canon.moritaSpaceMap (gridDiagramMap S S' η n) h))
          ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
            ((evaluation _ _).obj (op ⦋0⦌) ⋙ Functor.const SimplexCategoryᵒᵖ)) :=
  NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun _ ↦
    NatTrans.congr_app (revMoritaGamma_naturality (secondDirection j (n + 1)) η
        (decide_eq_false (Nat.ne_of_gt hj)) h)
      (toCanonGamma.obj m, op ((cellIndexFunctor j (n + 1)).obj (a.unop, ⦋0⦌))))))

end HigherCat.Bridge
