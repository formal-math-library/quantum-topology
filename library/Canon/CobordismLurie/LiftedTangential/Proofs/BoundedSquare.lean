import Canon.CobordismLurie.Equivariant
import Canon.CobordismLurie.FunctorMaps
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.EquivariantPairing
import Canon.Lemmas.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Restriction along pairings, under a change of the paired objects

A square of pairings of `Γ`-objects with a simplicial set, such as the pairings of bounded and of
fibrewise bounded framed bordisms with the frames, gives a square of the maps to equivariant
maps.  So when the changes of the objects are weak equivalences on functor spaces, one map is a
weak equivalence if the other is.

## Main results

* `CobordismLurie.LiftedTangential.isModHom_funPrecomp_app`: precomposition with an equivariant map
  is equivariant.
* `CobordismLurie.LiftedTangential.curry_pair_comp_postcompose`: the square of restrictions.
* `CobordismLurie.LiftedTangential.isWeakEquivalence_curry_pair_of_square`: the comparison.
* `CobordismLurie.LiftedTangential.isWeakEquivalence_curry_pair_of_free`: the comparison when
  the paired simplicial set is free and the changes are weak equivalences on functor spaces.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

namespace CobordismLurie.LiftedTangential

variable {n : ℕ} (G : SSet.{u}) [GrpObj G] {A A' B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A.map f).app k)]
  [∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ), ModObj G ((A'.obj m).obj k)]
  [∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
    IsModHom G ((A'.obj m).map g)]
  [∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
    IsModHom G ((A'.map f).app k)]

/-- **Precomposition with an equivariant map of `Γ`-objects is equivariant.** -/
theorem isModHom_funPrecomp_app (α : A ⟶ A')
    (hα : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ), IsModHom G ((α.app m).app K))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsModHom G ((funPrecomp α C).app k) := by
  refine (isModHom_iff_smulApp G _ _ _).2 fun c g φ => Subtype.ext ?_
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).obj d) :=
    fun d => tensorLeftModObj G ((A.obj d.1).obj d.2) _
  let _ : ∀ d, ModObj G ((Functor.uncurry.obj A' ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).obj d) :=
    fun d => tensorLeftModObj G ((A'.obj d.1).obj d.2) _
  have (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) :
      IsModHom G ((Functor.uncurry.map α ▷
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell.{u} n).obj k.unop)).app d) := by
    have := hα d.1 d.2
    exact isModHom_tensorHom G _ ((α.app d.1).app d.2) (𝟙 _)
  exact CoherentFamily.translate_precomp G (Functor.uncurry.map α ▷
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell.{u} n).obj k.unop)) _ φ.1

/-- Precomposition on the spaces of functors. -/
abbrev funPrecompCore {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (α : A ⟶ A')
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun A' C).core ⟶ (symmMonoidalFun A C).core :=
  (funPrecomp α C).app (op (zeroIndex n))

/-- Precomposition with an equivariant map is equivariant on the spaces of functors. -/
theorem isModHom_funPrecompCore (α : A ⟶ A')
    (hα : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ), IsModHom G ((α.app m).app K))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) : IsModHom G (funPrecompCore α C) :=
  isModHom_funPrecomp_app G α hα C (op (zeroIndex n))

section Square

variable {S : SSet.{u}} [ModObj G S]
  {j : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
    (A.obj m).obj K ⊗ S ⟶ (B.obj m).obj K}
  {hmap : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
    (A.obj m).map g ▷ S ≫ j m K' = j m K ≫ (B.obj m).map g}
  {happ : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
    (A.map f).app K ▷ S ≫ j m' K = j m K ≫ (B.map f).app K}
  {j' : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
    (A'.obj m).obj K ⊗ S ⟶ (B'.obj m).obj K}
  {hmap' : ∀ (m : SegalGamma) (K K' : (Fin n → SimplexCategory)ᵒᵖ) (g : K ⟶ K'),
    (A'.obj m).map g ▷ S ≫ j' m K' = j' m K ≫ (B'.obj m).map g}
  {happ' : ∀ (m m' : SegalGamma) (f : m ⟶ m') (K : (Fin n → SimplexCategory)ᵒᵖ),
    (A'.map f).app K ▷ S ≫ j' m' K = j' m K ≫ (B'.map f).app K}
  (α : A ⟶ A') (β : B ⟶ B')
  (hsq : ∀ (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ),
    (α.app m).app K ▷ S ≫ j' m K = j m K ≫ (β.app m).app K)
  (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
  (hp : ∀ (c : SimplexCategoryᵒᵖ) (w : (symmMonoidalFun B C).core.obj c) (g : G.obj c)
    (s : S.obj c), (symmMonoidalFun.pair j hmap happ C).app c (w, smulApp G S g s) =
      smulApp G (symmMonoidalFun A C).core g
        ((symmMonoidalFun.pair j hmap happ C).app c (w, s)))
  (hp' : ∀ (c : SimplexCategoryᵒᵖ) (w : (symmMonoidalFun B' C).core.obj c) (g : G.obj c)
    (s : S.obj c), (symmMonoidalFun.pair j' hmap' happ' C).app c (w, smulApp G S g s) =
      smulApp G (symmMonoidalFun A' C).core g
        ((symmMonoidalFun.pair j' hmap' happ' C).app c (w, s)))
  [IsModHom G (funPrecompCore α C)]

include hsq in
/-- Restricting along the first pairing after changing the objects is restricting along the
second and then changing the objects. -/
theorem pair_funPrecomp (c : SimplexCategoryᵒᵖ) (w : (symmMonoidalFun B' C).core.obj c)
    (s : S.obj c) :
    (funPrecompCore α C).app c
        ((symmMonoidalFun.pair j' hmap' happ' C).app c (w, s)) =
      (symmMonoidalFun.pair j hmap happ C).app c
        ((funPrecompCore β C).app c w, s) := by
  refine Subtype.ext (funext fun m => funext fun σ => SSet.hom_ext fun q =>
    ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine congrArg ((w.1 m σ).app q) (Prod.ext (Prod.ext ?_ rfl) rfl)
  exact ConcreteCategory.congr_hom (congr_app (hsq σ.left.1 σ.left.2) q)
    (show ((A.obj σ.left.1).obj σ.left.2 ⊗ S).obj q from
      ((x.1.1 : ((A.obj σ.left.1).obj σ.left.2).obj q),
        ((SSet.yonedaEquiv.symm s).app q x.2.2 : S.obj q)))

include hsq in
/-- **The square of restrictions to equivariant maps.** -/
theorem curry_pair_comp_postcompose :
    equivariantHom.curry G (symmMonoidalFun.pair j' hmap' happ' C) hp' ≫
        equivariantPostcompose (G := G) S (funPrecompCore α C) =
      funPrecompCore β C ≫
        equivariantHom.curry G (symmMonoidalFun.pair j hmap happ C) hp := by
  ext c z
  refine Subtype.ext (Functor.HomObj.ext (funext fun d => funext fun b => ?_))
  ext s
  exact (pair_funPrecomp (hmap' := hmap') (happ' := happ') α β hsq C d
    ((symmMonoidalFun B' C).core.map b z) s).trans
    (congrArg (fun w => (symmMonoidalFun.pair j hmap happ C).app d (w, s))
      (NatTrans.naturality_apply (funPrecompCore β C) b z))

include hsq in
/-- **Comparison of restrictions along pairings**: when the changes of objects give weak
equivalences, one restriction is a weak equivalence if the other is. -/
theorem isWeakEquivalence_curry_pair_of_square
    (hβ : IsWeakEquivalence (funPrecompCore β C))
    (hα : IsWeakEquivalence
      (equivariantPostcompose (G := G) S (funPrecompCore α C)))
    (h : IsWeakEquivalence (equivariantHom.curry G (symmMonoidalFun.pair j hmap happ C) hp)) :
    IsWeakEquivalence (equivariantHom.curry G (symmMonoidalFun.pair j' hmap' happ' C) hp') :=
  hα.of_comp_right ((congrArg IsWeakEquivalence
    (curry_pair_comp_postcompose G α β hsq C hp hp')).mpr (hβ.comp h))

include hsq in
/-- **Comparison for a free paired simplicial set**: if precomposition along the changes of
objects are weak equivalences of Kan complexes, one restriction is a weak equivalence if the
other is. -/
theorem isWeakEquivalence_curry_pair_of_free (hS : IsLevelwiseFree G S)
    [SSet.KanComplex (symmMonoidalFun A C).core] [SSet.KanComplex (symmMonoidalFun A' C).core]
    (hα : IsWeakEquivalence (funPrecompCore α C)) (hβ : IsWeakEquivalence (funPrecompCore β C))
    (h : IsWeakEquivalence (equivariantHom.curry G (symmMonoidalFun.pair j hmap happ C) hp)) :
    IsWeakEquivalence (equivariantHom.curry G (symmMonoidalFun.pair j' hmap' happ' C) hp') :=
  isWeakEquivalence_curry_pair_of_square G α β hsq C hp hp' hβ
    (CobordismLow.isWeakEquivalence_equivariantPostcomp hS _ hα) h

end Square

end CobordismLurie.LiftedTangential
