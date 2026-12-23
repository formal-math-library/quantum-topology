import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.Cells

/-!
# Points of the space of all maps into the powers of the rows

A map of three variables to a row, the variables being a chain, a pointed finite set under `⟨k⟩` and
an object over a multi-index, is a point of the `Γ`-object of all maps into the powers of the rows.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.StrongArrows.ambientPoint`: the point.
* `ComparisonTheorems.TCPresentation.StrongArrows.map_ambientPoint`,
  `ComparisonTheorems.TCPresentation.StrongArrows.gammaMap_ambientPoint`: it is natural.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial SSet InfinityCat HigherCat
open CartesianMonoidalCategory (fst snd lift)

namespace ComparisonTheorems.TCPresentation.StrongArrows

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {k k' : SegalGamma}
  {K K' : Fin (n + 1 + m) → SimplexCategory}

/-- Maps of the pointed set act on the chains of maps. -/
theorem chainMap_gammaMap (f : k ⟶ k') (x : (((rowsAmbient 𝒱 n).obj k).obj (op K)) _⦋0⦌) :
    chainMap ((((rowsAmbient 𝒱 n).map f).app (op K)).app _ x) = chainMap x ≫
      (ihom _).map ((MonoidalClosed.pre (gammaUnder.{u}.map f.op)).app _ ▷ NDelta.{u} n) := by
  obtain ⟨g, rfl⟩ := chainMap.symm.surjective x
  rw [Equiv.apply_symm_apply]
  exact (Equiv.eq_symm_apply _).1 rfl

/-- The point of the ambient space that a map of three variables gives. -/
def ambientPoint (w : stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n)) ⊗
      (gammaUnder.{u}.obj (op k) ⊗
        NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))) ⟶
    𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) :
    (((rowsAmbient 𝒱 n).obj k).obj (op K)) _⦋0⦌ :=
  chainMap.symm (ofFamily (MonoidalClosed.curry w) (NDelta.overProj.{u} _))

/-- The family of the point that a map of three variables gives. -/
theorem family_chainMap_ambientPoint (w : stdSimplex.{u}.obj _ ⊗ (gammaUnder.{u}.obj (op k) ⊗
      NDelta.over.{u} _) ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) :
    family (chainMap (ambientPoint w)) = MonoidalClosed.curry w := by
  rw [ambientPoint, Equiv.apply_symm_apply, family_ofFamily]

/-- The point that a map of three variables gives is natural in the multi-index. -/
theorem map_ambientPoint (w : stdSimplex.{u}.obj _ ⊗ (gammaUnder.{u}.obj (op k) ⊗
      NDelta.over.{u} _) ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) (g : K' ⟶ K) :
    (((rowsAmbient 𝒱 n).obj k).map g.op).app _ (ambientPoint w) =
      ambientPoint ((stdSimplex.{u}.map ((takeFunctor (n + 1) m).map g (Fin.last n)) ⊗ₘ
        (𝟙 _ ⊗ₘ (NDelta.overFunctor.{u} n).map ((initFunctor n).map
          ((takeFunctor (n + 1) m).map g)))) ≫ w ≫ 𝒱.map ((dropFunctor (n + 1) m).map g).op) := by
  refine chainMap.injective ((chainMap_map g _).trans ?_)
  rw [ambientPoint, ambientPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Eq.trans ?_ (ofFamily_curry_natural w (NDelta.overProj.{u} _) _ _ _ _)
  rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]
  rfl

/-- The point that a map of three variables gives is natural in the pointed set. -/
theorem gammaMap_ambientPoint (w : stdSimplex.{u}.obj _ ⊗ (gammaUnder.{u}.obj (op k) ⊗
      NDelta.over.{u} _) ⟶ 𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) (f : k ⟶ k') :
    (((rowsAmbient 𝒱 n).map f).app (op K)).app _ (ambientPoint w) =
      ambientPoint ((𝟙 _ ⊗ₘ (gammaUnder.{u}.map f.op ⊗ₘ 𝟙 _)) ≫ w) := by
  refine chainMap.injective ((chainMap_gammaMap f _).trans ?_)
  rw [ambientPoint, ambientPoint, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h := ofFamily_curry_natural w (NDelta.overProj.{u} _) (𝟙 _) (gammaUnder.{u}.map f.op) (𝟙 _)
    (𝟙 _)
  simp only [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp, Category.comp_id,
    CategoryTheory.Functor.map_id] at h
  exact h

end ComparisonTheorems.TCPresentation.StrongArrows
