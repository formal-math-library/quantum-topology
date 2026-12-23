import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.Reversed
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalLevels
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.Cells

/-!
# Cells of composite algebras read backwards

The bisimplicial spaces of `j`- and `(j + 1)`-cells of composite algebras are isomorphic to
themselves with the first direction reversed, naturally in the finite pointed set.

## Main definitions and results

* `HigherCat.Bridge.revMoritaCells`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

variable (j N : ℕ)

/-- The place of the first direction of the cells of degree `j`. -/
def cellDirection : Fin N → Bool := fun i ↦ decide ((i : ℕ) + 1 = j)

/-- Reversing the place of the first direction of the cells reverses that direction. -/
theorem revHom_cellIndexFunctor_map {a a' b b' : SimplexCategory} (θ : a' ⟶ a) (η : b' ⟶ b) :
    Canon.MultiSimplex.revHom (cellDirection j N)
        ((cellIndexFunctor j N).map (Prod.mkHom θ η : (a', b') ⟶ (a, b))) =
      (cellIndexFunctor j N).map
        (Prod.mkHom (SimplexCategory.rev.map θ) η : (a', b') ⟶ (a, b)) := by
  funext i
  let F : SimplexCategory × SimplexCategory ⥤ SimplexCategory :=
    if (i : ℕ) + 1 < j then (Functor.const _).obj ⦋1⦌ else
      if (i : ℕ) + 1 = j then CategoryTheory.Prod.fst SimplexCategory SimplexCategory else
        if (i : ℕ) = j then CategoryTheory.Prod.snd SimplexCategory SimplexCategory else
          (Functor.const _).obj ⦋0⦌
  have key : ∀ G : SimplexCategory × SimplexCategory ⥤ SimplexCategory, F = G →
      (if cellDirection j N i then
          SimplexCategory.rev.map (G.map (Prod.mkHom θ η : (a', b') ⟶ (a, b)))
        else G.map (Prod.mkHom θ η : (a', b') ⟶ (a, b))) =
      G.map (Prod.mkHom (SimplexCategory.rev.map θ) η : (a', b') ⟶ (a, b)) := by
    intro G hG
    simp only [cellDirection, decide_eq_true_eq]
    by_cases h₁ : (i : ℕ) + 1 < j
    · obtain rfl : (Functor.const _).obj ⦋1⦌ = G := (if_pos h₁).symm.trans hG
      rw [if_neg (by omega)]
      rfl
    · by_cases h₂ : (i : ℕ) + 1 = j
      · obtain rfl : CategoryTheory.Prod.fst SimplexCategory SimplexCategory = G :=
          ((if_pos h₂).symm.trans (if_neg h₁).symm).trans hG
        rw [if_pos h₂]
        rfl
      · rw [if_neg h₂]
        by_cases h₃ : (i : ℕ) = j
        · obtain rfl : CategoryTheory.Prod.snd SimplexCategory SimplexCategory = G :=
            (((if_pos h₃).symm.trans (if_neg h₂).symm).trans (if_neg h₁).symm).trans hG
          rfl
        · obtain rfl : (Functor.const _).obj ⦋0⦌ = G :=
            (((if_neg h₃).symm.trans (if_neg h₂).symm).trans (if_neg h₁).symm).trans hG
          rfl
  simp only [cellIndexFunctor, Functor.pi'_map, Canon.MultiSimplex.revHom]
  exact key F rfl

variable {j} {N}

/-- A `Γ`-space isomorphic to itself with the first direction of its cells reversed has cells
isomorphic to themselves read backwards. -/
noncomputable def revCellsIso (A : Canon.GammaSpace.{u} N)
    (R : (𝟭 Canon.SegalGamma).prod (Canon.MultiSimplex.reverse (cellDirection j N)).op ⋙ A ≅ A) :
    (ofGammaSpace A ⋙ cellsFunctor j N) ⋙ reverseFirst ≅ ofGammaSpace A ⋙ cellsFunctor j N :=
  let c (m : SegalGamma) (a b : SimplexCategoryᵒᵖ) :
      Canon.SegalGamma × (Fin N → SimplexCategory)ᵒᵖ :=
    (toCanonGamma.obj m, op ((cellIndexFunctor j N).obj (a.unop, b.unop)))
  NatIso.ofComponents
    (fun m ↦ NatIso.ofComponents
      (fun a ↦ NatIso.ofComponents (fun b ↦ R.app (c m a b))
        fun {b b'} η ↦ by
          have h := R.hom.naturality (Prod.mkHom (𝟙 _)
            ((cellIndexFunctor j N).map
              (Prod.mkHom (𝟙 a.unop) η.unop : (a.unop, b'.unop) ⟶ (a.unop, b.unop))).op :
            c m a b ⟶ c m a b')
          refine Eq.trans (congrArg (· ≫ (R.app _).hom) ?_) h
          refine congrArg A.map (Prod.ext rfl (congrArg Quiver.Hom.op ?_))
          refine Eq.trans ?_ (revHom_cellIndexFunctor_map j N (𝟙 a.unop) η.unop).symm
          rw [SimplexCategory.rev.map_id]
          rfl)
      fun {a a'} θ ↦ by
        refine NatTrans.ext (funext fun b ↦ ?_)
        have h := R.hom.naturality (Prod.mkHom (𝟙 _)
          ((cellIndexFunctor j N).map
            (Prod.mkHom θ.unop (𝟙 b.unop) : (a'.unop, b.unop) ⟶ (a.unop, b.unop))).op :
          c m a b ⟶ c m a' b)
        refine Eq.trans (congrArg (· ≫ (R.app _).hom) ?_) h
        exact congrArg A.map (Prod.ext rfl (congrArg Quiver.Hom.op
          (revHom_cellIndexFunctor_map j N θ.unop (𝟙 b.unop)).symm)))
    fun {m m'} f ↦ by
      refine NatTrans.ext (funext fun a ↦ NatTrans.ext (funext fun b ↦ ?_))
      have h := R.hom.naturality (Prod.mkHom (toCanonGamma.map f) (𝟙 _) : c m a b ⟶ c m' a b)
      refine Eq.trans (congrArg (· ≫ (R.app _).hom) ?_) h
      exact congrArg A.map (Prod.ext rfl (congrArg Quiver.Hom.op
        (Canon.MultiSimplex.revHom_id _ _).symm))

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ}

/-- **The cells of composite algebras, read backwards in their first direction, are isomorphic to
the cells.** -/
noncomputable def revMoritaCells (hj : j < n + 1) :
    moritaCells S n j ⋙ reverseFirst ≅ moritaCells S n j :=
  revCellsIso (S.moritaGamma n) (S.revMoritaGamma (cellDirection j (n + 1))
    (decide_eq_false (Nat.ne_of_gt hj)))

end HigherCat.Bridge
