/-
The isotopy of associativity moves one product of three strips to the other.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripRound

/-!
# Associativity of strips along the straight isotopy

A multiplication by strips with the cell of the associator carries the product of the first two of
three strips, moved along the straight isotopy, to that of the last two, through the associator.

* `StripMultiplication.HasCells.move_leftS`: the equation.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates F A} {S : StripMultiplication K} {l' : ∀ a : A, 𝟙_ A ⊗ a ≅ a}
  {r' : ∀ a : A, a ⊗ 𝟙_ A ≅ a} {β' : ∀ a b : A, a ⊗ b ≅ b ⊗ a} {θ : ∀ a : A, a ≅ a}

namespace StripMultiplication

/-- **The straight isotopy moves one product of three strips to the other by the associator.** -/
theorem HasCells.move_leftS (h : S.HasCells (fun a b c => α_ a b c) l' r' β' θ) (a b c : A)
    {g : planes.{w} 3 ⟶ planes.{w} 1}
    (γ : Path (Hom.base (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c))) g)
    (hγ : ∀ t, γ t = (assocIsotopy t).toHom) :
    Elements.move (S.leftS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj (a ⊗ b) c)) γ ≫
        Elements.lift (K.one.map (α_ a b c).hom) =
      S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c)) := by
  have hbase : Hom.base (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c))) =
      (assocIsotopy 1).toHom :=
    (rightS_mulS_base a b c).trans (congrArg PlanesEmbedding.toHom assocEnd_one)
  have h₁ : RowEq (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c)))
      (S.rightS (Fin.cons a (pairObj b c)) ≫ S.mulS (pairObj a (b ⊗ c))) :=
    RowEq.of_move (Path.refl _) ⟨fun _ => assocIsotopy 1,
      isTame_assocIsotopy.comp_right continuous_const, fun _ => isAxial_assocIsotopy 1,
      fun _ => hbase⟩ (move_refl _)
  refine RowEq.eq_of_base ((h.assoc a b c).trans
    ((RowEq.of_family (fun t => isAxial_assocIsotopy t) isTame_assocIsotopy γ hγ).comp_lift _)) h₁ ?_
  exact (Category.comp_id _).trans ((γ.target.symm.trans (hγ 1)).trans hbase.symm)

end StripMultiplication

end FactorizationHomology.Bridge

end
