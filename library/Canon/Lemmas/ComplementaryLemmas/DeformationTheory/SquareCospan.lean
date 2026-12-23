import Canon.Lemmas.FoundationalLemmas.Spectrification.FinalSquare

/-!
# The cospan of the square is glued from two edges

## Main definitions and results

* `ComplementaryLemmas.DeformationTheory.cospanRight`, `ComplementaryLemmas.DeformationTheory.cospanLower`: the
  two sides of the square that end in its last corner.
* `ComplementaryLemmas.DeformationTheory.isPushout_squareCospan`: the cospan is glued from them.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet
open FoundationalLemmas.Spectrification

noncomputable section

namespace ComplementaryLemmas.DeformationTheory

/-- The right side of the square, in the cospan. -/
def cospanRight : (Δ[1] : SSet.{u}) ⟶ (squareCospan : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)) (by
    rintro d _ ⟨x, rfl⟩
    exact Or.inl fun _ => rfl)

/-- The lower side of the square, in the cospan. -/
def cospanLower : (Δ[1] : SSet.{u}) ⟶ (squareCospan : SSet.{u}) :=
  Subcomplex.lift (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))) (by
    rintro d _ ⟨x, rfl⟩
    exact Or.inr fun _ => rfl)

open scoped Classical in
/-- The cospan of the square is glued from its two sides. -/
theorem isPushout_squareCospan :
    IsPushout (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
      (SSet.const (stdSimplex.obj₀Equiv.symm 1)) cospanRight cospanLower := by
  have h₁ : ∀ {d : SimplexCategoryᵒᵖ} (x : (squareCospan : SSet.{u}).obj d),
      (∀ l, stdSimplex.asOrderHom x.1.1 l = 1) → cospanRight.app d x.1.2 = x := fun x hx =>
    Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun l => (hx l).symm) rfl)
  have h₂ : ∀ {d : SimplexCategoryᵒᵖ} (x : (squareCospan : SSet.{u}).obj d),
      (∀ l, stdSimplex.asOrderHom x.1.2 l = 1) → cospanLower.app d x.1.1 = x := fun x hx =>
    Subtype.ext (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun l => (hx l).symm))
  refine IsPushout.mk' ?_ (fun X f g h h' => ?_) fun X f g h => ?_
  · rw [const_comp, const_comp]
    exact congrArg SSet.const (Subtype.ext (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl)
      (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  · ext d x
    rcases x.2 with hx | hx
    · rw [← h₁ x hx]
      exact congrArg (fun φ => φ.app d x.1.2) h
    · rw [← h₂ x hx]
      exact congrArg (fun φ => φ.app d x.1.1) h'
  · have hfg : ∀ (d : SimplexCategoryᵒᵖ) (x : (squareCospan : SSet.{u}).obj d),
        (∀ l, stdSimplex.asOrderHom x.1.1 l = 1) → (∀ l, stdSimplex.asOrderHom x.1.2 l = 1) →
          f.app d x.1.2 = g.app d x.1.1 := fun d x hx hy => by
      refine Eq.trans (congrArg (f.app d) ?_) ((congrArg (fun φ => φ.app d
        (SSet.const (stdSimplex.obj₀Equiv.symm 0) |>.app d x.1.1)) h).trans (congrArg (g.app d) ?_))
      · exact SSet.stdSimplex.ext _ _ fun l => hy l
      · exact SSet.stdSimplex.ext _ _ fun l => (hx l).symm
    refine ⟨{ app := fun d => ↾fun x =>
                if ∀ l, stdSimplex.asOrderHom x.1.1 l = 1 then f.app d x.1.2 else g.app d x.1.1
              naturality := fun d e φ => ConcreteCategory.hom_ext _ _ fun x => ?_ }, ?_, ?_⟩
    · change (if ∀ l, stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map φ x.1.1) l = 1 then
        f.app e ((Δ[1] : SSet.{u}).map φ x.1.2) else g.app e ((Δ[1] : SSet.{u}).map φ x.1.1)) =
          X.map φ (if ∀ l, stdSimplex.asOrderHom x.1.1 l = 1 then f.app d x.1.2 else g.app d x.1.1)
      by_cases hx : ∀ l, stdSimplex.asOrderHom x.1.1 l = 1
      · rw [if_pos hx]
        exact (if_pos fun l => hx (φ.unop.toOrderHom l)).trans
          (NatTrans.naturality_apply f φ x.1.2)
      · rw [if_neg hx]
        refine Eq.trans ?_ (NatTrans.naturality_apply g φ x.1.1)
        split_ifs with hy
        · exact hfg _ (squareCospan.toSSet.map φ x) hy
            fun l => x.2.resolve_left hx (φ.unop.toOrderHom l)
        · rfl
    · ext d x
      exact if_pos fun _ => rfl
    · ext d x
      by_cases hx : ∀ l, stdSimplex.asOrderHom x l = 1
      · exact (if_pos hx).trans (hfg d (cospanLower.app d x) hx fun _ => rfl)
      · exact if_neg hx

end ComplementaryLemmas.DeformationTheory

end
