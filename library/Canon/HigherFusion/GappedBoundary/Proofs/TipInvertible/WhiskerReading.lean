/-
Functors reading whiskering on the right, compared with composition with a whiskered unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.TransposeRight

/-!
# Functors reading whiskering

For `r : u ⟶ p`, `π : p ⟶ s` and an arrow `W` read as `r ≫ π`, a functor on the endomorphisms of
`r` reads whiskering by `π` when it acts so on classes. When `π` has a right adjoint, transposed
composition with the whiskered unit is such a functor.

* `HigherFusion.ReadsWhiskering`
* `HigherFusion.readsWhiskering_transpose_unit`
-/

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open scoped Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

/-- Transposing a whiskered unit gives whiskering. -/
theorem homEquiv₂_symm_whiskered_unit {B : Type*} [Bicategory B] {a b c : B} {R : a ⟶ b}
    {P : b ⟶ c} {P' : c ⟶ b} {W : a ⟶ c} (adj : Bicategory.Adjunction P P') (J : R ≫ P ≅ W)
    (T : R ⟶ R) :
    adj.homEquiv₂.symm (T ≫ (ρ_ _).inv ≫ R ◁ adj.unit ≫ (α_ _ _ _).inv ≫ J.hom ▷ P') =
      T ▷ P ≫ J.hom := by
  rw [Adjunction.homEquiv₂_symm_apply]
  calc
    _ = T ▷ P ⊗≫ R ◁ adj.unit ▷ P ⊗≫ (J.hom ▷ (P' ≫ P) ≫ W ◁ adj.counit) ⊗≫ 𝟙 _ := by
      bicategory
    _ = T ▷ P ⊗≫ R ◁ leftZigzag adj.unit adj.counit ⊗≫ J.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u p s : X.Obj} {r : (X.homSpace u p).Obj} {π : (X.homSpace p s).Obj}
  {W : (X.homSpace u s).Obj}

/-- Acting on classes as whiskering by `π`, read at `W` by `J`. -/
def ReadsWhiskering (J : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
      (arrowHom hX u s).obj (hoCat.mk W))
    (H : hoCat ((X.homSpace u p).homSpace r r) ⥤ hoCat ((X.homSpace u s).homSpace W W)) : Prop :=
  ∀ y, (arrowHom hX u s).map (hoCat.homMk (H.obj y).as) =
    J.inv ≫ (arrowHom hX u p).map (hoCat.homMk y.as) ▷ _ ≫ J.hom

variable {hX}

/-- **Transposed composition with the whiskered unit reads whiskering.** -/
theorem readsWhiskering_transpose_unit {π' : (X.homSpace s p).Obj}
    (adj : Bicategory.Adjunction ((arrowHom hX p s).obj (hoCat.mk π))
      ((arrowHom hX s p).obj (hoCat.mk π')))
    (J : (arrowHom hX u p).obj (hoCat.mk r) ≫ (arrowHom hX p s).obj (hoCat.mk π) ≅
      (arrowHom hX u s).obj (hoCat.mk W))
    {w : (X.homSpace u p).Obj}
    (ψ : (arrowHom hX u p).obj (hoCat.mk w) ≅
      (arrowHom hX u s).obj (hoCat.mk W) ≫ (arrowHom hX s p).obj (hoCat.mk π'))
    (Q : hoCat ((X.homSpace u p).homSpace r w) ⥤ hoCat ((X.homSpace u s).homSpace W W))
    (hQ : IsRightTransposition hX adj J ψ Q)
    (k : hoCat ((X.homSpace u p).homSpace r w))
    (hk : (arrowHom hX u p).map (hoCat.homMk k.as) = (ρ_ _).inv ≫ _ ◁ adj.unit ≫
      (α_ _ _ _).inv ≫ J.hom ▷ _ ≫ ψ.inv) :
    ReadsWhiskering hX J (compRight (isCompleteNFoldSegal_homSpace hX u p) r k ⋙ Q) := fun y => by
  have hY := isCompleteNFoldSegal_homSpace hX u p
  let Y := (compRight hY r k).obj y
  have e : hoCat.homMk Y.as = hoCat.homMk y.as ≫ hoCat.homMk k.as := homMk_compFunctor_obj hY y k
  have h := hQ Y
  rw [e, Functor.map_comp, hk] at h
  refine h.trans ?_
  refine congrArg (J.inv ≫ ·) ?_
  rw [← Bicategory.homEquiv₂_symm_whiskered_unit adj J]
  congr 1
  simp

end HigherFusion

end
