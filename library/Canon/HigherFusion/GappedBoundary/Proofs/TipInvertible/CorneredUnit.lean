/-
Units exact after whiskering by an arrow out of a unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.AgreementClasses
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.UnitExact

/-!
# Exact units from fully faithful whiskering

In the fully dualizable part let `r` start at a unit and let whiskering of its endomorphisms by `π`
act on classes as a fully faithful functor. Then the unit of `π`, whiskered by `r`, is an exact
inclusion.

* `HigherFusion.FusEmbedding.exists_exact_unit`
-/

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace TensorCat
open BraidedDualizability.Reading FusionFieldTheory.Dualizable CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace HigherFusion

/-- Composition with a fixed cell last, followed by a functor that keeps products, keeps them. -/
theorem isUnitMultiple_compRight_comp {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete D)
    {x y x' y' : (D.obj (1 : ℕ)).Obj} {k₁ k₂ k₃ : ((D.obj (1 : ℕ)).homSpace x y).Obj}
    {l₁ l₂ : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    (hY : IsCompleteNFoldSegal ((D.obj (1 : ℕ)).homSpace x y))
    (k : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k₂ k₃))
    (T : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k₁ k₃) ⥤
      hoCat (((D.obj (1 : ℕ)).homSpace x' y').homSpace l₁ l₂))
    (hT : ∀ {a'} {φ : a' ⟶ a'} {g h} {η θ : g ⟶ h}, IsUnitMultiple (C := D) φ η θ →
      IsUnitMultiple (C := D) φ (T.map η) (T.map θ))
    {a : hoCat (closedTwo (D.map (SegalGamma.unitHom (1 : ℕ))))} {φ : a ⟶ a}
    {g h : hoCat (((D.obj (1 : ℕ)).homSpace x y).homSpace k₁ k₂)} {η θ : g ⟶ h}
    (H : IsUnitMultiple φ η θ) :
    IsUnitMultiple φ ((compRight (n := 0) hY k₁ k ⋙ T).map η)
      ((compRight (n := 0) hY k₁ k ⋙ T).map θ) := by
  simp only [Functor.comp_map]
  exact hT (H.compRight hC hY k)

namespace FusEmbedding

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

-- The implicit arguments of `arrowHom` at `n := 0` are slow to unify with the literal `3`.
set_option maxHeartbeats 800000 in
/-- **A whiskered unit is exact** when whiskering reads a fully faithful functor. -/
theorem exists_exact_unit {u p s : (E.part.obj (1 : ℕ)).Obj} (hu : IsUnitObj E.part u)
    {r : ((E.part.obj (1 : ℕ)).homSpace u p).Obj} {π : ((E.part.obj (1 : ℕ)).homSpace p s).Obj}
    {π' : ((E.part.obj (1 : ℕ)).homSpace s p).Obj}
    (adj : Bicategory.Adjunction
      ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) p s).obj (hoCat.mk π))
      ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) s p).obj (hoCat.mk π')))
    (hp : HasPartner (n := 0) (E.part_complete.2 (1 : ℕ)) adj.unit)
    {W : ((E.part.obj (1 : ℕ)).homSpace u s).Obj}
    (φ : (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u p).obj (hoCat.mk r) ≫
      (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) p s).obj (hoCat.mk π) ≅
      (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u s).obj (hoCat.mk W))
    (H : hoCat (((E.part.obj (1 : ℕ)).homSpace u p).homSpace r r) ⥤
      hoCat (((E.part.obj (1 : ℕ)).homSpace u s).homSpace W W)) [H.Full] [H.Faithful]
    (hH : ReadsWhiskering (n := 0) (E.part_complete.2 (1 : ℕ)) φ H) :
    ∃ η' : (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) p s).obj (hoCat.mk π) ≫
        (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) s p).obj (hoCat.mk π') ⟶ 𝟙 _,
      (arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u p).obj (hoCat.mk r) ◁ adj.unit ≫
          _ ◁ η' = 𝟙 _ ∧
        ReadsIdRetract (n := 0) (E.part_complete.2 (1 : ℕ))
          ((arrowHom (n := 0) (E.part_complete.2 (1 : ℕ)) u p).obj (hoCat.mk r) ◁ η' ≫
            _ ◁ adj.unit) := by
  obtain ⟨w, ψ, Q, hQe, hQm, hQ⟩ := exists_transposeRight_keeps E.part_complete adj φ W
  refine exists_exact_whiskered_unit_of_transposition (n := 0) (E.part_complete.2 (1 : ℕ))
    adj hp φ ψ Q hQ H hH fun k l hkl hiso => ?_
  have hY := isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) u p
  obtain ⟨⟨l', ⟨al⟩⟩, r', ⟨ar⟩⟩ := adjoints_of_admitsAdjointCells hY
    (admitsAdjointCells_homSpace E.isPart.2.1.2 u p) ((markedHom hY r w).obj k)
  have := (adjoints_compRight hY (a := r) k al ar).1
  have := hQe
  have := Q.isLeftAdjoint_of_isEquivalence
  have hL : (compRight hY r k ⋙ Q).IsLeftAdjoint := Functor.isLeftAdjoint_comp _ _
  dsimp only [Nat.reduceAdd] at hiso hkl hY k ⊢
  obtain ⟨hF, hF'⟩ := @full_faithful_of_agreement C E u p u s hu hu r r W W H
    (compRight hY r k ⋙ Q) _ _ hL
    (fun K => isUnitMultiple_compRight_comp E.part_complete hY k Q hQm K) hiso
  refine homMk_comp_eq_id_of_full_faithful_compRight hY k l hkl ⟨?_, ?_⟩
    fun c => E.exists_comp_comp_eq_self_hom hu c
  · exact Functor.Full.of_comp_faithful _ Q
  · exact Functor.Faithful.of_comp _ Q

end FusEmbedding

end HigherFusion

end
