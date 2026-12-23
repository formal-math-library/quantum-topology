import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ExactLeftArrow
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FactorActions
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.LeftArrowRow
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovedModule
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.MovedRows
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ReadActions
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.StrictRegularFactor
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.WhiskerAction

/-!
# The monad of a paired adjunction is that of a regular arrow

In an injectively fibrant part, an adjunction paired with an arrow out of a unit is a module whose
arrow has the endomorphisms of a regular one. Every adjunction at that regular arrow has the monad
of the first.

* `HigherFusion.FusEmbedding.exists_regular_monad_of_paired`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading
open CobordismProgram TensorCat HigherFusion.BarResolution
open TensorCat.TCPresentation (homSpaceArrow)
open HigherFusion.AdjunctionCells (one two left)
open HigherFusion.SplitColimits (leftArrow readIso₃)
open Canon (IsInjectivelyFibrant)
open scoped Bicategory

noncomputable section

namespace HigherFusion

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

set_option maxHeartbeats 1600000 in
-- the statements at the dimension `3` are compared with those at `0 + 3`
/-- **The monad of a paired adjunction is that of a regular arrow.** -/
theorem FusEmbedding.exists_regular_monad_of_paired
    (fX : IsInjectivelyFibrant (E.part.obj (1 : ℕ))) (hn : IsNCategory (E.part.obj (1 : ℕ)))
    (G : E.part.obj (1 : ℕ) ⊗ E.part.obj (1 : ℕ) ⟶ E.part.obj (1 : ℕ))
    (aL av : adjunctionShape ⟶ E.part.obj (1 : ℕ))
    (hG : lift (𝟙 _) (toPointShape _ ≫ pointMap (E.part.obj (1 : ℕ)) (objMap av one)) ≫ G = 𝟙 _)
    (hu : IsUnitObj E.part (m := (1 : ℕ)) (objMap aL one))
    {m₁ : rightModuleShape ⟶ E.part.obj (1 : ℕ)}
    (hm₁ : m₁ = lift (rightModuleIncl ≫ moduleToAdjunction ≫ aL)
      (collapseModule ((av.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌)
        FreeAdjunctionCell.leftAdjoint)) ≫ G)
    (hbij : ∀ ν' : rightModuleCells₂ ⋙ discrete ⟶
        (NUpleSimplicialSpace.truncation 2 1).obj (E.part.obj (1 : ℕ)),
      ∀ h, HasWhiskerBijection (cellClassesπ ((NUpleSimplicialSpace.truncation 2 1).map m₁) ν' h))
    (hreg : ∀ (W : ((E.part.obj (1 : ℕ)).homSpace (objMap aL one)
        (targetObject (by simp) m₁)).Obj)
      (H : hoCat (((E.part.obj (1 : ℕ)).homSpace (objMap aL one) (objMap aL two)).homSpace
          (leftArrow aL rfl rfl) (leftArrow aL rfl rfl)) ⥤
        hoCat (((E.part.obj (1 : ℕ)).homSpace (objMap aL one)
          (targetObject (by simp) m₁)).homSpace W W)),
      LiftsMonoidally (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) _ _)
        (isCompleteNFoldSegal_homSpace (E.part_complete.2 (1 : ℕ)) _ _) H →
      (∀ {a : hoCat (closedTwo (E.part.map (SegalGamma.unitHom (1 : ℕ))))} (φ : a ⟶ a) {g g'}
        (η θ : g ⟶ g'), IsUnitMultiple φ η θ → IsUnitMultiple φ (H.map η) (H.map θ)) →
      H.IsLeftAdjoint →
      ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
        (r : ((E.part.obj (1 : ℕ)).homSpace (objMap aL one) p).Obj)
        (π' : ((E.part.obj (1 : ℕ)).homSpace p (targetObject (by simp) m₁)).Obj),
        IsFusionCat Ψ ∧
        E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
          (objMap (homSpaceMap (E.partι.app (1 : ℕ)) _ p) r)) ∧
        HasWhiskerFactor (n := 0) (E.part_complete.2 (1 : ℕ)) H r π') :
    ∃ (Ψ : FinTensorCat.{0, 0, 1} ℂ) (p : (E.part.obj (1 : ℕ)).Obj)
      (c : ((E.part.obj (1 : ℕ)).curry _⦋1⦌).Obj)
      (hc : ∀ j, cellEnd (E.part.obj (1 : ℕ)) j c =
        objVertex (E.part.obj (1 : ℕ)) (![objMap aL one, p] j) (op (zeroIndex 2))),
      IsFusionCat Ψ ∧
      E.IsArrowValue (regularFromVect Ψ) (objMap (homSpaceArrow _ _ _)
        (objMap (homSpaceMap (E.partι.app (1 : ℕ)) _ p) (arrowAt c hc))) ∧
      ∀ a : adjunctionShape ⟶ E.part.obj (1 : ℕ),
        (a.app (op (CobordismProgram.arrowIndex 2))).app (op ⦋0⦌) FreeAdjunctionCell.leftAdjoint =
          c →
        SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ aL)) =
          SSet.π₀.mk (coherentNat.ofNatTrans (monadToAdjunction ≫ a)) := by
  have hX := E.part_complete.2 (1 : ℕ)
  obtain ⟨W, w, hW₀, hW₁, hW₂, hl₀, hl₁, hw₂, e₀, e₁⟩ := exists_actionCells
  have hclass := eq_face_of_len_eq_one hW₀ hW₁ hW₂ hl₀ hl₁
  obtain ⟨v₀, v₁, v₂⟩ := face_zero_of_witness hW₁ hW₂ hl₁
  subst hm₁
  obtain ⟨μ, ρ, C₁, hμ, hρ, hm, oμ, oρ, hc₁⟩ :=
    exists_pairedModule_cells G aL av hG W w hW₀ hW₁ hW₂ e₀ e₁
  obtain ⟨p, q, t, l, tl, M, A, hp, hq, pa, pb, pd, qa, qb, qd, rt, rt', hw, hw', rA, rT, rA', rT',
      θ, θ₁, hθ, hθ₁, τ, τa, τb, τd, hmove⟩ :=
    exists_movedRows hX oμ oρ hW₀ hW₁ hW₂ hw₂ e₀ e₁ C₁ rfl hc₁
  obtain rfl := IsRow.eq_leftArrow hμ v₀ v₁ v₂ (e₁ ▸ rT) rfl rfl
  obtain ⟨Ψ, p', c, hc, c', hc', J, Θ, hΨ, hval, hΘ, hJ⟩ :=
    E.exists_strictFactor_of_regularFactor fX τ τa τb τd hreg
  refine ⟨Ψ, p', c, hc, hΨ, hval, fun a ha => ?_⟩
  obtain ⟨hone, htwo⟩ := ends_of_leftArrow_eq a hc ha
  subst htwo
  obtain ⟨m', μ', ν, C₂, hμ', hν, hm', oμ', oν, hC₂, hc₂⟩ :=
    exists_movedModule fX hX a c' hc' W w hW₀ hW₁ hW₂ e₀ e₁
  rw [hone] at oμ' oν
  subst hC₂
  obtain ⟨p₂, q₂, t₂, l₂, tl₂, M₂, A₂, hp₂, hq₂, p₂a, p₂b, p₂d, q₂a, q₂b, q₂d, rt₂, rt₂', hw₂',
      hw₂'', rA₂, rT₂, rA₂', rT₂', θ₂, θ₃, hθ₂, hθ₃, τ₂, τ₂a, τ₂b, τ₂d, hmove₂⟩ :=
    exists_movedRows hX oμ' oν hW₀ hW₁ hW₂ hw₂ e₀ e₁ C₂ (π := arrowAt C₂.arrow hc') rfl hc₂
  obtain rfl := IsRow.eq_arrowAt_of_leftArrow hμ' v₀ v₁ v₂ (e₁ ▸ rT₂) hc ha
  obtain ⟨j₀⟩ := nonempty_readHom_idHom_iso hX (𝟙 _) (objMap aL one)
  obtain ⟨F, hF, hF'⟩ := exists_equivalence_whisker_action hX aL hW₀ hW₁ hW₂ hl₀ hl₁ hw₂ μ hμ hw
    hp pa pb pd rA rT hθ j₀
  obtain ⟨F₂, hF₂, hF₂'⟩ := exists_equivalence_whisker_action hX a hW₀ hW₁ hW₂ hl₀ hl₁ hw₂ μ' hμ'
    hw₂' hp₂ p₂a p₂b p₂d rA₂ rT₂ hθ₂ j₀
  obtain ⟨ψ, φ, hψ⟩ := E.exists_conjugate_movedActions hX hu hmove hmove₂ j₀ F hF' F₂ hF₂' J Θ hJ
  have key := π₀_mk_monad_eq_of_readAct
    (o := fun i => if i = 2 then targetObject (by simp) _ else objMap aL one) fX hX hn
    (if_neg (by decide)) (if_pos rfl) _ m' ρ ν hρ hν oρ oν hW₀ hW₁ hW₂ hl₀ hl₁ hw₂ e₀ e₁ hclass
    hq hq₂ qa qb qd q₂a q₂b q₂d hw' hw₂'' rA' rT' rA₂' rT₂' rt' rt₂' hθ₁ hθ₃ ψ φ hψ
    (fun ν' h => by subst hρ; exact hbij ν' h)
  rwa [hm, hm'] at key

end HigherFusion

end
