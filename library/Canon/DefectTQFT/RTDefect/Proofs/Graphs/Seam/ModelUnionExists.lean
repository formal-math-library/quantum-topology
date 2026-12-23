/-
The sheets of a glued model as unions of pieces which show straight networks of the two models.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.ModelBands
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.ModelPieces
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.ModelUnion
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.PieceFigures
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.SheetFilling

/-!
# The union of the pieces on all sheets of a glued model

The pieces of the sheets of a glued model with the bands along their seams show the graphs of
straight networks of the two models, pushed into the glued bordism.

## Main results

* `FieldTheoryResults.RTDefect.exists_isModelUnion`: the union.
-/

open Set Function Filter Topology Manifold CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect DefectTQFT.FRS
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

variable {S₀ S₁ S₂ : BordismB.ExtendedSurface}
  {P : CircleModel θ S₀} {Q : CircleModel θ S₁} {R : CircleModel θ S₂}
  {V : BordismB S₀.surface S₁.surface} {V' : BordismB S₁.surface S₂.surface}
  {X : BordismB S₀.surface S₂.surface} {j₁ : V.carrier → X.carrier}
  {j₂ : V'.carrier → X.carrier} {M : WallModel k P Q V} {M' : WallModel k Q R V'}
  {N : WallModel k P R X}
  {σ₁ : Fin M.count → Fin N.count}
  {φ₁ : ∀ a, (M.sheet a).carrier → (N.sheet (σ₁ a)).carrier}
  {σ₂ : Fin M'.count → Fin N.count}
  {φ₂ : ∀ a, (M'.sheet a).carrier → (N.sheet (σ₂ a)).carrier}

/-- The figures indexed by sheets are those indexed by pieces sheet by sheet. -/
theorem iSup_fiber {α : Type*} [CompleteLattice α] {n m : ℕ} (σ : Fin n → Fin m) {I : Fin m → Type*}
    (side : ∀ a, I a → Bool) (s : Bool) (e : ∀ a, {b // σ b = a} → I a)
    (hside : ∀ a b, side a (e a b) = s) (hsurj : ∀ a i, side a i = s → ∃ b, e a b = i)
    (F : Fin n → α) (G : ∀ a, I a → α) (hFG : ∀ a b, G a (e a b) = F b.1) :
    ⨆ b, F b = ⨆ a, ⨆ i : {i // side a i = s}, G a i.1 := by
  refine le_antisymm (iSup_le fun b => ?_) (iSup_le fun a => iSup_le fun i => ?_)
  · exact le_iSup_of_le (σ b) (le_iSup_of_le ⟨e _ ⟨b, rfl⟩, hside _ _⟩ (hFG (σ b) ⟨b, rfl⟩).ge)
  · obtain ⟨b, hb⟩ := hsurj a i.1 i.2
    exact le_iSup_of_le b.1 (hb ▸ (hFG a b).le)

/-- **The pieces on all sheets with their bands show the two graphs.** -/
theorem exists_isModelUnion (hgl : BordismB.IsGluing V V' X j₁ j₂)
    (h : IsGluedModel M M' N (fun p => ⟨σ₁ p.1, φ₁ p.1 p.2⟩) (fun p => ⟨σ₂ p.1, φ₂ p.1 p.2⟩)
      j₁ j₂)
    (halg : (∀ a, N.algebra (σ₁ a) = M.algebra a) ∧ ∀ a, N.algebra (σ₂ a) = M'.algebra a)
    (hdiff : (∀ a x, (∀ l z, sigmaRim M (.inr l) (halfLineMk 0, z) ≠ ⟨a, x⟩) →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₁ a) x) ∧
      ∀ a x, (∀ l z, sigmaRim M' (.inl l) (halfLineMk 0, z) ≠ ⟨a, x⟩) →
        IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (φ₂ a) x)
    (G : CobordismGraph (S := P.marked true) (S' := Q.marked false) V)
    (G' : CobordismGraph (S := Q.marked true) (S' := R.marked false) V')
    {D₁ : ∀ a, Double (M.sheet a)} {N₁ : ∀ a, Network (M.sheet a)}
    {D₂ : ∀ a, Double (M'.sheet a)} {N₂ : ∀ a, Network (M'.sheet a)} {c₁ c₂ : ℝ}
    (h₁ : ∀ a, (N₁ a).IsFRS (D₁ a)) (h₂ : ∀ a, (N₂ a).IsFRS (D₂ a))
    (hG : IsPictureBy M G.figure D₁ N₁) (hG' : IsPictureBy M' G'.figure D₂ N₂)
    (hs₁ : IsStraightAtEnds M G.figure c₁) (hs₂ : IsStraightAtEnds M' G'.figure c₂) :
    ∃ U B circle side, IsModelUnion (Q := Q) j₁ j₂ N U B circle side G.figure G'.figure := by
  choose hseam U e c u₁ u₂ hmap hband hrim hfig₁ hfig₂ using
    fun a => exists_modelPieces hgl h halg hdiff h₁ h₂ a
  let side : ∀ a, (U a).Index → Bool := fun a p => ((e a).symm p).isRight
  let circle : ∀ a, (U a).Seam → Fin Q.count := fun a l => ((c a).symm l).1
  have hown : ∀ a l s, side a ((U a).union.own l s) = s := fun a l s => by
    obtain ⟨l, rfl⟩ := (c a).surjective l
    cases s
    · exact (congrArg (side a) (congrArg Sigma.fst ((hrim a).1 l 1))).trans
        (congrArg Sum.isRight ((e a).symm_apply_apply _))
    · exact (congrArg (side a) (congrArg Sigma.fst ((hrim a).2 l 1))).trans
        (congrArg Sum.isRight ((e a).symm_apply_apply _))
  have hbij : Bijective fun p : Σ a, (U a).Seam => circle p.1 p.2 := by
    constructor
    · rintro ⟨a, l⟩ ⟨a', l'⟩ (hl : ((c a).symm l).1 = ((c a').symm l').1)
      obtain rfl : a = a' := ((c a).symm l).2.symm.trans
        ((congrArg (fun q => σ₁ (M.owner (.inr q))) hl).trans ((c a').symm l').2)
      exact congrArg (Sigma.mk a) ((c a).symm.injective (Subtype.ext hl))
    · exact fun q => ⟨⟨_, c _ ⟨q, rfl⟩⟩, congrArg Subtype.val ((c _).symm_apply_apply _)⟩
  have halgQ : ∀ a l, N.algebra a = Q.algebra (circle a l) := fun a l => by
    refine (congrArg N.algebra ((c a).symm l).2).symm.trans ((halg.1 _).trans ?_)
    exact M.algebra_owner (.inr _)
  have hleft : G.figure.map j₁ = pieceFigure N U side false := by
    rw [h.map_figure_left hgl G hG.figure_eq]
    refine iSup_fiber σ₁ side false (fun a b => e a (.inl b)) (fun a b => ?_) (fun a i hi => ?_) _
      (fun a i => placedFigure (fun p => N.band a ((U a).union.map i p.1, p.2))
        ((U a).double i).height ((U a).net i)) fun a b => ?_
    · exact congrArg Sum.isRight ((e a).symm_apply_apply _)
    · obtain ⟨b | b, rfl⟩ := (e a).surjective i
      · exact ⟨b, rfl⟩
      · exact absurd (hi.symm.trans (congrArg Sum.isRight ((e a).symm_apply_apply _)))
          Bool.false_ne_true
    · rw [← hfig₁ a b (W := X) fun p => N.band (σ₁ b.1) (φ₁ b.1 p.1, p.2)]
      exact congrArg (placedFigure · _ _) (funext fun p =>
        ((hband a).1 b p.1 p.2).trans (h.band_left ⟨b.1, _⟩ p.2).symm)
  have hright : G'.figure.map j₂ = pieceFigure N U side true := by
    rw [h.map_figure_right hgl G' hG'.figure_eq]
    refine iSup_fiber σ₂ side true (fun a b => e a (.inr b)) (fun a b => ?_) (fun a i hi => ?_) _
      (fun a i => placedFigure (fun p => N.band a ((U a).union.map i p.1, p.2))
        ((U a).double i).height ((U a).net i)) fun a b => ?_
    · exact congrArg Sum.isRight ((e a).symm_apply_apply _)
    · obtain ⟨b | b, rfl⟩ := (e a).surjective i
      · exact absurd ((congrArg Sum.isRight ((e a).symm_apply_apply _)).symm.trans hi)
          Bool.false_ne_true
      · exact ⟨b, rfl⟩
    · rw [← hfig₂ a b (W := X) fun p => N.band (σ₂ b.1) (φ₂ b.1 p.1, p.2)]
      exact congrArg (placedFigure · _ _) (funext fun p =>
        ((hband a).2 b p.1 p.2).trans (h.band_right ⟨b.1, _⟩ p.2).symm)
  have hcircle : ∀ a l t z, N.band a ((U a).union.map _ ((U a).union.rim l t z), 0) =
      bicollar V V' j₁ j₂ (0, Q.annulus (circle a l) (z, 0)) := by
    intro a l t z
    obtain ⟨l, rfl⟩ := (c a).surjective l
    have key : (⟨a, (U a).union.map _ ((U a).union.rim (c a l) t z)⟩ :
        Σ i, (N.sheet i).carrier) =
          ⟨σ₁ (M.owner (.inr l.1)), φ₁ _ (M.rim (.inr l.1) (halfLineMk 0, z))⟩ := by
      cases t
      · refine (congrArg (fun p : Σ i, ((U a).sheet i).carrier =>
          (⟨a, (U a).union.map p.1 p.2⟩ : Σ i, (N.sheet i).carrier)) ((hrim a).1 l z)).trans ?_
        refine ((hmap a).1 ⟨_, l.2⟩ _).trans ?_
        rw [Homeomorph.apply_symm_apply]
      · refine (congrArg (fun p : Σ i, ((U a).sheet i).carrier =>
          (⟨a, (U a).union.map p.1 p.2⟩ : Σ i, (N.sheet i).carrier)) ((hrim a).2 l z)).trans ?_
        refine ((hmap a).2 ⟨_, hseam a l⟩ _).trans ?_
        rw [Homeomorph.apply_symm_apply]
        exact (seam_point hgl h l.1 z).1.symm
    obtain ⟨δ, hδ, hp⟩ := M.exists_product
    refine ((congrArg (fun p => sigmaBand N (p, 0)) key).trans (h.band_left ⟨_, _⟩ 0)).trans ?_
    rw [show circle a (c a l) = l.1 from congrArg Subtype.val ((c a).symm_apply_apply l),
      BordismB.bicollar_of_nonpos le_rfl, neg_zero]
    exact congrArg j₁ ((hp _ ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hδ) z 0).2 l.1)
  have hsub : ∀ a l t, placedFigure (fun p => N.band a ((U a).union.map _ p.1, p.2))
      ((U a).double ((U a).union.own l t)).height ((U a).net _) ≤ pieceFigure N U side t :=
    fun a l t => le_iSup_of_le a (le_iSup_of_le ⟨(U a).union.own l t, hown a l t⟩ le_rfl)
  choose B hB using fun a => exists_seamBands hgl h hs₁ hs₂ (U a) (circle a) (hcircle a)
    (fun l => hleft ▸ (hsub a l false).1) fun l => hright ▸ (hsub a l true).1
  exact ⟨U, B, circle, side,
    { own := hown
      circle_bijective := hbij
      algebra_eq := halgQ
      band_eq := hB
      left := hleft
      right := hright }⟩

end FieldTheoryResults.RTDefect

end
