import Canon.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

universe u

open CategoryTheory Limits Simplicial

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.InnerFibration

open SSet

/-- The product square exhibiting `X × Δ[1] ⟶ Δ[1]` as the base change of `X ⟶ Δ[0]`. -/
theorem isPullback_prod (X : SSet.{u}) :
    IsPullback (prod.fst : X ⨯ Δ[1] ⟶ X) prod.snd (stdSimplex.isTerminalObj₀.from X)
      (stdSimplex.isTerminalObj₀.from Δ[1]) :=
  IsPullback.of_is_product' (prodIsProd _ _) _

/-- The fibre of `X × Δ[1] ⟶ Δ[1]` over a vertex `v` is `X`, embedded at height `v`. -/
theorem isPullback_fiber (X : SSet.{u}) (v : Δ[0] ⟶ Δ[1]) :
    IsPullback (prod.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ v))
      (stdSimplex.isTerminalObj₀.from X) prod.snd v := by
  refine IsPullback.of_right (h₁₂ := prod.fst)
    (h₂₂ := stdSimplex.isTerminalObj₀.from Δ[1]) ?_ (prod.lift_snd _ _) (isPullback_prod X)
  have h₁ : prod.lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X ≫ v) ≫ prod.fst = 𝟙 X :=
    prod.lift_fst _ _
  have h₂ : v ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h₁, h₂]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- The identity correspondence from a quasi-category `X` to itself: the projection
`X × Δ[1] ⟶ Δ[1]`, with both fibres identified with `X`. -/
noncomputable def idCorrespondence (X : SSet.{u}) [X.Quasicategory] :
    Quasicategory.Correspondence X X where
  total := X ⨯ Δ[1]
  proj := prod.snd
  innerFibration := ⟨MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_prod X)
    ((quasicategory_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).mp inferInstance).mem⟩
  isoFiberZero := (isPullback_fiber X _).isoPullback.symm
  isoFiberOne := (isPullback_fiber X _).isoPullback.symm

/-- The identity correspondence of the quasi-category `N(Fin 3)` (the nerve of the poset
`0 < 1 < 2`): the projection `N(Fin 3) × Δ[1] ⟶ Δ[1]`, whose fibres over `0` and `1` are both
`N(Fin 3)` (Groth, A short course on ∞-categories, §1.2, p. 18-19). -/
noncomputable def idCorrespondence_nerveFin3 :
    Quasicategory.Correspondence (nerve (Fin 3)) (nerve (Fin 3)) :=
  idCorrespondence (nerve (Fin 3))

end HT.Witnesses.AlgebraicTopology.Quasicategory.InnerFibration
