/-
The fibre of a homotopy fibre product over one factor of its second leg.
-/
import Canon.HigherCat.HomotopyPullback.Witnesses.SegalCovers
import Canon.Lemmas.HigherCat.EmbeddingFibre

/-!
# Homotopy fibres over a factor of a leg

Let `l : X ⟶ Z` and `r : A ⊗ E ⟶ Z` with `E` contractible. The homotopy fibre over a point `a` of
the projection of their homotopy fibre product to `A` is the homotopy fibre of `l` over the image
of `a` and any point of `E`.

## Main results

* `FusionFieldTheory.isWeakEquivalence_toLegFibre`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory

variable {X A E Z : SSet.{u}} (l : X ⟶ Z) (r : A ⊗ E ⟶ Z) (a : A _⦋0⦌) (e : E _⦋0⦌)

/-- A point of the fibre of `l` over the image of `(a, e)` lies in the fibre over `a`. -/
def toLegFibre : hoPullback l (lift (SSet.const a) (SSet.const e) ≫ r : Δ[0] ⟶ Z) ⟶
    hoFiber (hoPullback.snd l r ≫ fst A E) a :=
  hoPullback.lift (a := hoPullback.map (g' := r) (𝟙 X) (lift (SSet.const a) (SSet.const e))
      (𝟙 Z) (by simp) (by simp)) (b := hoPullback.snd _ _)
    (by rw [hoPullback.map_snd_assoc, lift_fst])

/-- The underlying point of the homotopy fibre product. -/
theorem toLegFibre_ι :
    toLegFibre l r a e ≫ hoFiber.ι _ _ =
      hoPullback.map (g' := r) (𝟙 X) (lift (SSet.const a) (SSet.const e)) (𝟙 Z) (by simp)
        (by simp) :=
  hoPullback.lift_fst _

/-- **The fibre over one factor of the second leg.** -/
theorem isWeakEquivalence_toLegFibre [SSet.KanComplex X] [SSet.KanComplex A] [SSet.KanComplex E]
    [SSet.KanComplex Z] (hE : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from E)) :
    IsWeakEquivalence (toLegFibre l r a e) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_tensor A E
  have := fibration_fst A E
  have := fibration_hoPullback_snd l r
  have := kanComplex_hoPullback l r
  have he : IsWeakEquivalence (SSet.const e : (Δ[0] : SSet.{u}) ⟶ E) :=
    hE.of_comp_right ((congrArg IsWeakEquivalence
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)).mp (isWeakEquivalence_id _))
  let b : E ⟶ A ⊗ E := lift (SSet.const a) (𝟙 E)
  let t := SSet.stdSimplex.isTerminalObj₀.from E
  let g : Δ[0] ⟶ A := SSet.const a
  have sqE : IsPullback b t (fst A E) g := by
    refine IsPullback.of_isLimit' ⟨by simp [b, t, g, SSet.comp_const]⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun s => s.fst ≫ snd A E) (fun s => ?_)
      (fun s => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) fun s m hm _ => ?_
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, SSet.comp_const, s.condition]
        exact (SSet.comp_const _ _).symm
      · simp [b]
    · rw [← hm]
      simp [b]
  have sq := (isPullback_hoPullback_map_snd b l r).paste_vert sqE
  have hw := isWeakEquivalence_hoPullback_lift_of_isPullback_of_fibration_left sq
  have hm : IsWeakEquivalence (hoPullback.map (f := l)
      (g := lift (SSet.const a) (SSet.const e) ≫ r) (f' := l) (g' := b ≫ r) (𝟙 X)
      (SSet.const e : Δ[0] ⟶ E) (𝟙 Z) (by simp)
      (by simp [b, comp_lift_assoc, SSet.comp_const])) :=
    isWeakEquivalence_hoPullback_map (isWeakEquivalence_id X) he _ _
  refine (congrArg IsWeakEquivalence ?_).mp (hm.comp hw)
  refine (hoPullback.comp_lift _ _).trans
    (hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  congr 1

end FusionFieldTheory
