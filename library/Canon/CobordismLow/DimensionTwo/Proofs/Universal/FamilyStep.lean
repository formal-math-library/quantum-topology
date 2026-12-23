import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.PowerReduction
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.FibreCriterion

/-!
# Extension read on components of fibres in powers

Restriction between fibres over a vertex is a weak equivalence as soon as, over the constant
point in every power of the target, it is bijective on components.  So extension over components
of maps follows from such bijections.

## Main results

* `CobordismLow.Local.ExtendsOver.of_bijective_powers`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open Canon (mapSpace)

namespace CobordismLow.Local

attribute [local instance] Functor.functorCategoryMonoidalClosed

variable {N : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} N} {O L B : Diagram N}

/-- Restriction between the maps into a diagram over a point of the maps out of the common
part. -/
noncomputable abbrev restrictionOver (Z : Diagram N) (l : O ⟶ L) (b : L ⟶ B)
    (s : (Δ[0] : SSet.{0}) ⟶ mapSpace O Z) :
    pullback (mapSpace.precomp b Z ≫ mapSpace.precomp l Z) s ⟶
      pullback (mapSpace.precomp l Z) s :=
  pullback.map _ _ _ _ (mapSpace.precomp b Z) (𝟙 _) (𝟙 _) (by simp) (by simp)

/-- **Extension read on components in powers.**  Maps out of `L` over `T₀` extend to `B` when,
over one vertex of each component in `T₀`, restriction between the fibres over its constant point
in every power of the target is bijective on components. -/
theorem ExtendsOver.of_bijective_powers (hC : IsTarget C) {l : O ⟶ L} {b : L ⟶ B} [Mono l]
    [Mono b] {T₀ : Set (SSet.π₀ (mapSpace O (model C)))}
    (h : ∀ c ∈ T₀, ∃ o, SSet.π₀.mk o = c ∧ ∀ K : SSet.{0},
      Function.Bijective (SSet.mapπ₀ (restrictionOver (model C ⋙ ihom K) l b
        (SSet.const ((mapSpace.postcomp O (DimensionOne.constPower (model C) K)).app _ o))))) :
    ExtendsOver C (classesOver l T₀) b := by
  refine .of_fibres hC fun c hc => ?_
  obtain ⟨o, ho, hbij⟩ := h c hc
  refine ⟨o, ho, ?_⟩
  let e := (pullback.congrHom (mapSpace.precomp_comp l b (model C))
    (rfl : SSet.const (X := Δ[0]) o = SSet.const o))
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.IsWeakEquivalence.of_isIso e.hom)).1 ?_
  refine DimensionOne.isWeakEquivalence_restriction_of_powers l (l ≫ b) (SSet.const o) b rfl _
    (by
      dsimp [e, fibreRestriction, pullback.map]
      erw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.comp_id])
    fun K rL hrL => ?_
  have hs : SSet.const (X := Δ[0]) o ≫ mapSpace.postcomp O (DimensionOne.constPower (model C) K) =
      SSet.const ((mapSpace.postcomp O (DimensionOne.constPower (model C) K)).app _ o) :=
    SSet.const_comp _ _
  let a := pullback.congrHom (mapSpace.precomp_comp l b (model C ⋙ ihom K)) hs
  let a' := pullback.congrHom (rfl : mapSpace.precomp l (model C ⋙ ihom K) = _) hs
  have key : rL ≫ a'.hom = a.hom ≫ restrictionOver (model C ⋙ ihom K) l b
      (SSet.const ((mapSpace.postcomp O (DimensionOne.constPower (model C) K)).app _ o)) := by
    apply pullback.hom_ext
    · dsimp [a, a', restrictionOver, pullback.map]
      erw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
        pullback.lift_fst_assoc]
      exact hrL
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have bij : ∀ {A A' : SSet.{0}} (f : A ≅ A'), Function.Bijective (SSet.mapπ₀ f.hom) := fun f =>
    Function.bijective_iff_has_inverse.2 ⟨SSet.mapπ₀ f.inv,
      fun x => by rw [← SSet.mapπ₀_comp_apply, f.hom_inv_id, SSet.mapπ₀_id_apply],
      fun x => by rw [← SSet.mapπ₀_comp_apply, f.inv_hom_id, SSet.mapπ₀_id_apply]⟩
  have : SSet.mapπ₀ a'.hom ∘ SSet.mapπ₀ rL =
      SSet.mapπ₀ (restrictionOver (model C ⋙ ihom K) l b
        (SSet.const ((mapSpace.postcomp O (DimensionOne.constPower (model C) K)).app _ o))) ∘
      SSet.mapπ₀ a.hom := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, ← SSet.mapπ₀_comp_apply,
      ← SSet.mapπ₀_comp_apply, key]
  exact (Function.Bijective.of_comp_iff' (bij a') _).1 (this ▸ (hbij K).comp (bij a))

end CobordismLow.Local
