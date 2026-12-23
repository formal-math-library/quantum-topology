import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.FullyFaithfulMapSpaces
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.Links2.FunctionSpectrum.Omega
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Mapping spaces between constant maps

The mapping space between two constant maps from a simplicial set `K` to `D` is the space of maps
from `K` to the mapping space in `D`.  So constant maps to `D` are fully faithful as soon as the
constant maps to the mapping spaces of `D` are weak equivalences.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.exists_iso_mapSpace_constFunctor`
* `ComplementaryLemmas.ContractiblePrestack.isFullyFaithful_constFunctor_of_isWeakEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

variable {K D Z Z' : SSet.{u}} {x y : D _⦋0⦌}

/-- A family of constant maps at one vertex is constant at that vertex. -/
theorem uncurry_const_constFunctor (x : D _⦋0⦌) :
    MonoidalClosed.uncurry (SSet.const ((constFunctor K D).app _ x) : Z ⟶ (ihom K).obj D) =
      SSet.const x := by
  rw [← SSet.const_comp, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, SSet.comp_const]

/-- The exchange of two factors. -/
abbrev exchange (A B Z : SSet.{u}) : A ⊗ (B ⊗ Z) ⟶ B ⊗ (A ⊗ Z) :=
  lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _))

/-- A map to a mapping space with a parameter in `K`, as a map to the mapping space of constant
maps. -/
def toConstants (ψ : K ⊗ Z ⟶ D.mapSpace x y) :
    Z ⟶ ((ihom K).obj D).mapSpace ((constFunctor K D).app _ x) ((constFunctor K D).app _ y) :=
  mapSpace.ofArrows (MonoidalClosed.curry (exchange K Δ[1] Z ≫ mapSpace.arrows ψ))
    (MonoidalClosed.uncurry_injective (by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        uncurry_const_constFunctor, ← mapSpace.lift_const_zero_comp_arrows ψ]
      rfl))
    (MonoidalClosed.uncurry_injective (by
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
        uncurry_const_constFunctor, ← mapSpace.lift_const_one_comp_arrows ψ]
      rfl))

/-- A map to the mapping space of constant maps, as a map to the mapping space with a parameter. -/
def ofConstants (φ : Z ⟶ ((ihom K).obj D).mapSpace ((constFunctor K D).app _ x)
    ((constFunctor K D).app _ y)) : K ⊗ Z ⟶ D.mapSpace x y :=
  mapSpace.ofArrows (exchange Δ[1] K Z ≫ MonoidalClosed.uncurry (mapSpace.arrows φ))
    (by
      have h := congrArg MonoidalClosed.uncurry (mapSpace.lift_const_zero_comp_arrows φ)
      rw [uncurry_const_constFunctor, MonoidalClosed.uncurry_natural_left] at h
      exact h)
    (by
      have h := congrArg MonoidalClosed.uncurry (mapSpace.lift_const_one_comp_arrows φ)
      rw [uncurry_const_constFunctor, MonoidalClosed.uncurry_natural_left] at h
      exact h)

/-- The arrows of `toConstants`. -/
theorem arrows_toConstants (ψ : K ⊗ Z ⟶ D.mapSpace x y) : mapSpace.arrows (toConstants ψ) =
    MonoidalClosed.curry (exchange K Δ[1] Z ≫ mapSpace.arrows ψ) :=
  mapSpace.arrows_ofArrows _ _ _

/-- The arrows of `ofConstants`. -/
theorem arrows_ofConstants (φ : Z ⟶ ((ihom K).obj D).mapSpace ((constFunctor K D).app _ x)
    ((constFunctor K D).app _ y)) : mapSpace.arrows (ofConstants φ) =
      exchange Δ[1] K Z ≫ MonoidalClosed.uncurry (mapSpace.arrows φ) :=
  mapSpace.arrows_ofArrows _ _ _

/-- `toConstants` is natural. -/
theorem comp_toConstants (g : Z' ⟶ Z) (ψ : K ⊗ Z ⟶ D.mapSpace x y) :
    g ≫ toConstants ψ = toConstants (K ◁ g ≫ ψ) := by
  refine mapSpace.hom_ext ?_
  rw [mapSpace.arrows_comp, arrows_toConstants, arrows_toConstants, mapSpace.arrows_comp,
    ← MonoidalClosed.curry_natural_left]
  rfl

/-- `ofConstants` is natural. -/
theorem whiskerLeft_ofConstants (g : Z' ⟶ Z) (φ : Z ⟶ ((ihom K).obj D).mapSpace
    ((constFunctor K D).app _ x) ((constFunctor K D).app _ y)) :
    K ◁ g ≫ ofConstants φ = ofConstants (g ≫ φ) := by
  refine mapSpace.hom_ext ?_
  rw [mapSpace.arrows_comp, arrows_ofConstants, arrows_ofConstants, mapSpace.arrows_comp,
    MonoidalClosed.uncurry_natural_left]
  rfl

/-- `ofConstants` is a left inverse of `toConstants`. -/
theorem ofConstants_toConstants (ψ : K ⊗ Z ⟶ D.mapSpace x y) : ofConstants (toConstants ψ) = ψ := by
  refine mapSpace.hom_ext ?_
  rw [arrows_ofConstants, arrows_toConstants, MonoidalClosed.uncurry_curry]
  rfl

/-- `ofConstants` is a right inverse of `toConstants`. -/
theorem toConstants_ofConstants (φ : Z ⟶ ((ihom K).obj D).mapSpace ((constFunctor K D).app _ x)
    ((constFunctor K D).app _ y)) : toConstants (ofConstants φ) = φ := by
  refine mapSpace.hom_ext (MonoidalClosed.uncurry_injective ?_)
  rw [arrows_toConstants, arrows_ofConstants, MonoidalClosed.uncurry_curry]
  rfl

variable (K x y) in
/-- **The mapping spaces between constant maps** are the maps to the mapping spaces. -/
theorem exists_iso_mapSpace_constFunctor :
    ∃ Θ : (ihom K).obj (D.mapSpace x y) ≅
        ((ihom K).obj D).mapSpace ((constFunctor K D).app _ x) ((constFunctor K D).app _ y),
      constFunctor K _ ≫ Θ.hom = mapSpaceMap (constFunctor K D) x y := by
  refine ⟨⟨toConstants ((ihom.ev K).app _), MonoidalClosed.curry (ofConstants (𝟙 _)), ?_, ?_⟩, ?_⟩
  · rw [← MonoidalClosed.curry_natural_left, whiskerLeft_ofConstants, Category.comp_id,
      ofConstants_toConstants]
    exact MonoidalClosed.uncurry_injective (by
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq,
        MonoidalCategory.whiskerLeft_id, Category.id_comp])
  · rw [comp_toConstants, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      toConstants_ofConstants]
  · refine mapSpace.hom_ext (MonoidalClosed.uncurry_injective ?_)
    rw [comp_toConstants, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry,
      ← Category.id_comp (mapSpaceMap _ _ _), arrows_comp_mapSpaceMap, arrows_toConstants,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, whiskerLeft_snd, ← Category.comp_id (snd K _),
      mapSpace.arrows_comp]
    rfl

/-- **Constant maps are fully faithful** if, up to equivalence, those to the mapping spaces are weak
equivalences. -/
theorem isFullyFaithful_constFunctor_of_isWeakEquivalence [Quasicategory D]
    (h : ∀ x y : D _⦋0⦌, ∃ (A : SSet.{u}) (_ : A.KanComplex) (ν : A ⟶ D.mapSpace x y),
      HigherCat.IsWeakEquivalence ν ∧ HigherCat.IsWeakEquivalence (constFunctor K A)) :
    InfinityCat.IsFullyFaithful (constFunctor K D) := isFullyFaithful_iff.2 fun x y => by
  obtain ⟨A, _, ν, hν, hA⟩ := h x y
  have := underObjects.kanComplex_mapSpace x y
  have := underObjects.kanComplex_mapSpace ((constFunctor K D).app _ x) ((constFunctor K D).app _ y)
  obtain ⟨Θ, hΘ⟩ := exists_iso_mapSpace_constFunctor K x y
  have hc : ν ≫ constFunctor K (D.mapSpace x y) = constFunctor K A ≫ (ihom K).map ν := by
    simp [constFunctor, ← MonoidalClosed.curry_natural_left, ← MonoidalClosed.curry_natural_right]
  refine isHomotopyEquivalence_of_isWeakEquivalence (hΘ ▸ HigherCat.IsWeakEquivalence.comp
    (.of_comp_left hν ?_) (HigherCat.isWeakEquivalence_of_isIso _))
  rw [hc]
  exact hA.comp (Published2.isWeakEquivalence_ihom_map K hν)

end ComplementaryLemmas.ContractiblePrestack

end
