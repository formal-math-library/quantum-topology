import Canon.Lemmas.ComplementaryLemmas.ModuleAction.Equivalence
import Canon.Lemmas.ComplementaryLemmas.ModuleAction.VectorSpaces
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

noncomputable section

universe v₁ u₁ v u

open CategoryTheory Limits MonoidalCategory

namespace ComplementaryLemmas.ModuleAction

open AlgebraicGeometry MonoidalLeftAction

variable {𝒞 : Type u₁} {ℳ ℳ' : Type u} [Category.{v₁} 𝒞] [MonoidalCategory 𝒞] [Category.{v} ℳ]
  [Category.{v} ℳ']

/-- Along the identity of `𝒞`, linear functors are those functors that preserve colimits and carry
Mathlib's structure of a lax left linear functor with invertible structure maps. -/
theorem isLinear_iff_laxLeftLinear [A : MonoidalLeftAction 𝒞 ℳ] [A' : MonoidalLeftAction 𝒞 ℳ']
    (F : ℳ ⥤ ℳ') (e : (𝟭 𝒞).prod F ⋙ leftActionFunctor A' ≅ leftActionFunctor A ⋙ F) :
    IsLinear (𝟭 𝒞) A A' F e ↔ PreservesColimits F ∧
      ∃ L : F.LaxLeftLinear 𝒞, ∀ M c, L.μₗ M c = (lineator e M c).hom := by
  constructor
  · intro h
    have hu (c : ℳ) : (lineator e (𝟙_ 𝒞) c).hom ≫ F.map (λₗ c).hom = (λₗ (F.obj c)).hom := by
      have h1 : 𝟙 _ ⊵ₗ F.obj c ≫ (lineator e (𝟙_ 𝒞) c).hom ≫ F.map (λₗ c).hom =
        (λₗ (F.obj c)).hom := h.unit c
      rwa [id_actionHomLeft, Category.id_comp] at h1
    have ha (M N : 𝒞) (c : ℳ) : (lineator e (M ⊗ N) c).hom ≫ F.map (αₗ M N c).hom =
        (αₗ M N (F.obj c)).hom ≫ M ⊴ₗ (lineator e N c).hom ≫ (lineator e M (N ⊙ₗ c)).hom := by
      have h1 : 𝟙 _ ⊵ₗ F.obj c ≫ (lineator e (M ⊗ N) c).hom ≫ F.map (αₗ M N c).hom =
        (αₗ M N (F.obj c)).hom ≫ M ⊴ₗ (lineator e N c).hom ≫ (lineator e M (N ⊙ₗ c)).hom :=
        h.assoc M N c
      rwa [id_actionHomLeft, Category.id_comp] at h1
    exact ⟨h.preservesColimits,
      { μₗ M c := (lineator e M c).hom
        μₗ_naturality_left f c := lineator_naturality_left e f c
        μₗ_naturality_right M _ _ g := lineator_naturality_right e M g
        μₗ_associativity := ha
        μₗ_unitality c := (hu c).symm }, fun _ _ => rfl⟩
  · rintro ⟨hF, L, hL⟩
    refine ⟨hF, fun c => ?_, fun M N c => ?_⟩
    · change 𝟙 _ ⊵ₗ F.obj c ≫ (lineator e (𝟙_ 𝒞) c).hom ≫ F.map (λₗ c).hom = (λₗ (F.obj c)).hom
      rw [id_actionHomLeft, Category.id_comp, ← hL]
      exact (L.μₗ_unitality c).symm
    · change 𝟙 _ ⊵ₗ F.obj c ≫ (lineator e (M ⊗ N) c).hom ≫ F.map (αₗ M N c).hom =
        (αₗ M N (F.obj c)).hom ≫ M ⊴ₗ (lineator e N c).hom ≫ (lineator e M (N ⊙ₗ c)).hom
      rw [id_actionHomLeft, Category.id_comp, ← hL, ← hL, ← hL]
      exact L.μₗ_associativity M N c

/-- For a homomorphism `R → S` of commutative rings, the category of `S`-modules is the base change
of the category of `R`-modules along the extension of scalars. -/
theorem isBaseChange_extendScalars {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    IsBaseChange (ModuleCat.extendScalars.{u, u, u} f) (selfLeftAction _) (selfLeftAction _)
      (ModuleCat.extendScalars f) (unitLineator _) :=
  isBaseChange_unitLineator _
    (ModuleCat.extendRestrictScalarsAdj f).leftAdjoint_preservesColimits (isCocomplete_moduleCat S)

/-- Non-instance: the functor from vector spaces to the zero category is linear, but it is not a
base change along the identity of `Vect_ℚ`. -/
theorem not_isBaseChange_zero (f : Empty → Unit) :
    ¬ IsBaseChange (𝟭 (ModuleCat.{0} ℚ)) (famAction Unit) (famAction Empty) (restrictFam _ f)
      (Iso.refl _) := by
  intro h
  have := h.isEquivalence (isCocomplete_famAction _)
  have h1 : (fun _ : Unit => 𝟙 (ModuleCat.of ℚ ℚ)) = fun _ => 0 :=
    (restrictFam _ f).map_injective (funext fun x => x.elim)
  have h2 := congrArg (fun g => ModuleCat.Hom.hom (g ()) (1 : ℚ)) h1
  change (1 : ℚ) = 0 at h2
  norm_num at h2

/-- The isomorphism `V ⊗ W ≅ V ⊗ W` that is multiplication by `-1`. -/
def negLineator : (𝟭 (ModuleCat.{0} ℚ)).prod (𝟭 (ModuleCat.{0} ℚ)) ⋙
    leftActionFunctor (selfLeftAction _) ≅ leftActionFunctor (selfLeftAction _) ⋙ 𝟭 _ :=
  NatIso.ofComponents (fun X => ⟨-𝟙 (X.1 ⊗ X.2), -𝟙 (X.1 ⊗ X.2),
    (Preadditive.neg_comp_neg _ _).trans (Category.comp_id _),
    (Preadditive.neg_comp_neg _ _).trans (Category.comp_id _)⟩) fun {X X'} f => by
      have h (g : X.1 ⊗ X.2 ⟶ X'.1 ⊗ X'.2) : g ≫ (-𝟙 _) = (-𝟙 _) ≫ g := by
        rw [Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id, Category.id_comp]
      exact h (f.1 ▷ X.2 ≫ X'.1 ◁ f.2)

/-- Non-instance: with the isomorphisms `V ⊗ W ≅ V ⊗ W` that multiply by `-1`, the identity functor
is not linear. -/
theorem not_isLinear_negLineator :
    ¬ IsLinear (𝟭 (ModuleCat.{0} ℚ)) (selfLeftAction _) (selfLeftAction _) (𝟭 _) negLineator := by
  intro h
  have h1 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ▷ (𝟙_ _) ≫ (-𝟙 (𝟙_ _ ⊗ 𝟙_ _)) ≫ (λ_ (𝟙_ _)).hom =
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := h.unit (𝟙_ (ModuleCat.{0} ℚ))
  rw [id_whiskerRight, Category.id_comp, Preadditive.neg_comp, Category.id_comp] at h1
  have h2 : -𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 𝟙 _ := by
    rw [← Iso.inv_hom_id (λ_ (𝟙_ (ModuleCat.{0} ℚ))), ← Preadditive.comp_neg, h1]
  have h3 := congrArg (fun g => ModuleCat.Hom.hom g (1 : ℚ)) h2
  change (-1 : ℚ) = 1 at h3
  norm_num at h3

end ComplementaryLemmas.ModuleAction

end
