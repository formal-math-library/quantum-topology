import Canon.CategoryTheory.Presentable.DGCategory.Balancing
import Canon.InfinityCat.PrL
import Canon.Lemmas.ComplementaryLemmas.Balancing.Action
import Canon.Lemmas.RefinedNotions.Balancing.Determined
import Canon.Lemmas.RefinedNotions.Balancing.SimpleTensors

/-!
# Tests for the tensor product of DG categories

* The unit law: `C` is the tensor product of `V` and `C` over `V`, by the action `(v, c) ↦ v · c`.
  So the point is not, unless `C` is equivalent to it.
* Two tensor products of `C` and `D` are equivalent.
* The balancing counts: functors out of `C ⊗ D` that preserve colimits are equivalent exactly if
  they agree on the `c ⊠ d` by an equivalence that respects the balancings.  Two balancings of one
  functor on `C × D` thus give two different functors on `C ⊗ D`, unless an equivalence of that
  functor with itself carries the one to the other.
* An example of this: `ℤ`, as a discrete monoidal category, acts trivially on the point.  The
  universal balanced functor to categories is `pt × pt → Bℤ`, and not the point: an integer moves
  across it as itself.  Two functors out of `Bℤ` that agree on its object need not be equivalent.
-/

namespace RefinedNotions.BalancingSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet InfinityCat
open ComplementaryLemmas

universe w u

variable {V : SSet.{u}} {μ : MonoidalData V} {σ : μ.SymmetricData}
  {C D : DGCat.{w} V μ} {T T' E : SSet.{u}} {pair : C.carrier ⊗ D.carrier ⟶ T}
  {pair' : C.carrier ⊗ D.carrier ⟶ T'}

/-- The functors that preserve small colimits are closed under composition. -/
instance : MorphismProperty.IsMultiplicative
    (fun _ _ F => PreservesSmallColimits.{w} F : MorphismProperty SSet.{u}) where
  id_mem X := PresentableObj.preservesSmallColimits_id X
  comp_mem _ _ hf hg := PresentableObj.preservesSmallColimits_comp hf hg

/-- **Two tensor products are equivalent**, by a functor that carries `c ⊠ d` to `c ⊠ d`. -/
theorem exists_isEquivalence (h : DGCat.IsTensorProduct σ C D pair)
    (h' : DGCat.IsTensorProduct σ C D pair') : ∃ F : T ⟶ T', IsEquivalence F ∧
      PreservesSmallColimits.{w} F ∧
        ∃ θ : SSet.Homotopy (pair ≫ F) pair', θ.ComponentwiseInvertible := by
  obtain ⟨hT, hp, β, hβ⟩ := h
  obtain ⟨hT', hp', β', hβ'⟩ := h'
  obtain ⟨F, θ, hF, he, hθ, -⟩ :=
    hβ.exists_isEquivalence (fun h => h.1.1) hβ' hT hT' hp.1 hp.2 hp'.1 hp'.2
  exact ⟨F, he, hF, θ, hθ⟩

section Unit

variable [ActionLaws μ.associator μ.rightUnitor μ.associator μ.leftUnitor]
  (hV : SSet.IsPresentable.{w} V) (hs : IsStable V)
  (ht : PreservesColimitsInEachVariable.{w} μ.tensor) (C : DGCat.{w} V μ)
  [ActionLaws μ.associator μ.rightUnitor C.action.associator C.action.unitor]

/-- **The unit law** `V ⊗ C = C`. -/
theorem isTensorProduct_action :
    DGCat.IsTensorProduct σ ⟨V, hV, hs, μ.regularAction, ht.1, ht.2⟩ C C.action.act := by
  have := hV.1
  have := C.isPresentable.1
  exact ⟨⟨C.isPresentable, C.isStable⟩, ⟨C.cocontinuous_left, C.cocontinuous_right⟩,
    Balancing.action σ C.action, Balancing.isUniversal_action σ C.action (fun h => h.1.1) _⟩

/-- **Non-example**: the point is the tensor product of `V` and `C` only if `C` is equivalent to
it. -/
theorem not_isTensorProduct_point (hC : ∀ F : C.carrier ⟶ Δ[0], ¬ IsEquivalence F)
    (pair : V ⊗ C.carrier ⟶ Δ[0]) :
    ¬ DGCat.IsTensorProduct σ ⟨V, hV, hs, μ.regularAction, ht.1, ht.2⟩ C pair := fun h =>
  let ⟨F, hF, _⟩ := exists_isEquivalence (isTensorProduct_action hV hs ht C) h
  hC F hF

end Unit

/-- **The balancing counts**: functors out of the tensor product are equivalent exactly if they
agree on the `c ⊠ d` by an equivalence that respects the balancings. -/
theorem exists_homotopic_iff (h : DGCat.IsTensorProduct σ C D pair) :
    ∃ β : Balancing σ C.action D.action pair, ∀ {E : SSet.{u}}, SSet.IsPresentable.{w} E →
      IsStable E → ∀ {F F' : T ⟶ E}, PreservesSmallColimits.{w} F → PreservesSmallColimits.{w} F' →
        ((∃ H : SSet.Homotopy F F', H.ComponentwiseInvertible) ↔
          ∃ θ : SSet.Homotopy (pair ≫ F) (pair ≫ F'), θ.ComponentwiseInvertible ∧
            (β.comp F).IsMap (β.comp F') θ) := by
  obtain ⟨-, -, β, hβ⟩ := h
  refine ⟨β, fun hE hs _ _ hF hF' => ?_⟩
  have := hE.1
  exact homotopic_iff hβ ⟨hE, hs⟩ hF hF'

/-- Two balancings `γ` and `γ'` of one functor `G` give two functors out of the tensor product that
agree on the `c ⊠ d`.  They are equivalent only if an equivalence `G ≃ G` carries `γ` to `γ'`. -/
theorem exists_functors_of_balancings (h : DGCat.IsTensorProduct σ C D pair)
    (hE : SSet.IsPresentable.{w} E) (hs : IsStable E) {G : C.carrier ⊗ D.carrier ⟶ E}
    (hG : PreservesColimitsInEachVariable.{w} G) (γ γ' : Balancing σ C.action D.action G) :
    ∃ F F' : T ⟶ E, (∃ θ : SSet.Homotopy (pair ≫ F) G, θ.ComponentwiseInvertible) ∧
      (∃ θ : SSet.Homotopy (pair ≫ F') G, θ.ComponentwiseInvertible) ∧
        ((∃ H : SSet.Homotopy F F', H.ComponentwiseInvertible) ↔
          ∃ η : SSet.Homotopy G G, η.ComponentwiseInvertible ∧ γ.IsMap γ' η) := by
  obtain ⟨-, -, β, hβ⟩ := h
  have := hE.1
  obtain ⟨F, θ, hF, hθ, hm⟩ := hβ.factor ⟨hE, hs⟩ hG.1 hG.2 γ
  obtain ⟨F', θ', hF', hθ', hm'⟩ := hβ.factor ⟨hE, hs⟩ hG.1 hG.2 γ'
  exact ⟨F, F', ⟨θ, hθ⟩, ⟨θ', hθ'⟩,
    homotopic_iff_of_factor hβ ⟨hE, hs⟩ hF hF' hθ hθ' hm hm'⟩

section Integers

/-- **Example**: let `ℤ` act trivially on the point.  The functor `pt × pt → Bℤ` is universal among
the balanced functors to categories. -/
theorem isUniversal_balancing : (SimpleTensors.balancing (Multiplicative ℤ)).IsUniversal
    (fun E => ∃ (D : Type) (_ : SmallCategory D), E = nerve D) ⊤ :=
  SimpleTensors.isUniversal _

/-- **Non-example**: the functor `pt × pt → pt` is not. -/
theorem not_isUniversal_trivialBalancing :
    ¬ (SimpleTensors.trivialBalancing (Multiplicative ℤ)).IsUniversal
      (fun E => ∃ (D : Type) (_ : SmallCategory D), E = nerve D) ⊤ :=
  SimpleTensors.not_isUniversal_trivialBalancing _ ⟨_, _, rfl⟩

/-- **The factorization is unique**: let the trivial group act on the point.  The functor
`pt × pt → Bℤ` is not universal, although every balanced functor factors through it. -/
theorem not_isUniversal_unitBalancing :
    ¬ (SimpleTensors.unitBalancing (Multiplicative ℤ)).IsUniversal
      (fun E => ∃ (D : Type) (_ : SmallCategory D), E = nerve D) ⊤ :=
  SimpleTensors.not_isUniversal_unitBalancing _ ⟨_, _, rfl⟩

/-- Two functors out of `Bℤ` agree on its object, and they are not equivalent. -/
theorem exists_comp_eq_and_isEmpty_homotopy :
    ∃ F F' : nerve (SingleObj (Multiplicative ℤ)) ⟶ nerve (SingleObj (Multiplicative ℤ)),
      SimpleTensors.pair _ ≫ F = SimpleTensors.pair _ ≫ F' ∧ IsEmpty (SSet.Homotopy F F') :=
  ⟨_, _, SimpleTensors.pair_comp_id _, SimpleTensors.isEmpty_homotopy_const _⟩

end Integers

end RefinedNotions.BalancingSanity
