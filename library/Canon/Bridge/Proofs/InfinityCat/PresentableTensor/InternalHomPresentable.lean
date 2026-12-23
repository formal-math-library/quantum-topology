import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.PreimagePresentable
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Corepresentable
import Canon.Lemmas.InfinityCat.FunctorTransformations
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.InfinityCat.CocontinuousFunctors
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Colimit preserving functors between presentable quasicategories form a presentable one

Let `i : J ⟶ C` be presented by `y : J ⟶ P` and a small class of edges, with `J` small, and let
`D` be presentable.  Then the maps `J ⟶ D` that extend along `i` are the preimage, under a colimit
preserving map `Fun(J, D) ⟶ Fun(K, D)`, of the functors that invert given edges of a small `K`;
these are fixed by restriction along an endomorphism of `K` with a transformation from the
identity along those edges.  So they form a presentable quasicategory, and so do the colimit
preserving functors from `C` to `D`.

See more: Lurie, *Higher topos theory*, Proposition 5.5.3.8.

## Main results

* `InfinityCat.isPresentable_extendableMaps`: the extendable maps.
* `InfinityCat.isPresentable_cocontinuousMaps`: the colimit preserving functors.
* `InfinityCat.isPresentable_cocontinuousFunctors`: the same for `Fun^L(C, D)`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

open LocalizationExistence (InvertsEdges isInvertibleEdge_app)

variable {C D J K P : SSet.{u}}

/-- Restriction along an endomorphism with a transformation from the identity is invertible at a
functor that inverts the edges of the transformation. -/
theorem isIso_component_precompTransformation [Quasicategory D] (τ : K ⊗ Δ[1] ⟶ K)
    {T : K _⦋1⦌ → Prop} (hτ : ∀ v : K _⦋0⦌,
      let k := SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ τ)
      T k ∨ K.IsInvertibleEdge k)
    {f g : (ihom K).obj D ⟶ (ihom K).obj D} (h₀ : ι₀ ≫ precompTransformation D τ = f)
    (h₁ : ι₁ ≫ precompTransformation D τ = g)
    {q : ((ihom K).obj D) _⦋0⦌} (hq : InvertsEdges T (homOfVertex q)) :
    IsIso (Truncated.HomotopyCategory.homMk
      (MapEdge.component (precompTransformation D τ) h₀ h₁ q).toTruncated) := by
  refine (SSet.isInvertibleEdge_iff_isIso_homMk _).1 (isInvertibleEdge_of_components _ fun v => ?_)
  have e : (SSet.evalAt D v).app _ (MapEdge.component (precompTransformation D τ) h₀ h₁ q).edge =
      (homOfVertex q).app _ (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ τ)) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, component_precompTransformation_evalAt, ← Category.assoc,
      SSet.yonedaEquiv_comp]
  rw [e]
  rcases hτ v with h | h
  · exact hq _ h
  · exact isInvertibleEdge_app _ h

/-- **The maps extendable along a presented map form a presentable quasicategory.** -/
theorem isPresentable_extendableMaps [Quasicategory C] [Quasicategory P] [Quasicategory D]
    [Quasicategory J] (hJ : ∀ n, Small.{w} (J.obj n)) (hD : InfinityCat.IsPresentable.{w} D)
    {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop} [Small.{w} {e // S e}]
    (h : IsPresentedBy.{w} i y S) :
    InfinityCat.IsPresentable.{w}
      (fullSubcomplex ((ihom J).obj D) (extendableMaps i (cocontinuousMaps.{w} C D)) :
        SSet.{u}) := by
  obtain ⟨K, hK, hKs, T, Φ, τ, hΦ, heq, hτ₀, hτ₁, hτ⟩ :=
    exists_preimage_eq_extendableMaps hD.1 h
  have hD' : ∀ (L : SSet.{u}) (_ : ∀ n, Small.{w} (L.obj n)), HasColimitsOfShape L D :=
    fun L hL => hasColimitsOfShape_of_isCocomplete hD.1 hL
  have h₀ : ι₀ ≫ precompTransformation D τ = 𝟙 ((ihom K).obj D) :=
    (lift_const_precompTransformation _ τ).trans (by
      rw [show CartesianMonoidalCategory.lift (𝟙 K) (SSet.const _) ≫ τ = 𝟙 K from hτ₀]
      exact congrArg (fun η => NatTrans.app η D) (MonoidalClosed.pre_id K))
  have hE : PreservesSmallColimits.{w} ((pre (ι₁ ≫ τ)).app D) :=
    (preservesSmallColimits_into_functors_iff hD' _).2 fun k => by
      rw [SSet.pre_app_comp_evalAt]
      exact preservesSmallColimits_evalAt hD.1 _
  simp only [heq]
  refine isPresentable_preimage_of_transformation (isPresentable_functors hJ hD)
    (isPresentable_functors hKs hD) hΦ (isClosedUnderSmallColimits_invertsEdges hD.1 T) hE
    (precompTransformation D τ) h₀ (lift_const_precompTransformation _ τ) (fun b k _ => ?_)
    fun q hq => isIso_component_precompTransformation τ hτ _ _ hq
  rw [homOfVertex_pre_app_vertex, NatTrans.comp_app_apply]
  exact isInvertibleEdge_app _ (hτ₁ k)

/-- **The colimit preserving functors out of a presented quasicategory to a presentable one form a
presentable quasicategory.** -/
theorem isPresentable_cocontinuousMaps [Quasicategory C] [Quasicategory P] [Quasicategory D]
    [Quasicategory J] (hJ : ∀ n, Small.{w} (J.obj n)) (hD : InfinityCat.IsPresentable.{w} D)
    {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop} [Small.{w} {e // S e}]
    (h : IsPresentedBy.{w} i y S) :
    InfinityCat.IsPresentable.{w}
      (fullSubcomplex ((ihom C).obj D) (cocontinuousMaps.{w} C D) : SSet.{u}) :=
  (IsEquivalence.isPresentable_iff
    (h.generating D fun _ hL => hasColimitsOfShape_of_isCocomplete hD.1 hL)).2
    (isPresentable_extendableMaps hJ hD h)

/-- `Fun^L(C, D)` is presentable for presented `C` and presentable `D`. -/
theorem isPresentable_cocontinuousFunctors [Quasicategory C] [Quasicategory P] [Quasicategory D]
    [Quasicategory J] (hJ : ∀ n, Small.{w} (J.obj n)) (hD : InfinityCat.IsPresentable.{w} D)
    {i : J ⟶ C} {y : J ⟶ P} {S : P _⦋1⦌ → Prop} [Small.{w} {e // S e}]
    (h : IsPresentedBy.{w} i y S) :
    ∃ _ : Quasicategory (cocontinuousFunctors.{w} C D : SSet.{u}),
      InfinityCat.IsPresentable.{w} (cocontinuousFunctors.{w} C D : SSet.{u}) :=
  ⟨inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{u})),
    isPresentable_cocontinuousMaps hJ hD h⟩

end InfinityCat
