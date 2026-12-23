import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Tensoring with a unit object

In a monoidal infinity-category the tensor product with a value of a functor associated to
`[1] → [0]`, on either side, is equivalent to the identity: both are read from the family over
`[2]` that the degeneracy gives, whose other entry and whose product are the object itself.

## Main results

* `InfinityCat.IsMonoidalProduct.areEquivalentMaps_unit_left`
* `InfinityCat.IsMonoidalProduct.areEquivalentMaps_unit_right`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- Any two maps into the fibre over `[0]` of a monoidal infinity-category are equivalent. -/
theorem IsDeltaMonoidal.areEquivalentMaps_to_pt_zero (hp : IsDeltaMonoidal 1 p) {K : SSet.{u}}
    (a b : K ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) : AreEquivalentMaps a b := by
  have := hp.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  have := quasicategory_fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  obtain ⟨F, -, hE⟩ := hp.segal fun _ => ⦋0⦌
  have := quasicategory_piConst (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌)
    (fibre p (NDelta.corolla.{u} 1) : SSet.{u})
  have : IsEmpty (DeltaN.Cell fun _ : Fin 1 => ⦋0⦌) := ⟨fun c => (c 0).elim0⟩
  exact .of_postcomp ((isEquivalence_iff_isCategoricalEquivalence _).1 hE)
    (.of_eq (Pi.hom_ext _ _ isEmptyElim))

/-- Functors associated to edges from the fibre over `[a]` compose to one associated to the
composite. -/
theorem IsAssociatedFunctor.areEquivalentMaps_edgeOfHom_comp (hp : IsCoCartesianFibration p)
    {a b c : SimplexCategory} {φ : b ⟶ a} {ψ : c ⟶ b}
    {F : (fibre p (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => b)}
    {G : (fibre p (NDelta.pt fun _ => b) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => c)}
    {H : (fibre p (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => c)}
    (hF : IsAssociatedFunctor p (NDelta.edgeOfHom φ) F)
    (hG : IsAssociatedFunctor p (NDelta.edgeOfHom ψ) G) {χ : c ⟶ a} (hχ : ψ ≫ φ = χ)
    (hH : IsAssociatedFunctor p (NDelta.edgeOfHom χ) H) : AreEquivalentMaps (F ≫ G) H := by
  subst hχ
  exact IsAssociatedFunctor.areEquivalentMaps_comp hp hF hG hH

/-- A functor associated to a map followed by one associated to a retraction of it is equivalent
to the identity. -/
theorem IsAssociatedFunctor.areEquivalentMaps_id_of_retraction (hp : IsCoCartesianFibration p)
    {a b : SimplexCategory} {φ : b ⟶ a} {ψ : a ⟶ b}
    {F : (fibre p (NDelta.pt fun _ => a) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => b)}
    {G : (fibre p (NDelta.pt fun _ => b) : SSet.{u}) ⟶ fibre p (NDelta.pt fun _ => a)}
    (hF : IsAssociatedFunctor p (NDelta.edgeOfHom φ) F)
    (hG : IsAssociatedFunctor p (NDelta.edgeOfHom ψ) G) (h : ψ ≫ φ = 𝟙 a) :
    AreEquivalentMaps (F ≫ G) (𝟙 _) := by
  refine IsAssociatedFunctor.areEquivalentMaps_edgeOfHom_comp hp hF hG h ?_
  have e : NDelta.edgeOfHom.{u} (𝟙 a) = Edge.id (NDelta.pt fun _ : Fin 1 => a) :=
    nerve.edgeMk_id _
  rw [e]
  exact isAssociatedFunctor_id hp _

namespace IsMonoidalProduct

variable {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
    (deltaUnderlying 1 p : SSet.{u})}
  {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}

/-- **A unit on the left.** -/
theorem areEquivalentMaps_unit_left (hT : IsMonoidalProduct p T)
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (w : (deltaUnderlying 1 p : SSet.{u}) ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) :
    AreEquivalentMaps (lift (w ≫ U) (𝟙 _) ≫ T) (𝟙 _) := by
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hunit, -, hGD⟩ := hT
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  have := quasicategory_fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋2⦌)
  have := quasicategory_fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOfHom.{u} (SimplexCategory.σ (0 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌))
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOfHom.{u} (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOfHom.{u} ((SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌) ≫
      (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)))
  have h₀ : AreEquivalentMaps (W ≫ F₀) (w ≫ U) :=
    (IsAssociatedFunctor.areEquivalentMaps_edgeOfHom_comp hc hW hF₀
      (by ext i : 3; fin_cases i <;> rfl) hH).trans
      ((IsAssociatedFunctor.areEquivalentMaps_edgeOfHom_comp hc hR hU rfl hH).symm.trans
        ((hp.areEquivalentMaps_to_pt_zero R w).postcomp U))
  have h₁ : AreEquivalentMaps (W ≫ F₁) (𝟙 _) :=
    IsAssociatedFunctor.areEquivalentMaps_id_of_retraction hc hW hF₁
      (by ext i : 3; fin_cases i <;> rfl)
  have h₂ : AreEquivalentMaps (W ≫ D) (𝟙 _) :=
    IsAssociatedFunctor.areEquivalentMaps_id_of_retraction hc hW hD
      (by ext i : 3; fin_cases i <;> rfl)
  have hpair : AreEquivalentMaps (lift (w ≫ U) (𝟙 _)) (W ≫ lift F₀ F₁) := by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · erw [lift_fst, Category.assoc, lift_fst]
      exact h₀.symm
    · erw [lift_snd, Category.assoc, lift_snd]
      exact h₁.symm
  refine (hpair.postcomp T).trans ?_
  refine (((AreNaturallyEquivalent.areEquivalentMaps hGD).symm.precomp
    (W ≫ lift F₀ F₁))).trans ?_
  have hu := ((AreNaturallyEquivalent.areEquivalentMaps hunit).symm.precomp W).postcomp D
  refine AreEquivalentMaps.trans ?_ h₂
  simpa only [Category.assoc, Category.id_comp] using hu

/-- **A unit on the right.** -/
theorem areEquivalentMaps_unit_right (hT : IsMonoidalProduct p T)
    (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
    (w : (deltaUnderlying 1 p : SSet.{u}) ⟶ (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u})) :
    AreEquivalentMaps (lift (𝟙 _) (w ≫ U) ≫ T) (𝟙 _) := by
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hunit, -, hGD⟩ := hT
  have hc := hp.isCoCartesianFibration
  have := hc.1
  have := quasicategory_fibre p (NDelta.corolla.{u} 1)
  have := quasicategory_fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋2⦌)
  have := quasicategory_fibre p (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌)
  obtain ⟨W, hW⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOfHom.{u} (SimplexCategory.σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌))
  obtain ⟨R, hR⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOfHom.{u} (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌))
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOfHom.{u} ((SimplexCategory.σ (0 : Fin 1) : ⦋1⦌ ⟶ ⦋0⦌) ≫
      (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)))
  have h₁ : AreEquivalentMaps (W ≫ F₁) (w ≫ U) :=
    (IsAssociatedFunctor.areEquivalentMaps_edgeOfHom_comp hc hW hF₁
      (by ext i : 3; fin_cases i <;> rfl) hH).trans
      ((IsAssociatedFunctor.areEquivalentMaps_edgeOfHom_comp hc hR hU rfl hH).symm.trans
        ((hp.areEquivalentMaps_to_pt_zero R w).postcomp U))
  have h₀ : AreEquivalentMaps (W ≫ F₀) (𝟙 _) :=
    IsAssociatedFunctor.areEquivalentMaps_id_of_retraction hc hW hF₀
      (by ext i : 3; fin_cases i <;> rfl)
  have h₂ : AreEquivalentMaps (W ≫ D) (𝟙 _) :=
    IsAssociatedFunctor.areEquivalentMaps_id_of_retraction hc hW hD
      (by ext i : 3; fin_cases i <;> rfl)
  have hpair : AreEquivalentMaps (lift (𝟙 _) (w ≫ U)) (W ≫ lift F₀ F₁) := by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · erw [lift_fst, Category.assoc, lift_fst]
      exact h₀.symm
    · erw [lift_snd, Category.assoc, lift_snd]
      exact h₁.symm
  refine (hpair.postcomp T).trans ?_
  refine (((AreNaturallyEquivalent.areEquivalentMaps hGD).symm.precomp
    (W ≫ lift F₀ F₁))).trans ?_
  have hu := ((AreNaturallyEquivalent.areEquivalentMaps hunit).symm.precomp W).postcomp D
  refine AreEquivalentMaps.trans ?_ h₂
  simpa only [Category.assoc, Category.id_comp] using hu

end IsMonoidalProduct

end InfinityCat
