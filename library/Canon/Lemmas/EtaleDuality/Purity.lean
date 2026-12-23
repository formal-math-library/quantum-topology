import Canon.Lemmas.EtaleDuality.CommShift
import Canon.Lemmas.EtaleDuality.Engine.DirectSums
import Canon.Lemmas.EtaleDuality.Engine.InjectiveDevissage
import Canon.Lemmas.EtaleDuality.Engine.PointDevissage
import Canon.Lemmas.GeometricCanonicalBasis.Duality.Purity

/-!
# Purity for sections

Let `i` be a section of `r : X ⟶ S` and `t : V ⟶ S` the restriction of `r` to the complement of the
section. Suppose that all complexes `N` of étale sheaves on `S` are direct images of their inverse
images along `r`, and that `t_* t^* N` is the direct sum of `N` and `N⟦-1⟧` for the direct images
`N` of nonzero sheaves on geometric points, where a self-extension of the identity functor on the
sheaves on `V` gives the second summand. Then `N⟦-2⟧` and `i^! r^* N` are isomorphic, naturally in
the complex `N`.

## Main results

* `EtaleComplex.isGE_upperShriek`: the right adjoint of the direct image from a closed subscheme is
  left exact.
* `EtaleComplex.exists_purity`: purity.
-/

universe u

open CategoryTheory Limits Pretriangulated Triangulated AlgebraicGeometry DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

section Exact

variable {κ : Type u} [CommRing κ] {S V X : Scheme.{u}} {i : S ⟶ X} {j : V ⟶ X}

/-- The direct image is left exact. -/
instance (f : V ⟶ X) (K : EtaleComplex κ V) (n : ℤ) [K.IsGE n] : ((push κ f).obj K).IsGE n :=
  isGE_rightDerivedFunctorPlus_obj _ K n

/-- The inverse image is left exact. -/
instance (f : V ⟶ X) (K : EtaleComplex κ X) (n : ℤ) [K.IsGE n] : ((pull κ f).obj K).IsGE n :=
  (plus_isGE_iff _ n).2 fun m hm ↦ ((EtaleSheaf.pull κ f).map_isZero
    (Plus.isZero_homology_of_isGE K n m hm)).of_iso ((pullHomologyIso κ f m).app K)

variable [IsClosedImmersion i] [IsOpenImmersion j] (h : IsCompl (Set.range i) (Set.range j))

include h

/-- The right adjoint of the direct image from a closed subscheme is left exact. -/
theorem isGE_upperShriek (K : EtaleComplex κ X) (n : ℤ) [K.IsGE n] :
    ((upperShriek κ i).obj K).IsGE n := by
  let t := Plus.TStructure.t (C := EtaleSheaf κ X)
  let M := (push κ j).obj ((pull κ j).obj K)
  have : t.IsGE (M⟦(-1 : ℤ)⟧) (n + 1) := t.isGE_shift M n (-1) (n + 1)
  have h₁ : t.IsGE (M⟦(-1 : ℤ)⟧) n := t.isGE_of_ge _ n (n + 1)
  obtain ⟨δ, hT⟩ := exists_triangle_upperShriek κ h K
  have h₂ : ((push κ i).obj ((upperShriek κ i).obj K)).IsGE n :=
    t.isGE₂ _ (inv_rot_of_distTriang _ hT) n h₁ ‹_›
  have h₃ : ((pull κ i).obj ((push κ i).obj ((upperShriek κ i).obj K))).IsGE n := inferInstance
  exact @TStructure.isGE_of_iso _ _ _ _ _ _ _ Plus.TStructure.t _ _
    ((asIso (pullPushAdj κ i).counit).app ((upperShriek κ i).obj K)) n h₃

end Exact

/-- **Purity** for a section `i` of `r` with complement `j`. -/
theorem exists_purity {κ : Type u} [Field κ] [Finite κ] {S V X : Scheme.{u}} [IsNoetherian S]
    [IsLocallyNoetherian X] {r : X ⟶ S} {i : S ⟶ X} {j : V ⟶ X} [IsClosedImmersion i]
    [IsOpenImmersion j] (h : IsCompl (Set.range i) (Set.range j)) (hi : i ≫ r = 𝟙 S) {t : V ⟶ S}
    (ht : j ≫ r = t) (hr : ∀ N, IsIso ((pullPushAdj κ r).unit.app N))
    (E : SelfExtension (EtaleSheaf κ V))
    (hE : ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ S),
      ∃ M : EtaleSheaf κ (Spec (.of Ω)), ¬ IsZero M ∧ unitSumLocus E.actionPlus (pullPushAdj κ t)
        ((Plus.singleFunctor _ 0).obj ((EtaleSheaf.push κ x).obj M))) :
    ∃ ξ : shiftFunctor (EtaleComplex κ S) (-2 : ℤ) ⟶ pull κ r ⋙ upperShriek κ i,
      ∀ N, IsIso (ξ.app N) := by
  obtain ⟨b, hb⟩ := exists_boundary (pullPushAdj κ r) (pullPushAdj κ j) (upperShriekAdj κ i)
    (pushComp hi ≪≫ pushId κ) (fun M ↦ exists_triangle_upperShriek κ h M) fun A B f ↦ by
      have h₀ : IsZero ((pull κ j).obj (((push κ i).obj A)⟦(1 : ℤ)⟧)) :=
        ((shiftFunctor _ (1 : ℤ)).map_isZero ((isRecollement κ h).isZero_obj A)).of_iso
          (((pull κ j).commShiftIso (1 : ℤ)).app _)
      exact ((pullPushAdj κ j).homEquiv _ _).symm.injective (h₀.eq_of_src _ _)
  let adj := (pullPushAdj κ r).comp (pullPushAdj κ j)
  obtain ⟨ξ, hξ⟩ := exists_shift_neg_two
    (unitShift E.actionPlus adj ≫ Functor.whiskerRight b (shiftFunctor _ (1 : ℤ)))
  refine ⟨ξ, isIso_app_of_injective ξ (fun K n _ ↦ ?_) (fun K n _ ↦ ?_) fun I _ n ↦ ?_⟩
  · let t := Plus.TStructure.t (C := EtaleSheaf κ S)
    have : t.IsGE (K⟦(-2 : ℤ)⟧) (n + 2) := t.isGE_shift K n (-2) (n + 2)
    exact t.isGE_of_ge _ n (n + 2)
  · exact isGE_upperShriek h ((pull κ r).obj K) n
  · let P : ObjectProperty (EtaleSheaf κ S) := fun F ↦
      IsIso (ξ.app ((Plus.singleFunctor _ n).obj F))
    have : P.IsStableUnderRetracts := ⟨fun ρ ↦ (MorphismProperty.isomorphisms _).of_retract
      (NatTrans.retractArrowApp ξ (ρ.map (Plus.singleFunctor _ n)))⟩
    refine prop_of_injective_of_exists (P := P) (fun {J} F _ hF ↦ Plus.isIso_app_sigma ξ
      (fun m ↦ ?_) (fun m ↦ ?_) hF) (fun x ↦ (hE x).imp fun M hM ↦ ⟨hM.1, ?_⟩) I
    · exact preservesCoproducts_homology J n m
        (shiftEquiv' (EtaleComplex κ S) 2 (-2) (by lia)).toAdjunction fun K hK ↦
          IsConstructible.le_shift (2 : ℤ) K hK
    · let Φ := Plus.singleFunctor _ n ⋙ upperShriek κ i ⋙ Plus.homologyFunctor _ m
      have : PreservesColimitsOfShape (Discrete J) (EtaleSheaf.pull κ r ⋙ Φ) := inferInstance
      exact preservesColimitsOfShape_of_natIso (F := EtaleSheaf.pull κ r ⋙ Φ)
        (Functor.isoWhiskerRight (pullSingleIso κ r n).symm
          (upperShriek κ i ⋙ Plus.homologyFunctor _ m))
    · let N := (Plus.singleFunctor _ 0).obj ((EtaleSheaf.push κ x).obj M)
      have hN := E.isDirectSum_shift (pullPushAdj κ t) N (-n) hM.2
      change unitSumLocus E.actionPlus (pullPushAdj κ t) (N⟦-n⟧) at hN
      rw [← unitSumLocus_congr _ adj (pullPushAdj κ t) (pushComp ht)] at hN
      obtain ⟨w, hw⟩ := hb _ (hr (N⟦-n⟧))
      exact (NatTrans.isIso_app_iff_of_iso ξ
        (((Plus.singleFunctors _).shiftIso (-n) n 0 (by lia)).app _)).1
        (hξ _ (isIso_unitShift_comp adj _ hw hN))

end EtaleDuality.EtaleComplex
