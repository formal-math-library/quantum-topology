import Canon.Lemmas.EtaleDuality.Detection
import Canon.Lemmas.EtaleDuality.Engine.CoproductHomology
import Canon.Lemmas.EtaleDuality.Noetherian.Functors
import Canon.Lemmas.EtaleDuality.Recollement

/-!
# Direct images of direct sums of étale sheaves

The higher direct images of étale sheaves along a morphism of noetherian schemes commute with direct
sums, and so does the cohomology of `i^!` for a closed immersion `i`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory
open ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality.EtaleComplex

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}}

/-- The direct image of a constructible complex from a closed subscheme is constructible. -/
theorem IsConstructible.push (i : X ⟶ Y) [IsClosedImmersion i] {K : EtaleComplex κ X}
    (hK : IsConstructible K) : IsConstructible ((push κ i).obj K) := by
  obtain ⟨V, h⟩ := exists_isCompl_range_ι i
  let f : ∀ b, (cond b X V : Scheme.{u}) ⟶ Y
    | true => i
    | false => V.ι
  refine isConstructible_of_pull f (fun y ↦ ?_) (Bool.forall_bool.2 ⟨?_, ?_⟩)
  · obtain hy | hy := (codisjoint_iff.1 h.codisjoint).ge (Set.mem_univ y)
    exacts [⟨true, hy⟩, ⟨false, hy⟩]
  · exact IsConstructible.prop_of_isZero ((isRecollement κ h).isZero_obj K)
  · exact IsConstructible.prop_of_iso ((asIso (pullPushAdj κ i).counit).app K).symm hK

variable [Finite κ] [IsLocallyNoetherian X] (J : Type u) (m n : ℤ)

/-- The cohomology of a right adjoint functor commutes with direct sums of sheaves if its left
adjoint preserves constructible complexes. -/
theorem preservesCoproducts_homology [IsLocallyNoetherian Y]
    {L : EtaleComplex κ X ⥤ EtaleComplex κ Y} {R : EtaleComplex κ Y ⥤ EtaleComplex κ X} [R.Additive]
    (adj : L ⊣ R) (hL : ∀ K, IsConstructible K → IsConstructible (L.obj K)) :
    PreservesColimitsOfShape (Discrete J)
      (Plus.singleFunctor _ m ⋙ R ⋙ Plus.homologyFunctor _ n) :=
  Plus.preservesCoproducts_homology adj isSeparating_isNoetherianObject
    (fun _ n hT ↦ (hL _ (isConstructible_single hT n)).prop fun _ hF ↦
      Plus.mapsToFiniteSums_single (A := EtaleSheaf κ Y) isSeparating_isNoetherianObject hF) J m n

/-- The higher direct images commute with direct sums of sheaves. -/
instance (f : Y ⟶ X) [IsNoetherian Y] : PreservesColimitsOfShape (Discrete J)
    (Plus.singleFunctor _ m ⋙ push κ f ⋙ Plus.homologyFunctor _ n) :=
  preservesCoproducts_homology J m n (pullPushAdj κ f) fun _ hK ↦ hK.pull f

/-- The cohomology of `i^!` for a closed immersion `i` commutes with direct sums of sheaves. -/
instance (i : X ⟶ Y) [IsClosedImmersion i] [IsLocallyNoetherian Y] :
    PreservesColimitsOfShape (Discrete J)
      (Plus.singleFunctor _ m ⋙ upperShriek κ i ⋙ Plus.homologyFunctor _ n) :=
  preservesCoproducts_homology J m n (upperShriekAdj κ i) fun _ hK ↦ hK.push i

end EtaleDuality.EtaleComplex
