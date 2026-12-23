/-
The value of a closed surface as a factorization homology of a small copy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.BalancedReading
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.EmptyValue
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ClosedPointReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ValueReadings

/-!
# The reading of a closed surface

When a functor on surfaces is factorization homology with coefficients in a balanced braided
category and sends the empty surface in a connected surface to an object, the category and the
object are a factorization homology of the small copy of the surface.

## Main definitions

* `FactorizationHomology.Bridge.copyDiscsMap`: tame planes of a surface as discs of the copy.

## Main results

* `FactorizationHomology.Bridge.closedReading_of_isDistinguishedObject`.
-/

universe w

open CategoryTheory MonoidalCategory Topology

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam InfinityCat InfinityCat.OperadicNerve

/-- Tame planes of a surface as discs of a copy. -/
def copyDiscsMap {S : Surface.{w} false} [BoundarylessManifold S.corners S] {M₀ : Type}
    [TopologicalSpace M₀] (h : S ≃ₜ M₀) :
    DiscSystem.Map (DiscSystem.smooth S) (DiscSystem.disc (copyOrientation S h)) :=
  (DiscSystem.smoothMap S).comp (discsSystemMap h (isPositiveAt_copy_iff S h))

/-- Taking discs in a copy is an equivalence of fundamental groupoids. -/
instance isEquivalence_copyDiscsMap {S : Surface.{w} false} [BoundarylessManifold S.corners S]
    {M₀ : Type} [TopologicalSpace M₀] (h : S ≃ₜ M₀) (r : ℕ) :
    (FundamentalGroupoid.map ((copyDiscsMap h).toMap r)).IsEquivalence := by
  change (FundamentalGroupoid.map (((discsSystemMap h (isPositiveAt_copy_iff S h)).toMap r).comp
    ((DiscSystem.smoothMap S).toMap r))).IsEquivalence
  rw [FundamentalGroupoid.map_comp]
  infer_instance

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier} (hθ : TensorCat.IsTwist θ)
  {S : Surface.{w + 1} false} [BoundarylessManifold S.corners S] [ConnectedSpace S] {M₀ : Type}
  [TopologicalSpace M₀] (h : S ≃ₜ M₀)

/-- **The reading of a closed surface**: its value and its distinguished object are a
factorization homology of the copy. -/
theorem closedReading_of_isDistinguishedObject {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}
    (hA : IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ) {D : Pr.{w, w, w + 1} k}
    {OS : D.carrier} (hOS : IsDistinguishedObject 𝔽 S D OS) : ClosedReading hθ h D OS := by
  let := balancedBraided hθ
  obtain ⟨⟨hA₀, -, hK⟩, hE⟩ := hOS
  obtain ⟨K, eB, O, hO, hone', hone⟩ := exists_isBalanced_readFunctor hA fun _ => rfl
  let y : TamePlanes S 0 := ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  have eS : readObj (familiesData 𝔽) ⟨Mfld2Op.single S, trivial⟩ = PrOp.Fam.single D :=
    congrArg (fun T : Arr k => T.tgt) (arr_of_sendsEmptyTo hE (X := Disk2Op.planes 0) rfl
      ((smoothModel S (P := IsFamily.{w}) fun _ => trivial).map 0 y))
  have hS : Small.{w} S := small_of_injective h.injective
  have hU := isUniversal_readingRestricted hA₀ eS hS hK
  refine ⟨readingDiscCocone hA₀ O hO eB hone' hone (copyDiscsMap h) eS hU.isLinearLeg,
    isFactorizationHomology_readingDiscCocone hA₀ O hO eB hone' hone (copyDiscsMap h) eS hS hK, ?_⟩
  obtain ⟨ω⟩ := nonempty_readingDiscCocone_distinguished_iso hA₀ O hO eB hone' hone
    (copyDiscsMap h) eS hU.isLinearLeg y
  obtain ⟨ω'⟩ := nonempty_singleEquiv_value_zero_iso eS hE O.ofDisk y
  exact ⟨ω ≪≫ ω'⟩

end FactorizationHomology.Bridge

end
