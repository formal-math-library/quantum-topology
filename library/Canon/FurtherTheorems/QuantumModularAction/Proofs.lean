import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.Existence
import Canon.Lemmas.FurtherTheorems.QuantumDouble.EdgeVertices
import Canon.Lemmas.FurtherTheorems.QuantumDouble.FlipUnique
import Canon.Lemmas.FurtherTheorems.QuantumDouble.Proofs.MappingClassRun
import Canon.Lemmas.FurtherTheorems.QuantumDouble.TropicalPentagon
import Canon.FurtherTheorems.QuantumModularAction.Statements

/-!
# The action of the mapping class group on the quantum spaces of a surface: proof

* `FurtherTheorems.QuantumModularAction.exists_mappingClass_action_proved`: the theorem.
-/

open scoped Manifold ContDiff

namespace FurtherTheorems.QuantumModularAction

open GarsideBaxter.DonaldsonThomas Surface in
/-- A closed surface with punctures has an ideal triangulation without self-folded triangles. -/
theorem exists_idealTriangulation {M : Type*} [TopologicalSpace M] {g : ℕ} {P : Finset M}
    (hM : GarsideBaxter.IsDecoratedSurface M g 0 P) (h : 2 < 2 * g + P.card) :
    ∃ (F E : Type) (T : IdealTriangulation ↥((P : Set M)ᶜ) F E),
      ∀ f, Function.Injective (T.side f) := by
  have hS := hM.1.compl_of_closed P.finite_toSet
  rw [Set.ncard_coe_finset] at hS
  obtain ⟨E, T, -⟩ := hS.exists_idealTriangulation_glued hM.2.1.card_pos h
  obtain ⟨T', hT'⟩ := exists_injective_side T fun T' f k _ => fun ⟨p, hp, huniq⟩ =>
    T'.not_isBoundarySide_of_isOfType hS f (k + 2) fun q hq =>
      (huniq q hq).trans (huniq (f, k + 2) rfl).symm
  exact ⟨_, E, T', hT'⟩

-- The statement reads the morphisms of groups through their category.
attribute [local instance 2000] CategoryTheory.CategoryStruct.toQuiver in
/-- **The mapping class group of a punctured surface acts on its quantum `X`-space and on its
quantum double** by automorphisms, proved.

Route: the published proof.  A flip is a composite of mutations
(`GarsideBaxter.DonaldsonThomas.isTrackedRun_of_isProperExchange`, and
`FurtherTheorems.QuantumDouble.exists_flip_mutation` and
`FurtherTheorems.QuantumDouble.eq_of_isQuantumFlip` for `SL₂`), flips lead back from the image of a
triangulation under a diffeomorphism
(`GarsideBaxter.DonaldsonThomas.isTrackedRun_pushforward_of_preservesOn`), and a cluster
transformation that is trivial on the classical space is trivial on the quantum double
(`FurtherTheorems.QuantumDouble.doublePathFunctor_eq_id`), so on the quantum `X`-space.  Departures:
the relations between flips are replaced by the action on framed local systems
(`FurtherTheorems.QuantumDouble.IsRunOf.mul`); the pentagon is computed on tropical points
(`FurtherTheorems.QuantumDouble.tropicalXRun_pentagon`); triviality on the double comes from the lowest
terms of quantum seeds with principal coefficients
(`FurtherTheorems.QuantumDouble.IsFramed.isReordering`). -/
theorem exists_mappingClass_action_proved {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 2) M) {g b : ℕ} {P : Finset M}
    (hM : GarsideBaxter.IsDecoratedSurface M g b P) :
    (b = 0 → 2 < 2 * g + P.card →
      ∃ (F E : Type) (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E),
        ∀ f, Function.Injective (T.side f)) ∧
    ∀ (F E : Type) [Fintype F] [DecidableEq F]
      (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E), (∀ f, Function.Injective (T.side f)) →
      (∀ T' f₁ k₁ f₂ k₂, f₁ ≠ f₂ → T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ →
        (∀ f, Function.Injective (T'.side f)) → ∃! φ, IsQuantumFlip T T' (T.side f₁ k₁) φ) ∧
      (∀ d d', IsPentagon T d d' →
        IsClusterTransformationMap (triangulationFeed T 2) [d, d', d, d', d] (Equiv.swap d d') 1) ∧
      ∀ m, 2 ≤ m →
        let ActsBy : Surface.MarkedMod o (P : Set M) → List (Cluster.InnerVertex T.side m) →
            Equiv.Perm (Cluster.InnerVertex T.side m) → Prop := fun φ ks π =>
          GarsideBaxter.IsBirationallyEqual
            (Obj := fun K _ => FockGoncharov.FramedLocalSystem K m P)
            (fun _ _ => FockGoncharov.FramedLocalSystem.IsIsomorphic)
            (fun _ _ => FockGoncharov.HasInnerCoordinates T)
            (fun _ _ => IsMappingClassImage φ)
            fun _ _ x v => Cluster.xMutationRun (Cluster.mTriangulationExchange T m) ks x (π v)
        ∃ ρ : Surface.MarkedMod o (P : Set M) ⟶ GrpCat.of (QuantumAut (triangulationFeed T m)),
          ∀ φ, (∃ ks π, ActsBy φ ks π) ∧
            ∀ ks π, ActsBy φ ks π →
              IsClusterTransformationMap (triangulationFeed T m) ks π (ρ φ) := by
  refine ⟨fun hb h => ?_, fun F E _ _ T hT => ⟨fun T' f₁ k₁ f₂ k₂ hf h hT' => ?_, fun d d' h => ?_,
    fun m hm => QuantumDouble.exists_mappingClass_aut hM.1 hm hT⟩⟩
  · subst hb
    exact exists_idealTriangulation hM h
  · obtain ⟨d, μ, hd, hμ, hε⟩ := QuantumDouble.exists_flip_mutation hf h hT hT'
    obtain ⟨φ, hφ⟩ := QuantumDouble.exists_isQuantumMutation (f := triangulationFeed T 2)
      (g := triangulationFeed T' 2) (fun _ => rfl) (fun _ => rfl) hε
    have hφ' : IsQuantumFlip T T' (T.side f₁ k₁) φ :=
      ⟨⟨f₁, k₁, f₂, k₂, hf, rfl, h⟩, d, μ, hd, hμ, hφ⟩
    exact ⟨φ, hφ', fun _ h => QuantumDouble.eq_of_isQuantumFlip h hφ'⟩
  · obtain ⟨hne, he⟩ := QuantumDouble.exchange_of_isPentagon h
    exact QuantumDouble.isQuantumTransformation_one_of_return (f := triangulationFeed T 2)
      (fun _ => rfl) fun l i => QuantumDouble.tropicalXRun_pentagon
        (GarsideBaxter.DonaldsonThomas.mTriangulationExchange_skew T) hne he l i

end FurtherTheorems.QuantumModularAction
