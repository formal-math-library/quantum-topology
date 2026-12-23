/-
Partners from systems on the complements of placed books.
-/
import Canon.DGGPR.Proofs.StateSpace.Model.ComplementDomain
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafBooks
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Member
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.Main

/-!
# Partners from placed books

Dual graphs have the figures of their systems and the model handlebodies have models in space.
So the vectors of a state sum have partners once graphs in the model handlebodies have combinations
such that placed books have systems of the right number.

## Main results

* `FieldTheoryResults.Orbifold.hasPartners_of_books`: partners from placed books.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Set

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

/-- The model handlebody is connected: each of its components meets its connected boundary. -/
theorem connectedSpace_modelBordism (G : ℕ) :
    ConnectedSpace (SkeinStructure.GraphBasis.Model.bordism G).carrier := by
  let d := SkeinStructure.GraphBasis.Model.domain G
  have : ConnectedSpace (Canon.DoubleModel.boundarySurface G).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.HandlebodyProfile.Surface G))
  let e : (Canon.DoubleModel.boundarySurface G).carrier → d.Space := fun x => d.collar (x, 0)
  have hE : IsPreconnected (range e) :=
    isPreconnected_range (d.isOpenEmbedding_collar.continuous.comp
      (continuous_id.prodMk continuous_const))
  have hu : IsPreconnected (univ : Set d.Space) := by
    refine isPreconnected_of_forall_pair fun x _ y _ => ?_
    obtain ⟨a, ha, ⟨a', s⟩, hs, ea⟩ := d.exists_boundary_mem_connectedComponent x
    obtain rfl : s = 0 := hs
    obtain ⟨b, hb, ⟨b', t⟩, ht, eb⟩ := d.exists_boundary_mem_connectedComponent y
    obtain rfl : t = 0 := ht
    refine ⟨connectedComponent x ∪ range e ∪ connectedComponent y, subset_univ _,
      Or.inl (Or.inl mem_connectedComponent), Or.inr mem_connectedComponent, ?_⟩
    exact (isPreconnected_connectedComponent.union a ha (show a ∈ range e from ⟨a', ea⟩)
      hE).union b
      (Or.inr (show b ∈ range e from ⟨b', eb⟩)) hb isPreconnected_connectedComponent
  let φ := SkeinStructure.GraphBasis.Model.spaceDiffeomorph G
  have hu' : IsPreconnected (univ : Set (SkeinStructure.GraphBasis.Model.bordism G).carrier) := by
    rw [← φ.surjective.range_eq, ← image_univ]
    exact hu.image _ φ.continuous.continuousOn
  exact { isPreconnected_univ := hu', toNonempty := ⟨φ (e (Classical.arbitrary _))⟩ }

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}
  {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}

/-- **Partners from placed books.** -/
theorem hasPartners_of_books [IsIdempotentComplete C] (hC : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (Z' : RTTheory k θ' r') (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (ι : ∀ g, (memberFilling g).toBordismB.carrier → EuclideanSpace ℝ (Fin 3))
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 3)))
    (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB → ℕ)
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (memberFilling g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (memberFilling g).toBordismB)
    (hmodel : ∀ g, IsMemberModel (memberFilling g) (max g 1) (ι g) (U g))
    (hbook : HasBookSystems hV Z' σ memberFilling (fun g => max g 1) ι n c G') :
    HasPartners hV Z' :=
  have hN : ∀ g, ConnectedSpace (memberFilling g).toBordismB.carrier := fun g =>
    connectedSpace_modelBordism g
  hasPartners_of_leafIdentity hC hr hV Z' σ memberFilling n c G'
    (hasLeafIdentity_of_books hC hr (Rigidity.hasFigures Z hC hr) hV hcomp σ memberFilling
      (fun g => (hN g).toPreconnectedSpace) (fun g => max g 1) ι U hmodel n c G' hbook)

end FieldTheoryResults.Orbifold

end
