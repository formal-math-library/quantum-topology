import Canon.Bridge.Proofs.InfinityCat.ToNerveEquivalence
import Canon.DerivedGeometry.Prestack
import Canon.Lemmas.DerivedGeometry.EtaleLift.UnderPiZero
import Mathlib.CategoryTheory.Category.ULift

/-!
# When `π₀` of étale algebras is an equivalence

`π₀` from the étale algebras over an animated algebra `A` to those over `π₀ A` is an equivalence
as soon as the étale edges out of `A` are coCartesian for `π₀` and every étale algebra under
`π₀ A` is `π₀` of one over `A`.

## Main results

* `InfinityCat.isEquivalence_toNerve_of_universe`: the criterion for a map to the nerve of a category with
  homs in a lower universe.
* `DerivedGeometry.animatedAlgebras.isEquivalence_piZeroEtale`: the criterion for étale algebras.
-/

universe v w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet

noncomputable section

namespace InfinityCat

variable {D : Type w} [Category.{v} D]

/-- A chain, with lifted homs. -/
def nerveUpHom : (nerve D : SSet.{max w v}) ⟶ nerve (AsSmall.{max w v} D) where
  app _ := ↾fun s => s ⋙ AsSmall.up
  naturality _ _ _ := rfl

/-- A chain, with homs brought down. -/
def nerveDownHom : nerve (AsSmall.{max w v} D) ⟶ (nerve D : SSet.{max w v}) where
  app _ := ↾fun s => s ⋙ AsSmall.down
  naturality _ _ _ := rfl

/-- Lifting the universes of a category gives an isomorphism of nerves. -/
def nerveUpIso : (nerve D : SSet.{max w v}) ≅ nerve (AsSmall.{max w v} D) where
  hom := nerveUpHom
  inv := nerveDownHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- A map from a quasicategory to the nerve of any category is an equivalence if boundaries of
dimension at least three fill in the source, edges with one image have one class, every morphism
between images is an image and every object is isomorphic to an image. -/
theorem isEquivalence_toNerve_of_universe {C : SSet.{max w v}} [Quasicategory C] {π : C ⟶ nerve D}
    (hfill : ∀ (n : ℕ) (β : (∂Δ[n + 3] : SSet.{max w v}) ⟶ C),
      ∃ τ : Δ[n + 3] ⟶ C, ∂Δ[n + 3].ι ≫ τ = β)
    (hfaith : ∀ {x y : C _⦋0⦌} (e e' : Edge x y),
      nerve.homEquiv (e.map π) = nerve.homEquiv (e'.map π) →
        Truncated.HomotopyCategory.homMk e.toTruncated =
          Truncated.HomotopyCategory.homMk e'.toTruncated)
    (hfull : ∀ (x y : C _⦋0⦌) (g : nerveEquiv (π.app _ x) ⟶ nerveEquiv (π.app _ y)),
      ∃ e : Edge x y, nerve.homEquiv (e.map π) = g)
    (hsurj : ∀ d : D, ∃ x : C _⦋0⦌, Nonempty (nerveEquiv (π.app _ x) ≅ d)) :
    IsEquivalence π := by
  let F : D ⥤ AsSmall.{max w v} D := AsSmall.up
  have hF : ∀ {x y : C _⦋0⦌} (e : Edge x y),
      nerve.homEquiv (e.map (π ≫ nerveUpHom)) = F.map (nerve.homEquiv (e.map π)) := by
    intro x y e
    have key : ∀ {a b a' b' : D} (g : a ⟶ b) (p : a' = a) (q : b = b')
        (p' : F.obj a' = F.obj a) (q' : F.obj b = F.obj b'),
        eqToHom p' ≫ F.map g ≫ eqToHom q' = F.map (eqToHom p ≫ g ≫ eqToHom q) := by
      rintro a b a' b' g rfl rfl p' q'
      simp
    exact key (ComposableArrows.hom (π.app _ e.edge : ComposableArrows D 1))
      (congrArg nerveEquiv (e.map π).src_eq.symm) (congrArg nerveEquiv (e.map π).tgt_eq) _ _
  have h : IsEquivalence (π ≫ (nerveUpIso (D := D)).hom) := by
    refine isEquivalence_toNerve hfill (fun e e' he => hfaith e e' ?_) (fun x y g => ?_)
      fun d => ?_
    · exact ((Equiv.ulift.symm).injective ((hF e).symm.trans (he.trans (hF e'))) : _)
    · obtain ⟨e, he⟩ := hfull x y g.down
      exact ⟨e, (hF e).trans ((congrArg F.map he).trans rfl)⟩
    · obtain ⟨x, ⟨i⟩⟩ := hsurj (AsSmall.down.obj d)
      exact ⟨x, ⟨AsSmall.up.mapIso i⟩⟩
  have hπ : π = (π ≫ (nerveUpIso (D := D)).hom) ≫ (nerveUpIso (D := D)).inv := by
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hπ]
  have : Quasicategory (nerve (AsSmall.{max w v} D) : SSet.{max w v}) := inferInstance
  exact h.comp (isEquivalence_of_isIso _)

end InfinityCat

namespace DerivedGeometry.animatedAlgebras

open InfinityCat

variable {k : Type u} [CommRing k] (A : (animatedAlgebras k) _⦋0⦌)

/-- `π₀` from étale algebras over `A` to étale algebras over `π₀ A` is an equivalence if the
étale edges out of `A` are coCartesian and every étale algebra under `π₀ A` is an image. -/
theorem isEquivalence_piZeroEtale
    (hP : ∀ s, IsEtale (structureEdge A s) → IsCoCartesianEdge (piZero k) (structureEdge A s))
    (hsurj : ∀ X : etaleUnderCat ((piZeroChain A).obj (0 : Fin 1)),
      ∃ s : (etaleAlgebrasUnder A : SSet.{u + 1}) _⦋0⦌,
        Nonempty (nerveEquiv ((piZeroEtaleUnder A).app _ s) ≅ X)) :
    IsEquivalence (piZeroEtale A) := by
  have := animatedAlgebras.quasicategory k
  have hP' : ∀ s ∈ {s | IsEtale (structureEdge A s)},
      IsCoCartesianEdge (piZero k) (homotopyEdge (altSlice.pointCylinder A) s).edge := hP
  rw [piZeroEtale_eq]
  refine (isEquivalence_toNerve_of_universe ?_ ?_ ?_ hsurj).comp
    (isEquivalence_nerveMap_functor _)
  · exact fun n β => altSlice.exists_fill_boundary hP' _ _ _ (piZeroEtaleUnder_cylinder A) n β
  · exact fun e e' h => altSlice.homMk_eq_of_image_eq hP' _ _ _ (piZeroEtaleUnder_cylinder A) e e' h
  · exact fun x y g => altSlice.exists_edge_of_hom hP' _ _ _ (piZeroEtaleUnder_cylinder A) x y g

end DerivedGeometry.animatedAlgebras

end
