/-
The identity at the leaves from open books with the fillings at the seam.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafSystems
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.PlacedClosing

/-!
# The identity at the leaves from placed books

A connected bordism glued to the filling of a list is presented by an open book with thin copies
of models of the fillings at separated ranges of slots of the seam, each range with its two
neighbours in different components.  So it suffices to find, for every such book and arbitrarily
thin copies, a complement with a system of the right number.

## Main definitions

* `FieldTheoryResults.Orbifold.HasBookSystems`: placed books have such systems.

## Main results

* `FieldTheoryResults.Orbifold.hasLeafIdentity_of_books`: the identity at the leaves from such books.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR DefectTQFT Set Function Filter Topology
open Braid Braid.ClosedBraid DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff

noncomputable section

universe v u u'

namespace FieldTheoryResults.Orbifold

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {V : StateValues D Z}
  {C' : Type u'} [Category.{v} C'] [MonoidalCategory C'] [BraidedCategory C']
  [RightRigidCategory C'] [Preadditive C'] [Linear k C'] {θ' : 𝟭 C' ≅ 𝟭 C'} {r' : k}
  {Z' : RTTheory k θ' r'}

/-- **Placed books have systems.**  For every book of a closed bordism with thin copies of the
models `ι` at separated ranges of slots, each range with its neighbours in different components,
and for arbitrarily small proportions, the complement has a system of the right number. -/
def HasBookSystems (hV : IsStateSum D Z V) (Z' : RTTheory k θ' r')
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g)) (m : ℕ → ℕ)
    (ι : ∀ g, (N g).toBordismB.carrier → EuclideanSpace ℝ (Fin 3))
    (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ)
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB) : Prop :=
  ∀ {I : Type v} (π : I → ℕ) (l : FreeMagma (Option I))
  (G : ∀ i : ListLeaf l, CobordismGraph (S := DecoratedSurface.empty)
    (S' := D.dualSurface (atomSurface (π i.label)) (σ (π i.label)))
    (N (π i.label)).toBordismB)
  (X : ExtendedBordismB BordismB.ExtendedSurface.empty BordismB.ExtendedSurface.empty)
  [ConnectedSpace X.toBordismB.carrier] (w₀ : ℕ) (w : List (Fin (w₀ - 1) × Bool))
  {ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1}}
  (P : Presentation ν w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
    X.toBordismB.orientation (ContinuousMap.const X.toBordismB.carrier PUnit.unit))
  (a : ListLeaf l → ℕ) (s : ℕ), 2 ≤ w₀ → s < w₀ →
  (∀ i, s < a i ∧ a i + m (π i.label) < w₀) →
  (∀ i i', i ≠ i' → a i + m (π i.label) + 1 < a i' ∨ a i' + m (π i'.label) + 1 < a i) →
  InjOn (fun j : Fin w₀ => ReshetikhinTuraev.Component.mk w j)
    {j | (j : ℕ) = s ∨ ∃ i, (j : ℕ) ∈ Icc (a i - 1) (a i + m (π i.label))} →
  ∃ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (W : ExtendedBordismB (listSurface (fun b => atomSurface (π b)) l)
      BordismB.ExtendedSurface.empty)
    (j₁ : (listFilling (fun b => N (π b)) l).toBordismB.carrier → X.toBordismB.carrier)
    (j₂ : W.toBordismB.carrier → X.toBordismB.carrier),
    (listFilling (fun b => N (π b)) l).IsGluing W X j₁ j₂ →
    (∀ i x, j₁ (ListLeaf.map (fun b => N (π b)) l i x) =
      P.surgery (Knot.stereoInv (seamChart w (a i) (scaleNormal ε (ι (π i.label) x))))) →
    HasComplementSystem hV Z' c G' π l G X j₁

/-- **The identity at the leaves from placed books.**  The models `ι` of the fillings stand thin
at the seam of an open book of the glued bordism; for arbitrarily small proportions the
complement has a
system of the right number. -/
theorem hasLeafIdentity_of_books (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (hfig : HasFigures D Z) (hV : IsStateSum D Z V)
    (hcomp : ∀ {S S' S'' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
      (W' : BordismB.ExtendedBordismB S' S'') (X : BordismB.ExtendedBordismB S S'')
      (j₁ : W.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W'.toBordismB.carrier → X.toBordismB.carrier), W.IsGluing W' X j₁ j₂ →
      ∀ τ σ τ', V W τ σ ≫ V W' σ τ' = V X τ τ')
    (σ : ∀ g, OrderedTriangulation (atomSurface g).surface)
    (N : ∀ g, ExtendedBordismB BordismB.ExtendedSurface.empty (atomSurface g))
    (hN : ∀ g, PreconnectedSpace (N g).toBordismB.carrier) (m : ℕ → ℕ)
    (ι : ∀ g, (N g).toBordismB.carrier → EuclideanSpace ℝ (Fin 3))
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 3)))
    (hmodel : ∀ g, IsMemberModel (N g) (m g) (ι g) (U g))
    (n : ∀ g, CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB → ℕ)
    (c : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB), Fin (n g G) → k)
    (G' : ∀ g (G : CobordismGraph (S := DecoratedSurface.empty)
      (S' := D.dualSurface (atomSurface g) (σ g)) (N g).toBordismB),
      Fin (n g G) → CobordismGraph (S := DecoratedSurface.empty)
      (S' := DecoratedSurface.ofExtended (C := C') (atomSurface g)) (N g).toBordismB)
    (hbook : HasBookSystems hV Z' σ N m ι n c G') :
    HasLeafIdentity hV Z' σ N n c G' := by
  refine hasLeafIdentity_of_systems hθ hr hfig hV hcomp σ N n c G' fun π l G W hW => ?_
  obtain ⟨X, j₁, j₂, hj, hX, w₀, w, P, a, s, hw₀, hs, ha, hsep, hinj, hΦ⟩ :=
    exists_placedClosing (A := fun b => atomSurface (π b)) (N := fun b => N (π b))
      (m := fun b => m (π b)) (ι := fun b => ι (π b)) (V := fun b => U (π b))
      (fun b => hmodel (π b))
      (fun b => (inferInstanceAs
        (Nonempty (SkeinStructure.GraphBasis.Model.surface (π b)).carrier)))
      (fun b => hN (π b)) W
  obtain ⟨ε, hbook, Φ, hΦo, hplaced⟩ :=
    ((hbook π l G X w₀ w P a s hw₀ hs ha hsep hinj).and_eventually hΦ).exists
  have hj' := isGluing_of_equiv_closed hj Φ hΦo rfl
  exact ⟨X, _, _, hj', hbook W _ _ hj' hplaced⟩

end FieldTheoryResults.Orbifold

end
