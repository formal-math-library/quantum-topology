/-
The torus theorem for toral pieces from their plane systems.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.TorusTheorem.Atoroidal
import Canon.Bridge.Proofs.TorusTheorem.Fibre.NormalCyclic
import Canon.Bridge.Proofs.TorusTheorem.NestedFamily
import Canon.Bridge.Proofs.TorusTheorem.Surface.Excluded
import Canon.Lemmas.TorusTheorem.Dichotomy

/-!
# The torus theorem from a plane system

In a geometrically atoroidal toral piece a free abelian subgroup of rank two that fixes no plane
over the boundary gives, by the algebraic core, either a normal cyclic subgroup fixing all planes,
and then a Seifert fibration, or a tree, and there is none. So a piece without Seifert fibration
is atoroidal.

## Main results

* `TorusTheorem.manifold3_isOrientableManifold`
* `TorusTheorem.isAtoroidal_of_isPlaneSystem`
-/

open Canon
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (IsToralPiece IsGeomAtoroidal)

namespace TorusTheorem

variable {X : Type} [TopologicalSpace X]

/-- A toral piece is an orientable 3-manifold in the differentiable sense. -/
theorem manifold3_isOrientableManifold (hX : IsToralPiece X) :
    Manifold3.IsOrientableManifold X := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have := hX.isOrientableManifold.1.t2Space
  have := hX.isOrientableManifold.1.secondCountable
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace
    (TopManifold.IsTopologicalManifold.ofOther hX.isIrreducible.1)
  let := cs
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  exact ⟨inferInstance, inferInstance, cs, this,
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold hX.isOrientableManifold⟩

/-- **The torus theorem for toral pieces, from the plane system.** In a toral piece without
Seifert fibration in which every inner torus is parallel to the boundary, every map of a torus
injective on fundamental groups is homotopic into the boundary. -/
theorem isAtoroidal_of_isPlaneSystem (hX : IsToralPiece X) (hg : IsGeomAtoroidal X)
    (hS : IsEmpty (Manifold3.SeifertFibration X)) (x₀ : X)
    (hP : IsPlaneSystem (FundamentalGroup X x₀) (Piece x₀ (manifoldBoundary 3 X))) :
    Manifold3.IsAtoroidal X := by
  refine isAtoroidal_of_forall_stabilizer hX x₀ fun A hA => ?_
  by_contra hfix
  push Not at hfix
  have hA' : ∀ w : Piece x₀ (manifoldBoundary 3 X),
      ¬ A ≤ MulAction.stabilizer (FundamentalGroup X x₀) w := fun w h => by
    obtain ⟨a, ha, hne⟩ := hfix w
    exact hne (h ha)
  obtain ⟨e⟩ := hA
  rcases exists_normal_or_nestedFamily hP e hA' with
    ⟨c, hc, hn, hw⟩ | ⟨F, hF, hne, hmove, hfree, hedge⟩
  · exact hS.false (nonempty_seifertFibration_of_normal hX (manifold3_isOrientableManifold hX) hg
      x₀ c hc hn hw).some
  obtain ⟨V, _, T, hT, hadj, hinv, hbd, hno, hE⟩ :=
    exists_tree_of_isNestedFamily hF hne hmove hfree
  refine false_of_tree hX hg x₀ hT hadj hinv (fun w => ?_) hno fun u v huv => ?_
  · obtain ⟨p, hp⟩ := hbd w
    exact ⟨p, fun g hgw => hp g hgw⟩
  · obtain ⟨E, hEF, hfixE⟩ := hE u v huv
    obtain ⟨c, hc, hcE⟩ := hedge E hEF
    exact ⟨c, hc, fun g hu hv => hcE g (hfixE g hu hv)⟩

end TorusTheorem
