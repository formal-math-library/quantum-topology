/-
The basis of graph-like elements of a lollipop tree, from a standard model of the tree.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.BasisAssembly
import Canon.Bridge.Proofs.GilmerMasbaum.HandlebodyModel.Transfer
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.CurveClass
import Canon.Bridge.Proofs.GilmerMasbaum.TreeLattice
import Canon.Lemmas.Skein.StripGraph.StateClass

/-!
# Graph-like elements of a lollipop tree in the lattice

The coloured graphs of a lollipop tree have exactly one skein each, hence the graph-like element
of a small colouring exists and is unique.  A diffeomorphism of the disc with holes onto the planar
region that carries each loop to the loop round a hole and each halved colouring to the vector of
its coloured tree is a standard model of the tree.  With a standard model the vectors of the
graph-like elements are a basis of the lattice of the boundary of any handlebody on the disc with
holes.

## Main definitions

* `WRT.HasStandardModel`: a lollipop tree has a standard model.

## Main results

* `WRT.existsUnique_isGraphLikeElement_of_isLollipopTree`;
* `WRT.exists_lollipopBasis_of_standardModel`.
-/

noncomputable section

open scoped Manifold ContDiff
open Set Module BordismB

namespace WRT

open PointStateSpace
open Canon (bhmvStateSpace)
open Canon.BHMVPlanar (loopVector treeVector treeGraphVector vLattice planarRegion transferVector
  TreeColouring)

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {g nV nE : ℕ}
  {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE}

/-- The lollipop tree has a **standard model** at `A` and `p = 2 m + 1`: an orientation preserving
diffeomorphism `ψ` onto the planar region, an order `π` of the loops and a bracketing `τ` of the
leaves such that the small colourings are the coloured trees of `τ`, the skein of the loop
`π t` becomes the loop round the hole `t` and that of a halved colouring its tree vector. -/
def HasStandardModel (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (o : Manifold.Orientation (𝓡 2) F) (A : ℂˣ) (m : ℕ) (δ : ℂ) (hδ0 : δ ≠ 0) : Prop :=
  ∃ (ψ : F ≃ₘ^∞⟮𝓡 2, 𝓘(ℝ, ℝ × ℝ)⟯ planarRegion g)
    (hψ : Canon.IsOrientationPreserving o.toOther
      (Canon.Skein.Torus.planeManifoldOrientation.restrict (planarRegion g)) ψ)
    (τ : Canon.Bracketing) (π : Fin g ≃ Fin g)
    (E : lollipopColourings G loop (2 * m + 1) ≃ TreeColouring τ m g),
    τ.size = g ∧
    (∀ σ : lollipopColourings G loop (2 * m + 1),
      (∀ t : Fin g, ((E σ).1.1 t : ℕ) = σ.1 (loop (π t))) ∧
        ∀ t : Fin g, (E σ).1.2.leafColour t = stickColour G loop σ.1 (π t)) ∧
    (∀ i z, G.IsColouredSkein o A (Pi.single (loop i) 1) z →
      transferVector ψ o hψ A z = loopVector A hδ0 (π.symm i)) ∧
    ∀ (σ : lollipopColourings G loop (2 * m + 1)) (y : Skein.SkeinAlgebra o ℂ A),
      G.IsColouredSkein o A (halfStickColouring G loop σ.1) y →
        transferVector ψ o hψ A y = treeVector A hδ0 (E σ).halfLoops (E σ).1.2

/-- **Existence and uniqueness of graph-like elements.**  Every small colouring of a lollipop tree
has exactly one graph-like element. -/
theorem existsUnique_isGraphLikeElement_of_isLollipopTree (o : Manifold.Orientation (𝓡 2) F)
    (A : ℂˣ) {p : ℕ} (hG : IsClosedLollipopTree G loop) {σ : Fin nE → ℕ}
    (hσ : σ ∈ lollipopColourings G loop p) : ∃! x, IsGraphLikeElement G loop o A σ x :=
  existsUnique_isGraphLikeElement hG.2.2 o A
    (fun colour h => (homotopyInvariant o ℂ A).existsUnique_isColouredSkein G colour
      (fun v => (h v).1) fun v => (h v).2)
    ⟨hG.1, hG.2.1, hG.2.2.isLollipopShape⟩ hσ

/-- **The lollipop basis, from a standard model.**  The graph-like elements of a tree with a
standard model give a basis of the lattice of the boundary. -/
theorem exists_lollipopBasis_of_standardModel {m : ℕ} [Fact (2 * m + 1).Prime] (hm : 2 ≤ m)
    {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * m + 1))) {δ : ℂ}
    (hδ : δ = -((A : ℂ) ^ 2 + (↑A⁻¹ : ℂ) ^ 2)) (hδ0 : δ ≠ 0)
    (hG : IsClosedLollipopTree G loop) (hmodel : HasStandardModel G loop o A m δ hδ0)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (ι : F × ℝ → H.toBordismB.carrier)
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι)
    (hι' : Function.Injective ι)
    (hιo : (Skein.thickenedOrientation o).Preserves H.toBordismB.orientation ι)
    (hιr : range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ) :
    (∀ σ ∈ lollipopColourings G loop (2 * m + 1),
        ∃! x, IsGraphLikeElement G loop o A σ x) ∧
      ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
          PointStateSpace (2 * m + 1) A (BandedPoints.empty S), IsSkeinVectorMap H Φ ∧
        ∀ x : lollipopColourings G loop (2 * m + 1) →
            Skein.SkeinModule (Skein.thickenedOrientation o) ℂ A,
          (∀ σ : lollipopColourings G loop (2 * m + 1),
            IsGraphLikeElement G loop o A σ (x σ)) →
          ∃ b : Basis (lollipopColourings G loop (2 * m + 1)) (integralRing (2 * m + 1) A)
              (lattice (2 * m + 1) A (BandedPoints.empty S)),
            ∀ σ : lollipopColourings G loop (2 * m + 1),
              (b σ : PointStateSpace (2 * m + 1) A (BandedPoints.empty S)) =
                Φ (Skein.SkeinModule.map (Skein.thickenedOrientation o)
                  H.toBordismB.orientation ℂ A ι (x σ)) := by
  obtain ⟨ψ, hψ, τ, π, e, hτ, he, hloop, hhalf⟩ := hmodel
  obtain ⟨b, hb, hspan⟩ :=
    Canon.BHMVPlanar.exists_treeBasis_vLattice (by omega) hA hδ hδ0 τ hτ
  obtain ⟨Φ, Θ, hΦ, hΦΘ, hΘ, -⟩ :=
    exists_handlebodyTransfer (by omega) hA H hH hι hι' hιo hιr ψ hψ
  refine ⟨fun σ hσ => existsUnique_isGraphLikeElement_of_isLollipopTree o A hG hσ, Φ, hΦ,
    fun x hx => ?_⟩
  obtain ⟨B, hB⟩ := exists_basis_lattice_of_model (hδ.trans (by ring)) hδ0 π e he Θ hΘ
    (transferVector ψ o hψ A) (Canon.BHMVPlanar.transferVector_mul ψ o hψ A) hloop hhalf b hb
    hspan x hx
  exact ⟨B, fun σ => (hB σ).trans (hΦΘ _).symm⟩

end WRT

end
