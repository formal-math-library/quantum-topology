/-
The graph-like basis of a surface with coloured points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PlanarProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.BallPoints
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ForkBasis
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.OnePoint
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.UnitrivalentTree
import Canon.FurtherTheorems.GraphLikeBasis.Statements

/-!
# The graph-like basis of a surface with coloured points

The number of the coloured points is reduced to one, or to three on a sphere, by fusing two
neighbouring points of a fork of the tree.  With one point a handle is added beyond it, which gives
a surface without points.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_graphLikeBasis_proved`
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace

namespace FurtherTheorems.GraphLikeBasis

/-- **The graph-like basis of a surface with coloured points.**

Route: by induction on the number of the points, from surfaces without points, instead of the
source's dual basis, lollipop lemma for coloured points and count of indices.  Without points the
basis is that of the skein lattice of the handlebody (`exists_basis_of_count_eq_zero`, from
`WRT.exists_lollipopBasis_proved`), and the lattice of the sphere is spanned by the ball
(`exists_basis_sphere_of_count_eq_zero`).  Two points at a fork are fused by an integral form of the
fusion rule (`exists_fusion`), which replaces the 3-ball lemma: the lattice is the direct sum over
the colours of the third edge (`exists_basis_of_fork`).  Balls with two or three points have a
lattice of rank at most one (`exists_basis_ball`).  With one point the vectors of all its colours
are read off the basis of the surface with one more handle beyond the point
(`exists_basis_of_count_eq_one`). -/
theorem exists_graphLikeBasis_proved (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsLollipopTree G loop ∨ g = 0 ∧ IsUnitrivalentGraph G g)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsPlanarProduct g G o point P H κ) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsGraphLikeVector G loop o point H κ σ v ↔ v = b σ := by
  replace hκ := hκ.isPlanarHandlebody
  simp only [isGraphLikeVector_iff, and_iff_right hG, and_iff_right hκ, Subtype.coe_prop, true_and]
  rw [← isGraphLikeTree_iff] at hG
  replace hκ := hκ.isFlatPresentation
  obtain ⟨n, hn⟩ : ∃ n, P.count = n := ⟨_, rfl⟩
  induction n generalizing nV nE G loop P H κ point with
  | zero =>
    rcases g.eq_zero_or_pos with rfl | hg
    · exact exists_basis_sphere_of_count_eq_zero hp hp₅ hA hG hH hκ hn
    · exact exists_basis_of_count_eq_zero p hp hp₅ A hA g hg F o G loop hG S E P H hH κ point hκ hn
  | succ n ih =>
    by_cases h : 2 ≤ P.count ∧ (g = 0 → 4 ≤ P.count)
    · exact exists_basis_of_fork hp hp₅ hA hG hP hs hκ h.1 h.2
        fun G' loop' P' H' κ' point' hG' hn' hP' hs' hH' hκ' =>
          ih G' loop' hG' P' hP' hs' H' (hH'.map2 Homeomorph.trans hH) κ' point' hκ' (by omega)
    rcases g.eq_zero_or_pos with rfl | hg
    · have := hκ.count_ne_one hG
      exact exists_basis_ball p hp hp₅ A hA F o G loop hG S E P hP hs H hH κ point hκ (by omega)
        (by omega)
    · exact exists_basis_of_count_eq_one p hp hp₅ A hA g F o G loop hG S E P hP hs H hH κ point hκ
        (by omega)

end FurtherTheorems.GraphLikeBasis
