/-
The metabolizer of the branched cover of a filling along a slice disc.
-/
import Canon.Knot.Solvable.Proofs.CassonGordon.KernelMetabolizer
import Canon.Lemmas.CassonGordon.RationalSphere.PrimePower
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Proofs.FillingClass
import Canon.Lemmas.TopologicalTheories.CG.Assembly.FillingRank
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.BranchedFilling
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.CompletionOriented
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Cycle
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# The kernel of the branched filling is a metabolizer

Let the sphere bound an oriented manifold with the second homology of a solution off a slice disc
of the knot.  The branched cover of prime power degree along the disc has finite first homology,
and the classes of the branched cover of the knot that die in it form a metabolizer of the
linking pairing.

## Main results

* `FarTopology.CG.isMetabolizer_ker_branchedFilling`.
-/

open scoped Manifold ContDiff
open Metric Set Topology CategoryTheory AlgebraicTopology TopManifold CassonGordon
open SingularHomology (integralH1)
open Knot (IsSmoothCyclicBranchedCover)

noncomputable section

namespace FarTopology.CG

/-- **The metabolizer of the branched filling.** -/
theorem isMetabolizer_ker_branchedFilling {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
    {D : Set Q} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {e : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Q)} (hQ : IsTopologicalManifold 4 Q)
    (μQ : TopManifold.Orientation 4 Q) (he : IsEmbedding e) (heb : range e = boundary 4 Q)
    (hD : IsSliceDisc D (e '' K.carrier)) (h1 : Subsingleton (integralH1 Q))
    {N W : Type} [TopologicalSpace N] [ConnectedSpace N] [CompactSpace N] [TopologicalSpace W]
    {m : ℕ} (hm : 2 ≤ m) {i : C(N, W)} (hi : IsSolution m i) (ι : C(W, Q))
    (hι : IsOpenEmbedding fun x : ↥(boundary 4 W)ᶜ => ι x) (hdisj : Disjoint (range ι) D)
    (hH : Function.Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom ι)))
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {π : E → ↥Dᶜ} {τ : E ≃ₜ E}
    (hπ : IsCoveringMap π) {n : ℕ} (hn : IsPrimePow n) (hcard : ∀ y, Nat.card (π ⁻¹' {y}) = n)
    (hb : IsTotallyBranched π τ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc : IsSmoothCyclicBranchedCover n K o p) {Φ : C(M, Completion π)} (hΦ : IsEmbedding Φ)
    (hΦr : range Φ = boundary 4 (Completion π))
    {l : AddCommGroup.torsion (integralH1 M) →+
      AddCommGroup.torsion (integralH1 M) →+ AddCircle (1 : ℚ)}
    (hl : Manifold3.IsLinkingPairing o l) :
    AddMonoidHom.IsMetabolizer l (AddMonoidHom.ker
      ((integralH1.map Φ).toAddMonoidHom.comp
        (AddCommGroup.torsion (integralH1 M)).subtype)) ∧
      Finite (integralH1 (Completion π)) := by
  have : NeZero n := ⟨hn.ne_zero⟩
  have := hc.1.compactSpace
  have := hc.1.t2Space
  have := hc.connectedSpace
  have : Finite (integralH1 M) := (hc.isRationalHomologySphere hn).2.2.2.2.2
  have := hQ.t2Space
  have hn0 : 0 < n := hn.pos
  have hV := hb.isTopologicalManifold hπ hn0 hcard hQ hD.isProperSubmanifold
  have := hV.t2Space
  have := compactSpace_completion hD.isProperSubmanifold.2.1 hπ fun y =>
    (Nat.card_pos_iff.1 ((hcard y).symm ▸ hn0)).2
  have : ConnectedSpace (Completion π) :=
    { toPreconnectedSpace := hb.denseRange_ofCover.preconnectedSpace
        (Completion.isOpenEmbedding_ofCover hπ.continuous).continuous
      toNonempty := ⟨Completion.ofCover (Classical.arbitrary E)⟩ }
  have := hV.locallyPathConnectedSpace
  have : PathConnectedSpace (Completion π) := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨hfin, κ, hκ, hκ', z, ζ, hζ, hζΦ, hdet, hspan⟩ :=
    finite_and_exists_unimodular_filling hQ he heb hD h1 hm hi ι hι hdisj hH hb hπ hn hcard Φ
      hΦr.subset
  obtain ⟨μV⟩ := hb.nonempty_orientation hπ hn0 hcard hQ hD.isProperSubmanifold μQ
  obtain ⟨zM, hzM⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace (n := 3) o (by simp)
  obtain ⟨zV, bV, hzV, hbV, hbd⟩ := Rho.exists_boundingCycle hV μV hΦ hΦr hzM
  refine ⟨?_, hfin⟩
  exact isMetabolizer_ker_of_relativeDual o hl hV.toOther hΦ (hΦr.trans hV.boundary_eq_other)
    (isLocalGenerator_of_isRelativeFundamentalCycle hV hzV hbV) hzM
    (by rw [map_sub, hbd, add_sub_cancel_right])
    fun η hη => exists_relative_eval_eq z ζ hζ hζΦ hdet hspan η hη

end FarTopology.CG
