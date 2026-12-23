/-
The metaboliser with vanishing invariants of a knot concordant to a solvable one.
-/
import Canon.Knot.Solvable.Proofs.CassonGordon.BoundingPairs
import Canon.Knot.Solvable.Proofs.CassonGordon.SliceMetabolizer
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeExistence
import Canon.Lemmas.TopologicalTheories.CG.PieceP.SliceBranched
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SliceFilling
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceHomology
import Canon.Lemmas.Knot.Longitude

/-!
# The metaboliser of a slice filling

A knot concordant to a knot with a solution of level three bounds a slice disc in a filling of the
sphere; the classes of a prime power branched cover which die in the cover of the filling form a
metaboliser, and the characters vanishing on it have the ordinary signature.

## Main results

* `FarTopology.CG.exists_metabolizer_signature_eq`.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Metric CategoryTheory AlgebraicTopology Set TopManifold Topology SingularHomology
open TopManifold.IsRhoInvariant TopManifold.SolidTorusGluing
open Knot.IsCassonGordonSignature (hermitianSignature)

noncomputable section

namespace FarTopology.CG

open Knot.CappedTube (Sphere₃)

/-- **The metaboliser of a slice filling.** -/
theorem exists_metabolizer_signature_eq (K J : Knot.Link (𝓡 3) Sphere₃ 1)
    (j k : Fin 1 × Circle → Sphere₃)
    (hj : ∀ i t, j (i, Circle.exp t) = J i t) (hk : ∀ i t, k (i, Circle.exp t) = K i t)
    (hjk : Knot.TopologicallyConcordant j k) (hJ : Knot.IsSolvable 3 J)
    (n : ℕ) (hn : IsPrimePow n)
    (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (o : Manifold.Orientation (𝓡 3) M) (p : M → Sphere₃)
    (hc : Knot.IsSmoothCyclicBranchedCover n K o p)
    (l : AddCommGroup.torsion (integralH1 M) →+ AddCommGroup.torsion (integralH1 M) →+
      AddCircle (1 : ℚ))
    (hl : Manifold3.IsLinkingPairing o l) (_ : ∀ x y, l x y = l y x)
    (_ : Function.Bijective l) :
    ∃ P, AddMonoidHom.IsMetabolizer l P ∧
      ∀ (m : ℕ), IsPrimePow m →
        ∀ χ : integralH1 M →+ ZMod m, (∀ x ∈ P, χ x.1 = 0) →
          ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
            [IsManifold (𝓡∂ 4) ∞ W] (oW : Manifold.Orientation (𝓡∂ 4) W) (r : ℕ)
            (z : singularChain W 4) (a : singularCochain W (ZMod m × ℤ) 1) (k : ℕ)
            (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (s : ℤ),
            Knot.IsCassonGordonBoundingPair K o p χ oW r z a →
            Knot.IsTwistedIntersectionMatrix oW a z A → Manifold.IsSignature 1 oW s →
            ∃ q : ℂ[T;T⁻¹], q ≠ 0 ∧ ∀ (L : ℕ) (ζ : Circle), 0 < L → ζ ^ L = 1 →
              Knot.CassonGordon.evalUnit (Circle.toUnits ζ) q ≠ 0 →
                hermitianSignature
                  (A.map (Knot.CassonGordon.evalUnit (Circle.toUnits ζ))) = s := by
  classical
  have hn0 : 0 < n := hn.pos
  have : NeZero n := ⟨hn0.ne'⟩
  have := hc.1.compactSpace
  have := hc.1.t2Space
  have : Finite (integralH1 M) := (hc.isRationalHomologySphere hn).2.2.2.2.2
  obtain ⟨TJ, WJ, _, iJ, Q, _, _, e, ι, D, hTJ, hsol, hQ, hQc, ⟨oQ⟩, he, heb, hD, hιc, hιo, hdisj,
    hQ1, hQ2⟩ := exists_sliceFilling hJ hj hjk
  have hkK : range k = K.carrier := range_eq_carrier_of_exp hk
  have hDK : IsSliceDisc D (e '' K.carrier) := hkK ▸ hD
  obtain ⟨T, hT, hoT, -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (subset_univ _)
  have := hQ.t2Space
  obtain ⟨eP, heP, hePb, hext, hnew⟩ := exists_traceBoundary (T := T) hQ he heb
  obtain ⟨hS, -, -⟩ := hasFlatChartAt_traceSphere (T := T) hQ he heb hD hk
  have hj' : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hP₀ : IsTopologicalManifold 4 (Glued (e ∘ T.circleTubeMap) handleTorus) :=
    isTopologicalManifold_glued hQ hj' ((range_comp_subset_range _ _).trans heb.subset)
      isTopologicalManifold_handle isEmbedding_handleTorus range_handleTorus_subset
  have := hP₀.t2Space
  have : CompactSpace Handle := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (Glued (e ∘ T.circleTubeMap) handleTorus) := inferInstance
  obtain ⟨oP⟩ := nonempty_orientation_trace (T := T) hQ he heb oQ hQ1
  obtain ⟨g₀, hg₀, hg₀0, -, hg₀T⟩ := exists_tubeFunction T hT hoT
  obtain ⟨U₀, -, hU₀⟩ := exists_surgeryPhase T hg₀.continuous hg₀0 hg₀T
  obtain ⟨dQ, hdQ⟩ := exists_bijective_degree_compl hQ he heb hD hQ1 ι hdisj hQ2.2
  obtain ⟨δ, aS, haS, -, hloop, -, Φc, hΦc, bc, ζc, -, hdisc, x₀, c₀, hc₀, hc₀1⟩ :=
    exists_traceDegree hQ he heb hDK hQ1 hext U₀ hU₀ hdQ.2
  have : PathConnectedSpace ↥Dᶜ := pathConnectedSpace_compl_disc hQ he heb hD
  have := pathConnectedSpace_compl_traceSphere (T := T) hQ he heb hDK
  have hmer := exists_traceLoop_value_one hQ he heb hDK haS hΦc bc ζc hdisc c₀ hc₀ (Or.inl hc₀1)
  obtain ⟨C⟩ := nonempty_degreeCover (n := n) (Knot.CassonGordon.convexModel_of_isLocalHomeomorph
    (convexModel_topologicalManifold hP₀)
    hS.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph) haS
  obtain ⟨E₀, _, π₀, τ₀, -, Φ, Jv, hE₀, hπ₀, hcard₀, -, -, -, -, -, hb₀, -, -, hΦ, hΦr, hΦp, hJv,
    hJvr, hJvp, -⟩ := exists_sliceBranched hQ he heb hDK hQ1 hmer C hc
  have : ConnectedSpace TJ.ZeroSurgerySpace := @PathConnectedSpace.connectedSpace _ _
    (Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace TJ)
  obtain ⟨hP, -⟩ := isMetabolizer_ker_branchedFilling hQ oQ he heb hDK hQ1 (show 2 ≤ 3 by norm_num)
    hsol ι hιo hdisj hQ2 hπ₀ hn hcard₀ hb₀ hc hΦ hΦr hl
  refine ⟨_, hP, fun m hm χ hχ W _ _ _ oW r z a kk A sW hpair hA hsW => ?_⟩
  exact exists_signature_eq_of_sliceFilling hT hoT hQ he heb hk hD hQ1 hsol ι hιo hdisj hQ2 heP
    hePb hext hnew oP hU₀ haS (fun iS hiS => (hloop iS hiS).2) hmer hn C hc Φ Jv
    hΦp hJv hJvr hJvp hm (fun _ hx => apply_eq_zero_of_torsion_ker Φ χ hχ hx) hpair hA hsW

end FarTopology.CG
