import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.GapPoints
import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Trace
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Shift.IntervalMain
import Canon.Lemmas.Skein.MullerEmpty

/-!
# The edges survive, for a closed end locus

Let a closed end locus around the marked points hold one marked point in each of its components
and contain no boundary edge.  The surface with gaps outside it meets the conditions on the open
subset, so the edges of a triangulation keep nonzero values in a ring without zero divisors.

## Main results

* `Canon.IdealTriangulation.exists_algHom_apply_liftValue_ne_zero_closed`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

universe u

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface
open _root_.Skein (MullerSkein StatedTangle StatedSurfaceTangle StatedSkein)

variable {S : MarkedSurface}

/-- **The edges survive, for a closed end locus.**  For a closed end locus `P` with one marked
point in each component and off some inner point of each boundary edge there is a homomorphism
from its skein algebra to a ring without zero divisors which does not kill the edges. -/
theorem exists_algHom_apply_liftValue_ne_zero_closed (T : IdealTriangulation S)
    (hS : S.BoundaryMarked) {P : Set S.carrier} (hPb : P ⊆ S.boundary) (hPc : IsClosed P)
    (hsub : (S.marked : Set S.carrier) ⊆ P)
    (hsep : ∀ p ∈ S.marked, ∀ q ∈ S.marked, q ∈ connectedComponentIn P p → q = p)
    (hcov : ∀ x ∈ P, ∃ p ∈ S.marked, p ∈ connectedComponentIn P x)
    (hgap : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ P)
    {k : Type u} [CommRing k] [IsDomain k] {v : kˣ}
    (F₀ : MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation)
        (S.marked : Set S.carrier) k (v ^ 2) →ₐ[k]
      MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation) P k (v ^ 2))
    (hF₀ : ∀ (U₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (S.marked : Set S.carrier))
      (U : _root_.Skein.MarkedTangle (𝓡∂ 2) P), U.1.1 = U₀.1.1 →
      F₀ (MullerSkein.mk _ _ k (v ^ 2) U₀) = MullerSkein.mk _ _ k (v ^ 2) U) :
    ∃ (D : Type u) (_ : Ring D) (_ : NoZeroDivisors D) (_ : Nontrivial D) (_ : Algebra k D),
      Function.Injective (algebraMap k D) ∧
      ∃ θ : MullerSkein (_root_.Manifold.Orientation.ofOther S.orientation) P k (v ^ 2) →ₐ[k] D,
        ∀ i L, T.IsEdgeLink i L → θ (F₀
          (liftValue hS (_root_.Manifold.Orientation.ofOther S.orientation) v L)) ≠ 0 := by
  classical
  obtain h | h := S.marked.eq_empty_or_nonempty
  · have : IsEmpty S.carrier := ⟨fun x => by
      obtain ⟨p, hp, -⟩ := T.exists_marked_mem_connectedComponent x
      simp [h] at hp⟩
    obtain ⟨θ, -⟩ := MullerSkein.exists_algHom_bijective_of_isEmpty
      (_root_.Manifold.Orientation.ofOther S.orientation) P k (v ^ 2)
    exact ⟨k, inferInstance, inferInstance, inferInstance, inferInstance, fun _ _ e => e,
      θ, fun i => isEmptyElim ((T.edge i).toFun 0)⟩
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : SecondCountableTopology S.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) S.carrier
  obtain ⟨V, B, hV, hPV, hcompP, -, htail, hgapV, hnc, hVb, F, E, lam, hlam⟩ :=
    T.exists_gapSurface h (_root_.Manifold.Orientation.ofOther S.orientation) hPc hPb hsub hcov hgap
  exact exists_algHom_apply_liftValue_ne_zero (T := T) (B := B) hS hV hsub hsep hPb hPV hcompP
    (fun p y hy => htail p y ⟨hy.1, hy.2.trans (by norm_num)⟩) hgapV hnc _ hVb lam hlam
    (MullerSkein.mk_plusLift_eq_zero_of_isContractibleArcUnion_of_isPuncturedBordered _ hV hPV hPb
      hcompP hVb k v)
    (hasLiftExchange hS v) F₀ hF₀

end Canon.IdealTriangulation

end
