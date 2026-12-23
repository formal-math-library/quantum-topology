/-
The comparison for the collapsed models of surfaces with boundary edges.
-/
import Canon.Bridge.Proofs.MullerSkein.Collapse.Gaps
import Canon.Bridge.Proofs.MullerSkein.Comparison
import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Closed
import Canon.Bridge.Proofs.MullerSkein.Exchange
import Canon.Bridge.Proofs.MullerSkein.Surjective
import Canon.Lemmas.Skein.IntervalCollapse.Algebra

/-!
# The comparison for the collapsed models of surfaces with boundary edges

When boundary edges collapse to the marked points of a triangulated marked surface, the skein
algebra of the points maps onto that of the edges, and the composite with the class of a link by
its lifts is an isomorphism: the edges of the triangulation are not killed at the larger end
locus, as they survive in the quantum trace of the surface with a gap in each edge of the boundary.

## Main results

* `Canon.IdealTriangulation.exists_bijective_comp_algHom_liftValue`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff LaurentPolynomial

namespace Canon.IdealTriangulation

open _root_.Canon.MarkedSurface

/-- The composite of the class of a link by its lifts with the homomorphism onto the skein algebra
of the collapsed boundary edges is an isomorphism. -/
theorem exists_bijective_comp_algHom_liftValue {M : MarkedSurface} (hM : M.BoundaryMarked)
    (TT : IdealTriangulation M) {V : TopologicalSpace.Opens M.carrier}
    {A₀ : Set (Set M.carrier)} {Φc : ℝ → M.carrier → M.carrier}
    (MS : _root_.Skein.BoundaryEdgeSurface M.carrier A₀)
    (hV : (V : Set M.carrier)ᶜ = ⋃₀ A₀)
    (hc : _root_.Skein.IsIntervalCollapse (_root_.Manifold.Orientation.ofOther M.orientation)
      (V : Set M.carrier)ᶜ (M.marked : Set M.carrier) Φc)
    {R : Type*} [CommRing R] (v : Rˣ)
    (Ψ : _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther M.orientation)
        (M.marked : Set M.carrier) R (v ^ 2) →ₐ[R]
      _root_.Skein.MullerSkein (_root_.Manifold.Orientation.ofOther M.orientation)
        (V : Set M.carrier)ᶜ R (v ^ 2))
    (hΨ : ∀ (W₀ : _root_.Skein.MarkedTangle (𝓡∂ 2) (M.marked : Set M.carrier))
      (W : _root_.Skein.MarkedTangle (𝓡∂ 2) (V : Set M.carrier)ᶜ), W.1.1 = W₀.1.1 →
      Ψ (_root_.Skein.MullerSkein.mk _ _ R (v ^ 2) W₀) =
        _root_.Skein.MullerSkein.mk _ _ R (v ^ 2) W) :
    ∃ ψ : MullerAlgebra M R v →ₐ[R] _root_.Skein.MullerSkein
        (_root_.Manifold.Orientation.ofOther M.orientation) (M.marked : Set M.carrier) R (v ^ 2),
      Function.Bijective (Ψ.comp ψ) ∧ ∀ L, ψ (MullerAlgebra.mk R v L) =
        liftValue hM (_root_.Manifold.Orientation.ofOther M.orientation) v L := by
  obtain ⟨F₀, hF₀s, hF₀⟩ := hc.exists_algHom_surjective ℤ[T;T⁻¹] (halfVariable ^ 2)
  have hcov : ∀ x ∈ (V : Set M.carrier)ᶜ,
      ∃ p ∈ M.marked, p ∈ connectedComponentIn (V : Set M.carrier)ᶜ x :=
    fun x hx => ⟨Φc 1 x, hc.map_one_mem x hx, hc.mapsTo_component 1 x hx⟩
  have hgap : ∀ e, (TT.edge e).IsBoundary →
      ∃ t ∈ Ioo (0 : ℝ) 1, (TT.edge e).toFun t ∉ (V : Set M.carrier)ᶜ := fun e _ => by
    rw [hV]
    exact IdealArc.exists_notMem_sUnion MS (hV ▸ hc.subset) (hV ▸ hc.eq_of_mem_component) _
  obtain ⟨D, _, _, _, _, hD, θ, hθ⟩ := TT.exists_algHom_apply_liftValue_ne_zero_closed hM
    hc.subset_boundary V.isOpen.isClosed_compl hc.subset hc.eq_of_mem_component hcov hgap
    F₀ hF₀
  obtain ⟨ψ', hbij, hψ'⟩ := exists_bijective_algHom_map TT (hasLiftExchange hM _)
    (exists_mk_eq_smul_liftClass hM _ _) (hasLiftExchange hM v) hD hc.subset
    hc.eq_of_mem_component F₀ hF₀s hF₀ Ψ hΨ θ hθ
  obtain ⟨ψ, hψ⟩ := (hasLiftExchange hM v).exists_liftHom
  refine ⟨ψ, ?_, hψ⟩
  convert hbij using 2
  refine RingQuot.ringQuot_ext' R _ _ (FreeAlgebra.hom_ext (funext fun L => ?_))
  exact (congrArg Ψ (hψ L)).trans (hψ' L).symm

end Canon.IdealTriangulation

end
