/-
Fields without zeros with homologous classes represent one Euler structure.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.EulerStructure.DifferenceClass.CapClass
import Canon.Lemmas.EulerStructure.DifferenceClass.LoopClass
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Criterion
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.Splitting
import Canon.Bridge.Proofs.Manifold.PoincareDualityClosed.Core
import Canon.Lemmas.EulerStructure.DifferenceClass.Proofs.LocalTurns
import Canon.Lemmas.EulerStructure.Homologous
import Canon.Lemmas.SeibergWitten.HalfClassFibre.Proofs.LiftingSplitting

/-!
# The class of a field in first homology

On a closed connected oriented three-manifold over three-space with a frame, the coordinates of a
field without zeros have a two-cochain and, with a fundamental cycle, a class in first homology.
Homologous fields have one class, and fields with one class are homologous: their cochains then
differ by a coboundary, so the turns of their lifts to spinors over small balls fit together to a
continuous family of rotations which turns the one field into a positive multiple of the other.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.1.

## Main definitions

* `SpinorCocycle.fieldMap`: the coordinates of a field.

## Main results

* `SpinorCocycle.capChain_sub_mem_of_homologous`: homologous fields.
* `SpinorCocycle.mk_eq_mk_of_capChain_sub_mem`: fields with one class.
-/

open scoped Manifold ContDiff Topology Simplicial
open Set PoleDegree EulerVect Manifold AlgebraicTopology SingularSimplex FloerAnalysis.SpinClass

noncomputable section

namespace SpinorCocycle

variable {N : Type} [TopologicalSpace N]

variable [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The coordinates of a continuous field in the frame. -/
def fieldMap (u : ∀ x : N, TangentSpace (𝓡 3) x)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u) : C(N, ℝ × ℂ) :=
  ⟨fun x => frameCoord he x (u x), continuous_frameCoord he hu.1⟩

omit [T2Space N] [CompactSpace N] in
/-- The coordinates depend continuously on the tangent vector. -/
theorem continuous_frameCoord_totalSpace :
    Continuous fun p : TangentBundle (𝓡 3) N => frameCoord he p.1 p.2 := by
  have hc := continuous_pi_iff.1 (continuous_frame_coeff_totalSpace he)
  exact (hc 0).prodMk (Complex.equivRealProdCLM.symm.continuous.comp ((hc 1).prodMk (hc 2)))

variable {u u' : ∀ x : N, TangentSpace (𝓡 3) x}
  (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
  (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')

omit [T2Space N] [CompactSpace N] in
/-- The coordinates of a field without zeros have no zeros. -/
theorem fieldMap_ne_zero (x : N) : fieldMap he u hu x ≠ 0 := frameCoord_ne_zero he (hu.2.1 x)

omit [T2Space N] [CompactSpace N] in
/-- The cochain of a field is a cocycle. -/
theorem singularCoboundary_cochain_fieldMap :
    singularCoboundary ℤ N ℤ 2 (cochain (fieldMap he u hu)) = 0 :=
  singularCoboundary_cochain_eq_zero _ (fieldMap_ne_zero he hu)

/-- **Homologous fields have one class.** -/
theorem capChain_sub_mem_of_homologous [ConnectedSpace N]
    (h : SmoothEulerStructure.Homologous (𝓡 3) u u') {μ : singularChain N 3}
    (hμ : singularChainBoundary N 3 μ = 0) :
    capChain 1 2 3 (cochain (fieldMap he u hu)) μ -
      capChain 1 2 3 (cochain (fieldMap he u' hu')) μ ∈
        LinearMap.range (singularChainBoundary N 2) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty N)
  obtain ⟨F, hFc, hF0, hFend⟩ := h x
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← Set.compl_eq_univ_sdiff] at hFc hF0 hFend
  obtain ⟨ψ, hψ, hxψ, -⟩ := exists_ballChart (Filter.univ_mem (f := 𝓝 x))
  refine capChain_sub_mem_of_homotopy_off_point (ψ.isOpenEmbedding hψ)
    (by rwa [← image_univ, ← hψ, ψ.image_source_eq_target]) (fieldMap_ne_zero he hu)
    (fieldMap_ne_zero he hu') (F := fun p => frameCoord he p.2 (F p.1 p.2)) ?_
    (fun p hp => frameCoord_ne_zero he (hF0 p.1 hp.1 p.2 hp.2).1) (fun y hy => ?_)
    (fun y hy => ?_) hμ
  · exact (continuous_frameCoord_totalSpace he).comp_continuousOn
      (f := fun p : ℝ × N => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) N)) hFc
  · exact congrArg (frameCoord he y) (hFend y hy).1
  · exact congrArg (frameCoord he y) (hFend y hy).2

include he in
/-- **Fields with one class are homologous.** -/
theorem mk_eq_mk_of_capChain_sub_mem [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N}
    {μ : singularChain N 3} (hμ : IsFundamentalCycle o μ)
    (h : capChain 1 2 3 (cochain (fieldMap he u hu)) μ -
      capChain 1 2 3 (cochain (fieldMap he u' hu')) μ ∈
        LinearMap.range (singularChainBoundary N 2)) :
    SmoothEulerStructure.mk u hu = SmoothEulerStructure.mk u' hu' := by
  set G := fieldMap he u hu
  set G' := fieldMap he u' hu'
  -- the cochains differ by a coboundary
  have hα : cochain G - cochain G' ∈ singularCocyclesB ℤ N ℤ 2 := mem_singularCocycles_iff.2 <| by
    rw [map_sub, singularCoboundary_cochain_fieldMap, singularCoboundary_cochain_fieldMap, sub_self]
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    (hμ.mem_singularCoboundaries_of_capChain_eq_boundary (p := 1) (q := 0) rfl hα
      (by
        obtain ⟨a, ha⟩ := h
        exact ⟨a, by rw [ha, capChain_sub_left]⟩))
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) N
  have hG : ∀ x, G x ≠ 0 := fieldMap_ne_zero he hu
  have hG' : ∀ x, G' x ≠ 0 := fieldMap_ne_zero he hu'
  obtain ⟨R, hR, hpq⟩ := exists_relativePair (exists_localTurn hG hG' hη)
  have hne : ∀ {p : ℂ × ℂ}, Complex.normSq p.1 + Complex.normSq p.2 = 1 → p ≠ 0 := fun h h0 => by
    simp [h0] at h
  have ha : Continuous fun x => len (G x) / len (G' x) :=
    (continuous_len.comp G.continuous).div (continuous_len.comp G'.continuous)
      fun x => (len_pos (hG' x)).ne'
  have hpos : ∀ x, 0 < len (G x) / len (G' x) := fun x => div_pos (len_pos (hG x)) (len_pos (hG' x))
  -- the family of pairs turns the one field into a positive multiple of the other
  refine Quotient.sound ((homologous_frameRotation he hu (hu'.smul_pos ha hpos) hR (fun x => ?_)
    fun x => ?_).trans (SmoothEulerStructure.Homologous.smul_pos hu' ha hpos))
  · obtain ⟨p, q, hp, hq, p1, q1, h⟩ := hpq x
    exact h ▸ relativePair_ne_zero (hG x) (hG' x) hp (hne p1) hq (hne q1)
  · obtain ⟨p, q, hp, hq, p1, q1, h⟩ := hpq x
    have e := spinorRotation_relativePair (hG x) (hG' x) hp (hne p1) hq
    rw [p1, q1, mul_one, mul_one, ← h] at e
    rw [show frameCoord he x (u x) = G x from rfl, e]
    conv_lhs => rw [← frameVector_frameCoord he x (u' x)]
    show _ • frameVector _ x (G' x) = _
    simp only [frameVector, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.smul_re, Complex.smul_im, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_add, smul_smul]

end SpinorCocycle
