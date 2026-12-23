/-
The Chern–Simons values of flat connections in the two parts of the library.
-/
import Canon.Bridge.Proofs.Gauge.Connection
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Gauge.ChernSimonsValues
import Canon.Gauge.ChernSimons.Witnesses.Unitary
import Canon.Lemmas.Gauge.Sl2Span
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.PartitionParametrization
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Existence

/-!
# The Chern–Simons functional in the two parts of the library

`Gauge.chernSimons` integrates the Chern–Simons form through a chart partition, the other part of the library
sums the densities over positively oriented parametrisations.  Both give one number, also across
an orientation preserving diffeomorphism, so the sets of values on flat `SU(n)`-connections
modulo the integers agree.

## Main results

* `Gauge.chernSimons_eq_of_other`: the two functionals agree.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator Topology
open MeasureTheory Set Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [T2Space M] [CompactSpace M] in
/-- A positive parametrisation of the copy, read on `M`, sends the coordinate vectors to a frame
of sign one. -/
theorem frameSign_of_parametrisation {o : Manifold.Orientation (𝓡 3) M}
    {oN : Canon.ManifoldOrientation (𝓡 3) N} (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hΨ : o.Preserves (Manifold.Orientation.ofOther oN) Ψ)
    {U : Set (Fin 3 → ℝ)} {g : (Fin 3 → ℝ) → N} (hg : Canon.IsPositiveParametrisation oN U g)
    {t : Fin 3 → ℝ} (ht : t ∈ U) (h : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3))) :
    Manifold.frameSign (o.toFun (Ψ.symm (g t))) (fun k =>
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (Ψ.symm ∘ g) t
        (Canon.coordinateVector (Fin.cast h.symm k))) = 1 := by
  obtain ⟨hfin, hpos⟩ := hg.isPositiveFrame t ht
  have hP := (Manifold.Orientation.preservesAt_iff_other
    (Manifold.Orientation.ofOther oN) o Ψ.symm (g t)).1 (hΨ.diffeomorph_symm (g t))
  obtain ⟨hdim, hiff⟩ := hP
  have hframe := (hiff _).1 hpos
  have hcomp := mfderiv_comp t (Ψ.symm.mdifferentiable (by simp) (g t))
    ((hg.contMDiffAt ht).mdifferentiableAt (by simp))
  set v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))) → EuclideanSpace ℝ (Fin 3) := fun k =>
    mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (Ψ.symm ∘ g) t (Canon.coordinateVector (Fin.cast h.symm k))
    with hv
  have hv' : Canon.IsPositiveFrame (o.toFun (Ψ.symm (g t)) :
      _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))) v := by
    refine Eq.mpr (congrArg _ (funext fun k => ?_)) hframe
    exact DFunLike.congr_fun hcomp _
  have hli : LinearIndependent ℝ v := by
    obtain ⟨f, hf, -, hp⟩ := hv'
    by_contra hdep
    exact hp.ne' (f.map_linearDependent _ hdep)
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := ⟨Fin.cast h 0⟩
  let b := basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  have hb : ⇑b = v := coe_basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)
  rw [← hb] at hv'
  exact hb ▸ Manifold.frameSign_basis_of_eq ((Canon.isPositiveFrame_basis_iff _ b).1 hv').symm

/-- **The two functionals agree**: if the connection `B` on `M` is the form `A` on the copy
carried by an orientation preserving diffeomorphism, the functional of `B` is the invariant
of `A`. -/
theorem chernSimons_eq_of_other {o : Manifold.Orientation (𝓡 3) M}
    {oN : Canon.ManifoldOrientation (𝓡 3) N} (Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hΨ : o.Preserves (Manifold.Orientation.ofOther oN) Ψ)
    {B : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin n) ℂ)}
    {A : Canon.MatrixOneForm (𝓡 3) N n}
    (hAB : ∀ x v, B x ![v] = A (Ψ x) (mfderiv (𝓡 3) (𝓡 3) Ψ x v))
    {s : ℝ} (hs : Canon.IsChernSimonsInvariant oN A s) :
    chernSimons o B = (s : ℂ) := by
  obtain ⟨-, -, m, U, g, ρ, hU, hρ, hρ1, rfl⟩ := hs
  rw [chernSimons_eq_ofReal_of_le_unitaryGroup Matrix.specialUnitaryGroup_le_unitaryGroup]
  simp only [Canon.chernSimonsIntegral, ← Finset.mul_sum]
  congr 2
  have h3 : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := finrank_euclideanSpace_fin.symm
  set α := B.csForm (2 / 3)
  let b₀ : OrthonormalBasis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)) := (EuclideanSpace.basisFun (Fin 3) ℝ).reindex (finCongr h3)
  set b := b₀.toBasis with hb
  have hvol : b.addHaar = volume := b₀.addHaar_eq_volume
  have hα : Manifold.ContinuousInCharts (𝓡 3) α := (isSmoothForm_csForm _ B).continuousInCharts
  have hsupp : IsCompact (closure {x | α x ≠ 0}) := isClosed_closure.isCompact
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let h : Fin m → EuclideanSpace ℝ (Fin 3) → M := fun j z => Ψ.symm (g j (L z))
  have hg : ∀ j, ∀ z ∈ L ⁻¹' U j,
      MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (h j) z := fun j z hz =>
    ((Ψ.symm.contMDiff.contMDiffAt.comp z (((hU j).contMDiffAt hz).comp z
      L.contDiff.contMDiff.contMDiffAt))).mdifferentiableAt (by simp)
  have hsum := Manifold.finsum_chartIntegral_eq_sum_setIntegral (𝓡 3) b.addHaar
    (Manifold.hasCompactSupport_formDensity (𝓡 3) o hsupp h3 b)
    (Manifold.isContinuousDensity_formDensity (𝓡 3) o hα h3 b)
    (Manifold.chartPartition (𝓡 3) M).1.toPartitionOfUnity id
    (Manifold.chartPartition_isSubordinate (𝓡 3))
    (f := fun j x => ρ j (Ψ x)) (fun j => (ρ j).continuous.comp Ψ.continuous) (fun x => hρ1 (Ψ x))
    (g := h) (U := fun j => L ⁻¹' U j) (fun j => ((hU j).isOpen.preimage L.continuous).measurableSet)
    hg (fun j z hz z' hz' e => L.injective ((hU j).injOn hz hz' (Ψ.symm.injective e)))
    fun j x hx => by
      obtain ⟨t, ht, htx⟩ := (hρ j).2 (subset_tsupport _ hx)
      refine ⟨L.symm t, by simpa using ht, ?_⟩
      simp [h, htx]
  have hint : Manifold.integral (𝓡 3) o α = Manifold.chartSum (𝓡 3) o α h3 b b.addHaar
      (fun c => ⇑((Manifold.chartPartition (𝓡 3) M).1.toPartitionOfUnity c)) id := by
    rw [Manifold.chartSum_basis (𝓡 3) o α h3 (finBasis ℝ _) b, Manifold.integral, dif_pos h3]
    rfl
  rw [hint, Manifold.chartSum_eq_finsum_chartIntegral, hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  set F : (Fin 3 → ℝ) → ℝ := fun t =>
    ρ j (g j t) * Canon.chernSimonsDensity (A.pullback (g j)) t with hF
  rw [hvol]
  refine Eq.trans (setIntegral_congr_fun ((hU j).isOpen.preimage L.continuous).measurableSet
    (g := fun z => F (L z)) fun z hz => ?_) ?_
  · have hT : ∀ w, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (h j) z w =
        mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (Ψ.symm ∘ g j) (L z) (L w) := by
      intro w
      have hd : MDifferentiableAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (Ψ.symm ∘ g j) (L z) :=
        (Ψ.symm.contMDiff.contMDiffAt.comp (L z) ((hU j).contMDiffAt hz)).mdifferentiableAt
          (by simp)
      rw [show h j = (Ψ.symm ∘ g j) ∘ L from rfl,
        (hd.hasMFDerivAt.comp z (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ)).hasMFDerivAt).mfderiv]
      rfl
    have hLb : ∀ k, L (b k) = Canon.coordinateVector (Fin.cast h3.symm k) := fun k => by
      ext i
      simp [L, b, b₀, Canon.coordinateVector, Pi.single_apply]
    have hev : ∀ᶠ w in 𝓝 (L z), ContMDiffAt 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ (Ψ.symm ∘ g j) w :=
      Filter.mem_of_superset ((hU j).isOpen.mem_nhds hz) fun w hw =>
        Ψ.symm.contMDiff.contMDiffAt.comp w ((hU j).contMDiffAt hw)
    have hdens : B.csForm (2 / 3) (Ψ.symm (g j (L z))) (fun k =>
          mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) (Ψ.symm ∘ g j) (L z) (Canon.coordinateVector k)) =
        Canon.chernSimonsDensity (A.pullback (g j)) (L z) :=
      B.csForm_eq_density hev (Filter.mem_of_superset ((hU j).isOpen.mem_nhds hz) fun w hw v =>
        Connection.pullback_eq_of_other Ψ hAB
          (((hU j).contMDiffAt hw).mdifferentiableAt (by simp)) v)
    have key : |(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (h j) z :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).det| *
        Manifold.formDensity (𝓡 3) o α h3 b (h j z) =
          Canon.chernSimonsDensity (A.pullback (g j)) (L z) := by
      set T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (h j) z
      have := Manifold.frameSign_smul_apply_comp (𝓡 3) o α h3 b (h j z)
        (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      simp only [smul_eq_mul, ContinuousLinearMap.coe_coe] at this
      refine this.symm.trans ?_
      rw [← hdens, ← one_mul (B.csForm (2 / 3) _ _)]
      refine congrArg₂ (· * ·) ?_ ?_
      · refine (congrArg (Manifold.frameSign _) (funext fun k => ?_)).trans
          (frameSign_of_parametrisation Ψ hΨ (hU j) hz h3)
        exact (hT (b k)).trans (by rw [hLb])
      · refine congrArg (α (h j z)) (funext fun k => ?_)
        exact (hT (b (Fin.cast h3 k))).trans (by rw [hLb]; rfl)
    simp only [smul_eq_mul, mul_assoc, key, hF, h, Ψ.apply_symm_apply]
  · exact (PiLp.volume_preserving_ofLp (Fin 3)).setIntegral_preimage_emb
      L.toHomeomorph.measurableEmbedding F (U j)

end Gauge
