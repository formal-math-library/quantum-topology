/-
Regular levels of maps of a four-manifold with boundary to the three-space.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.CurveImage
import Canon.Lemmas.Manifold.ImmersionLift
import Canon.Lemmas.Manifold.Orientation.NormalCoordinates
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.Manifold.RegularSuperlevelSubdomain
import Canon.Lemmas.Manifold.RegularValue
import Canon.Manifold.Orientation.Pullback

/-!
# Regular levels as one-manifolds

A closed level of a smooth map to the three-space on an open subset of a compact oriented
four-manifold is a one-manifold in the interior, if the map is regular there.  Cut off near the
boundary, it is a compact one-manifold with boundary.  So its preimage under an embedding of the
four-manifold onto the part that is cut off is an embedded one-manifold.

## Main results

* `FloerAnalysis.exists_curve_superlevel`: superlevel sets in a one-manifold.
* `FloerAnalysis.exists_isEmbeddedOneManifold_preimage`: the preimage of the level.
-/

open Function Set CompactOrientedCurve TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

/-- A compact superlevel set in an oriented one-manifold, for a regular value, is a compact
one-manifold with boundary. -/
theorem exists_curve_superlevel {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M] [IsManifold (𝓡 1) ∞ M]
    (o : Manifold.Orientation (𝓡 1) M) {H : M → ℝ} (hH : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ H) {t : ℝ}
    (hK : IsCompact {x | t ≤ H x}) (ht : ∀ x, H x = t → mfderiv (𝓡 1) 𝓘(ℝ, ℝ) H x ≠ 0) :
    ∃ (Y : CompactOrientedCurve) (i : Y.carrier → M), ContMDiff (𝓡∂ 1) (𝓡 1) ∞ i ∧ Injective i ∧
      (∀ y, Injective (mfderiv (𝓡∂ 1) (𝓡 1) i y)) ∧ range i = {x | t ≤ H x} ∧
      ∀ y, (𝓡∂ 1).IsInteriorPoint y → H (i y) ≠ t := by
  let K : Set M := {x | t ≤ H x}
  have hH' : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x => H x - t := hH.sub contMDiff_const
  have hd' (x : M) : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun x => H x - t) x = mfderiv (𝓡 1) 𝓘(ℝ, ℝ) H x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) (H x)).sub_const t).hasMFDerivAt.comp x
      (hH.mdifferentiableAt (by simp)).hasMFDerivAt
    exact h1.mfderiv.trans (ContinuousLinearMap.id_comp _)
  obtain ⟨_, _, hv, hd, hb, -⟩ := Manifold.exists_manifold_superlevel (m := 0) (K := K) hH'
    (fun x => (sub_nonneg (a := H x) (b := t)).symm) fun x hx => by
      rw [hd']
      exact LinearMap.surjective (f := (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) H x).toLinearMap) fun h0 =>
        ht x (sub_eq_zero.1 hx) (ContinuousLinearMap.coe_injective h0)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let Y : CompactOrientedCurve :=
    { carrier := K
      orientation := o.comap Subtype.val (hv.of_le (by simp)) hd }
  refine ⟨Y, Subtype.val, hv, Subtype.val_injective, fun y => (hd y).1, Subtype.range_coe,
    fun y hy h => ?_⟩
  refine ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hy ?_
  show y ∈ (𝓡∂ 1).boundary K
  rw [hb]
  exact sub_eq_zero.2 h

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- **A regular level is a one-manifold.**  A closed level `Z` of a smooth map to the three-space,
regular at the inner points, is pulled back to an embedded one-manifold by the embeddings onto
`{t ≤ H}`, for small values `t` of a function `H` that is positive at inner points only. -/
theorem exists_isEmbeddedOneManifold_preimage (oX : Manifold.Orientation (𝓡∂ 4) X) {U Z : Set X}
    (hU : IsOpen U) (hZ : IsClosed Z) {G : X → EuclideanSpace ℝ (Fin 3)}
    (hG : ContMDiffOn (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ G U) {b : EuclideanSpace ℝ (Fin 3)}
    (hZG : ∀ x, x ∈ Z ↔ x ∈ U ∧ G x = b)
    (hreg : ∀ x ∈ U, (𝓡∂ 4).IsInteriorPoint x → G x = b →
      Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G x))
    {H : X → ℝ} (hH : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ H)
    (hHi : ∀ x, 0 < H x → (𝓡∂ 4).IsInteriorPoint x) {τ : ℝ} (hτ : 0 < τ) :
    ∃ t ∈ Ioo 0 τ, ∀ ψ : X → X, ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ ψ → Injective ψ →
      (∀ x, Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ x)) → range ψ = {x | t ≤ H x} →
      (∀ x, H (ψ x) = t ↔ (𝓡∂ 4).IsBoundaryPoint x) → IsEmbeddedOneManifold (ψ ⁻¹' Z) := by
  let V : Opens X := ⟨U ∩ {x | 0 < H x}, hU.inter (isOpen_lt continuous_const hH.continuous)⟩
  let f : Fin 3 → V → ℝ := fun l x => G x l - b l
  have hval : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : V → X) := contMDiff_subtype_val
  have hGV : ContMDiff (𝓡∂ 4) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ fun x : V => G x :=
    hG.comp_contMDiff hval fun x => x.2.1
  have hxG {x : V} (hx : x ∈ Manifold.zeroSet f) : G x = b := by
    ext l
    exact sub_eq_zero.1 (hx l)
  have hf : Manifold.IsRegularZeroSet (𝓡∂ 4) 1 f := by
    refine ⟨fun l => ?_, fun x _ => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2
      (hHi x x.2.2), by simp, fun x hx w => ?_⟩
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) l).contDiff.contMDiff.comp hGV).sub contMDiff_const
    · obtain ⟨v, hv⟩ := hreg x x.2.1 (hHi x x.2.2) (hxG hx) (WithLp.toLp 2 w)
      refine ⟨v, fun l => ?_⟩
      have h1 := ((hG x x.2.1).contMDiffAt (hU.mem_nhds x.2.1)).mdifferentiableAt (by simp)
      have h2 := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.sub_const (b l)).hasMFDerivAt.comp x
        (h1.hasMFDerivAt.comp x (hval.mdifferentiableAt (by simp)).hasMFDerivAt)
      rw [Manifold.mfderiv_opens_subtype_val] at h2
      refine (DFunLike.congr_fun h2.mfderiv v).trans ?_
      exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u l) hv
  let _ := hf.chartedSpace
  have := hf.isManifold
  have hi := hf.contMDiff_val
  have hid := hf.injective_mfderiv_val
  obtain ⟨o⟩ := hf.nonempty_orientation (oX.restrictOpens V)
  let i : Manifold.zeroSet f → X := fun x => (x : V)
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) X
  have : LocallyCompactSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 1)) _
  have hHM : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun x => H (i x) := hH.comp (hval.comp hi)
  obtain ⟨t, ht, htr⟩ := Manifold.exists_mem_Ioo_forall_mfderiv_ne_zero
    (fun x => BoundarylessManifold.isInteriorPoint) hHM hτ
  have hiZ (x : X) : (∃ y : Manifold.zeroSet f, t ≤ H (i y) ∧ i y = x) ↔ x ∈ Z ∧ t ≤ H x := by
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hZG _).2 ⟨y.1.2.1, hxG y.2⟩, hy⟩
    · have h1 := (hZG x).1 h.1
      exact ⟨⟨⟨x, h1.1, ht.1.trans_le h.2⟩, fun l => sub_eq_zero.2 (congrArg (· l) h1.2)⟩, h.2, rfl⟩
  have hc : IsCompact {x | t ≤ H (i x)} := by
    rw [(Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).isCompact_iff]
    convert (hZ.inter (isClosed_le continuous_const hH.continuous)).isCompact using 1
    exact ext hiZ
  obtain ⟨Y, k, hk, hki, hkd, hkr, hkb⟩ := exists_curve_superlevel o hHM hc htr
  refine ⟨t, ht, fun ψ hψ hψi hψd hψr hψb => ?_⟩
  have hkH (y : Y.carrier) : t ≤ H (i (k y)) := hkr.subset (mem_range_self y)
  have hψY (y : Y.carrier) : ∃ x, ψ x = i (k y) := hψr.symm.subset (hkH y)
  choose j hj using hψY
  have hik : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ fun y => i (k y) := (hval.comp hi).comp hk
  have hjs : ContMDiff (𝓡∂ 1) (𝓡∂ 4) ∞ j := Manifold.contMDiff_of_immersion_comp hψ hψd hik
    ((hψ.continuous.isClosedEmbedding hψi).isInducing.continuous_iff.2
      (hik.continuous.congr fun y => (hj y).symm)) hj
  have hr : range j = ψ ⁻¹' Z := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, rfl⟩
      rw [mem_preimage, hj]
      exact ((hiZ _).1 ⟨k y, hkH y, rfl⟩).1
    · obtain ⟨z, hz, hzx⟩ := (hiZ (ψ x)).2 ⟨hx, hψr.subset (mem_range_self x)⟩
      obtain ⟨y, rfl⟩ := hkr.symm.subset hz
      exact ⟨y, hψi ((hj y).trans hzx)⟩
  rw [← hr]
  refine isEmbeddedOneManifold_range_curve Y hjs (fun y y' h => ?_) (fun y => ?_) fun y hy => ?_
  · exact hki (Subtype.ext (Subtype.ext ((hj y).symm.trans ((congrArg ψ h).trans (hj y')))))
  · have h1 : Injective (mfderiv (𝓡∂ 1) (𝓡∂ 4) (ψ ∘ j) y) := by
      rw [show ψ ∘ j = Subtype.val ∘ Subtype.val ∘ k from funext hj,
        mfderiv_comp y (hval.mdifferentiableAt (by simp))
          ((hi.comp hk).mdifferentiableAt (by simp)),
        mfderiv_comp y (hi.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp)),
        Manifold.mfderiv_opens_subtype_val]
      exact (hid _).comp (hkd y)
    rw [mfderiv_comp y (hψ.mdifferentiableAt (by simp)) (hjs.mdifferentiableAt (by simp))] at h1
    exact fun u v huv => h1 (congrArg (mfderiv (𝓡∂ 4) (𝓡∂ 4) ψ (j y)) huv)
  · refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hkb y hy ?_
    rw [← hj]
    exact (hψb _).2 h

end FloerAnalysis
