/-
Collars of the two sides of the seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Sides
import Canon.Lemmas.Manifold.CollarSubset
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# Collars of the seams

The edge of the surface cut open along its seams has a collar, which orients it.  The orientation is
the same on both sides of the seams: the regions at the two sides have opposite orientations.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.exists_seamCollar`: the collar.
-/

open Set Filter Function Topology Module Manifold Sum Checks TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T}

/-- **The collar of the seams.**  It preserves orientation for an orientation of the edge, and also
after the exchange of the two sides. -/
theorem exists_seamCollar {U : Set M.piece.Surface} (hU : IsOpen U) (hUe : M.piece.edgeFace ⊆ U) :
    ∃ (c : EuclideanHalfSpace 1 × M.piece.Edge → M.piece.Surface)
      (R : Manifold.Orientation (𝓡∂ 1) M.piece.Edge),
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ c ∧ Injective c ∧
      (∀ z, c (halfLineMk 0, z) = M.piece.edgeIncl z) ∧ (∀ p, c p ∈ U) ∧
      (BordismB.halfLine.prod R).Preserves (M.piece.orientation Cover.orientation) c ∧
      (BordismB.halfLine.prod R).Preserves (M.piece.orientation Cover.orientation)
        (c ∘ Prod.map id otherSide) := by
  obtain ⟨c₀, hc₀, hi₀, h0₀⟩ := M.piece.exists_edgeCollar
  obtain ⟨c, hc, hi, h0, hcU, -⟩ := exists_shortCollar hc₀ hi₀ hU fun z => by
    rw [h0₀]
    exact hUe z.2
  let o : Manifold.Orientation (𝓡∂ 2) (Cover (𝓡∂ 2) M.carrier) := Cover.orientation
  obtain ⟨R, hR⟩ := exists_orientation_of_collar (M.piece.orientation o) hc
  refine ⟨c, R, hc, hi, fun z => (h0 z).trans (h0₀ z), hcU, hR, ?_⟩
  have hvd : MDifferentiable (𝓠 2) (𝓡∂ 2) M.piece.val :=
    NeatPiece.contMDiff_val.mdifferentiable (by simp)
  have hdd : MDifferentiable (𝓡∂ 2) (𝓡∂ 2) (Cover.deck (I := 𝓡∂ 2) (S := M.carrier)) :=
    (Cover.contMDiff_deck (n := ∞)).mdifferentiable (by simp)
  let q : EuclideanHalfSpace 1 × M.piece.Edge → M.piece.Surface := c ∘ Prod.map id otherSide
  have hq : IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ q := fun p => IsLocalDiffeomorphAt.comp _ _
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph.prodMap
      isLocalDiffeomorph_otherSide) p) (hc _)
  have hcd : MDifferentiable quarterPlane (𝓠 2) c := hc.mdifferentiable (by simp)
  have hqd : MDifferentiable quarterPlane (𝓠 2) q := hq.mdifferentiable (by simp)
  suffices H : ∀ z, (BordismB.halfLine.prod R).PreservesAt (-o)
      (Cover.deck ∘ M.piece.val ∘ q) (halfLineMk 0, z) by
    rintro ⟨t, z⟩
    refine (?_ : (BordismB.halfLine.prod R).PreservesAt (M.piece.orientation o) q (halfLineMk 0, z))
      |>.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
        (isPreconnected_range (f := fun s : EuclideanHalfSpace 1 => (s, z))
          (Continuous.prodMk_left z)) (fun p _ => hq p) ⟨halfLineMk 0, rfl⟩ ⟨t, rfl⟩
    refine (M.piece.preserves_val o _).of_comp_left ?_ (hvd _) (hqd _)
    exact (Cover.reverses_deck _).of_comp_left (H z) (hdd _) ((hvd _).comp _ (hqd _))
  intro z
  obtain ⟨a, ha⟩ : ∃ a : NeatChart M.piece.carrier, M.piece.edgeVal z ∈ a.source :=
    M.piece.exists_chart _ z.2.1
  let f : Cover (𝓡∂ 2) M.carrier → ℝ := fun η => a.coord η 1
  let π : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcz : ∀ z, M.piece.val (c (halfLineMk 0, z)) = M.piece.edgeVal z := fun z => by
    rw [h0, h0₀]
    rfl
  have hqz : ∀ z, Cover.deck (M.piece.val (q (halfLineMk 0, z))) = M.piece.edgeVal z := fun z => by
    change Cover.deck (M.piece.val (c (halfLineMk 0, otherSide z))) = _
    rw [hcz, edgeVal_otherSide, Cover.deck_deck]
  have hfd : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f (M.piece.edgeVal z)
      (π.comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) a.coord (M.piece.edgeVal z))) :=
    π.hasFDerivAt.hasMFDerivAt.comp _ (NeatChart.mdifferentiableAt_coord ha).hasMFDerivAt
  have hv : ∀ {r : EuclideanHalfSpace 1 × M.piece.Edge → M.piece.Surface},
      IsLocalDiffeomorph quarterPlane (𝓠 2) ∞ r →
        Bijective (mfderiv quarterPlane (𝓡∂ 2) (M.piece.val ∘ r) (halfLineMk 0, z)) := fun hr => by
    rw [mfderiv_comp _ (hvd _) (hr.mdifferentiable (by simp) _)]
    exact (NeatPiece.bijective_mfderiv_val _).comp
      (hr.mfderivToContinuousLinearEquiv (by simp) _).bijective
  have hF : Bijective (mfderiv quarterPlane (𝓡∂ 2) (Cover.deck ∘ M.piece.val ∘ q)
      (halfLineMk 0, z)) := by
    rw [mfderiv_comp _ (hdd _) ((hvd _).comp _ (hqd _))]
    have h : Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Cover.deck (I := 𝓡∂ 2) (S := M.carrier))
        (M.piece.val (q (halfLineMk 0, z)))) :=
      (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => Bijective L)
        (Cover.mfderiv_deck _)).mpr bijective_id
    exact h.comp (hv hq)
  have hcc : Continuous (M.piece.val ∘ c) := NeatPiece.contMDiff_val.continuous.comp hcd.continuous
  have hFc : Continuous (Cover.deck ∘ M.piece.val ∘ q) :=
    hdd.continuous.comp (NeatPiece.contMDiff_val.continuous.comp hqd.continuous)
  refine preservesAt_neg_of_sides (c := M.piece.val ∘ c) (f := f)
    (fun z => (hqz z).trans (hcz z).symm)
    ((hvd _).comp _ (hcd _)) ((hdd _).comp _ ((hvd _).comp _ (hqd _))) (hv hc) hF
    (by rw [comp_apply, hcz]; exact hfd.mdifferentiableAt) ?_ ?_ ?_ ?_
    ((M.piece.preserves_val o _).comp (hR _) (hvd _) (hcd _))
  · rw [comp_apply, hcz, hfd.mfderiv]
    intro h
    obtain ⟨v, hv⟩ := (NeatChart.bijective_mfderiv_coord ha).2 (EuclideanSpace.single 1 (1 : ℝ))
    have h1 : π (EuclideanSpace.single 1 1) = 0 :=
      (congrArg π hv).symm.trans (DFunLike.congr_fun h v)
    simp [π] at h1
  · filter_upwards [NeatPiece.contMDiff_edgeVal.continuous.continuousAt.eventually
      (a.open_source.mem_nhds ha)] with z' hz'
    rw [comp_apply, hcz]
    exact (NeatChart.mem_edge_iff hz').1 z'.2
  · filter_upwards [hcc.continuousAt.eventually (a.open_source.mem_nhds
      (by rw [comp_apply, hcz]; exact ha))] with p hp
    exact (a.mem_iff _ hp).1 (NeatPiece.val_mem _)
  · filter_upwards [hFc.continuousAt.eventually (a.open_source.mem_nhds
      (show Cover.deck (M.piece.val (q (halfLineMk 0, z))) ∈ a.source by rw [hqz]; exact ha))]
      with p hp
    refine not_lt.1 fun h => ?_
    have h1 := (a.mem_iff _ hp).2 h.le
    have h2 := mt (NeatChart.mem_edge_iff hp).1 h.ne'
    rw [mem_edge_piece_iff] at h2
    refine (deck_mem_piece_iff h2).1 ?_ h1
    exact (Cover.deck_deck (M.piece.val (q p))).symm ▸ NeatPiece.val_mem _

end ClarkMorrisonWalker.SmoothCobordism
