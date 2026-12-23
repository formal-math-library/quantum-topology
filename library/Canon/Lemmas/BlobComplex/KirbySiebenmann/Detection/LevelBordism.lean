/-
A compact part of a hypersurface of a vector space, cut off by a second function, as a bordism.
-/
import Canon.Lemmas.Bordism.ExtendedThreeManifold
import Canon.Lemmas.Bordism.OutgoingRegion.Differential
import Canon.Lemmas.Bordism.OutgoingRegion.Regular
import Canon.Lemmas.Manifold.OrientedLevel

/-!
# Parts of hypersurfaces as bordisms

Let `g` and `q` be smooth functions on a vector space of dimension `m + 2`, and let the set
`{g = 0, q ≤ 0}` be compact.  If the differential of `g` does not vanish on it and the two
differentials are independent where both functions vanish, this set is a manifold with boundary
`{g = q = 0}`.  If the boundary is connected, its component is a bordism from the empty manifold.

## Main results

* `KirbySiebenmann.exists_bordism_of_levels`: the bordism with its inclusion and its end.
-/

open Module Set Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace KirbySiebenmann

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g q : E → ℝ}

/-- A neighbourhood of a compact part of a level on which the level is regular and a little more of
it is still compact. -/
theorem exists_opens_isCompact [FiniteDimensional ℝ E] (hg : ContDiff ℝ ∞ g) (hq : ContDiff ℝ ∞ q)
    (hK : IsCompact {x | g x = 0 ∧ q x ≤ 0}) (hreg : ∀ x, g x = 0 → q x ≤ 0 → fderiv ℝ g x ≠ 0) :
    ∃ (Ω : TopologicalSpace.Opens E) (δ : ℝ), 0 < δ ∧ {x | g x = 0 ∧ q x ≤ 0} ⊆ Ω ∧
      (∀ x ∈ Ω, fderiv ℝ g x ≠ 0) ∧ IsCompact {x | x ∈ Ω ∧ g x = 0 ∧ q x ≤ δ} := by
  have := FiniteDimensional.proper_real E
  obtain ⟨K, hKc, hVK, hKU⟩ := exists_compact_between hK
    (isOpen_ne.preimage (hg.continuous_fderiv (by simp)) : IsOpen {x | fderiv ℝ g x ≠ 0})
    fun x hx => hreg x hx.1 hx.2
  have hg0 : IsClosed {x | g x = 0} := isClosed_eq hg.continuous continuous_const
  obtain ⟨δ, hδ, hδK⟩ := ((hKc.inter_right hg0).diff (isOpen_interior (s := K))).exists_forall_le'
    (a := 0) hq.continuous.continuousOn fun x hx => not_le.1 fun h => hx.2 (hVK ⟨hx.1.2, h⟩)
  refine ⟨⟨interior K, isOpen_interior⟩, δ / 2, half_pos hδ, hVK,
    fun x hx => hKU (interior_subset hx), ?_⟩
  have h : {x | x ∈ interior K ∧ g x = 0 ∧ q x ≤ δ / 2} =
      K ∩ ({x | g x = 0} ∩ {x | q x ≤ δ / 2}) := by
    ext x
    refine ⟨fun hx => ⟨interior_subset hx.1, hx.2⟩, fun hx => ⟨by_contra fun h => ?_, hx.2⟩⟩
    have h1 := hδK x ⟨⟨hx.1, hx.2.1⟩, h⟩
    have h2 : q x ≤ δ / 2 := hx.2.2
    linarith
  exact h ▸ hKc.inter_right (hg0.inter (isClosed_le hq.continuous continuous_const))

/-- Two functionals which vanish on the same hyperplane are dependent. -/
theorem not_linearIndependent_of_comp_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] {D : V →L[ℝ] E}
    (hD : Injective D) (hdim : finrank ℝ E = finrank ℝ V + 1) {B C : E →L[ℝ] ℝ}
    (hB : ∀ v, B (D v) = 0) (hC : ∀ v, C (D v) = 0) : ¬ LinearIndependent ℝ ![B, C] := fun h => by
  have hB0 : B ≠ 0 := h.ne_zero 0
  obtain ⟨u, hu⟩ : ∃ u, B u = 1 := LinearMap.surjective
    (f := B.toLinearMap) (fun h0 => hB0 (ContinuousLinearMap.coe_injective h0)) 1
  have hker : LinearMap.range D.toLinearMap = LinearMap.ker B.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact hB v) ?_
    have h1 := LinearMap.finrank_range_add_finrank_ker B.toLinearMap
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective fun h0 =>
      hB0 (ContinuousLinearMap.coe_injective h0)), finrank_top, finrank_self] at h1
    have h2 := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD
    omega
  have hCB : C = C u • B := ContinuousLinearMap.ext fun x => by
    obtain ⟨v, hv⟩ : x - B x • u ∈ LinearMap.range D.toLinearMap := hker ▸ by simp [hu]
    have h1 : C (x - B x • u) = 0 := hv ▸ hC v
    rw [map_sub, map_smul, sub_eq_zero] at h1
    simpa [mul_comm] using h1
  have h1 := LinearIndependent.pair_iff.1 h (C u) (-1) (by
    rw [neg_one_smul, ← hCB, add_neg_cancel])
  exact neg_ne_zero.2 one_ne_zero h1.2

/-- **A part of a hypersurface as a bordism.**  Let the set `{g = 0, q ≤ 0}` be compact, the level
of `g` be regular on it, and the common level of `g` and `q` be regular and connected.  The
component of the common level in this set is, by an open embedding, a bordism from the empty
manifold. -/
theorem exists_bordism_of_levels {m : ℕ} (hE : finrank ℝ E = m + 2) (hg : ContDiff ℝ ∞ g)
    (hq : ContDiff ℝ ∞ q) (hK : IsCompact {x | g x = 0 ∧ q x ≤ 0})
    (hreg : ∀ x, g x = 0 → q x ≤ 0 → fderiv ℝ g x ≠ 0)
    (hreg' : ∀ x, g x = 0 → q x = 0 → LinearIndependent ℝ ![fderiv ℝ g x, fderiv ℝ q x])
    (hconn : IsConnected {x | g x = 0 ∧ q x = 0}) :
    ∃ (L : BordismB.ClosedOrientedManifold m)
      (W : BordismB (BordismB.ClosedOrientedManifold.empty m) L)
      (j : W.carrier → {x // g x = 0 ∧ q x ≤ 0}), ConnectedSpace W.carrier ∧ IsOpenEmbedding j ∧
      ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, E) ∞ (fun w => (j w).1) ∧
      (∀ w, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) (fun w => (j w).1) w)) ∧
      (∀ w, q (j w).1 = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint w) ∧ (∀ y, q y.1 = 0 → y ∈ range j) ∧
      Nonempty (L.carrier ≃ₜ {x // g x = 0 ∧ q x = 0}) := by
  have : FiniteDimensional ℝ E := .of_finrank_pos (by omega)
  obtain ⟨Ω, δ, hδ, hVΩ, hgΩ, hc⟩ := exists_opens_isCompact hg hq hK hreg
  -- the hypersurface near the region
  let oE : Manifold.Orientation 𝓘(ℝ, E) E := Manifold.Orientation.ofModel 𝓘(ℝ, E)
    (finBasis ℝ E).orientation
  have hval : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : Ω → E) := contMDiff_subtype_val
  obtain ⟨F, t₁, t₂, t₃, oF, ι, hι, hιr, hιs, hιd⟩ := Manifold.exists_orientedLevel (k := m + 1)
    (oE.restrictOpens Ω) (g := g ∘ Subtype.val) (hg.contMDiff.comp hval)
    (fun x _ => BoundarylessManifold.isInteriorPoint) (fun x _ h0 => by
      rw [mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
        (hval.mdifferentiableAt (by simp)), Manifold.mfderiv_opens_subtype_val,
        mfderiv_eq_fderiv] at h0
      exact hgΩ x x.2 h0) hE
  let X : Type := Manifold.OverHalfSpace (m + 1) F
  let D := Manifold.OverHalfSpace.diffeomorph (m + 1) F ∞
  let k : X → E := fun x => (ι (D.symm x)).1
  have hk : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, E) ∞ k := hval.comp (hιs.comp D.symm.contMDiff)
  have hke : IsEmbedding k :=
    IsEmbedding.subtypeVal.comp (hι.comp D.symm.toHomeomorph.isEmbedding)
  have hkr : range k = {x | x ∈ Ω ∧ g x = 0} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(ι _).2, hιr.subset (mem_range_self _)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, hy⟩ : (⟨x, h1⟩ : Ω) ∈ range ι := hιr ▸ h2
      exact ⟨D y, by simp [k, hy]⟩
  have hkd : ∀ x, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) k x) := fun x => by
    have h1 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) k x = (mfderiv (𝓡 (m + 1)) 𝓘(ℝ, E) ι (D.symm x)).comp
        (mfderiv (𝓡∂ (m + 1)) (𝓡 (m + 1)) D.symm x) := by
      rw [← mfderiv_comp x (hιs.mdifferentiableAt (by simp))
        (D.symm.contMDiff.mdifferentiableAt (by simp))]
      refine (mfderiv_comp x (g := Subtype.val) (f := ι ∘ D.symm) (hval.mdifferentiableAt (by simp))
        ((hιs.comp D.symm.contMDiff).mdifferentiableAt (by simp))).trans ?_
      rw [Manifold.mfderiv_opens_subtype_val]
      rfl
    rw [h1]
    exact (hιd _).comp
      ((D.symm.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  have : T2Space X := hke.t2Space
  have : SecondCountableTopology X := hke.secondCountableTopology
  have : LocallyCompactSpace X := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ (m + 1))
  -- the function which cuts the region off
  let f : X → ℝ := fun x => -q (k x)
  have hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f := (hq.contMDiff.comp hk).neg
  have hcomp : ∀ {r : E → ℝ}, ContDiff ℝ ∞ r → ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (r ∘ k) x = 0 →
      ∀ v, fderiv ℝ r (k x) (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) k x v) = 0 := fun hr x h v => by
    rw [mfderiv_comp x (hr.contMDiff.mdifferentiableAt (by simp))
      (hk.mdifferentiableAt (by simp)), mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h v
  have hgk : ∀ x, g (k x) = 0 := fun x => (hkr.subset (mem_range_self x)).2
  have hfreg : ∀ x, f x = 0 → mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x ≠ 0 := fun x hx h0 => by
    have h1 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = -mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (q ∘ k) x :=
      ((hq.contMDiff.comp hk).mdifferentiableAt (by simp)).hasMFDerivAt.neg.mfderiv
    have h2 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (q ∘ k) x = 0 := neg_eq_zero.1 (h1.symm.trans h0)
    have h3 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (g ∘ k) x = 0 := by
      rw [show g ∘ k = fun _ => 0 from funext hgk, mfderiv_const]
    let A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] E := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) k x
    exact not_linearIndependent_of_comp_eq_zero (D := A) (hkd x)
      (by rw [hE, finrank_euclideanSpace_fin]) (hcomp hg x h3) (hcomp hq x h2)
      (hreg' _ (hgk x) (neg_eq_zero.1 hx))
  have hfc : IsCompact {x | -δ ≤ f x} := by
    have h1 : {x | -δ ≤ f x} = k ⁻¹' {x | x ∈ Ω ∧ g x = 0 ∧ q x ≤ δ} := by
      ext x
      exact ⟨fun h => ⟨(hkr.subset (mem_range_self x)).1, hgk x, neg_le_neg_iff.1 h⟩,
        fun h => neg_le_neg_iff.2 h.2.2⟩
    rw [h1, hke.isInducing.isCompact_preimage_iff fun x hx => hkr.superset ⟨hx.1, hx.2.1⟩]
    exact hc
  have hlevel : k '' {x | f x = 0} = {x | g x = 0 ∧ q x = 0} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hgk y, neg_eq_zero.1 hy⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ := hkr.superset ⟨hVΩ ⟨h1, h2.le⟩, h1⟩
      exact ⟨y, neg_eq_zero.2 h2, rfl⟩
  obtain ⟨C, L, W, j, hj, hW, h0C, hC0, hCc, hint⟩ :=
    BordismB.exists_isOutgoingRegion_of_isConnected (Manifold.OverHalfSpace.orientation (m + 1) oF)
      hf hδ hfc (fun x _ => BoundarylessManifold.isInteriorPoint) hfreg
      ⟨(hlevel ▸ hconn.nonempty).of_image,
        hke.isInducing.isPreconnected_image.1 (hlevel ▸ hconn.isPreconnected)⟩
  have hjC : ∀ w, j w ∈ C := fun w => hj.range_eq.subset (mem_range_self w)
  let i : W.carrier → {x // g x = 0 ∧ q x ≤ 0} := fun w =>
    ⟨k (j w), hgk _, neg_nonneg.1 (hC0 (hjC w))⟩
  have hi : IsEmbedding i := .of_comp ((hk.continuous.comp hj.continuous).subtype_mk _)
    continuous_subtype_val (hke.comp hj.isClosedEmbedding.isEmbedding)
  have hbd : ∀ w, q (i w).1 = 0 ↔ (𝓡∂ (m + 1)).IsBoundaryPoint w := fun w => by
    rw [← not_iff_not, ← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    refine Iff.trans ?_ (hint w)
    exact ⟨fun h => lt_of_le_of_ne (hC0 (hjC w)) fun h' => h (neg_eq_zero.1 h'.symm),
      fun h h' => (neg_eq_zero.2 h').not_gt h⟩
  have hrange : ∀ y, q y.1 = 0 → y ∈ range i := fun y hy => by
    obtain ⟨x, hx⟩ : y.1 ∈ range k := hkr.superset ⟨hVΩ y.2, y.2.1⟩
    obtain ⟨w, hw⟩ : x ∈ range j := hj.range_eq ▸ h0C (neg_eq_zero.2 (hx ▸ hy))
    exact ⟨w, Subtype.ext ((congrArg k hw).trans hx)⟩
  refine ⟨L, W, i, hW, ⟨hi, ?_⟩, hk.comp hj.contMDiff, fun w => ?_, hbd, hrange, ?_⟩
  · have h1 : (range i)ᶜ = Subtype.val ⁻¹' (k '' ({x | 0 ≤ f x} \ C)) := by
      ext y
      obtain ⟨x, hx⟩ : y.1 ∈ range k := hkr.superset ⟨hVΩ y.2, y.2.1⟩
      have h2 : y ∈ range i ↔ x ∈ C := by
        rw [← hj.range_eq]
        exact ⟨fun ⟨w, hw⟩ => ⟨w, hke.injective ((congrArg Subtype.val hw).trans hx.symm)⟩,
          fun ⟨w, hw⟩ => ⟨w, Subtype.ext ((congrArg k hw).trans hx)⟩⟩
      rw [mem_compl_iff, h2]
      refine ⟨fun h => ⟨x, ⟨neg_nonneg.2 (hx ▸ y.2.2), h⟩, hx⟩, ?_⟩
      rintro ⟨x', hx', h⟩
      exact hke.injective (h.trans hx.symm) ▸ hx'.2
    rw [← isClosed_compl_iff, h1]
    refine IsClosed.preimage continuous_subtype_val (IsCompact.isClosed ?_)
    exact (hfc.of_isClosed_subset hCc fun x hx => (neg_nonpos.2 hδ.le).trans hx.1).image
      hk.continuous
  · have h1 : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) (k ∘ j) w = (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) k (j w)).comp
        (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w) :=
      mfderiv_comp w (hk.mdifferentiableAt (by simp)) (hj.contMDiff.mdifferentiableAt (by simp))
    show Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, E) (k ∘ j) w)
    rw [h1]
    exact (hkd _).comp (hj.bijective_mfderiv w).injective
  · have hb : ∀ w, q (i w).1 = 0 ↔ w ∈ range W.outEnd := fun w =>
      (hbd w).trans (Set.ext_iff.1 W.boundary_eq_range_outEnd w)
    let ψ : L.carrier → {x // g x = 0 ∧ q x = 0} := fun y =>
      ⟨(i (W.outEnd y)).1, (i (W.outEnd y)).2.1, (hb _).2 (mem_range_self y)⟩
    have hψ : Bijective ψ := by
      refine ⟨fun y y' h => ?_, fun x => ?_⟩
      · have h0 : (ψ y).1 = (ψ y').1 := congrArg _ h
        exact congrArg Prod.snd (W.injective_outCollar (hi.injective (Subtype.ext h0)))
      · obtain ⟨w, hw⟩ := hrange ⟨x.1, x.2.1, x.2.2.le⟩ x.2.2
        obtain ⟨y, rfl⟩ := (hb w).1 (hw ▸ x.2.2)
        have h0 : (i (W.outEnd y)).1 = x.1 := congrArg _ hw
        exact ⟨y, Subtype.ext h0⟩
    have hψc : Continuous ψ :=
      (continuous_subtype_val.comp (hi.continuous.comp W.outEnd.continuous)).subtype_mk _
    exact ⟨hψc.homeoOfEquivCompactToT2 (f := .ofBijective ψ hψ)⟩

end KirbySiebenmann
