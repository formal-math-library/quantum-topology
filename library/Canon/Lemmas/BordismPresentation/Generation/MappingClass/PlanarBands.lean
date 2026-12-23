/-
Bands of planar bordisms read in the plane.
-/
import Canon.Lemmas.Bordism.MorseModels
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.SeamBands

/-!
# Bands in a planar model

A smooth map of a strip into the plane which is a chart along the middle segment, is given by the
collar at the two ends of the segment and stays in the image inside, is read back as a band of
the bordism once the strip is thin enough.

## Main results

* `BordismPresentation.Generation.exists_tube`: an open set about a segment contains a strip.
* `BordismPresentation.Generation.exists_isSeamBand`: the band.
-/

open Set Function Topology
open scoped Manifold ContDiff
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Generation

open BordismB

/-- An open set of the plane which contains a segment of the axis contains a strip about it. -/
theorem exists_tube {O : Set (ℝ × ℝ)} (hO : IsOpen O) {a b : ℝ}
    (h : ∀ x ∈ Icc a b, (x, (0 : ℝ)) ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Icc a b, ∀ θ, |θ| < δ → (x, θ) ∈ O := by
  obtain ⟨u, v, -, hv, hau, h0v, huv⟩ := generalized_tube_lemma (isCompact_Icc (a := a) (b := b))
    (isCompact_singleton (x := (0 : ℝ))) hO
    (by rintro ⟨x, θ⟩ ⟨hx, rfl⟩; exact h x hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  exact ⟨δ, hδ, fun x hx θ hθ => huv ⟨hau hx, hball (by simpa using hθ)⟩⟩

variable {M N Q : ClosedOrientedManifold 1} {S : BordismB M N} {ι : S.carrier → ℂ}

/-- **A band from its picture in the plane.** -/
theorem exists_isSeamBand (hι : S.IsPlanarEmbedding ι) {V : Set ℂ} (hV : IsOpen V)
    (hVr : V ⊆ range ι) {c : EuclideanHalfSpace 1 × Q.carrier → S.carrier} {T : ℝ → ℝ}
    {z₀ z₁ : ℝ → Q.carrier} {ρ : ℝ} (hρ : 0 < ρ) {P : ℝ × ℝ → ℂ}
    (hP : ContDiff ℝ ∞ P) (hbij : ∀ x ∈ Icc (0 : ℝ) 1, Bijective (fderiv ℝ P (x, 0)))
    (hinj : InjOn (fun x => P (x, 0)) (Icc (0 : ℝ) 1))
    (hstart : ∀ x ∈ Icc (0 : ℝ) ρ, ∀ θ, P (x, θ) = ι (c (halfLineMk (T x), z₀ θ)))
    (hfinish : ∀ x ∈ Icc (1 - ρ) (1 : ℝ), ∀ θ, P (x, θ) = ι (c (halfLineMk (T (1 - x)), z₁ θ)))
    (hstartV : ∀ x ∈ Ioc (0 : ℝ) ρ, ∀ θ, P (x, θ) ∈ V)
    (hfinishV : ∀ x ∈ Ico (1 - ρ) (1 : ℝ), ∀ θ, P (x, θ) ∈ V)
    (hmid : ∀ x ∈ Icc ρ (1 - ρ), P (x, 0) ∈ V) :
    ∃ (δ : ℝ) (F : ℝ × ℝ → S.carrier), 0 < δ ∧
      IsSeamBand c T (fun w => z₀ (δ * w)) (fun w => z₁ (δ * w)) ρ F ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ι (F (x, 0)) = P (x, 0) := by
  have : Nonempty S.carrier := ⟨c (halfLineMk 0, z₀ 0)⟩
  -- the picture is a chart along the middle
  let A : Set (ℝ × ℝ) := {p | IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ P p}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun p ⟨Φ, hp, hΦ⟩ =>
    Filter.mem_of_superset (Φ.open_source.mem_nhds hp) fun q hq => ⟨Φ, hq, hΦ⟩
  have hA0 : ∀ x ∈ Icc (0 : ℝ) 1, (x, (0 : ℝ)) ∈ A := fun x hx =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint' _)
      (Filter.Eventually.of_forall fun y => (hP.contMDiff y))
      (by rw [mfderiv_eq_fderiv]; exact hbij x hx)
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_tube hA hA0
  obtain ⟨t, ht, hti⟩ := InjOn.exists_mem_nhdsSet (f := P) (s := Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ))
    (fun p ⟨hp, hp'⟩ q ⟨hq, hq'⟩ e => by
      obtain ⟨x, θ⟩ := p
      obtain ⟨y, θ'⟩ := q
      obtain rfl : θ = 0 := hp'
      obtain rfl : θ' = 0 := hq'
      exact Prod.ext (hinj hp hq e) rfl)
    (isCompact_Icc.prod isCompact_singleton) (fun p _ => hP.continuous.continuousAt)
    (fun p ⟨hp, hp'⟩ => by
      obtain ⟨x, θ⟩ := p
      obtain rfl : θ = 0 := hp'
      obtain ⟨Φ, hΦp, hΦ⟩ := hA0 x hp
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦp, fun a ha b hb e =>
        Φ.injOn ha hb ((hΦ ha).symm.trans (e.trans (hΦ hb)))⟩)
  obtain ⟨O, hO, hsO, hOt⟩ := mem_nhdsSet_iff_exists.1 ht
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_tube hO fun x hx => hsO ⟨hx, rfl⟩
  obtain ⟨δ₃, hδ₃, h₃⟩ := exists_tube (hV.preimage hP.continuous) hmid
  obtain ⟨δ, hδ, hd₁, hd₂, hd₃⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ :=
    ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have habs : ∀ w ∈ Ioo (-1 : ℝ) 1, |δ * w| < δ := fun w hw => by
    rw [abs_mul, abs_of_pos hδ]
    exact mul_lt_of_lt_one_right hδ (abs_lt.2 hw)
  have hmem : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1, P (x, δ * w) ∈ V := fun x hx w hw => by
    rcases le_total x ρ with h | h
    · exact hstartV x ⟨hx.1, h⟩ _
    · rcases le_total x (1 - ρ) with h' | h'
      · exact h₃ x ⟨h, h'⟩ _ ((habs w hw).trans_le hd₃)
      · exact hfinishV x ⟨h', hx.2⟩ _
  let F : ℝ × ℝ → S.carrier := fun p => invFun ι (P (p.1, δ * p.2))
  have hend0 : ∀ x ∈ Icc (0 : ℝ) ρ, ∀ w, F (x, w) = c (halfLineMk (T x), z₀ (δ * w)) :=
    fun x hx w => (congrArg (invFun ι) (hstart x hx _)).trans (leftInverse_invFun hι.1 _)
  have hend1 : ∀ x ∈ Icc (1 - ρ) (1 : ℝ), ∀ w, F (x, w) = c (halfLineMk (T (1 - x)), z₁ (δ * w)) :=
    fun x hx w => (congrArg (invFun ι) (hfinish x hx _)).trans (leftInverse_invFun hι.1 _)
  have hιF : ∀ x ∈ Icc (0 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1, ι (F (x, w)) = P (x, δ * w) := by
    intro x hx w hw
    refine invFun_eq ?_
    rcases hx.1.eq_or_lt with rfl | h0
    · exact ⟨_, (hstart 0 ⟨le_rfl, hρ.le⟩ _).symm⟩
    · rcases hx.2.eq_or_lt with rfl | h1
      · exact ⟨_, (hfinish 1 ⟨by linarith, le_rfl⟩ _).symm⟩
      · exact hVr (hmem x ⟨h0, h1⟩ w hw)
  have hloc : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (-1 : ℝ) 1,
      (𝓡∂ 2).IsInteriorPoint (F (x, w)) ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ F (x, w) := fun x hx w hw => by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
    have hg : IsLocalDiffeomorphAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ι (F (x, w)) :=
      hι.isLocalDiffeomorphAt hV hVr (by rw [hιF x hx' w hw]; exact hmem x hx w hw)
    refine ⟨(hg.isInteriorPoint_iff (by simp)).2 (BoundarylessManifold.isInteriorPoint' _), ?_⟩
    let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
      (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne'))
    have hs : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L (x, w) :=
      L.toDiffeomorph.isLocalDiffeomorph _
    have hP' := hs.comp (K := 𝓘(ℝ, ℂ)) (P := ℂ) (g := P) (h₁ x hx' _ ((habs w hw).trans_le hd₁))
    have hi : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (invFun ι) (P (x, δ * w)) := by
      have h := hg.localInverse_isLocalDiffeomorphAt
      rw [hιF x hx' w hw] at h
      refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h (Filter.EventuallyEq.symm ?_)
      have hm : P (x, δ * w) ∈ hg.localInverse.source := by
        rw [← hιF x hx' w hw]; exact hg.localInverse_mem_source
      filter_upwards [hg.localInverse.open_source.mem_nhds hm] with z hz
      conv_lhs => rw [← hg.localInverse_right_inv hz]
      exact leftInverse_invFun hι.1 _
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hP'.comp (K := 𝓡∂ 2) (P := S.carrier) hi
  refine ⟨δ, F, hδ, ⟨fun x hx w hw => (hloc x hx w hw).1, fun x hx w hw => (hloc x hx w hw).2,
    fun x hx w _ => hend0 x hx w, fun x hx w _ => hend1 x hx w, ?_⟩, fun x hx => ?_⟩
  · rintro ⟨x, w⟩ ⟨hx, hw⟩ ⟨y, v⟩ ⟨hy, hv⟩ e
    have h := congrArg ι e
    rw [hιF x hx w hw, hιF y hy v hv] at h
    have h' := hti (hOt (h₂ x hx _ ((habs w hw).trans_le hd₂)))
      (hOt (h₂ y hy _ ((habs v hv).trans_le hd₂))) h
    exact Prod.ext (congrArg Prod.fst h' :) (mul_left_cancel₀ hδ.ne' (congrArg Prod.snd h' :))
  · rw [hιF x hx 0 (by norm_num), mul_zero]

end BordismPresentation.Generation
