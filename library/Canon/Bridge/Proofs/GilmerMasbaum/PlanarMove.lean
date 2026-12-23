/-
Plane motions of links that are flat in a coordinate copy of space.
-/
import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.FlatRow
import Canon.Other.Proofs.Lemmas.Manifold.Link.Motion
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.DiscArcs
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Plane motions in a coordinate copy of space

In any oriented three-manifold, a link that lies flat in a coordinate copy of space, at height
zero and framed vertically, follows every compactly supported motion of the plane by an isotopy
that leaves the rest of the link alone.

## Main definitions

* `Canon.Skein.BoxAlgebra.IsPlanarOver`

## Main results

* `Canon.Skein.BoxAlgebra.IsPlanarOver.exists_isIsotopic_motion`
-/

noncomputable section

open Set Function Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M} {L : FramedLink I M} {P : Set (ℝ × ℝ)}

/-- Over the coordinates `φ` of space the framed points of the link are exactly the vertical
vectors at height zero over the set `P` of the plane. -/
def IsPlanarOver (φ : Space → M) (L : FramedLink I M) (P : Set (ℝ × ℝ)) : Prop :=
  {z ∈ L.support | z.proj ∈ range φ} = framed I φ '' planarLift P

/-- A motion of the plane run to the time `χ` at each height, as a map of space. -/
def heightMotion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (χ : ℝ → ℝ) (q : Space) : Space :=
  !₂[(T.toFun (χ (q 2)) ⟨q 0, q 1⟩).re, (T.toFun (χ (q 2)) ⟨q 0, q 1⟩).im, q 2]

/-- The inverse of the motion at each height. -/
def heightMotionInv (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (χ : ℝ → ℝ) (q : Space) : Space :=
  !₂[(T.invFun (χ (q 2)) ⟨q 0, q 1⟩).re, (T.invFun (χ (q 2)) ⟨q 0, q 1⟩).im, q 2]

lemma leftInverse_heightMotion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) (χ : ℝ → ℝ) :
    LeftInverse (heightMotionInv T χ) (heightMotion T χ) := fun q => by
  have h : (⟨heightMotion T χ q 0, heightMotion T χ q 1⟩ : ℂ) =
      T.toFun (χ (q 2)) ⟨q 0, q 1⟩ := by simp [heightMotion]
  have h2 : heightMotion T χ q 2 = q 2 := by simp [heightMotion]
  rw [heightMotionInv, h2, h, T.left_inv]
  ext i
  fin_cases i <;> simp

lemma contDiff_motion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) :
    ContDiff ℝ ∞ (uncurry T.toFun) ∧ ContDiff ℝ ∞ (uncurry T.invFun) := by
  constructor
  · have h := T.contMDiff_toFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h
  · have h := T.contMDiff_invFun
    rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff] at h

lemma contDiff_atHeight {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ → ℂ → ℂ}
    (hf : ContDiff ℝ ∞ (uncurry f)) {χ : X → ℝ} (hχ : ContDiff ℝ ∞ χ) {q : X → Space}
    (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ fun x => (!₂[(f (χ x) ⟨q x 0, q x 1⟩).re, (f (χ x) ⟨q x 0, q x 1⟩).im, q x 2] :
      Space) := by
  have hc : ∀ k : Fin 3, ContDiff ℝ ∞ fun x => q x k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp hq
  have hz : ContDiff ℝ ∞ fun x => f (χ x) ⟨q x 0, q x 1⟩ := hf.comp (hχ.prodMk
    (Complex.equivRealProdCLM.symm.contDiff.comp ((hc 0).prodMk (hc 1))))
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k
  exacts [Complex.reCLM.contDiff.comp hz, Complex.imCLM.contDiff.comp hz, hc 2]

/-- The image of a set of the plane under the map of the plane given in complex coordinates. -/
def moveSet (f : ℂ → ℂ) (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (fun z => Complex.equivRealProdCLM (f (Complex.equivRealProdCLM.symm z))) '' P

/-- Off the prism over a set outside which the motion rests, and where the time is zero, the
motion at each height rests. -/
lemma heightMotion_eq_self {T : LinkMotion 𝓘(ℝ, ℂ) ℂ} {χ : ℝ → ℝ} {q : Space}
    (h : χ (q 2) = 0 ∨ T.toFun (χ (q 2)) ⟨q 0, q 1⟩ = ⟨q 0, q 1⟩) : heightMotion T χ q = q := by
  have key : T.toFun (χ (q 2)) ⟨q 0, q 1⟩ = ⟨q 0, q 1⟩ := by
    rcases h with h | h
    · rw [h, T.zero]
    · exact h
  rw [heightMotion, key]
  ext k
  fin_cases k <;> simp

lemma contDiff_heightMotion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (heightMotion T χ) :=
  contDiff_atHeight (f := T.toFun) (χ := fun q : Space => χ (q 2)) (q := fun q => q)
    (contDiff_motion T).1 (hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff) contDiff_id

/-- The motion at each height is an immersion. -/
lemma injective_fderiv_heightMotion (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (q : Space) : Injective (fderiv ℝ (heightMotion T χ) q) := by
  have h1 : Differentiable ℝ (heightMotion T χ) :=
    (contDiff_heightMotion T hχ).differentiable (by simp)
  have h2 : Differentiable ℝ (heightMotionInv T χ) :=
    (contDiff_atHeight (f := T.invFun) (χ := fun q : Space => χ (q 2)) (q := fun q => q)
      (contDiff_motion T).2 (hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
      contDiff_id).differentiable (by simp)
  have hid : heightMotionInv T χ ∘ heightMotion T χ = id :=
    funext (leftInverse_heightMotion T _)
  have := fderiv_comp q (h2 (heightMotion T χ q)) (h1 q)
  rw [hid, fderiv_id] at this
  exact LeftInverse.injective (g := fderiv ℝ (heightMotionInv T χ) (heightMotion T χ q))
    fun v => (DFunLike.congr_fun this v).symm

/-- Where the time is one at all nearby heights, the motion carries vertical vectors at height
zero along as vertical vectors. -/
lemma tangentMap_heightMotion_vertical (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ z : ℝ, |z| ≤ 1 / 2 → χ z = 1) (w : ℝ × ℝ) :
    tangentMap (𝓡 3) (𝓡 3) (heightMotion T χ)
        (⟨flatPt w, vertical⟩ : TangentBundle (𝓡 3) Space) =
      ⟨flatPt (Complex.equivRealProdCLM (T.toFun 1 (Complex.equivRealProdCLM.symm w))),
        vertical⟩ := by
  have hline : ∀ t : ℝ, |t| ≤ 1 / 2 → heightMotion T χ (flatPt w + t • vertical) =
      flatPt (Complex.equivRealProdCLM (T.toFun 1 (Complex.equivRealProdCLM.symm w))) +
        t • vertical := fun t ht => by
    have hw : (flatPt w + t • vertical) 2 = t := by simp [flatPt, vertical, Encircling.graphPt]
    have he : (⟨(flatPt w + t • vertical) 0, (flatPt w + t • vertical) 1⟩ : ℂ) =
        Complex.equivRealProdCLM.symm w := by
      apply Complex.ext <;> simp [flatPt, vertical, Encircling.graphPt]
    rw [heightMotion, hw, hχ1 t ht, he]
    ext k
    fin_cases k <;> simp [flatPt, vertical, Encircling.graphPt]
  have h0 := hline 0 (by norm_num)
  rw [zero_smul, add_zero, add_zero] at h0
  refine TotalSpace.ext h0 (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (heightMotion T χ) (flatPt w) vertical : Space) = vertical
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => flatPt w + t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add (flatPt w)
  have h2 := ((contDiff_heightMotion T hχ).differentiable (by simp)
    (flatPt w + (0 : ℝ) • vertical)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  rw [zero_smul, add_zero] at h2
  have h4 : HasDerivAt (fun t : ℝ =>
      flatPt (Complex.equivRealProdCLM (T.toFun 1 (Complex.equivRealProdCLM.symm w))) +
        t • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add
      (flatPt (Complex.equivRealProdCLM (T.toFun 1 (Complex.equivRealProdCLM.symm w))))
  refine (h2.congr_of_eventuallyEq ?_).unique h4
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
  rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
  exact (hline t ht.le).symm

variable [T2Space M]

/-- **Plane motions.** A link that is planar over coordinates of space is isotopic to one that is
planar there along the moved set and is the same elsewhere. -/
theorem IsPlanarOver.exists_isIsotopic_motion (hφ : IsPositiveEmbedding o φ)
    (h : IsPlanarOver φ L P) (T : LinkMotion 𝓘(ℝ, ℂ) ℂ) {K : Set ℂ} (hK : IsCompact K)
    (hT : ∀ s, ∀ x ∉ K, T.toFun s x = x) :
    ∃ L' : FramedLink I M, L.IsIsotopic L' ∧ IsPlanarOver φ L' (moveSet (T.toFun 1) P) ∧
      {z ∈ L'.support | z.proj ∉ range φ} = {z ∈ L.support | z.proj ∉ range φ} := by
  let χ : ℝ → ℝ := fun z => Real.smoothTransition (2 - z ^ 2)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))
  have hχ1 : ∀ z : ℝ, |z| ≤ 1 / 2 → χ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs z, abs_nonneg z])
  have hχ0 : ∀ z : ℝ, 2 ≤ z ^ 2 → χ z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  let g : ℝ → Space → Space := fun s => heightMotion T fun z => s * χ z
  obtain ⟨hTs, hTi⟩ := contDiff_motion T
  have hg : ContDiff ℝ ∞ fun p : ℝ × Space => g p.1 p.2 :=
    contDiff_atHeight (f := T.toFun) hTs
      (contDiff_fst.mul (hχ.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd)))
      contDiff_snd
  let B : Set Space :=
    (fun y : ℂ × ℝ => (!₂[y.1.re, y.1.im, y.2] : Space)) '' (K ×ˢ Icc (-2 : ℝ) 2)
  have hBc : IsCompact B :=
    (hK.prod isCompact_Icc).image (PiLp.continuous_toLp 2 _ |>.comp (continuous_pi fun k => by
      fin_cases k
      exacts [Complex.continuous_re.comp continuous_fst, Complex.continuous_im.comp continuous_fst,
        continuous_snd]))
  have hgB : ∀ s q, q ∉ B → g s q = q := fun s q hq => heightMotion_eq_self <| by
    by_cases hz : q 2 ∈ Icc (-2 : ℝ) 2
    · refine .inr (hT _ _ fun hm => hq ⟨(⟨q 0, q 1⟩, q 2), ⟨hm, hz⟩, ?_⟩)
      ext k
      fin_cases k <;> simp
    · refine .inl (mul_eq_zero_of_right _ (hχ0 _ ?_))
      rw [mem_Icc, not_and_or, not_le, not_le] at hz
      rcases hz with hz | hz <;> nlinarith
  have hinj : ∀ s, Injective (g s) := fun s => (leftInverse_heightMotion T _).injective
  have himm : ∀ s q, Injective (fderiv ℝ (g s) q) := fun s q =>
    injective_fderiv_heightMotion T (contDiff_const.mul hχ) q
  have h0 : ∀ q, g 0 q = q := fun q => heightMotion_eq_self (.inl (zero_mul _))
  obtain ⟨L', hiso, hL'⟩ := FramedLink.exists_isIsotopic_extendById hφ.2.1 hφ.1
    hφ.bijective_mfderiv hg hBc hgB h0 hinj himm L
    (K := {z ∈ L.support | z.proj ∉ range φ})
    (P := (fun q : Space × Space => (⟨q.1, q.2⟩ : TangentBundle (𝓡 3) Space)) '' planarLift P)
    (fun p hp hm => hp.2 (image_subset_range _ _ hm))
    (by
      rw [image_image, show ((fun q : Space × Space =>
        tangentMap (𝓡 3) I φ ⟨q.1, q.2⟩)) = framed I φ from rfl, ← h]
      ext z
      constructor
      · intro hz
        by_cases hr : z.proj ∈ range φ
        exacts [.inr ⟨hz, hr⟩, .inl ⟨hz, hr⟩]
      · rintro (hz | hz) <;> exact hz.1)
  have hpush : ∀ w, tangentMap (𝓡 3) (𝓡 3) (g 1)
      (⟨flatPt w, vertical⟩ : TangentBundle (𝓡 3) Space) =
      ⟨flatPt (Complex.equivRealProdCLM (T.toFun 1 (Complex.equivRealProdCLM.symm w))),
        vertical⟩ := fun w =>
    tangentMap_heightMotion_vertical T (contDiff_const.mul hχ)
      (fun z hz => by rw [hχ1 z hz, one_mul]) w
  have hover : L'.support = {z ∈ L.support | z.proj ∉ range φ} ∪
      framed I φ '' planarLift (moveSet (T.toFun 1) P) := by
    rw [hL', image_image, image_image]
    congr 1
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      refine ⟨_, mem_planarLift_iff.2 ⟨_, mem_image_of_mem _ hw, rfl⟩, ?_⟩
      exact (congrArg (tangentMap (𝓡 3) I φ) (hpush w)).symm
    · rintro ⟨_, hq, rfl⟩
      obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := mem_planarLift_iff.1 hq
      exact ⟨_, mem_planarLift_iff.2 ⟨w, hw, rfl⟩, congrArg (tangentMap (𝓡 3) I φ) (hpush w)⟩
  refine ⟨L', hiso, ?_, ?_⟩
  · rw [IsPlanarOver, hover]
    ext z
    constructor
    · rintro ⟨hz | hz, hr⟩
      exacts [absurd hr hz.2, hz]
    · rintro ⟨q, hq, rfl⟩
      exact ⟨.inr ⟨q, hq, rfl⟩, mem_range_self _⟩
  · rw [hover]
    ext z
    constructor
    · rintro ⟨hz | ⟨q, -, rfl⟩, hr⟩
      exacts [hz, absurd (mem_range_self _) hr]
    · exact fun hz => ⟨.inl hz, hz.2⟩

end Canon.Skein.BoxAlgebra

end
