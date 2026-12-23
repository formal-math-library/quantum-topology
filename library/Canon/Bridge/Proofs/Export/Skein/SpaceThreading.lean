/-
Threaded framed links of space in the two parts of the library.
-/
import Canon.Bridge.Proofs.Skein.SpaceBracket
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.BandThreading
import Canon.Lemmas.Skein.Threading
import Canon.Skein.Threading
import Canon.Other.Proofs.Lemmas.Skein.Slide.ThreadValue

/-!
# Threaded framed links of space in the two parts of the library

A family of bands determines the framed link of its cores.  The cable of the bands with given
multiplicities is the class of parallel copies of that link, so the skein threaded along the bands
has as bracket the threaded bracket of the link of the cores.

## Main results

* `Export.exists_isParallelCopies_linkClass_cable`: cables are parallel copies.
* `Export.bracketEquiv_threadFamily`: the threaded brackets in the two parts of the library agree.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Export

open Skein Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

omit [IsManifold I ∞ M] [T2Space M] in
/-- The framed core of a band moved along the width is a longitude of the band. -/
theorem tangentMap_translate_eq_bandLongitude {f : ℝ × ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (c t : ℝ) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ => f (widthAffine c 1 p))
        ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = Canon.bandLongitude I f c t := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (widthAffine c 1) (t, 0)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) :=
    (hasFDerivAt_widthAffine c 1 (t, 0)).hasMFDerivAt
  have hp : widthAffine c 1 (t, 0) = (t, c) := by simp [widthAffine]
  have hc := mfderiv_comp (I' := 𝓘(ℝ, ℝ × ℝ)) ((t, 0) : ℝ × ℝ) (g := f)
    (f := widthAffine c 1) (hf.mdifferentiableAt (by simp)) hd.mdifferentiableAt
  refine Bundle.TotalSpace.ext (congrArg f hp) (heq_of_eq ?_)
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I (f ∘ widthAffine c 1) (t, 0) ((0 : ℝ), (1 : ℝ)) =
    mfderiv 𝓘(ℝ, ℝ × ℝ) I f (t, c) ((0, 1) : ℝ × ℝ)
  rw [hc, hd.mfderiv, hp]
  simp
  rfl

variable [FiniteDimensional ℝ E]

/-- **Cables are parallel copies.**  The class of the cable of a family of bands with given
multiplicities is the class of some parallel copies in the interior, with these multiplicities, of
the framed link of the cores. -/
theorem exists_isParallelCopies_linkClass_cable {n : ℕ} {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (k : Fin n → ℕ) :
    ∃ P : Canon.FramedLink I M, (Canon.bandCoreLink hb).IsParallelCopies k P ∧
      linkClass P = Quotient.mk (FramedLink.isotopySetoid I M) (cable I b k) ∧ IsInterior P := by
  classical
  -- a width below that of all strips
  obtain ⟨w, hw, hwle⟩ : ∃ w : ℝ, 0 < w ∧ ∀ i, 0 < k i → w ≤ stripWidth (k i) := by
    let S : Finset ℝ := insert 1 ((Finset.univ.filter fun i : Fin n => 0 < k i).image
      fun i : Fin n => stripWidth (k i))
    refine ⟨S.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 fun x hx => ?_,
      fun i hi => Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_image.2
        ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩, rfl⟩))⟩
    simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨i, ⟨-, hi⟩, rfl⟩
    · exact one_pos
    · exact stripWidth_pos hi
  have hwi : ∀ i, ∀ j < k i, w ≤ stripWidth (k i) := fun i j hj => hwle i (by omega)
  let cen : Fin n → ℕ → ℝ := fun i j => stripCentre (k i) j
  let u : Fin n → ℕ → ℝ := fun i j => cen i j - w
  let v : Fin n → ℕ → ℝ := fun i j => cen i j + w
  have huv : ∀ i, ∀ j < k i, u i j < v i j := fun i j _ => by simp only [u, v]; linarith
  have hlo : ∀ i, ∀ j < k i, -1 ≤ u i j := fun i j hj => by
    have := neg_one_le_stripCentre_sub hj
    have := hwi i j hj
    simp only [u, cen]; linarith
  have hhi : ∀ i, ∀ j < k i, v i j ≤ 1 := fun i j hj => by
    have := stripCentre_add_le_one hj
    have := hwi i j hj
    simp only [v, cen]; linarith
  have hlt : ∀ i, ∀ j' < k i, ∀ j < j', v i j < u i j' := fun i j' hj' j hjj => by
    have := stripCentre_add_lt_sub (k := k i) (by omega) hjj
    have := hwi i j' hj'
    simp only [u, v, cen]; linarith
  let g : Fin (∑ i, k i) → ℝ × ℝ → M := fun l p =>
    b (finSigmaFinEquiv.symm l).1
      (widthAffine (cen (finSigmaFinEquiv.symm l).1 (finSigmaFinEquiv.symm l).2) 1 p)
  have hthin : subBandFamily b k (-1) 1 u v = thinBand w g := by
    funext l p
    obtain ⟨s, t⟩ := p
    simp only [subBandFamily, subBand, thinBand, g, u, v, widthAffine_apply]
    refine congrArg _ (Prod.ext rfl ?_)
    simp only
    ring
  have hfam : IsBandFamily I (thinBand w g) := by
    rw [← hthin]
    refine isBandFamily_of_Icc (bandConditions_subBandFamily (W := {t : ℝ | |t| ≤ 1})
      (by norm_num) hb k u v huv (fun i j hj t ht => ?_) fun i j hj j' hj' hne => ?_)
    · exact abs_le.2 ⟨(hlo i j hj).trans ht.1, ht.2.trans (hhi i j hj)⟩
    · rcases lt_or_gt_of_ne hne with h | h
      · exact disjoint_Icc_of_lt (hlt i j' hj' j h)
      · exact (disjoint_Icc_of_lt (hlt i j hj j' h)).symm
  have hg : IsBandGerm I g := by
    have h := hfam.isBandGerm.thinBand (inv_ne_zero hw.ne')
    rw [thinBand_thinBand, mul_inv_cancel₀ hw.ne', thinBand_one] at h
    exact h
  obtain ⟨hL, hLg⟩ := exists_isGermOf_of_isBandGerm hg
  refine ⟨⟨_, _, hL⟩, ⟨b, 1, Canon.isSmoothBand_of_isBandFamily hb,
    fun c c' t t' s s' hs hs' h => (hb.2.2.2.1 c c' t s t' s' hs hs' h).1, fun _ _ => rfl,
    finSigmaFinEquiv.symm, fun j => cen (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2,
    fun j j' h h' => finSigmaFinEquiv.symm.injective ?_, fun j => ?_,
    fun j t => tangentMap_translate_eq_bandLongitude (hb.1 _) _ _⟩, ?_, ?_⟩
  · simp only at h h'
    revert h h'
    generalize finSigmaFinEquiv.symm j = p
    generalize finSigmaFinEquiv.symm j' = q
    obtain ⟨c, a⟩ := p
    obtain ⟨c', a'⟩ := q
    rintro (rfl : c = c') h'
    rcases lt_trichotomy (a : ℕ) a' with hl | he | hl
    · have := hlt c a' a'.isLt a hl
      simp only [u, v] at this
      change cen c a = cen c a' at h'
      linarith
    · rw [Fin.ext he]
    · have := hlt c a a.isLt a' hl
      simp only [u, v] at this
      change cen c a = cen c a' at h'
      linarith
  · have h1 := hlo _ _ (finSigmaFinEquiv.symm j).2.isLt
    have h2 := hhi _ _ (finSigmaFinEquiv.symm j).2.isLt
    simp only [u, v] at h1 h2
    rw [abs_lt]
    constructor <;> linarith
  · rw [linkClass_eq_germClass hLg,
      germClass_eq hg hw hfam ⟨bandSet (thinBand w g), _, _, hfam, rfl⟩ rfl]
    refine (Quotient.sound ?_).symm
    refine (FramedLink.bandIsotopic_cableBands hb k u v huv hlo hhi
      hlt (cable I b k) _ (coe_cable_eq_bandSet_cableBands hb k) ?_).isotopic
    show bandSet (thinBand w g) = _
    rw [← hthin, bandSet_eq_setOf_Icc]
    exact setOf_subBandFamily (by norm_num) b k u v huv
  · rintro _ ⟨_, ⟨_, ⟨l, rfl⟩, t, rfl⟩, rfl⟩
    exact hg.2.2.2.2 l t

/-- **The threaded brackets agree.**  The bracket of the skein threaded along a family of bands of
space is the threaded bracket of the framed link of their cores. -/
theorem bracketEquiv_threadFamily {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b)
    (P : Fin n → Polynomial R) :
    Skein.SkeinModule.bracketEquiv A
        (threadFamily (Manifold.Orientation.euclidean 3) A P b) =
      Canon.Skein.SpaceBracket.threadValue A (Canon.bandCoreLink hb) P := by
  choose C hC hCl using exists_isParallelCopies_linkClass_cable hb
  rw [Canon.Skein.SpaceBracket.threadValue_eq_sum A (L := Canon.bandCoreLink hb) P (C := C)
    fun i _ => hC i, threadFamily, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, Skein.SkeinModule.bracketEquiv_mk, bracket_eq_linkValue A (hCl k).1]
  rfl

/-- Threadings along one family of bands of space agree as soon as their threaded brackets do. -/
theorem threadFamily_eq_of_threadValue_eq {R : Type*} [CommRing R] (A : Rˣ) {n : ℕ}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandFamily (𝓡 3) b)
    {P Q : Fin n → Polynomial R}
    (h : Canon.Skein.SpaceBracket.threadValue A (Canon.bandCoreLink hb) P =
      Canon.Skein.SpaceBracket.threadValue A (Canon.bandCoreLink hb) Q) :
    threadFamily (Manifold.Orientation.euclidean 3) A P b =
      threadFamily (Manifold.Orientation.euclidean 3) A Q b :=
  (Skein.SkeinModule.bracketEquiv A).injective <| by
    rw [bracketEquiv_threadFamily A hb, bracketEquiv_threadFamily A hb, h]

end Export
