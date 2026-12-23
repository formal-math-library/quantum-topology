/-
Threading along the bands of a framed link as a combination of cables.
-/
import Canon.Bridge.Proofs.Skein.BandLink
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.BandThreading
import Canon.Lemmas.Skein.CableBands
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# Threading and cables

Threading polynomials along the cores of a family of bands, in the other part of the library, is the
combination of the links of cores and widths of the parallel sub-bands that make up the cables.

## Main results

* `Export.threadEach_bandLink_eq_sum`
-/

open scoped Manifold ContDiff Topology Polynomial
open Set Function Filter Skein Skein.OtherBridge

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The point of a parallel sub-band at height `v * t` about its midpoint. -/
private def centredBand {n : ℕ} (e : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) (v : Fin (∑ i, k i) → ℝ)
    (l : Fin (∑ i, k i)) (p : ℝ × ℝ) : M :=
  e (finSigmaFinEquiv.symm l).1
    (p.1, stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 + v l * p.2)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] in
/-- The midpoints of the parallel sub-bands lie strictly inside the band. -/
theorem abs_stripCentre_lt_one {k j : ℕ} (hj : j < k) : |stripCentre k j| < 1 := by
  have h1 := neg_one_le_stripCentre_sub hj
  have h2 := stripCentre_add_le_one hj
  have h3 := stripWidth_pos (Nat.zero_lt_of_lt hj)
  rw [abs_lt]
  constructor <;> linarith

/-- Different parallel sub-bands of one band have different midpoints. -/
theorem stripCentre_injective {k j j' : ℕ} (hj : j < k)
    (h : stripCentre k j = stripCentre k j') : j = j' := by
  have hk := two_mul_natCast_sub_one_pos (Nat.zero_lt_of_lt hj)
  simp only [stripCentre, add_right_inj, div_left_inj' hk.ne'] at h
  have h' : (j : ℝ) = (j' : ℝ) := by linarith
  exact_mod_cast h'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The parallel sub-bands with any non-zero width form germs. -/
private theorem isBandGerm_centredBand {n : ℕ} {e : Fin n → ℝ × ℝ → M}
    (he : IsBandFamily I e) (k : Fin n → ℕ) {v : Fin (∑ i, k i) → ℝ} (hv : ∀ l, v l ≠ 0) :
    IsBandGerm I (centredBand e k v) := by
  have hc : ∀ l : Fin (∑ i, k i), |stripCentre (k (finSigmaFinEquiv.symm l).1)
      (finSigmaFinEquiv.symm l).2| ≤ 1 := fun l =>
    (abs_stripCentre_lt_one (finSigmaFinEquiv.symm l).2.2).le
  have hd : ∀ (c : ℝ) (a : ℝ) (x : ℝ × ℝ),
      HasFDerivAt (fun p : ℝ × ℝ => (p.1, c + a * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (a • ContinuousLinearMap.snd ℝ ℝ ℝ)) x :=
    fun c a x => hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul a).const_add c)
  refine ⟨fun l => (he.1 _).comp (contDiff_fst.prodMk
      (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun l s t => he.2.1 _ _ _, fun l s => ?_, fun l l' s s' h => ?_, fun l s => ?_⟩
  · have hh := ((he.1 (finSigmaFinEquiv.symm l).1).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      ((s, 0) : ℝ × ℝ) (hd (stripCentre (k (finSigmaFinEquiv.symm l).1)
        (finSigmaFinEquiv.symm l).2) (v l) (s, 0)).hasMFDerivAt
    unfold centredBand
    erw [hh.mfderiv]
    intro x y hxy
    have hxy' := he.2.2.1 (finSigmaFinEquiv.symm l).1 s (stripCentre (k (finSigmaFinEquiv.symm l).1)
      (finSigmaFinEquiv.symm l).2 + v l * 0) (by simpa using hc l) hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy'
    exact Prod.ext h1 (mul_left_cancel₀ (hv l) h2)
  · obtain ⟨hij, hh, hk⟩ := he.2.2.2.1 _ _ _ _ _ _ (by simpa using hc l) (by simpa using hc l') h
    refine ⟨finSigmaFinEquiv.symm.injective ?_, hk⟩
    simp only [mul_zero, add_zero] at hh
    revert hij hh
    generalize finSigmaFinEquiv.symm l = p
    generalize finSigmaFinEquiv.symm l' = q
    obtain ⟨c, j⟩ := p
    obtain ⟨c', j'⟩ := q
    intro hij hh
    obtain rfl : c = c' := hij
    exact congrArg _ (Fin.ext (stripCentre_injective j.2 hh))
  · simpa [centredBand] using he.2.2.2.2 _ s _ (hc l)

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The sub-bands of a cable are the centred ones of the width of the strips. -/
private theorem cableBands_eq_centredBand {n : ℕ} (e : Fin n → ℝ × ℝ → M) (k : Fin n → ℕ) :
    cableBands e k = centredBand e k fun l => stripWidth (k (finSigmaFinEquiv.symm l).1) := by
  funext l x
  simp only [cableBands, subBandFamily, subBand, centredBand, widthAffine]
  congr 1
  refine Prod.ext rfl ?_
  ring

variable [T2Space M] [I.Boundaryless] {R : Type*} [CommRing R]

/-- **Threading along the cores of bands is a combination of cables.** -/
theorem threadEach_bandLink_eq_sum (o : Canon.ManifoldOrientation I M) (A : Rˣ) {n : ℕ}
    {e : Fin n → ℝ × ℝ → M} (he : IsBandFamily I e) (P : Fin n → R[X]) :
    Canon.SkeinModule.threadEach o A (bandLink he.isBandGerm) P =
      ∑ k ∈ Fintype.piFinset fun c => (P c).support, (∏ c, (P c).coeff (k c)) •
        Canon.SkeinModule.mk o R A (bandLink (he.cableBands k).isBandGerm) := by
  let v0 : ∀ k : Fin n → ℕ, Fin (∑ i, k i) → ℝ := fun k _ => 1
  have hg : ∀ k, IsBandGerm I (centredBand e k (v0 k)) := fun k =>
    isBandGerm_centredBand he k fun _ => one_ne_zero
  have hpar : ∀ k : Fin n → ℕ,
      (bandLink he.isBandGerm).IsParallelCopies k (bandLink (hg k)) := fun k =>
    ⟨e, 1, Canon.isSmoothBand_of_isBandFamily he,
      fun c c' t t' s s' hs hs' h => (he.2.2.2.1 c c' t s t' s' hs hs' h).1, fun _ _ => rfl,
      finSigmaFinEquiv.symm,
      fun l => stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2,
      fun l l' h h' => finSigmaFinEquiv.symm.injective (by
        replace h' : stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 =
          stripCentre (k (finSigmaFinEquiv.symm l').1) (finSigmaFinEquiv.symm l').2 := h'
        revert h h'
        generalize finSigmaFinEquiv.symm l = p
        generalize finSigmaFinEquiv.symm l' = q
        obtain ⟨c, j⟩ := p
        obtain ⟨c', j'⟩ := q
        intro h h'
        obtain rfl : c = c' := h
        exact congrArg _ (Fin.ext (stripCentre_injective (j' := (j' : ℕ)) j.2 h'))),
      fun l => abs_stripCentre_lt_one (finSigmaFinEquiv.symm l).2.2, fun l t => ?_⟩
  · refine (Canon.SkeinModule.threadEach_eq_sum (o := o) (A := A) (K := bandLink he.isBandGerm)
      (L := fun k => bandLink (hg k)) P fun k _ => hpar k).trans ?_
    refine Finset.sum_congr rfl fun (k : Fin n → ℕ) _ => congrArg _
      (Canon.SkeinModule.mk_eq_mk_of_isIsotopic ?_)
    let w : Fin (∑ i, k i) → ℝ := fun l => stripWidth (k (finSigmaFinEquiv.symm l).1)
    have hw : ∀ l, 0 < w l := fun l =>
      stripWidth_pos (Nat.zero_lt_of_lt (finSigmaFinEquiv.symm l).2.2)
    let Φ : ℝ → Fin (∑ i, k i) → ℝ × ℝ → M := fun u =>
      centredBand e k fun l => 1 + Real.smoothTransition u * (w l - 1)
    have hΦ : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u) := fun u _ =>
      isBandGerm_centredBand he k fun l => ne_of_gt (by
        rcases (Real.smoothTransition.le_one u).eq_or_lt with h1 | h1
        · rw [show Real.smoothTransition u = 1 from h1]; linarith [hw l]
        · nlinarith [Real.smoothTransition.nonneg u, hw l,
            mul_nonneg (Real.smoothTransition.nonneg u) (hw l).le])
    have key := isIsotopic_bandLink_of_family (I := I) (Φ := Φ) (fun l => by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.2.1,
          stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 +
            (1 + Real.smoothTransition p.1 * (w l - 1)) * p.2.2) : ℝ × ℝ) := by
        have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
        fun_prop
      exact (he.1 _).comp h1.contMDiff) hΦ
    have e0 : Φ 0 = centredBand e k (v0 k) := by
      funext l p
      simp [Φ, v0, Real.smoothTransition.zero]
    have e1 : Φ 1 = cableBands e k := by
      rw [cableBands_eq_centredBand]
      simp [Φ, w, Real.smoothTransition.one]
    convert key using 1
    · congr 1; exact e0.symm
    · congr 1; exact e1.symm
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1,
        stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 + 1 * p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        ((t, 0) : ℝ × ℝ) :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul (1 : ℝ)).const_add _)
    have hh := ((he.1 (finSigmaFinEquiv.symm l).1).mdifferentiableAt (by simp)).hasMFDerivAt.comp
      ((t, 0) : ℝ × ℝ) hd.hasMFDerivAt
    refine Bundle.TotalSpace.ext (by
      simp [bandLink, centredBand, v0, Canon.bandLongitude]
      rfl) ?_
    show HEq (mfderiv 𝓘(ℝ, ℝ × ℝ) I (centredBand e k (v0 k) l) (t, 0) ((0, 1) : ℝ × ℝ)) _
    unfold centredBand
    erw [hh.mfderiv]
    show HEq ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (e (finSigmaFinEquiv.symm l).1) ((t, 0).1, _))
      (((0, 1) : ℝ × ℝ).1, (1 : ℝ) • ((0, 1) : ℝ × ℝ).2)) _
    have h0 : stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 + 1 * 0 =
        stripCentre (k (finSigmaFinEquiv.symm l).1) (finSigmaFinEquiv.symm l).2 := by ring
    simp only [Canon.bandLongitude, smul_eq_mul, mul_one]
    erw [h0]
    rfl

end Export
