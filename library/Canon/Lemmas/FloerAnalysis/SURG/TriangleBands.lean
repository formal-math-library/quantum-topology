/-
Positive bands and thickened complements on a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.ISO.BandCoordinates
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Positive bands and thickened complements

The orientation of band coordinates is the same all over the strip, so disjoint circles are the
cores of positive bands.  A surface cut along circles stays connected when the circles are
thickened to strips: the cut surface is pushed out of the strips continuously.

## Main results

* `FloerAnalysis.Surgery.exists_positive_bands`: positive bands about disjoint circles.
* `FloerAnalysis.Surgery.isPreconnected_of_push`: connectedness passes to what is left by a push
  in local coordinates.
* `FloerAnalysis.Surgery.isPreconnected_diff_strips`: thickening circles to strips.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Module

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

/-- The determinant of two complex numbers is the area that they span. -/
theorem det_basisOneI (u v : ℂ) : Complex.basisOneI.det ![u, v] = signedArea u v := by
  simp [Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply, signedArea]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Band coordinates have one orientation.** -/
theorem forall_pos_or_forall_neg {G : ℝ × ℝ → S} (hG : IsBand G) :
    (∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ)))) ∨
      ∀ p : ℝ × ℝ, |p.2| < 1 →
        signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) < 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  set b : Basis (Fin 2) ℝ (ℝ × ℝ) := Basis.finTwoProd ℝ with hb
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  set oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (b.reindex (finCongr hn.symm)).orientation
  have hdet : ∀ p, Complex.basisOneI.det (fun i => bandDeriv G p (b i)) =
      signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) :=
    fun p => by
    rw [← det_basisOneI]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [hb]
  have hpos : ∀ p,
      0 < signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) →
      oP.PreservesAt oS G p := fun p h =>
    Manifold.Orientation.preservesAt_of_basis_det_pos hn Complex.finrank_real_complex b
      Complex.basisOneI rfl (hoS _) ((hdet p).symm ▸ h :)
  have hneg : ∀ p,
      signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) < 0 →
      oP.PreservesAt (-oS) G p := fun p h =>
    Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn Complex.finrank_real_complex b
      Complex.basisOneI rfl (hoS _) ((hdet p).symm ▸ h :)
  set P : Set (ℝ × ℝ) := {p | |p.2| < 1}
  have hP : IsOpen P := isOpen_lt continuous_snd.abs continuous_const
  have hopen : ∀ o : Manifold.Orientation 𝓘(ℝ, ℂ) S,
      IsOpen {p | p ∈ P ∧ oP.PreservesAt o G p} := fun o =>
    isOpen_iff_mem_nhds.2 fun p hp => Filter.Eventually.and (hP.mem_nhds hp.1)
      (hp.2.eventually (hG.contMDiff.contMDiffAt.of_le (by simp)))
  have hne : ∀ p ∈ P,
      signedArea (bandDeriv G p ((1 : ℝ), (0 : ℝ))) (bandDeriv G p ((0 : ℝ), (1 : ℝ))) ≠ 0 :=
    fun p hp => Isotopy.signedArea_unit_ne_zero (hG.bandDeriv_injective hp)
  have hcov : P ⊆ {p | p ∈ P ∧ oP.PreservesAt oS G p} ∪ {p | p ∈ P ∧ oP.PreservesAt (-oS) G p} :=
    fun p hp => (hne p hp).lt_or_gt.symm.imp (fun h => ⟨hp, hpos p h⟩) fun h => ⟨hp, hneg p h⟩
  have hconn : IsPreconnected P := by
    have : P = univ ×ˢ Ioo (-1 : ℝ) 1 := by
      ext p
      simp [P, abs_lt]
    rw [this]
    exact (convex_univ.prod (convex_Ioo _ _)).isPreconnected
  rcases hconn.subset_or_subset (hopen oS) (hopen (-oS))
    (disjoint_left.2 fun p h h' => h.2.not_neg h'.2) hcov with h | h
  · exact Or.inl fun p hp => ((hne p hp).lt_or_gt).resolve_left fun hlt =>
      (h hp).2.not_neg (hneg p hlt)
  · exact Or.inr fun p hp => ((hne p hp).lt_or_gt).resolve_right fun hgt =>
      (hpos p hgt).not_neg (h hp).2

omit [RiemannSurface S] in
/-- A band run backwards along its core is a band, of the opposite orientation. -/
theorem isBand_flip {G : ℝ × ℝ → S} (hG : IsBand G) :
    IsBand (fun p : ℝ × ℝ => G (-p.1, p.2)) ∧ ∀ p : ℝ × ℝ, |p.2| < 1 →
      signedArea (bandDeriv (fun p : ℝ × ℝ => G (-p.1, p.2)) p ((1 : ℝ), (0 : ℝ)))
          (bandDeriv (fun p : ℝ × ℝ => G (-p.1, p.2)) p ((0 : ℝ), (1 : ℝ))) =
        -signedArea (bandDeriv G (-p.1, p.2) ((1 : ℝ), (0 : ℝ)))
          (bandDeriv G (-p.1, p.2) ((0 : ℝ), (1 : ℝ))) := by
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) with hL
  have hL' : ∀ p : ℝ × ℝ, L p = (-p.1, p.2) := fun p => rfl
  have hfun : (fun p : ℝ × ℝ => G (-p.1, p.2)) = G ∘ L := rfl
  refine ⟨⟨?_, fun s t => ?_, fun p hp => ?_, fun p q hp hq e => ?_⟩, fun p hp => ?_⟩
  · rw [hfun]
    exact hG.contMDiff.comp L.contDiff.contMDiff
  · rw [show -(s + 2 * π) = -s + ((-1 : ℤ) : ℝ) * (2 * π) by push_cast; ring]
    exact hG.periodic_int _ _ _
  · rw [hfun]
    exact (L.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt _ hp)
  · obtain ⟨h2, k, hk⟩ := hG.injective (-p.1, p.2) (-q.1, q.2) hp hq e
    simp only at h2 hk
    exact ⟨h2, -k, by push_cast; linarith⟩
  · have hd : HasFDerivAt L (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := L.hasFDerivAt
    have hc : bandDeriv (fun p : ℝ × ℝ => G (-p.1, p.2)) p =
        (bandDeriv G (-p.1, p.2)).comp (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
      rw [hfun, bandDeriv, bandDeriv,
        mfderiv_comp p ((hG.isLocalDiffeomorphAt (L p) hp).mdifferentiableAt (by simp))
          hd.hasMFDerivAt.mdifferentiableAt, hd.hasMFDerivAt.mfderiv]
      rfl
    rw [hc]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL']
    rw [Isotopy.signedArea_map (bandDeriv G (-p.1, p.2)) (-1, (0 : ℝ)) (-0, (1 : ℝ))]
    simp

/-- **Positive bands.**  Disjoint circles off a closed set are the cores of disjoint positive
bands off that set. -/
theorem exists_positive_bands [CompactSpace S] {n : Type*} [Finite n] {γ : n → ℝ → S}
    (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ i)) (hper : ∀ i, Periodic (γ i) (2 * π))
    (hne : ∀ i s, curveVelocity (γ i) s ≠ 0)
    (hinj : ∀ i s t, γ i s = γ i t → ∃ k : ℤ, s - t = k * (2 * π))
    (hdis : Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) {K : Set S} (hK : IsClosed K)
    (hKγ : ∀ i, Disjoint (range (γ i)) K) :
    ∃ G : n → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 →
        0 < signedArea (bandDeriv (G i) p ((1 : ℝ), (0 : ℝ)))
          (bandDeriv (G i) p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ i, range (fun s => G i (s, 0)) = range (γ i)) ∧
      (∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ K) ∧
      ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j := by
  classical
  obtain ⟨G, hG, hG0, hGK, hGd⟩ := Isotopy.exists_isBand hγ hper hne hinj hdis hK hKγ
  set H : n → ℝ × ℝ → S := fun i =>
    if ∀ p : ℝ × ℝ, |p.2| < 1 →
        0 < signedArea (bandDeriv (G i) p ((1 : ℝ), (0 : ℝ)))
          (bandDeriv (G i) p ((0 : ℝ), (1 : ℝ))) then G i
    else fun p => G i (-p.1, p.2) with hH
  have key : ∀ i (p : ℝ × ℝ), ∃ p' : ℝ × ℝ, p'.2 = p.2 ∧ H i p = G i p' := fun i p => by
    simp only [hH]
    split_ifs
    exacts [⟨p, rfl, rfl⟩, ⟨(-p.1, p.2), rfl, rfl⟩]
  refine ⟨H, fun i => ?_, fun i p hp => ?_, fun i => ?_, fun i p hp => ?_,
    fun i j p q hp hq e => ?_⟩
  · simp only [hH]
    split_ifs
    exacts [hG i, (isBand_flip (hG i)).1]
  · simp only [hH]
    split_ifs with h
    · exact h p hp
    · rw [(isBand_flip (hG i)).2 p hp, neg_pos]
      exact ((forall_pos_or_forall_neg (hG i)).resolve_left h) _ hp
  · simp only [hH]
    split_ifs
    · exact congrArg range (funext (hG0 i))
    · simp only [hG0]
      exact ((Equiv.neg ℝ).surjective.range_comp (γ i))
  · obtain ⟨p', hp', e⟩ := key i p
    rw [e]
    exact hGK i p' (hp'.symm ▸ hp)
  · obtain ⟨p', hp', e₁⟩ := key i p
    obtain ⟨q', hq', e₂⟩ := key j q
    exact hGd i j p' q' (hp'.symm ▸ hp) (hq'.symm ▸ hq) (e₁.symm.trans (e.trans e₂))

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- **What a push leaves is connected.**  A push in local coordinates `G` on `W`, compatible with
their identifications and trivial outside the closed set `K`, which carries a preconnected set
`A` onto its subset `B` and fixes it, makes `B` preconnected. -/
theorem isPreconnected_of_push {E : Type*} [TopologicalSpace E] {G : E → S} {W : Set E}
    (hW : IsOpen W) (hG : ∀ x ∈ W, 𝓝 (G x) ≤ map G (𝓝 x)) {f : E → E}
    (hf : ∀ x ∈ W, ContinuousAt (G ∘ f) x)
    (hcompat : ∀ x ∈ W, ∀ y ∈ W, G x = G y → G (f x) = G (f y)) {K : Set S} (hK : IsClosed K)
    (hfK : ∀ x ∈ W, G x ∉ K → G (f x) = G x) {A B : Set S} (hA : IsPreconnected A)
    (hBA : B ⊆ A) (hAK : A ∩ K ⊆ G '' W) (hmove : ∀ x ∈ W, G x ∈ A → G (f x) ∈ B)
    (hfix : ∀ x ∈ W, G x ∈ B → G (f x) = G x) (hout : ∀ y ∈ A, y ∉ G '' W → y ∈ B) :
    IsPreconnected B := by
  classical
  set r : S → S := fun y => if h : ∃ x ∈ W, G x = y then G (f h.choose) else y with hr
  have hrG : ∀ x ∈ W, r (G x) = G (f x) := fun x hx => by
    have h : ∃ x' ∈ W, G x' = G x := ⟨x, hx, rfl⟩
    simp only [hr, dif_pos h]
    exact hcompat _ h.choose_spec.1 _ hx h.choose_spec.2
  have hrout : ∀ y, y ∉ G '' W → r y = y := fun y hy => dif_neg hy
  have hc : ContinuousOn r A := by
    refine fun y hy => ContinuousAt.continuousWithinAt ?_
    by_cases hyW : y ∈ G '' W
    · obtain ⟨x, hx, rfl⟩ := hyW
      refine Tendsto.mono_left ?_ (hG x hx)
      rw [tendsto_map'_iff, hrG x hx]
      refine Tendsto.congr' ?_ (hf x hx)
      filter_upwards [hW.mem_nhds hx] with z hz using (hrG z hz).symm
    · have hyK : y ∉ K := fun h => hyW (hAK ⟨hy, h⟩)
      refine continuousAt_id.congr ?_
      filter_upwards [hK.isOpen_compl.mem_nhds hyK] with z hz
      by_cases hzW : z ∈ G '' W
      · obtain ⟨x, hx, rfl⟩ := hzW
        rw [hrG x hx, hfK x hx hz]
        rfl
      · exact (hrout z hzW).symm
  have himg : r '' A = B := by
    refine Subset.antisymm ?_ fun y hy => ⟨y, hBA hy, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      by_cases hyW : y ∈ G '' W
      · obtain ⟨x, hx, rfl⟩ := hyW
        rw [hrG x hx]
        exact hmove x hx hy
      · rw [hrout y hyW]
        exact hout y hy hyW
    · by_cases hyW : y ∈ G '' W
      · obtain ⟨x, hx, rfl⟩ := hyW
        rw [hrG x hx, hfix x hx hy]
      · exact hrout y hyW
  exact himg ▸ hA.image r hc

/-- The push of a height out of the interval `|t| < a`. -/
def pushOut (a t : ℝ) : ℝ :=
  if t < 0 then min t (-a) else max t a

/-- The push is continuous off zero. -/
theorem continuousAt_pushOut (a : ℝ) {t : ℝ} (ht : t ≠ 0) : ContinuousAt (pushOut a) t := by
  rcases ht.lt_or_gt with h | h
  · refine ContinuousAt.congr (f := fun s => min s (-a))
      (continuousAt_id.min continuousAt_const) ?_
    filter_upwards [eventually_lt_nhds h] with s hs using (if_pos hs).symm
  · refine ContinuousAt.congr (f := fun s => max s a)
      (continuousAt_id.max continuousAt_const) ?_
    filter_upwards [eventually_gt_nhds h] with s hs using (if_neg hs.not_gt).symm

/-- The push leaves the interval. -/
theorem le_abs_pushOut (a t : ℝ) : a ≤ |pushOut a t| := by
  unfold pushOut
  split_ifs
  · exact le_trans (le_neg.1 (min_le_right t (-a))) (neg_le_abs _)
  · exact le_trans (le_max_right t a) (le_abs_self _)

/-- Outside the interval the push does nothing. -/
theorem pushOut_of_le {a t : ℝ} (h : a ≤ |t|) : pushOut a t = t := by
  unfold pushOut
  split_ifs with h0
  · exact min_eq_left (by rw [abs_of_neg h0] at h; linarith)
  · exact max_eq_left (by rwa [abs_of_nonneg (not_lt.1 h0)] at h)

/-- The push stays below any bound above the interval. -/
theorem abs_pushOut_lt {a t c : ℝ} (ha : 0 < a) (hac : a < c) (ht : |t| < c) :
    |pushOut a t| < c := by
  rcases le_or_gt a |t| with h | h
  · rwa [pushOut_of_le h]
  · unfold pushOut
    split_ifs
    · rw [min_eq_right (by linarith [(abs_lt.1 h).1]), abs_neg, abs_of_pos ha]
      exact hac
    · rw [max_eq_right (abs_lt.1 h).2.le, abs_of_pos ha]
      exact hac

variable {t : ℕ}

omit [RiemannSurface S] in
/-- **Thickening circles to strips.**  If the surface cut along the cores of disjoint bands and a
set off the bands is preconnected, so is the surface cut along strips of the bands and that
set. -/
theorem isPreconnected_diff_strips [T2Space S] {G : Fin t → ℝ × ℝ → S} (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {D : Set S}
    (hD : ∀ i (p : ℝ × ℝ), |p.2| < 1 → G i p ∉ D) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hconn : IsPreconnected ((⋃ i, range fun s => G i (s, 0)) ∪ D)ᶜ) :
    IsPreconnected ((⋃ i, G i '' {p | |p.2| < a}) ∪ D)ᶜ := by
  set W : Set (Fin t × ℝ × ℝ) := {x | |x.2.2| < 1 ∧ x.2.2 ≠ 0} with hW
  have hWo : IsOpen W :=
    (isOpen_lt (continuous_snd.snd).abs continuous_const).inter
      (isOpen_ne.preimage continuous_snd.snd)
  set K : Set S := ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-a) a) with hKdef
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image (hG i).contMDiff.continuous).isClosed
  have hKmem : ∀ i (p : ℝ × ℝ), |p.2| ≤ a → G i p ∈ K := fun i p hp => by
    obtain ⟨y, hy, e⟩ := Periodic.exists_mem_Ico₀ (f := fun s => G i (s, p.2))
      (fun s => (hG i).periodic s p.2) Real.two_pi_pos p.1
    exact mem_iUnion.2 ⟨i, (y, p.2), ⟨Ico_subset_Icc_self hy, abs_le.1 hp⟩, e.symm⟩
  refine isPreconnected_of_push (G := fun x : Fin t × ℝ × ℝ => G x.1 x.2) hWo (fun x hx => ?_)
    (f := fun x => (x.1, x.2.1, pushOut a x.2.2)) (fun x hx => ?_) (fun x hx y hy e => ?_) hK
    (fun x hx hxK => ?_) hconn ?_ ?_ (fun x hx hxA => ?_) (fun x hx hxB => ?_) (fun y hy hyW => ?_)
  · obtain ⟨Φ, hpΦ, hΦ⟩ := (hG x.1).isLocalDiffeomorphAt x.2 hx.1
    have h1 : map (G x.1) (𝓝 x.2) = 𝓝 (G x.1 x.2) := by
      rw [Filter.map_congr (hΦ.eventuallyEq_of_mem (Φ.open_source.mem_nhds hpΦ)), hΦ hpΦ]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hpΦ
    show 𝓝 (G x.1 x.2) ≤ map (fun y : Fin t × ℝ × ℝ => G y.1 y.2) (𝓝 (x.1, x.2))
    rw [← h1, nhds_prod_eq (x := x.1) (y := x.2), nhds_discrete (Fin t), Filter.pure_prod,
      Filter.map_map]
    rfl
  · refine ((hG x.1).contMDiff.continuous.continuousAt.comp
      ((continuous_snd.fst.continuousAt).prodMk (ContinuousAt.comp (x := x) (g := pushOut a)
        (f := fun y : Fin t × ℝ × ℝ => y.2.2) (continuousAt_pushOut a hx.2)
        continuous_snd.snd.continuousAt))).congr ?_
    filter_upwards [(continuous_fst.tendsto x).eventually
      ((isOpen_discrete ({x.1} : Set (Fin t))).mem_nhds rfl)] with y hy
    show G x.1 (y.2.1, pushOut a y.2.2) = G y.1 (y.2.1, pushOut a y.2.2)
    rw [show y.1 = x.1 from hy]
  · have hne := hd _ _ _ _ hx.1 hy.1 e
    show G x.1 (x.2.1, pushOut a x.2.2) = G y.1 (y.2.1, pushOut a y.2.2)
    rw [hne] at e ⊢
    obtain ⟨h2, k, hk⟩ := (hG y.1).injective _ _ hx.1 hy.1 e
    rw [show x.2.1 = y.2.1 + k * (2 * π) by linarith, h2, (hG y.1).periodic_int]
  · show G x.1 (x.2.1, pushOut a x.2.2) = G x.1 x.2
    rw [pushOut_of_le]
    exact le_of_not_ge fun h => hxK (hKmem x.1 x.2 h)
  · refine compl_subset_compl.2 (union_subset_union_left _ (iUnion_mono fun i => ?_))
    rintro _ ⟨s, rfl⟩
    exact ⟨(s, 0), by simpa using ha, rfl⟩
  · rintro y ⟨hyA, hyK⟩
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hyK
    refine ⟨(i, p), ⟨(abs_le.2 hp.2).trans_lt ha1, fun h0 => hyA (Or.inl ?_)⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, p.1, congrArg (G i) (Prod.ext rfl h0.symm)⟩
  · rintro (h | h)
    · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
      have hlt : |pushOut a x.2.2| < 1 := abs_pushOut_lt ha ha1 hx.1
      obtain rfl := hd _ _ _ _ (hp.trans ha1) hlt e
      have h2 := ((hG _).injective _ _ (hp.trans ha1) hlt e).1
      replace hp : |p.2| < a := hp
      rw [h2] at hp
      exact (le_abs_pushOut a x.2.2).not_gt hp
    · exact hD _ _ (abs_pushOut_lt ha ha1 hx.1) h
  · show G x.1 (x.2.1, pushOut a x.2.2) = G x.1 x.2
    rw [pushOut_of_le]
    exact le_of_not_gt fun h => hxB (Or.inl (mem_iUnion.2 ⟨x.1, x.2, h, rfl⟩))
  · refine fun h => h.elim (fun h => ?_) fun h => hy (Or.inr h)
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
    refine hyW ⟨(i, p), ⟨hp.trans ha1, fun h0 => hy (Or.inl ?_)⟩, rfl⟩
    exact mem_iUnion.2 ⟨i, p.1, congrArg (G i) (Prod.ext rfl h0.symm)⟩

end FloerAnalysis.Surgery
