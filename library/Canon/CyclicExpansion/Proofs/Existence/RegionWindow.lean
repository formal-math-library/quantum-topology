import Canon.CyclicExpansion.Proofs.Existence.WindowModel
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PuncturedDichotomy

/-!
# A region is a disc or is crossed by a strip that does not disconnect it

A region on one side only of its curves, one of them chosen, is looked at in the surface capped
beside that curve. If it has a second curve, the disc is moved next to that curve and a short strip
joins the two. If not, the capped side is a closed surface, so a sphere, when the region is a disc,
or it has a curve that does not separate; the disc is moved onto that curve and the rest of the
curve is the strip. In both cases the two sides of the strip are joined in the region.

## Main results

* `Canon.CurveSystem.disc_or_window`: the disc or the strip.
-/

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Canon.CurveSystem

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A point of a band whose angle runs over a whole turn is seen in the band chart only for the
chart's angle. -/
private theorem bandChart_eq_iff {T : Type} [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) T] {G : ℝ × ℝ → T} (hG : IsAnnularBand (𝓡 2) G)
    {v : EuclideanSpace ℝ (Fin 2)} {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
      (h : bandChart G v = G (t, s)) :
    v 1 = s ∧ (bandAngle (v 0) = t ∨ bandAngle (v 0) = t - 1) := by
  obtain ⟨h2, n, hn⟩ := hG.injective_mod _ _ h
  have h1 := abs_lt.1 (abs_bandAngle_lt (v 0))
  simp only at hn h2
  have hlt : -1 < (n : ℝ) ∧ (n : ℝ) < 2 := by constructor <;> linarith [ht.1, ht.2]
  have a1 : (-1 : ℤ) < n := by exact_mod_cast hlt.1
  have a2 : n < 2 := by exact_mod_cast hlt.2
  refine ⟨h2, ?_⟩
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · exact .inl (by simpa using hn.symm)
  · exact .inr (by rw [hn]; simp)

variable {C : CurveSystem X} {P : Set X} {e : Fin C.numCurves → ℝ × ℝ → X}
  (hP : P ∈ C.regions)
  (he : ∀ i, IsAnnularBand (𝓡 2) (e i) ∧ ∀ t, e i (t, 0) = C.curve i t)
  (hd : Pairwise (Disjoint on fun i => range (e i))) {i : Fin C.numCurves} (K : CapSide C P e i)

include hP he hd K

/-- The window between two curves of a region. -/
private theorem exists_window_two {j : Fin C.numCurves} (hj : j ≠ i)
    (hup : e j '' (univ ×ˢ Ioi 0) ⊆ P) (hlow : Disjoint P (e j '' (univ ×ˢ Iio 0))) :
    ∃ (w : ℝ × ℝ → X) (Γ : Set X), IsOpenEmbedding w ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w ∧ w ⁻¹' C.support = strandPair ∧ w (0, 0) ∈ P ∧
      IsPreconnected Γ ∧ Γ ⊆ P \ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
        w (0, 2) ∈ Γ ∧ w (0, -2) ∈ Γ := by
  set G : ℝ × ℝ → K.surface.carrier := K.fromX ∘ e j
  have hsee := K.range_band_subset j hj
  have hG : IsAnnularBand (𝓡 2) G := K.isAnnularBand_fromX_comp (he j).1 hsee
  have hGd : ∀ q, G q ∈ K.dom ∧ K.toX (G q) = e j q := fun q => K.fromX_mem _ (hsee ⟨q, rfl⟩)
  have hpos : ∀ q : ℝ × ℝ, 0 < q.2 → G q ∈ K.side := fun q hq =>
    (K.fromX_mem_side (hup ⟨q, ⟨trivial, hq⟩, rfl⟩)).1
  have hneg : ∀ q : ℝ × ℝ, q.2 ≤ 0 → G q ∉ K.side := fun q hq hin => by
    have hne : G q ≠ K.disc 0 := fun h => K.centre_notMem (h ▸ (hGd q).1)
    by_cases hball : G q ∈ K.disc '' closedBall 0 1
    · rw [← ball_union_sphere, image_union] at hball
      rcases hball with hball | hball
      · obtain ⟨p, hp⟩ := K.image_ball_subset ⟨_, ⟨hball, hne⟩, rfl⟩
        exact disjoint_left.1 (hd hj) ⟨q, rfl⟩ ⟨p, hp.trans (hGd q).2⟩
      · have h := K.image_sphere.subset ⟨_, hball, rfl⟩
        rw [(hGd q).2] at h
        exact band_notMem_range he hd hj q h
    · have h := (K.mem_region_iff _ hin hne).2 hball
      rw [(hGd q).2] at h
      rcases hq.lt_or_eq with hlt | h0
      · exact disjoint_left.1 hlow h ⟨q, ⟨trivial, hlt⟩, rfl⟩
      · exact (isConnected_region hP).2 h ((band_mem_support_iff he hd).2 h0)
  obtain ⟨hg, hgi⟩ := isLocalDiffeomorph_bandChart hG
  set c : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 2]
  have hgs : bandChart G '' ball c (3 / 2) ⊆ K.side := by
    rintro _ ⟨v, hv, rfl⟩
    refine hpos _ ?_
    have h := (PiLp.norm_apply_le (v - c) 1).trans_lt (mem_ball_iff_norm.1 hv)
    simp [c, Real.norm_eq_abs, abs_lt] at h
    change 0 < v 1
    linarith [h.1]
  obtain ⟨Θ, D, hΘ, hΘi, hsD, hΘs, hout⟩ :=
    K.exists_moved hg hgi c one_pos (by norm_num : (1 : ℝ) < 3 / 2) hgs
  -- the window
  set a : ℝ → ℝ := fun y => 1 / 2 * boundedStretch 1 y with hadef
  set m : ℝ → ℝ := fun y => 2 - √(1 - a y ^ 2) with hmdef
  have ha : ∀ y, |a y| < 1 / 2 := fun y => by
    rw [hadef, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    nlinarith [abs_boundedStretch_lt (k := 1) (by norm_num) y]
  have hrad : ∀ y, 3 / 4 < 1 - a y ^ 2 := fun y => by nlinarith [abs_lt.1 (ha y)]
  have hsq : ∀ y, 4 / 5 < √(1 - a y ^ 2) ∧ √(1 - a y ^ 2) ≤ 1 := fun y => by
    refine ⟨?_, Real.sqrt_le_one.2 (by nlinarith [sq_nonneg (a y)])⟩
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [hrad y]
  have hm : ∀ y, 1 ≤ m y ∧ m y < 6 / 5 := fun y => by
    constructor <;> simp only [hmdef] <;> linarith [hsq y]
  set f : ℝ → ℝ := fun x => boundedStretch (3 / 4) x + 1 / 2 with hfdef
  have hk : (1 / 2 : ℝ) < 3 / 4 := by norm_num
  have hf : ∀ x, -(1 / 4) < f x ∧ f x < 5 / 4 := fun x => by
    have := abs_lt.1 (abs_boundedStretch_lt hk x)
    constructor <;> simp only [hfdef] <;> linarith
  have hfinj : Injective f := fun x y h =>
    (strictMono_boundedStretch hk).injective (by simpa [hfdef] using h)
  obtain ⟨hV, hVi⟩ := isLocalDiffeomorph_shear (m := m) (a := fun y => bandAngle (a y)) 0
    (f := f) ((contDiff_boundedStretch hk).add contDiff_const)
    (fun x => by
      rw [hfdef, deriv_add_const]
      exact (deriv_boundedStretch_pos hk x).ne')
    (contDiff_const.sub ((contDiff_const.sub ((contDiff_const.mul
      (contDiff_boundedStretch (by norm_num))).pow 2)).sqrt
        fun y => (lt_trans (by norm_num) (hrad y)).ne'))
    (fun y => (lt_of_lt_of_le one_pos (hm y).1).ne')
    (contDiff_bandAngle.comp (contDiff_const.mul (contDiff_boundedStretch (by norm_num))))
    (fun y => by
      have h1 : HasDerivAt a (1 / 2 * deriv (boundedStretch 1) y) y :=
        (((contDiff_boundedStretch (k := 1) (by norm_num)).differentiable (by simp)
          y).hasDerivAt).const_mul _
      have h2 := ((contDiff_bandAngle.differentiable (by simp) (a y)).hasDerivAt).comp y h1
      rw [show (fun y => bandAngle (a y)) = bandAngle ∘ a from rfl, h2.deriv]
      exact mul_ne_zero (deriv_bandAngle_pos _).ne'
        (mul_ne_zero (by norm_num) (deriv_boundedStretch_pos (by norm_num) y).ne'))
    hfinj
    (strictMono_bandAngle.injective.comp fun y y' h =>
      (strictMono_boundedStretch (k := 1) (by norm_num)).injective
        (mul_left_cancel₀ (by norm_num) h))
  set V : ℝ × ℝ → ℝ × ℝ := fun p => (bandAngle (a p.2), f p.1 * m p.2) with hVdef
  have hVeq : V = Prod.swap ∘ fun p : ℝ × ℝ => (f p.1 * m p.2 + 0, bandAngle (a p.2)) :=
    funext fun p => by simp [hVdef]
  have hVl : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ V := fun p => by
    rw [hVeq]
    exact (hV p).comp (K := 𝓘(ℝ, ℝ × ℝ)) (P := ℝ × ℝ) (g := Prod.swap)
      ((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).toDiffeomorph.isLocalDiffeomorph _)
  have hs2 : ∀ p, (V p).2 < 3 / 2 := fun p => by
    simp only [hVdef]
    rcases le_or_gt 0 (f p.1) with h | h
    · nlinarith [hf p.1, hm p.2]
    · nlinarith [hf p.1, hm p.2]
  have hchart : ∀ p, G (V p) = bandChart G !₂[a p.2, (V p).2] := fun p => by
    simp [bandChart, hVdef]
  have hne : ∀ p, G (V p) ≠ bandChart G c := fun p h => by
    rw [hchart] at h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hgi h)
    simp [c] at this
    linarith [hs2 p]
  have hGD : ∀ p, G (V p) ∈ D := fun p => by
    by_cases hp : G (V p) ∈ K.side
    · exact hsD ⟨hp, hne p⟩
    · exact (hout _ (hGd _).1 hp).1
  obtain ⟨hwe, hws⟩ := exists_window_of_band hG hVl
    (by rw [hVeq]; exact Prod.swap_injective.comp hVi) (a := -(1 / 2)) (fun p => by
      have := abs_lt.1 (abs_bandAngle_lt (a p.2))
      constructor <;> simp only [hVdef] <;> linarith) hΘ hΘi hGD
  have hfl : f (-(1 / 2)) = 0 := by
    simp only [hfdef]
    rw [boundedStretch_neg_half hk]
    norm_num
  have hfr : f (1 / 2) = 1 := by
    simp only [hfdef]
    rw [boundedStretch_half hk]
    norm_num
  have hsupp : ∀ p, Θ (G (V p)) ∈ C.support ↔ p.1 = 1 / 2 ∨ p.1 = -(1 / 2) := fun p => by
    have hm0 : m p.2 ≠ 0 := (lt_of_lt_of_le one_pos (hm p.2).1).ne'
    have hl : (V p).2 = 0 ↔ p.1 = -(1 / 2) := by
      rw [hVdef]
      simp only [mul_eq_zero, hm0, or_false]
      rw [← hfinj.eq_iff (b := -(1 / 2)), hfl]
    rcases le_or_gt (V p).2 0 with hle | hgt
    · rw [(hout _ (hGd _).1 (hneg _ hle)).2, (hGd _).2, band_mem_support_iff he hd, hl]
      refine ⟨Or.inr, fun h => h.resolve_left fun h1 => ?_⟩
      have : (V p).2 = m p.2 := by simp only [hVdef, h1, hfr, one_mul]
      linarith [(hm p.2).1]
    · rw [(hΘs _ (hpos _ hgt) (hne p)).2, hchart, hgi.mem_set_image,
        mem_sphere_iff_sq zero_le_one]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, one_pow]
      have hlow' : 2 - (V p).2 > 0 := by linarith [hs2 p]
      have hiff : a p.2 ^ 2 + ((V p).2 - 2) ^ 2 = 1 ↔ (V p).2 = m p.2 := by
        refine ⟨fun h => ?_, fun h => ?_⟩
        · have : √(1 - a p.2 ^ 2) = 2 - (V p).2 := by
            rw [Real.sqrt_eq_iff_eq_sq (by nlinarith [hrad p.2]) hlow'.le]
            linear_combination -h
          simp only [hmdef]
          linarith
        · rw [h, hmdef]
          simp only
          linear_combination Real.sq_sqrt (show (0 : ℝ) ≤ 1 - a p.2 ^ 2 by linarith [hrad p.2])
      rw [hiff]
      refine ⟨fun h => .inl (hfinj ?_), fun h => ?_⟩
      · simp only [hVdef] at h
        rw [hfr]
        exact mul_right_cancel₀ hm0 (h.trans (one_mul _).symm)
      · rcases h with h | h
        · simp only [hVdef, h, hfr, one_mul]
        · exact absurd (hl.2 h) hgt.ne'
  -- two short verticals and the long horizontal
  have hin : ∀ z : ℝ × ℝ, 0 < z.2 → z.2 < 1 → G z ∈ K.side ∧ G z ≠ bandChart G c ∧
      G z ∉ bandChart G '' closedBall c 1 := fun z h0 h1 => by
    have hball : G z ∉ bandChart G '' closedBall c 1 := by
      rintro ⟨v, hv, hvz⟩
      have h2 := (hG.injective_mod _ _ hvz).1
      have h := (PiLp.norm_apply_le (v - c) 1).trans (mem_closedBall_iff_norm.1 hv)
      simp [c, Real.norm_eq_abs, abs_le] at h
      simp only at h2
      linarith [h.1]
    exact ⟨hpos z h0, fun h => hball (h ▸ ⟨c, mem_closedBall_self zero_le_one, rfl⟩), hball⟩
  set b := a 2 with hbdef
  have hamono : StrictMono a := fun x y h => mul_lt_mul_of_pos_left
    (strictMono_boundedStretch (by norm_num) h) (by norm_num)
  have haodd : ∀ y, a (-y) = -a y := fun y => by simp [hadef, boundedStretch, neg_div]
  have hb0 : 0 < bandAngle b := by
    rw [← bandAngle_zero]
    exact strictMono_bandAngle ((show a 0 = 0 by simp [hadef, boundedStretch]) ▸ hamono two_pos)
  have hb1 : bandAngle b < 2 / 5 := (abs_lt.1 (abs_bandAngle_lt b)).2
  set S : Set (ℝ × ℝ) := ({bandAngle b} ×ˢ Icc (1 / 4) (m 2 / 2) ∪
    Icc (bandAngle b) (1 - bandAngle b) ×ˢ {1 / 4}) ∪ {1 - bandAngle b} ×ˢ Icc (1 / 4) (m 2 / 2)
    with hSdef
  have hm2 := hm 2
  have hS : IsPreconnected S := by
    refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (isPreconnected_Icc.prod isPreconnected_singleton))
      (isPreconnected_singleton.prod isPreconnected_Icc)
    · exact ⟨(1 - bandAngle b, 1 / 4), .inr ⟨⟨by linarith, le_rfl⟩, rfl⟩,
        rfl, le_rfl, by linarith⟩
    · exact ⟨(bandAngle b, 1 / 4), ⟨rfl, le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩, rfl⟩
  have hSmem : ∀ z ∈ S, z.1 ∈ Icc (bandAngle b) (1 - bandAngle b) ∧ 0 < z.2 ∧ z.2 < 1 := by
    rintro ⟨t, s⟩ ((⟨rfl : t = _, hs⟩ | ⟨ht, rfl : s = _⟩) | ⟨rfl : t = _, hs⟩)
    · exact ⟨⟨le_rfl, by linarith⟩, by linarith [hs.1], by linarith [hs.2]⟩
    · exact ⟨ht, by norm_num, by norm_num⟩
    · exact ⟨⟨by linarith, le_rfl⟩, by linarith [hs.1], by linarith [hs.2]⟩
  have hf0 : f 0 = 1 / 2 := by simp [hfdef, boundedStretch]
  refine ⟨Θ ∘ G ∘ V, (Θ ∘ G) '' S, hwe, hws, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [mem_preimage, comp_apply, comp_apply, hsupp, strandPair, mem_ofPred_eq]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | h) <;> rw [h] <;> norm_num
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show p.1 ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with h | h
      exacts [.inl h, .inr h]
  · have hV0 : 0 < (V (0, 0)).2 ∧ (V (0, 0)).2 < 1 := by
      simp only [hVdef, hf0]
      constructor <;> linarith [hm 0]
    obtain ⟨h1, h2, h3⟩ := hin _ hV0.1 hV0.2
    exact (hΘs _ h1 h2).1.2 h3
  · refine hS.image _ fun z hz => ?_
    obtain ⟨h1, h2, -⟩ := hin z (hSmem z hz).2.1 (hSmem z hz).2.2
    exact ((hΘ _ (hsD ⟨h1, h2⟩)).contMDiffAt.continuousAt.comp
      hG.contMDiff.continuous.continuousAt).continuousWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hin z (hSmem z hz).2.1 (hSmem z hz).2.2
    refine ⟨(hΘs _ h1 h2).1.2 h3, ?_⟩
    rintro ⟨p, ⟨-, hp2⟩, hpz⟩
    obtain ⟨-, n, hn⟩ := hG.injective_mod _ _ (hΘi (hGD p) (hsD ⟨h1, h2⟩) hpz)
    have hlo : -bandAngle b < bandAngle (a p.2) := by
      rw [← bandAngle_neg, hbdef, ← haodd]
      exact strictMono_bandAngle (hamono (by linarith [hp2.1]))
    have hhi : bandAngle (a p.2) < bandAngle b :=
      strictMono_bandAngle (hamono (by linarith [hp2.2]))
    simp only [hVdef] at hn
    have hlt : 0 < (n : ℝ) ∧ (n : ℝ) < 1 := by
      constructor <;> linarith [(hSmem z hz).1.1, (hSmem z hz).1.2]
    have a1 : (0 : ℤ) < n := by exact_mod_cast hlt.1
    have a2 : n < 1 := by exact_mod_cast hlt.2
    omega
  · refine ⟨(bandAngle b, m 2 / 2), .inl (.inl ⟨rfl, by linarith, le_rfl⟩), ?_⟩
    simp [hVdef, hf0, hbdef]
    ring_nf
  · refine ⟨(1 - bandAngle b, m 2 / 2), .inr ⟨rfl, by linarith, le_rfl⟩, ?_⟩
    have hmeven : m (-2) = m 2 := by simp [hmdef, haodd]
    have := hG.periodic (-bandAngle b) (m 2 / 2)
    simp only [comp_apply, hVdef, hf0, hmeven, haodd, bandAngle_neg]
    rw [show (1 : ℝ) - bandAngle b = -bandAngle b + 1 by ring, this, hbdef]
    congr 2
    exact Prod.ext rfl (by ring)

omit hP he hd in
/-- The window across a capped side with a curve that does not separate it. -/
private theorem exists_window_one
    (δ : SimpleClosedCurve (𝓡 2) K.surface.carrier) (hδs : δ.range ⊆ K.side \ {K.disc 0})
    (hδc : IsPreconnected (K.side \ δ.range)) :
    ∃ (w : ℝ × ℝ → X) (Γ : Set X), IsOpenEmbedding w ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w ∧ w ⁻¹' C.support = strandPair ∧ w (0, 0) ∈ P ∧
      IsPreconnected Γ ∧ Γ ⊆ P \ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
        w (0, 2) ∈ Γ ∧ w (0, -2) ∈ Γ := by
  obtain ⟨G, hG, hcore, hGs⟩ := δ.exists_band_subset K.surface.orientation
    (U := K.side \ {K.disc 0}) (K.isOpen_side.sdiff isClosed_singleton) hδs
  have hGside : ∀ q, G q ∈ K.side := fun q => (hGs ⟨q, rfl⟩).1
  obtain ⟨hg, hgi⟩ := isLocalDiffeomorph_bandChart hG
  set cg := bandChart G 0 with hcg
  have hcgδ : cg ∈ δ.range := ⟨0, by rw [hcg]; simp [bandChart, bandAngle_zero, hcore]⟩
  -- a path on the far side, then the radius and the width
  have hcurveδ : ∀ q : ℝ × ℝ, q.2 ≠ 0 → G q ∉ δ.range := fun q hq h => by
    obtain ⟨t, ht⟩ := h
    exact hq ((hG.injective_mod _ _ ((hcore t).trans ht)).1).symm
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) K.surface.carrier
  have hopen : IsOpen (K.side \ δ.range) := K.isOpen_side.sdiff δ.isCompact_range.isClosed
  obtain ⟨γ, hγ⟩ := (hopen.isConnected_iff_isPathConnected.1
    ⟨⟨G (1 / 2, 1 / 4), hGside _, hcurveδ _ (by norm_num)⟩, hδc⟩).joinedIn
    (G (1 / 2, 1 / 4)) ⟨hGside _, hcurveδ _ (by norm_num)⟩
    (G (1 / 2, -(1 / 4))) ⟨hGside _, hcurveδ _ (by norm_num)⟩
  have hΓc : IsCompact (range γ) := isCompact_range γ.continuous
  have hΓ : ∀ y ∈ range γ, y ∈ K.side ∧ y ∉ δ.range := by
    rintro _ ⟨t, rfl⟩
    exact hγ t
  obtain ⟨ρ, hρ, hρΓ⟩ := Metric.isOpen_iff.1
    (hΓc.isClosed.isOpen_compl.preimage hg.contMDiff.continuous) 0
    fun h => (hΓ _ h).2 hcgδ
  set R := min (ρ / 3) (1 / 8) with hRdef
  have hR : 0 < R := lt_min (by linarith) (by norm_num)
  obtain ⟨u, v, -, hvo, hu, hv0, huv⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : ℝ)))
    (hΓc.isClosed.isOpen_compl.preimage hG.contMDiff.continuous) (by
      rintro ⟨t, s⟩ ⟨-, rfl : s = 0⟩ h
      exact (hΓ _ h).2 ⟨t, (hcore t).symm⟩)
  obtain ⟨η, hη, hηv⟩ := Metric.isOpen_iff.1 hvo 0 (hv0 rfl)
  set ε := min (R / 2) (η / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεR : ε ≤ R / 2 := min_le_left _ _
  have hgs : bandChart G '' ball 0 (2 * R) ⊆ K.side := by
    rintro _ ⟨z, -, rfl⟩
    exact hGside _
  obtain ⟨Θ, D, hΘ, hΘi, hsD, hΘs, -⟩ :=
    K.exists_moved hg hgi 0 hR (by linarith : R < 2 * R) hgs
  set α₀ := bandAngle (R / 2) with hα₀
  have hα₀0 : 0 < α₀ := by
    rw [hα₀, ← bandAngle_zero]
    exact strictMono_bandAngle (by linarith)
  have hα₀1 : α₀ < 2 / 5 := (abs_lt.1 (abs_bandAngle_lt _)).2
  set k := 1 / (2 * (1 - α₀)) with hkdef
  have hk : (1 / 2 : ℝ) < k := by
    rw [hkdef, div_lt_div_iff_of_pos_left one_pos two_pos (by linarith)]
    linarith
  set s : ℝ → ℝ := fun y => ε * boundedStretch 1 y with hsdef
  have hs : ∀ y, |s y| < ε := fun y => by
    rw [hsdef, abs_mul, abs_of_pos hε]
    nlinarith [abs_boundedStretch_lt (k := 1) (by norm_num) y]
  set α : ℝ → ℝ := fun y => bandAngle √(R ^ 2 - s y ^ 2) with hαdef
  have hrad : ∀ y, (R / 2) ^ 2 < R ^ 2 - s y ^ 2 := fun y => by
    have h := abs_lt.1 (hs y)
    nlinarith
  have hα : ∀ y, α₀ < α y ∧ α y < 2 / 5 := fun y => by
    refine ⟨strictMono_bandAngle ?_, (abs_lt.1 (abs_bandAngle_lt _)).2⟩
    rw [Real.lt_sqrt (by linarith)]
    exact hrad y
  set m : ℝ → ℝ := fun y => 1 - 2 * α y with hmdef
  have hm : ∀ y, 1 / 5 < m y ∧ m y < 1 - 2 * α₀ := fun y => by
    constructor <;> simp only [hmdef] <;> linarith [hα y]
  have hsc : ContDiff ℝ ∞ s := contDiff_const.mul (contDiff_boundedStretch (by norm_num))
  obtain ⟨hV, hVi⟩ := isLocalDiffeomorph_shear (f := boundedStretch k) (m := m) (a := s) (1 / 2)
    (contDiff_boundedStretch hk) (fun x => (deriv_boundedStretch_pos hk x).ne')
    (contDiff_const.sub (contDiff_const.mul (contDiff_bandAngle.comp
      ((contDiff_const.sub (hsc.pow 2)).sqrt fun y =>
        (lt_of_le_of_lt (sq_nonneg _) (hrad y)).ne'))))
    (fun y => (lt_trans (by norm_num) (hm y).1).ne') hsc
    (fun y => by
      rw [hsdef, deriv_const_mul_field']
      exact mul_ne_zero hε.ne' (deriv_boundedStretch_pos (by norm_num) y).ne')
    (strictMono_boundedStretch hk).injective
    (fun y y' h => (strictMono_boundedStretch (k := 1) (by norm_num)).injective
      (mul_left_cancel₀ hε.ne' h))
  set V : ℝ × ℝ → ℝ × ℝ := fun p => (boundedStretch k p.1 * m p.2 + 1 / 2, s p.2) with hVdef
  have hV1 : ∀ p, (V p).1 ∈ Ioo (0 : ℝ) 1 := fun p => by
    have hb := abs_boundedStretch_lt hk p.1
    have hprod : |boundedStretch k p.1 * m p.2| < 1 / 2 := by
      rw [abs_mul, abs_of_pos (lt_trans (by norm_num) (hm p.2).1)]
      have hlt : k * (1 - 2 * α₀) < 1 / 2 := by
        rw [hkdef, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by linarith)]
        linarith
      nlinarith [abs_nonneg (boundedStretch k p.1), hm p.2]
    simp only [hVdef, mem_Ioo]
    constructor <;> linarith [abs_lt.1 hprod]
  have hne : ∀ z : ℝ × ℝ, z.1 ∈ Ioo (0 : ℝ) 1 → G z ≠ cg := fun z hz h => by
    obtain ⟨t, u'⟩ := z
    rcases (bandChart_eq_iff hG hz h.symm).2 with h1 | h1 <;>
      · simp [bandAngle_zero] at h1
        linarith [hz.1, hz.2]
  have hGD : ∀ p, G (V p) ∈ D := fun p => hsD ⟨hGside _, hne _ (hV1 p)⟩
  obtain ⟨hwe, hws⟩ := exists_window_of_band hG hV hVi (a := 0)
    (fun p => by rw [zero_add]; exact hV1 p) hΘ hΘi hGD
  have hsupp : ∀ p, Θ (G (V p)) ∈ C.support ↔ p.1 = 1 / 2 ∨ p.1 = -(1 / 2) := fun p => by
    rw [(hΘs _ (hGside _) (hne _ (hV1 p))).2]
    set r := √(R ^ 2 - s p.2 ^ 2) with hrdef
    have hm0 : m p.2 ≠ 0 := (lt_trans (by norm_num) (hm p.2).1).ne'
    have hr : r ^ 2 = R ^ 2 - s p.2 ^ 2 :=
      Real.sq_sqrt (le_trans (sq_nonneg _) (hrad p.2).le)
    have hαr : α p.2 = bandAngle r := rfl
    refine ⟨fun ⟨z, hz, hzp⟩ => ?_, fun h => ?_⟩
    · rw [mem_sphere_iff_sq hR.le] at hz
      obtain ⟨h1, h2⟩ := bandChart_eq_iff hG (hV1 p) hzp
      simp only [PiLp.zero_apply, sub_zero, h1] at hz
      have hz0 : z 0 = r ∨ z 0 = -r := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
      have hx : boundedStretch k p.1 = 1 / 2 ∨ boundedStretch k p.1 = -(1 / 2) := by
        have hα' := hα p.2
        have hV' := hV1 p
        simp only [hVdef, hmdef] at h2 hV' hm0 ⊢
        rcases hz0 with h0 | h0 <;> rcases h2 with h2 | h2 <;>
          simp only [h0, bandAngle_neg, ← hαr] at h2
        · exact .inr (mul_right_cancel₀ hm0 (by linarith))
        · linarith [hV'.2]
        · linarith [hV'.1]
        · exact .inl (mul_right_cancel₀ hm0 (by linarith))
      rcases hx with hx | hx
      · exact .inl ((strictMono_boundedStretch hk).injective
        (hx.trans (boundedStretch_half hk).symm))
      · exact .inr ((strictMono_boundedStretch hk).injective
          (hx.trans (boundedStretch_neg_half hk).symm))
    · rcases h with h | h
      · refine ⟨!₂[-r, s p.2], (mem_sphere_iff_sq hR.le).2 (by simp; linarith), ?_⟩
        simp only [bandChart, Matrix.cons_val_zero, Matrix.cons_val_one, hVdef,
          h, boundedStretch_half hk, bandAngle_neg, hmdef, ← hαr]
        rw [← hG.periodic]
        congr 2
        ring
      · refine ⟨!₂[r, s p.2], (mem_sphere_iff_sq hR.le).2 (by simp; linarith), ?_⟩
        simp only [bandChart, Matrix.cons_val_zero, Matrix.cons_val_one, hVdef,
          h, boundedStretch_neg_half hk, hmdef, ← hαr]
        congr 2
        ring
  -- the long path
  have hV0 : ∀ y, V (0, y) = (1 / 2, s y) := fun y => by simp [hVdef, boundedStretch]
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hball : ∀ u' : ℝ, G (1 / 2, u') ∉ bandChart G '' closedBall 0 R := fun u' => by
    rintro ⟨z, -, hz⟩
    rcases (bandChart_eq_iff hG hhalf hz).2 with h | h <;>
      linarith [abs_lt.1 (abs_bandAngle_lt (z 0))]
  have hsmono : StrictMono s := fun x y h =>
    mul_lt_mul_of_pos_left (strictMono_boundedStretch (by norm_num) h) hε
  have hsodd : ∀ y, s (-y) = -s y := fun y => by simp [hsdef, boundedStretch, neg_div]
  have hs2 : 0 < s 2 ∧ s 2 < 1 / 4 := by
    refine ⟨(show s 0 = 0 by simp [hsdef, boundedStretch]) ▸ hsmono two_pos, ?_⟩
    linarith [(abs_lt.1 (hs 2)).2, min_le_right (ρ / 3) (1 / 8 : ℝ)]
  set S : Set K.surface.carrier := range γ ∪ G '' ({1 / 2} ×ˢ Icc (s 2) (1 / 4)) ∪
    G '' ({1 / 2} ×ˢ Icc (-(1 / 4)) (-s 2)) with hSdef
  have hS : IsPreconnected S := by
    refine IsPreconnected.union' ?_ (IsPreconnected.union' ?_ (isPreconnected_range γ.continuous)
      ((isPreconnected_singleton.prod isPreconnected_Icc).image _
        hG.contMDiff.continuous.continuousOn))
      ((isPreconnected_singleton.prod isPreconnected_Icc).image _
        hG.contMDiff.continuous.continuousOn)
    · exact ⟨_, .inl ⟨1, γ.target⟩, (1 / 2, -(1 / 4)), ⟨rfl, le_rfl, by linarith⟩, rfl⟩
    · exact ⟨_, ⟨0, γ.source⟩, (1 / 2, 1 / 4), ⟨rfl, hs2.2.le, le_rfl⟩, rfl⟩
  have hband : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε, G z ∉ range γ := fun z hz =>
    huv ⟨hu hz.1, hηv (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hz.2.1, hz.2.2, min_le_right (R / 2) (η / 2)])⟩
  have hSside : ∀ y ∈ S, y ∈ K.side ∧ y ≠ cg ∧ y ∉ bandChart G '' closedBall 0 R := by
    rintro y ((hy | ⟨⟨t, u'⟩, ⟨rfl : t = _, -⟩, rfl⟩) | ⟨⟨t, u'⟩, ⟨rfl : t = _, -⟩, rfl⟩)
    · refine ⟨(hΓ y hy).1, fun h => (hΓ y hy).2 (h ▸ hcgδ), ?_⟩
      rintro ⟨z, hz, rfl⟩
      refine hρΓ (mem_ball_zero_iff.2 ?_) hy
      linarith [mem_closedBall_zero_iff.1 hz, min_le_left (ρ / 3) (1 / 8 : ℝ)]
    · exact ⟨hGside _, hne _ hhalf, hball u'⟩
    · exact ⟨hGside _, hne _ hhalf, hball u'⟩
  refine ⟨Θ ∘ G ∘ V, Θ '' S, hwe, hws, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext p
    rw [mem_preimage, comp_apply, comp_apply, hsupp, strandPair, mem_ofPred_eq]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | h) <;> rw [h] <;> norm_num
    · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show p.1 ^ 2 = (1 / 2 : ℝ) ^ 2 by linarith) with h | h
      exacts [.inl h, .inr h]
  · rw [comp_apply, comp_apply, hV0]
    exact (hΘs _ (hGside _) (hne _ hhalf)).1.2 (hball _)
  · exact hS.image _ fun y hy => (hΘ _ (hsD ⟨(hSside y hy).1, (hSside y hy).2.1⟩)).contMDiffAt
      |>.continuousAt.continuousWithinAt
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hSside y hy
    refine ⟨(hΘs _ h1 h2).1.2 h3, ?_⟩
    rintro ⟨p, ⟨-, hp2⟩, hpy⟩
    have hy' : G (V p) = y := hΘi (hGD p) (hsD ⟨h1, h2⟩) hpy
    have hlo : -s 2 < s p.2 := by rw [← hsodd]; exact hsmono (by linarith [hp2.1])
    have hhi : s p.2 < s 2 := hsmono (by linarith [hp2.2])
    rcases hy with (hy | ⟨z, ⟨-, hz⟩, rfl⟩) | ⟨z, ⟨-, hz⟩, rfl⟩
    · exact hband (V p) ⟨⟨(hV1 p).1.le, (hV1 p).2.le⟩, (abs_lt.1 (hs p.2)).1.le,
        (abs_lt.1 (hs p.2)).2.le⟩ (hy' ▸ hy)
    all_goals
      have h := (hG.injective_mod _ _ hy').1
      simp only [hVdef] at h
    · linarith [hz.1]
    · linarith [hz.2]
  · exact ⟨_, .inl (.inr ⟨(1 / 2, s 2), ⟨rfl, le_rfl, hs2.2.le⟩, rfl⟩), by simp [hV0]⟩
  · exact ⟨_, .inr ⟨(1 / 2, -s 2), ⟨rfl, by linarith, le_rfl⟩, rfl⟩, by simp [hV0, hsodd]⟩

omit hP he hd in
/-- The disc, when the closed capped side is a sphere. -/
private theorem exists_disc (hcl : IsClosed K.side)
    {φ : EuclideanSpace ℝ (Fin 2) → K.surface.carrier} (hφl : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ φ)
    (hφi : Injective φ) (hφr : range φ = K.side \ {K.disc 0}) :
    ∃ (f : ℂ → X) (ρ : ℝ), 1 < ρ ∧ IsOpenEmbedding ((ball (0 : ℂ) ρ).domRestrict f) ∧
      f '' sphere 0 1 = (C.curve i).range ∧ f '' ball 0 1 = P ∧
      ∀ j ≠ i, Disjoint (C.curve j).range (f '' ball 0 ρ) := by
  let U : TopologicalSpace.Opens K.surface.carrier := ⟨K.side, K.isOpen_side⟩
  let T := K.surface.part U hcl
  have hUv := U.isLocalDiffeomorph_val (I := 𝓡 2) (n := ∞)
  have : ConnectedSpace T.carrier := isConnected_iff_connectedSpace.1
    ⟨⟨_, K.range_disc_subset ⟨0, rfl⟩⟩, K.isPreconnected_side⟩
  have hlift : ∀ {h : EuclideanSpace ℝ (Fin 2) → K.surface.carrier},
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ h → ∀ hm : ∀ v, h v ∈ U,
      IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (fun v => (⟨h v, hm v⟩ : T.carrier)) := fun {h} hl hm v =>
    IsLocalDiffeomorphAt.of_comp (g := fun v => (⟨h v, hm v⟩ : T.carrier)) (z := v) (hUv _)
      ((hl.contMDiff.continuous.subtype_mk hm).continuousAt) (hl v)
  have hcm : ∀ v, K.disc v ∈ U := fun v => K.range_disc_subset ⟨v, rfl⟩
  have hφm : ∀ v, φ v ∈ U := fun v => (hφr.subset ⟨v, rfl⟩).1
  obtain ⟨g, hg, hgi, hgc, hgs, hgb⟩ := exists_planeChart_compl_ball (W := T)
    (q := ⟨K.disc 0, hcm 0⟩) (hlift hφl hφm) (fun v w h => hφi (congrArg Subtype.val h))
    (by
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨v, hv⟩ h
        exact (hφr.subset ⟨v, rfl⟩).2 (congrArg Subtype.val (hv.trans h))
      · intro h
        obtain ⟨v, hv⟩ := hφr.symm.subset ⟨hy, fun h' => h (Subtype.ext h')⟩
        exact ⟨v, Subtype.ext hv⟩)
    (hlift K.isLocalDiffeomorph_disc hcm) (fun v w h => K.injective_disc (congrArg Subtype.val h))
    rfl one_pos
  set g' : EuclideanSpace ℝ (Fin 2) → K.surface.carrier := Subtype.val ∘ g
  have hg' : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ g' := fun v =>
    (hg v).comp (K := 𝓡 2) (P := K.surface.carrier) (hUv _)
  have hg'side : ∀ v, g' v ∈ K.side := fun v => (g v).2
  have hcompl : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))} (y : T.carrier),
      y ∈ (fun v => (⟨K.disc v, hcm v⟩ : T.carrier)) '' s ↔ y.1 ∈ K.disc '' s := fun {s} y =>
    ⟨fun ⟨v, hv, h⟩ => ⟨v, hv, congrArg Subtype.val h⟩,
      fun ⟨v, hv, h⟩ => ⟨v, hv, Subtype.ext h⟩⟩
  have himg : ∀ {s : Set (EuclideanSpace ℝ (Fin 2))} {y}, y ∈ g' '' s ↔
      ∃ hy : y ∈ K.side, (⟨y, hy⟩ : T.carrier) ∈ g '' s := fun {s y} =>
    ⟨fun ⟨v, hv, h⟩ => ⟨h ▸ hg'side v, v, hv, Subtype.ext h⟩,
      fun ⟨_, v, hv, h⟩ => ⟨v, hv, congrArg Subtype.val h⟩⟩
  have hc3 : ∀ y, y ∈ g' '' closedBall 0 3 ↔ y ∈ K.side ∧ y ∉ K.disc '' ball 0 1 := fun y => by
    rw [himg, hgc]
    simp only [mem_compl_iff, hcompl, exists_prop]
  have hb3 : ∀ y, y ∈ g' '' ball 0 3 ↔ y ∈ K.side ∧ y ∉ K.disc '' closedBall 0 1 := fun y => by
    rw [himg, hgb]
    simp only [mem_compl_iff, hcompl, exists_prop]
  have hs3 : g' '' sphere 0 3 = K.disc '' sphere 0 1 := by
    ext y
    rw [himg, hgs]
    simp only [hcompl, exists_prop]
    exact ⟨fun h => h.2, fun h => ⟨K.range_disc_subset (image_subset_range _ _ h), h⟩⟩
  -- a slightly larger disc misses the centre
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3) := isCompact_closedBall 0 3
  obtain ⟨η, hη, hηsub⟩ := hK.exists_thickening_subset_open
    (isClosed_singleton.isOpen_compl.preimage hg'.contMDiff.continuous) fun v hv h =>
      ((hc3 _).1 ⟨v, hv, h⟩).2 ⟨0, mem_ball_self one_pos, rfl⟩
  have hlarge : ball (0 : EuclideanSpace ℝ (Fin 2)) (3 + η) ⊆ g' ⁻¹' {K.disc 0}ᶜ := by
    rw [add_comm, ← thickening_closedBall hη (by norm_num : (0 : ℝ) ≤ 3)]
    exact hηsub
  set L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let M : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => (3 : ℝ) • L z
  have hM : ∀ z, ‖M z‖ = 3 * ‖z‖ := fun z => by simp [M, norm_smul]
  have hMsurj : ∀ {r : ℝ} (v : EuclideanSpace ℝ (Fin 2)), ‖v‖ = 3 * r →
      ∃ z : ℂ, ‖z‖ = r ∧ M z = v := fun {r} v hv => by
    refine ⟨(3 : ℝ)⁻¹ • L.symm v, ?_, ?_⟩
    · rw [norm_smul, L.symm.norm_map, hv, Real.norm_of_nonneg (by norm_num)]
      ring
    · change (3 : ℝ) • L ((3 : ℝ)⁻¹ • L.symm v) = v
      rw [map_smul, L.apply_symm_apply, smul_smul]
      norm_num
  set ρ := 1 + η / 3 with hρdef
  have hρ : ∀ z ∈ ball (0 : ℂ) ρ, g' (M z) ∈ K.dom := fun z hz => by
    refine K.side_subset_dom ⟨hg'side _, hlarge (mem_ball_zero_iff.2 ?_)⟩
    rw [hM]
    linarith [mem_ball_zero_iff.1 hz]
  refine ⟨K.toX ∘ g' ∘ M, ρ, by linarith [hρdef], ?_, ?_, ?_, fun j hj => ?_⟩
  · have hhom : IsLocalHomeomorphOn K.toX K.dom := IsLocalDiffeomorphOn.isLocalHomeomorphOn
      (I := 𝓡 2) (J := 𝓡 2) (n := ∞) fun y => K.isLocalDiffeomorphAt_toX y.1 y.2
    have hMh : IsOpenEmbedding M :=
      ((Homeomorph.smulOfNeZero (3 : ℝ) (by norm_num)).isOpenEmbedding).comp
        L.toHomeomorph.isOpenEmbedding
    have hg'e : IsOpenEmbedding g' := hg'.isLocalHomeomorph.isOpenEmbedding_of_injective
      fun v w h => hgi (Subtype.ext h)
    have hdomres : IsOpenEmbedding (K.dom.domRestrict K.toX) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuousOn_iff_continuous_domRestrict.1 hhom.continuousOn)
        (injOn_iff_injective.1 K.injOn_toX) fun O hO => ?_
      obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
      rw [Set.domRestrict_eq, image_comp, Subtype.image_preimage_coe]
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← hhom.map_nhds_eq hy.1]
      exact image_mem_map ((K.isOpen_dom.inter hO').mem_nhds hy)
    refine hdomres.comp (g := K.dom.domRestrict K.toX)
      (f := fun z : ball (0 : ℂ) ρ => (⟨g' (M z), hρ z z.2⟩ : K.dom)) ?_
    exact (IsOpenEmbedding.of_comp_iff _ K.isOpen_dom.isOpenEmbedding_subtypeVal).1
      ((hg'e.comp hMh).comp isOpen_ball.isOpenEmbedding_subtypeVal)
  · rw [image_comp, image_comp, show M '' sphere 0 1 = sphere 0 3 from ?_, hs3, K.image_sphere]
    ext v
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hz ⊢
      rw [hM, hz, mul_one]
    · intro hv
      obtain ⟨z, hz, rfl⟩ := hMsurj (r := 1) v (by rw [mem_sphere_zero_iff_norm.1 hv, mul_one])
      exact ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩
  · rw [image_comp, image_comp, show M '' ball 0 1 = ball 0 3 from ?_]
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨h1, h2⟩ := (hb3 y).1 hy
        refine (K.mem_region_iff y h1 fun h => h2 ⟨0, mem_closedBall_self zero_le_one, h.symm⟩).2 h2
      · intro hx
        obtain ⟨y, hy, rfl⟩ := K.region_subset hx
        exact ⟨y, (hb3 y).2 ⟨hy.1, (K.mem_region_iff y hy.1 hy.2).1 hx⟩, rfl⟩
    · ext v
      constructor
      · rintro ⟨z, hz, rfl⟩
        rw [mem_ball_zero_iff] at hz ⊢
        rw [hM]
        linarith
      · intro hv
        obtain ⟨z, hz, rfl⟩ := hMsurj (r := ‖v‖ / 3) v (by ring)
        exact ⟨z, mem_ball_zero_iff.2 (by linarith [mem_ball_zero_iff.1 hv, hM z]), rfl⟩
  · refine disjoint_left.2 ?_
    rintro x hxj ⟨z, hz, rfl⟩
    have hne : g' (M z) ≠ K.disc 0 := fun h => K.centre_notMem (h ▸ hρ z hz)
    have hxC : K.toX (g' (M z)) ∈ C.support := mem_iUnion.2 ⟨j, hxj⟩
    have hsp := K.image_sphere.subset ⟨_, (K.mem_support_iff _ (hg'side _) hne).1 hxC, rfl⟩
    exact disjoint_left.1 (C.disjoint hj) hxj hsp

omit hP he hd K in
/-- A region on one side of each of its curves is a disc, or is crossed by a strip between two
points of them, whose two sides are joined in the rest of the region. -/
theorem disc_or_window [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X]
    (o : ManifoldOrientation (𝓡 2) X) (C : CurveSystem X)
    {P : Set X} (hP : P ∈ C.regions) (hC : 0 < C.numCurves)
    (hside : ∀ x ∈ closure P ∩ C.support, ∃ᶠ y in 𝓝[C.supportᶜ] x, y ∉ P) :
    (∃ (i : Fin C.numCurves) (f : ℂ → X) (ρ : ℝ), 1 < ρ ∧
      IsOpenEmbedding ((ball (0 : ℂ) ρ).domRestrict f) ∧
      f '' sphere 0 1 = (C.curve i).range ∧ f '' ball 0 1 = P ∧
      ∀ j ≠ i, Disjoint (C.curve j).range (f '' ball 0 ρ)) ∨
    ∃ (w : ℝ × ℝ → X) (Γ : Set X), IsOpenEmbedding w ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ w ∧ w ⁻¹' C.support = strandPair ∧ w (0, 0) ∈ P ∧
      IsPreconnected Γ ∧ Γ ⊆ P \ w '' (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
        w (0, 2) ∈ Γ ∧ w (0, -2) ∈ Γ := by
  obtain ⟨e, he, hd, hsides⟩ := C.exists_sideBands o hP hside
  obtain ⟨i, hi⟩ : ∃ i, ((C.curve i).range ∩ closure P).Nonempty := by
    by_contra h
    push Not at h
    have hcl : IsClosed P := isClosed_of_closure_subset fun y hy =>
      (closure_region_subset hP hy).resolve_right fun hs => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hs
        exact notMem_empty y ((h j) ▸ ⟨hj, hy⟩)
    have huniv := IsClopen.eq_univ ⟨hcl, isOpen_region hP⟩ (isConnected_region hP).1.nonempty
    exact (isConnected_region hP).2 (huniv.ge (mem_univ (C.curve ⟨0, hC⟩ 0)))
      (mem_iUnion.2 ⟨⟨0, hC⟩, 0, rfl⟩)
  obtain ⟨K⟩ := C.nonempty_capSide o hP he hd (hsides i hi).1 (hsides i hi).2
  by_cases hone : ∀ j ≠ i, Disjoint (C.curve j).range (closure P)
  · have hcl := K.isClosed_side hone
    let U : TopologicalSpace.Opens K.surface.carrier := ⟨K.side, K.isOpen_side⟩
    let T := K.surface.part U hcl
    have : ConnectedSpace T.carrier := isConnected_iff_connectedSpace.1
      ⟨⟨_, K.range_disc_subset ⟨0, rfl⟩⟩, K.isPreconnected_side⟩
    have hUv := U.isLocalDiffeomorph_val (I := 𝓡 2) (n := ∞)
    rcases exists_plane_or_nonseparating_curve T ⟨K.disc 0, K.range_disc_subset ⟨0, rfl⟩⟩ with
      ⟨φ, hφi, hφl, hφr⟩ | ⟨δ, hδ0, hδc⟩
    · refine .inl ⟨i, exists_disc K hcl (φ := Subtype.val ∘ φ)
        (fun v => (hφl v).comp (K := 𝓡 2) (P := K.surface.carrier) (hUv _))
        (Subtype.val_injective.comp hφi) ?_⟩
      rw [range_comp, hφr]
      ext y
      exact ⟨fun ⟨z, hz, h⟩ => ⟨h ▸ z.2, fun h' => hz (Subtype.ext (h.trans h'))⟩,
        fun h => ⟨⟨y, h.1⟩, fun h' => h.2 (congrArg Subtype.val h'), rfl⟩⟩
    · obtain ⟨δ', hδ'⟩ := δ.exists_range_eq_image (f := Subtype.val)
        (fun y _ => hUv y) Subtype.val_injective.injOn
      refine .inr (exists_window_one K δ' ?_ ?_)
      · rw [hδ']
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨z.2, fun h => hδ0 (Subtype.ext (a2 := ⟨K.disc 0, _⟩) h ▸ hz)⟩
      · rw [hδ', show K.side \ Subtype.val '' δ.range = Subtype.val '' δ.rangeᶜ by
          ext y
          exact ⟨fun h => ⟨⟨y, h.1⟩, fun h' => h.2 ⟨_, h', rfl⟩, rfl⟩,
            fun ⟨z, hz, h⟩ => ⟨h ▸ z.2, fun ⟨z', hz', h'⟩ =>
              hz (Subtype.ext (h'.trans h.symm) ▸ hz')⟩⟩]
        exact hδc.image _ continuous_subtype_val.continuousOn
  · push Not at hone
    obtain ⟨j, hj, hmeet⟩ := hone
    obtain ⟨x, hx, hxP⟩ := not_disjoint_iff.1 hmeet
    obtain ⟨hup, hlow⟩ := hsides j ⟨x, hx, hxP⟩
    exact .inr (exists_window_two hP he hd K hj hup hlow)

end Canon.CurveSystem

end
