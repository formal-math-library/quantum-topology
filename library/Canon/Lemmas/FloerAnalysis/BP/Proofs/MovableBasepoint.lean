/-
A second basepoint of a knot diagram may be moved inside its region and out of the way of moves.
-/
import Canon.Bridge.Proofs.Heegaard.KnotFlowNice
import Canon.Lemmas.FloerAnalysis.BP.HeightSquash

/-!
# Moving the second basepoint out of the way

In a diagram read off from a flow which carries a knot, the second basepoint may be put anywhere
in a connected open set which avoids the curves and the first basepoint. So it can leave the
compact support of a finger move and the image of a slightly smaller site of a band slide, and
the moves which make the diagram nice with respect to the first basepoint alone never cross it.

## Main results

* `FloerAnalysis.isReadFromKnotFlow_move`: the second basepoint moves inside such a set.
* `FloerAnalysis.exists_point_off_compact`: a point of a finger chart leaves a compact set.
* `FloerAnalysis.exists_smaller_site`: a smaller site with the same bands at the two circles, and
  a point outside it joined to a given point off the curves.
-/

noncomputable section

open Set Filter Function Module
open scoped Manifold ContDiff Topology

namespace FloerAnalysis

open Canon Canon.Floer.Heegaard

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : ManifoldOrientation (𝓡 2) S} {m k : ℕ}

/-- A connected open set off the circles and off the first point carries the second point to any
other of its points, keeping the diagram read off from a flow which carries the knot. -/
theorem isReadFromKnotFlow_move {M : ClosedOrientedManifold 3} {K : Circle → M.carrier}
    {a b : Fin m → Set S} {w z z' : S} (h : IsReadFromKnotFlow o M K a b w z) {U : Set S}
    (hUo : IsOpen U) (hUc : IsPreconnected U) (hUa : ∀ i, Disjoint U (a i))
    (hUb : ∀ i, Disjoint U (b i)) (hw : w ∉ U) (hz : z ∈ U) (hz' : z' ∈ U) :
    IsReadFromKnotFlow o M K a b w z' := by
  obtain ⟨g, hg, hgz⟩ := exists_isIsotopicToIdIn_apply_eq (n := 2) hUo hUc hz hz'
  obtain ⟨φ, rfl⟩ := hg.exists_diffeomorph
  obtain ⟨H, mid, e, p, q, hK, ho, ha, hb, hwe, hze⟩ := h
  have hfix : ∀ A : Set S, Disjoint U A → φ '' A = A := fun A hA =>
    (image_congr fun x hx => hg.apply_of_notMem fun hxU => disjoint_left.1 hA hxU hx).trans
      (image_id' A)
  refine ⟨H, mid, e.trans φ, p, q, hK, ?_, fun i => ?_, fun i => ?_, ?_, ?_⟩
  · exact hg.isCompactlyIsotopicToId.isOrientationPreserving.comp ho
      (φ.contMDiff.mdifferentiable (by simp)) (e.contMDiff.mdifferentiable (by simp))
  · rw [Diffeomorph.coe_trans, image_comp, ← ha i, hfix _ (hUa i)]
  · exact (hfix _ (hUb i)).symm.trans ((congrArg (image φ) (hb i)).trans (image_image φ e _))
  · rw [Diffeomorph.coe_trans, comp_apply, ← hwe, hg.apply_of_notMem hw]
  · rw [Diffeomorph.coe_trans, comp_apply, ← hze, hgz]

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The component of a point in an open set of a surface is open. -/
theorem isOpen_connectedComponentIn_surface {V : Set S} (hV : IsOpen V) {x : S} :
    IsOpen (connectedComponentIn V x) :=
  haveI := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  hV.connectedComponentIn

omit [T2Space S] in
/-- A point off the curves in a finger chart is joined, inside the chart and off the curves, to
points outside any compact part of the chart. -/
theorem exists_point_off_compact {c : CurveSystem S m k} (χ : c.FingerChart o) {K : Set S}
    (hK : IsCompact K) (hKs : K ⊆ χ.chart.source) {z : S} (hzs : z ∈ χ.chart.source)
    (hz : z ∈ c.complement) :
    ∃ z', z' ∉ K ∧ z' ∈ connectedComponentIn (χ.chart.source ∩ c.complement) z := by
  set v : EuclideanSpace ℝ (Fin 2) := χ.chart z
  set e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set l : ℝ → S := fun t => χ.chart.symm (v + t • e)
  have hl : Continuous l := χ.continuous_symm.comp (by fun_prop)
  have hsub : range l ⊆ χ.chart.source ∩ c.complement := by
    rintro _ ⟨t, rfl⟩
    have hs : l t ∈ χ.chart.source := χ.symm_mem_source _
    have hco : χ.chart (l t) 1 = v 1 := by simp [l, e, χ.apply_symm]
    refine ⟨hs, fun hmem => hz ?_⟩
    rcases hmem with ha | hb
    · exact Or.inl ((χ.alpha_iff z hzs).2 (hco ▸ (χ.alpha_iff _ hs).1 ha))
    · exact Or.inr ((χ.beta_iff z hzs).2 (hco ▸ (χ.beta_iff _ hs).1 hb))
  have hzl : z ∈ range l := ⟨0, by simp [l, v, χ.chart.left_inv hzs]⟩
  obtain ⟨R, hR⟩ := (hK.image_of_continuousOn
    (χ.chart.continuousOn.mono hKs)).isBounded.exists_norm_le
  refine ⟨l (|R| + ‖v‖ + 1), fun hmem => ?_,
    (isPreconnected_range hl).subset_connectedComponentIn hzl hsub (mem_range_self _)⟩
  have h := hR _ ⟨_, hmem, χ.apply_symm _⟩
  have hn : ‖(|R| + ‖v‖ + 1) • e‖ = |R| + ‖v‖ + 1 := by
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
  have h2 := norm_sub_le (v + (|R| + ‖v‖ + 1) • e) v
  rw [add_sub_cancel_left, hn] at h2
  linarith [le_abs_self R]

section Site

variable {c : CurveSystem S m k} (site : c.SlideSite o)

omit [T2Space S] in
/-- Two points of a continuous segment of a site off the curves have one component. -/
private theorem map_mem_component {T : Set (ℝ × ℝ)} (hT : IsPreconnected T)
    (hTd : T ⊆ bridgeDomain site.width) (hTc : ∀ q ∈ T, site.map q ∈ c.complement)
    {p p' : ℝ × ℝ} (hp : p ∈ T) (hp' : p' ∈ T) :
    site.map p' ∈
      connectedComponentIn (site.map '' bridgeDomain site.width ∩ c.complement) (site.map p) :=
  (hT.image _ (site.continuousOn_map.mono hTd)).subset_connectedComponentIn
    (mem_image_of_mem _ hp)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨mem_image_of_mem _ (hTd hq), hTc q hq⟩)
    (mem_image_of_mem _ hp')

omit [T2Space S] in
/-- A point of a site off the curves is joined, inside the site and off the curves, to a point
with a height off the squashed half planes and off the narrower bridges. -/
private theorem exists_far_point {z : S} (hz : z ∈ c.complement)
    (hzi : z ∈ site.map '' bridgeDomain site.width) {u v : ℝ} (hu : 1 / 2 ≤ u) (hu1 : u < 1)
    (hv : 2 < v) (hv1 : v ≤ 5 / 2) {Y : ℝ} (hY : 60 ≤ Y) :
    ∃ x y : ℝ, (x, y) ∈ bridgeDomain site.width ∧
      site.map (x, y) ∈
        connectedComponentIn (site.map '' bridgeDomain site.width ∩ c.complement) z ∧
      ((|y| = Y) ∨ (u ≤ y ∧ y ≤ v ∧ ∀ n : ℤ, site.width / 2 ≤ |x - n|)) := by
  obtain ⟨⟨x, y⟩, hq, rfl⟩ := hzi
  have hr := site.width_pos
  have hr8 := site.width_le
  have hbeta : y ≠ 0 ∧ y ≠ 3 :=
    ⟨fun h => hz (Or.inr ((site.beta_iff _ hq).2 (Or.inl h))),
      fun h => hz (Or.inr ((site.beta_iff _ hq).2 (Or.inr h)))⟩
  -- points with one coordinate `x` in a half plane
  have hlow : ∀ y' : ℝ, y' < 1 → y' ≠ 0 → y < 1 → site.map (x, y') ∈ c.complement := by
    intro y' h1 h0 hy
    have hd : (x, y') ∈ bridgeDomain site.width := Or.inl h1
    rintro (ha | hb)
    · refine hz (Or.inl ((site.alpha_iff _ hq).2 (Or.inl ⟨hy, ?_⟩)))
      rcases (site.alpha_iff _ hd).1 ha with h | h
      · exact h.2
      · exact absurd h.1 (by show ¬ 2 < y'; linarith)
    · rcases (site.beta_iff _ hd).1 hb with h | h
      · exact h0 h
      · linarith [show y' = 3 from h]
  have hhigh : ∀ y' : ℝ, 2 < y' → y' ≠ 3 → 2 < y → site.map (x, y') ∈ c.complement := by
    intro y' h1 h0 hy
    have hd : (x, y') ∈ bridgeDomain site.width := Or.inr (Or.inl h1)
    rintro (ha | hb)
    · refine hz (Or.inl ((site.alpha_iff _ hq).2 (Or.inr ⟨hy, ?_⟩)))
      rcases (site.alpha_iff _ hd).1 ha with h | h
      · exact absurd h.1 (by show ¬ y' < 1; linarith)
      · exact h.2
    · rcases (site.beta_iff _ hd).1 hb with h | h
      · linarith [show y' = 0 from h]
      · exact h0 h
  -- a vertical segment
  have hvert : ∀ I : Set ℝ, IsPreconnected I →
      (∀ t ∈ I, (x, t) ∈ bridgeDomain site.width ∧ site.map (x, t) ∈ c.complement) →
      y ∈ I → ∀ y' ∈ I, site.map (x, y') ∈
        connectedComponentIn (site.map '' bridgeDomain site.width ∩ c.complement)
          (site.map (x, y)) := by
    intro I hI hIc hy y' hy'
    refine map_mem_component site (T := Prod.mk x '' I) (hI.image _ (by fun_prop)) ?_ ?_
      ⟨y, hy, rfl⟩ ⟨y', hy', rfl⟩
    · rintro _ ⟨t, ht, rfl⟩; exact (hIc t ht).1
    · rintro _ ⟨t, ht, rfl⟩; exact (hIc t ht).2
  rcases lt_or_gt_of_ne hbeta.1 with hy | hy
  · exact ⟨x, -Y, Or.inl (by show -Y < 1; linarith), hvert (Iio 0) isPreconnected_Iio
      (fun t (ht : t < 0) => ⟨Or.inl (by show t < 1; linarith),
        hlow t (by linarith) ht.ne (by linarith)⟩) hy (-Y) (show -Y < 0 by linarith),
      Or.inl (by rw [abs_neg, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y)])⟩
  rcases lt_or_gt_of_ne hbeta.2 with hy3 | hy3
  swap
  · exact ⟨x, Y, Or.inr (Or.inl (by show 2 < Y; linarith)), hvert (Ioi 3) isPreconnected_Ioi
      (fun t (ht : 3 < t) => ⟨Or.inr (Or.inl (by show 2 < t; linarith)),
        hhigh t (by linarith) ht.ne' (by linarith)⟩) hy3 Y (show 3 < Y by linarith),
      Or.inl (abs_of_nonneg (by linarith))⟩
  by_cases hbridge : ∃ n : ℤ, |x - n| < site.width
  · obtain ⟨n, hn⟩ := hbridge
    -- the whole bridge, between the two circles, is off the curves
    set T : Set (ℝ × ℝ) := Ioo ((n : ℝ) - site.width) (n + site.width) ×ˢ Ioo (0 : ℝ) 3
    have hTd : T ⊆ bridgeDomain site.width := fun q hq =>
      Or.inr (Or.inr ⟨n, abs_sub_lt_iff.2 ⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩⟩)
    have hTc : ∀ q ∈ T, site.map q ∈ c.complement := by
      intro q hq'
      have hper : ∀ w : ℝ, site.map (q.1, w) = site.map (q.1 - n, w) := fun w => by
        simpa using site.map_add_int (q.1 - n) w n
      have hsmall : |q.1 - n| < site.width :=
        abs_sub_lt_iff.2 ⟨by linarith [hq'.1.2], by linarith [hq'.1.1]⟩
      obtain ⟨h0, h3⟩ := site.alpha_notMem _ hsmall
      rintro (ha | hb)
      · rcases (site.alpha_iff _ (hTd hq')).1 ha with h | h
        · exact h0 (hper 0 ▸ h.2)
        · exact h3 (hper 3 ▸ h.2)
      · rcases (site.beta_iff _ (hTd hq')).1 hb with h | h
        · exact hq'.2.1.ne' h
        · exact hq'.2.2.ne h
    have hxy : (x, y) ∈ T :=
      ⟨⟨by linarith [(abs_lt.1 hn).1], by linarith [(abs_lt.1 hn).2]⟩, hy, hy3⟩
    have htarget : ((n : ℝ) + 3 * site.width / 4, (3 / 2 : ℝ)) ∈ T :=
      ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩
    refine ⟨_, _, hTd htarget, map_mem_component site
      (isPreconnected_Ioo.prod isPreconnected_Ioo) hTd hTc hxy htarget,
      Or.inr ⟨by linarith, by linarith, fun l => ?_⟩⟩
    rcases eq_or_ne l n with rfl | hl
    · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      linarith
    · have h1 : (1 : ℝ) ≤ |(n : ℝ) - l| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hl.symm)
      have h2 : |(n : ℝ) - l| ≤ |(n : ℝ) + 3 * site.width / 4 - l| + |3 * site.width / 4| := by
        have := abs_sub ((n : ℝ) + 3 * site.width / 4 - l) (3 * site.width / 4)
        rwa [show (n : ℝ) + 3 * site.width / 4 - l - 3 * site.width / 4 = n - l by ring] at this
      rw [abs_of_pos (show (0 : ℝ) < 3 * site.width / 4 by positivity)] at h2
      linarith
  · push Not at hbridge
    have hhalf : ∀ n : ℤ, site.width / 2 ≤ |x - n| := fun n => le_trans (by linarith) (hbridge n)
    rcases hq with h | h | ⟨n, hn⟩
    · exact ⟨x, u, Or.inl hu1, hvert (Ioo 0 1) isPreconnected_Ioo
        (fun t ht => ⟨Or.inl ht.2, hlow t ht.2 ht.1.ne' h⟩) ⟨hy, h⟩ u ⟨by linarith, hu1⟩,
        Or.inr ⟨le_rfl, by linarith, hhalf⟩⟩
    · exact ⟨x, v, Or.inr (Or.inl hv), hvert (Ioo 2 3) isPreconnected_Ioo
        (fun t ht => ⟨Or.inr (Or.inl ht.1), hhigh t ht.1 ht.2.ne h⟩) ⟨h, hy3⟩ v
          ⟨hv, by linarith⟩,
        Or.inr ⟨by linarith, le_rfl, hhalf⟩⟩
    · exact absurd hn (not_lt.2 (hbridge n))

omit [T2Space S] in
/-- A site contains a site with the same parallels near the two circles which misses, for any
given point off the curves, some point joined to it off the curves and inside a set free of the
basepoints. -/
theorem exists_smaller_site (hopen : IsOpen c.complement) {z : S} (hz : z ∈ c.complement) :
    ∃ site' : c.SlideSite o, site'.src = site.src ∧ site'.over = site.over ∧
      site'.levelBand 0 = site.levelBand 0 ∧ site'.levelBand 3 = site.levelBand 3 ∧
      ∃ z', z' ∉ site'.map '' bridgeDomain site'.width ∧ z' ∈ c.complement ∧
        (z' = z ∨ ∃ U, IsOpen U ∧ IsPreconnected U ∧ U ⊆ c.complement ∧
          (∀ l, c.base l ∉ U) ∧ z ∈ U ∧ z' ∈ U) := by
  obtain ⟨s, hs, hs', hs0, hs3, hs1, hs2, hsY⟩ := exists_heightSquash
  have hmono : StrictMono s := strictMono_of_deriv_pos hs'
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, s q.2)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_fst.prodMk (hs.comp contDiff_snd)
  have hψd : ∀ q ∈ bridgeDomain (site.width / 2), ψ q ∈ bridgeDomain site.width := by
    rintro q (h | h | ⟨n, hn⟩)
    · exact Or.inl (show s q.2 < 1 from (hmono h).trans hs1)
    · exact Or.inr (Or.inl (show 2 < s q.2 from hs2.trans (hmono h)))
    · exact Or.inr (Or.inr ⟨n, show |q.1 - n| < site.width by linarith [site.width_pos]⟩)
  have hfd : ∀ q : ℝ × ℝ, HasFDerivAt ψ
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (deriv s q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    fun q => hasFDerivAt_fst.prodMk
      ((((hs.differentiable (by simp)) q.2).hasDerivAt).comp_hasFDerivAt q hasFDerivAt_snd)
  have hpos : ∀ q ∈ bridgeDomain (site.width / 2),
      PreservesOrientationAt (ManifoldOrientation.ofVectorSpace Nice.pairOrientation) o
        (site.map ∘ ψ) q := fun q hq => by
    unfold PreservesOrientationAt
    rw [show differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (site.map ∘ ψ) q =
      (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) site.map (ψ q)).comp (fderiv ℝ ψ q) from by
        rw [← show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ψ q = fderiv ℝ ψ q from mfderiv_eq_fderiv]
        exact mfderiv_comp q ((site.contMDiffAt _ (hψd q hq)).mdifferentiableAt (by simp))
          (hψ.contMDiff.mdifferentiableAt (by simp)), (hfd q).fderiv]
    refine PreservesOrientation.comp ?_ (site.preservesOrientationAt _ (hψd q hq))
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hs' q.2]
  have hs00 : s 0 = 0 := hs0 0 (by norm_num)
  have hs33 : s 3 = 3 := hs3 3 (by norm_num)
  let site' : c.SlideSite o :=
    { site with
      width := site.width / 2
      width_pos := half_pos site.width_pos
      width_le := by linarith [site.width_le, site.width_pos]
      map := site.map ∘ ψ
      contMDiffAt := fun q hq =>
        (site.contMDiffAt _ (hψd q hq)).comp q hψ.contMDiff.contMDiffAt
      periodic := fun x y => site.periodic x (s y)
      injective_mod := fun p hp q hq he => by
        obtain ⟨h2, h1⟩ := site.injective_mod _ (hψd p hp) _ (hψd q hq) he
        exact ⟨hmono.injective h2, h1⟩
      bijective_mfderiv := fun q hq => (hpos q hq).bijective
      preservesOrientationAt := hpos
      alpha_iff := fun q hq => by
        have hbr : ∀ w : ℝ, (w = 0 ∨ w = 3) → (1 ≤ q.2 ∧ q.2 ≤ 2) →
            site.map (q.1, w) ∉ c.alphaUnion := by
          intro w hw hmid
          obtain h | h | ⟨n, hn⟩ := hq
          · linarith
          · linarith
          have hn' : |q.1 - n| < site.width := by linarith [site.width_pos]
          obtain ⟨h0, h3⟩ := site.alpha_notMem _ hn'
          have hper : site.map (q.1, w) = site.map (q.1 - n, w) := by
            simpa using site.map_add_int (q.1 - n) w n
          rcases hw with rfl | rfl <;> rw [hper] <;> assumption
        show site.map (ψ q) ∈ c.alphaUnion ↔ (q.2 < 1 ∧ site.map (q.1, s 0) ∈ c.alphaUnion) ∨
          (2 < q.2 ∧ site.map (q.1, s 3) ∈ c.alphaUnion)
        rw [site.alpha_iff _ (hψd q hq), hs00, hs33]
        show (s q.2 < 1 ∧ site.map (q.1, 0) ∈ c.alphaUnion) ∨
          (2 < s q.2 ∧ site.map (q.1, 3) ∈ c.alphaUnion) ↔ _
        refine or_congr ⟨fun ⟨h, ha⟩ => ⟨?_, ha⟩, fun ⟨h, ha⟩ => ⟨(hmono h).trans hs1, ha⟩⟩
          ⟨fun ⟨h, ha⟩ => ⟨?_, ha⟩, fun ⟨h, ha⟩ => ⟨hs2.trans (hmono h), ha⟩⟩
        · by_contra hc
          refine hbr 0 (Or.inl rfl) ⟨not_lt.1 hc, ?_⟩ ha
          by_contra h2
          linarith [hs2.trans (hmono (not_le.1 h2))]
        · by_contra hc
          refine hbr 3 (Or.inr rfl) ⟨?_, not_lt.1 hc⟩ ha
          by_contra h1
          linarith [(hmono (not_le.1 h1)).trans hs1]
      alpha_notMem := fun x hx => by
        show site.map (x, s 0) ∉ _ ∧ site.map (x, s 3) ∉ _
        rw [hs00, hs33]
        exact site.alpha_notMem x (by linarith [site.width_pos])
      beta_iff := fun q hq => by
        refine (site.beta_iff _ (hψd q hq)).trans (or_congr ?_ ?_)
        · exact ⟨fun h => hmono.injective (h.trans hs00.symm), fun h => by
            show s q.2 = 0; rw [h, hs00]⟩
        · exact ⟨fun h => hmono.injective (h.trans hs33.symm), fun h => by
            show s q.2 = 3; rw [h, hs33]⟩
      range_src := by
        show (range fun x => site.map (x, s 0)) = _
        rw [hs00]
        exact site.range_src
      range_over := by
        show (range fun x => site.map (x, s 3)) = _
        rw [hs33]
        exact site.range_over
      base_notMem := fun l hl => site.base_notMem l <| by
        obtain ⟨q, hq, he⟩ := hl
        exact ⟨ψ q, hψd q hq, he⟩ }
  have hband : ∀ (h : ℝ), (∀ y, |y - h| ≤ 1 / 2 → s y = y) →
      site'.levelBand h = site.levelBand h := fun h hh => funext fun q => by
    show site.map (q.1, s (h + squeezeLine (1 / 2) q.2)) = _
    rw [hh _ (by simpa using (abs_squeezeLine_lt (w := 1 / 2) (by norm_num) q.2).le)]
    rfl
  refine ⟨site', rfl, rfl, hband 0 (by simpa using hs0), hband 3 hs3, ?_⟩
  by_cases hzi : z ∈ site.map '' bridgeDomain site.width
  swap
  · refine ⟨z, fun h => hzi ?_, hz, Or.inl rfl⟩
    obtain ⟨q, hq, he⟩ := h
    exact ⟨ψ q, hψd q hq, he⟩
  -- the far point
  obtain ⟨x, y, hxy, hcomp, hfar⟩ := exists_far_point site hz hzi
    (u := max (1 / 2) ((1 + s 1) / 2)) (v := min (5 / 2) ((2 + s 2) / 2)) (le_max_left _ _)
    (max_lt (by norm_num) (by linarith)) (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
    (le_refl (60 : ℝ))
  set V := site.map '' bridgeDomain site.width ∩ c.complement
  have hVo : IsOpen V := (site.isOpen_image (isOpen_bridgeDomain _) subset_rfl).inter hopen
  refine ⟨site.map (x, y), fun h => ?_, (connectedComponentIn_subset _ _ hcomp).2,
    Or.inr ⟨_, isOpen_connectedComponentIn_surface hVo, isPreconnected_connectedComponentIn,
      fun p hp => (connectedComponentIn_subset _ _ hp).2,
      fun l hl => site.base_notMem l (connectedComponentIn_subset _ _ hl).1,
      mem_connectedComponentIn ⟨hzi, hz⟩, hcomp⟩⟩
  obtain ⟨q, hq, he⟩ := h
  obtain ⟨h2, n, hn⟩ := site.injective_mod _ (hψd q hq) _ hxy he
  change s q.2 = y at h2
  change x = q.1 + n at hn
  rcases hfar with hY | ⟨hlo, hhi, hx⟩
  · exact (hsY q.2).ne (h2 ▸ hY)
  have e1 : s 1 < y := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hlo)
  have e2 : y < s 2 := lt_of_le_of_lt (hhi.trans (min_le_right _ _)) (by linarith)
  rcases hq with h | h | ⟨l, hl⟩
  · linarith [hmono h]
  · linarith [hmono h]
  · have := hx (l + n)
    rw [hn, Int.cast_add, show q.1 + n - (l + n : ℝ) = q.1 - l by ring] at this
    linarith [show |q.1 - l| < site.width / 2 from hl]

end Site

end FloerAnalysis

end
