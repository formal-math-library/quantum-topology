/-
Sided fingers at the points of a nice diagram.
-/
import Canon.Lemmas.FloerAnalysis.BP.BandDisc
import Canon.Lemmas.FloerAnalysis.BP.DiscRectangle
import Canon.Lemmas.FloerAnalysis.BP.FingerEnd
import Canon.Lemmas.FloerAnalysis.BP.SidedFinger
import Canon.Lemmas.FloerAnalysis.BP.SquareChain
import Canon.Lemmas.FloerAnalysis.IND.DiagramIndexFormula
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# Sided fingers at given points

In a diagram nice for its basepoints every point off the circles is the tip of a sided finger.
If the region of the point has a basepoint the finger is a small disc at the point.  Otherwise
the region lies to the left of a chain of squares along an upper circle, the finger is a band
along that arc, and a push inside the region brings its tip to the point.

## Main results

* `FloerAnalysis.BP.exists_chainDisc`: the band along a chain of regions.
* `FloerAnalysis.BP.exists_isSidedFinger`: the sided finger with a given tip.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Complex

noncomputable section

namespace FloerAnalysis.BP

open FloerAnalysis.Cells

/-- A point which is none of `x 1, …, x n` lies in one of the gaps. -/
theorem exists_gap_index {n : ℕ} {x : ℕ → ℝ} {t : ℝ} (ht : ∀ k, 1 ≤ k → k ≤ n → t ≠ x k) :
    ∃ k ≤ n, (k ≠ 0 → x k < t) ∧ (k ≠ n → t < x (k + 1)) := by
  refine ⟨Nat.findGreatest (fun k => x k < t) n, Nat.findGreatest_le n,
    fun h => Nat.findGreatest_of_ne_zero rfl h, fun h => ?_⟩
  have hlt := lt_of_le_of_ne (Nat.findGreatest_le (P := fun k => x k < t) n) h
  exact lt_of_le_of_ne
    (not_lt.1 (Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt)) (ht _ (by omega) hlt)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (P : CurvePair S d)

/-- The velocity of a curve run with speed `σ`. -/
theorem curveVelocity_path_affine (c : Bool) (l : Fin d) (θ σ s : ℝ) :
    curveVelocity (fun t => P.path c l (θ + σ * t)) s =
      σ • HeegaardFloer.velocity (P.curve c l) (Circle.exp (θ + σ * s)) := by
  have hg : HasDerivAt (fun t : ℝ => θ + σ * t) σ s := by
    simpa using ((hasDerivAt_id s).const_mul σ).const_add θ
  have hc := (P.isCurveFamily c).contMDiff l
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (P.path c l ∘ fun t => θ + σ * t) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (P.path c l) (θ + σ * s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => θ + σ * t) s (1 : ℝ)) :=
    mfderiv_comp_apply s (hc.mdifferentiableAt (by simp)) hg.differentiableAt.mdifferentiableAt _
  rw [← RegionIndex.curveVelocity_comp_exp hc]
  refine h.trans ?_
  rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  exact (congrArg _ (mul_comm (1 : ℝ) σ)).trans
    ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (P.path c l) (θ + σ * s) : ℝ →L[ℝ] ℂ).map_smul σ 1)

omit [RiemannSurface S] in
/-- The side of a curve depends only on the point of the circle. -/
theorem side_congr {c : Bool} {l : Fin d} {θ θ' : ℝ} (h : Circle.exp θ = Circle.exp θ')
    (v : Bool) : P.side c l θ v = P.side c l θ' v := by
  simp only [CurvePair.side, sidePoint, h]

/-- The lengths along a curve increase. -/
theorem strictMono_lenSum (e : P.Dart) : StrictMono (P.lenSum e) :=
  strictMono_nat_of_lt_succ fun k => by
    rw [CurvePair.lenSum, CurvePair.lenSum, Finset.sum_range_succ]
    linarith [(P.len_spec (P.dartMap.east^[k] e)).1]

/-- The crossings on the arc of `n + 1` edges from a dart are at the partial sums of the
lengths. -/
theorem exists_eq_lenSum {e : P.Dart} {n : ℕ} {s : ℝ} (h₀ : P.lenSum e 0 < s)
    (h₁ : s < P.lenSum e (n + 1))
    (hs : P.path (P.family e) (P.curveIndex e) (P.angleOf e + sgn (P.forward e) * s) ∈
      P.crossings) : ∃ k, 1 ≤ k ∧ k ≤ n ∧ s = P.lenSum e k := by
  classical
  have hex : ∃ k, s < P.lenSum e (k + 1) := ⟨n, h₁⟩
  set k := Nat.find hex
  have hk : s < P.lenSum e (k + 1) := Nat.find_spec hex
  have hkn : k ≤ n := Nat.find_min' hex h₁
  have hlo : P.lenSum e k ≤ s := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · rw [hk0]; exact h₀.le
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rw [show k - 1 + 1 = k by omega] at this
      exact not_lt.1 this
  rcases hlo.eq_or_lt with he | hlt
  · refine ⟨k, Nat.one_le_iff_ne_zero.2 fun h0 => ?_, hkn, he.symm⟩
    rw [h0] at he
    exact h₀.ne he
  exfalso
  obtain ⟨hf, hv, hi, he⟩ := P.path_lenSum e k
  have hno := (P.len_spec (P.dartMap.east^[k] e)).2.2 (s - P.lenSum e k) ⟨by linarith, by
    rw [CurvePair.lenSum, Finset.sum_range_succ] at hk
    rw [CurvePair.lenSum]; linarith⟩
  rw [hf, hv, hi, P.path_congr (φ := P.angleOf e + sgn (P.forward e) * s)] at hno
  · exact hno hs
  rw [Circle.exp_add, he, ← Circle.exp_add]
  congr 1
  ring

/-- An arc through crossings whose first dart does not come again is shorter than its circle. -/
theorem lenSum_sub_lt_two_pi {e : P.Dart} {n : ℕ}
    (hne : ∀ k, 1 < k → k ≤ n → P.dartMap.east^[k] e ≠ P.dartMap.east^[1] e) :
    P.lenSum e n - P.lenSum e 1 < 2 * Real.pi := by
  by_contra hlt
  rw [not_lt] at hlt
  have hmono := strictMono_lenSum P e
  have h10 := hmono (show 0 < 1 by norm_num)
  have hpi := Real.two_pi_pos
  have hexp : Circle.exp (P.angleOf e + sgn (P.forward e) * (P.lenSum e 1 + 2 * Real.pi)) =
      Circle.exp (P.angleOf (P.dartMap.east^[1] e)) := by
    rw [(P.path_lenSum e 1).2.2.2, Circle.exp_eq_exp]
    cases P.forward e
    · exact ⟨-1, by simp; ring⟩
    · exact ⟨1, by simp; ring⟩
  obtain ⟨k, hk1, hkn, hk⟩ := exists_eq_lenSum P (e := e) (n := n)
    (s := P.lenSum e 1 + 2 * Real.pi) (by linarith)
    (by linarith [hmono (Nat.lt_succ_self n)]) (by
      rw [P.path_congr hexp, ← (P.path_lenSum e 1).1, ← (P.path_lenSum e 1).2.2.1,
        P.path_angleOf]
      exact (P.dartMap.east^[1] e).1.2)
  have hk1' : 1 < k := lt_of_le_of_ne hk1 fun h => by rw [← h] at hk; linarith
  obtain ⟨hf, hv, hi, he⟩ := P.path_lenSum e k
  obtain ⟨hf₁, hv₁, hi₁, -⟩ := P.path_lenSum e 1
  refine hne k hk1' hkn (P.dart_ext ?_ (hf.trans hf₁.symm) (hv.trans hv₁.symm))
  rw [← P.path_angleOf, ← P.path_angleOf (P.dartMap.east^[1] e), hf, hf₁, hi, hi₁]
  exact P.path_congr (he.trans (hk ▸ hexp))

variable [CompactSpace S]

/-- **The band along a chain.**  Along the edges from a dart of the second family, the corner at
the first crossing not coming again, there is a disc on the box in which the second family is
the horizontal of height `-4`, the first family are the verticals at given evenly spaced points,
and the cells above are in the regions of the corners of the chain. -/
theorem exists_chainDisc (hlow : ∀ l, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P.path false l))
    (hup : ∀ l, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P.path true l)) {e : P.Dart}
    (he : P.family e = true) {n : ℕ} (hn : 1 ≤ n)
    (hne : ∀ k, 1 < k → k ≤ n → P.dartMap.east^[k] e ≠ P.dartMap.east^[1] e)
    {x : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hx : ∀ k, x (k + 1) = x k + δ) (hA : -(11 / 5) < x 1)
    (hB : x n < 3) {N : Set S} (hN : IsClosed N) (hNu : Disjoint N (P.union true)) :
    ∃ φ : ℂ → S, IsDisc φ sidedBox ∧ Disjoint (φ '' sidedBox) N ∧
      (∀ z ∈ sidedBox, (φ z ∈ P.union true ↔ z.im = -4) ∧
        (φ z ∈ P.union false ↔ ∃ k, 1 ≤ k ∧ k ≤ n ∧ z.re = x k)) ∧
      ∀ k ≤ n, ∀ t ∈ Ioo (-(11 / 5) : ℝ) 3, (k ≠ 0 → x k < t) → (k ≠ n → t < x (k + 1)) →
        φ t ∈ P.off ∧ P.regionOf (φ t) = P.cornerRegion (P.dartMap.east^[k] e) := by
  set v := P.forward e
  set σ := sgn v
  set l := P.curveIndex e
  set θe := P.angleOf e
  set L := P.lenSum e
  have hσ : σ = 1 ∨ σ = -1 := by cases h : v <;> simp [σ, h]
  have hmono : StrictMono L := strictMono_lenSum P e
  set γ : ℝ → S := fun s => P.path true l (θe + σ * s) with hγ
  have hγsm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ :=
    (hup l).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hper : Periodic γ (2 * Real.pi) := fun s => P.path_congr (by
    rw [Circle.exp_eq_exp]
    rcases hσ with h | h <;> rw [h]
    · exact ⟨1, by ring⟩
    · exact ⟨-1, by push_cast; ring⟩)
  have hγne : ∀ s, curveVelocity γ s ≠ 0 := fun s => by
    rw [hγ, curveVelocity_path_affine]
    exact smul_ne_zero (sgn_ne_zero v) ((P.isCurveFamily true).velocity_ne_zero l _)
  have hinj : ∀ s t, γ s = γ t → ∃ k : ℤ, s - t = k * (2 * Real.pi) := fun s t h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (P.eq_of_path_eq h).2
    rcases hσ with h' | h' <;> rw [h'] at hm
    · exact ⟨m, by linarith⟩
    · exact ⟨-m, by push_cast; linarith⟩
  -- the new time
  set η := (2 * Real.pi - (L n - L 1)) / 2 with hη
  have hη0 : 0 < η := by linarith [lenSum_sub_lt_two_pi P hne]
  set L' : ℕ → ℝ := fun k =>
    if k = 0 then max (L 0) (L 1 - η)
    else if k = n + 1 then min (L (n + 1)) (L 1 + 2 * Real.pi - η) else L k with hL'
  have hL'k : ∀ k, 1 ≤ k → k ≤ n → L' k = L k := fun k h1 h2 => by
    simp [hL', show k ≠ 0 by omega, show k ≠ n + 1 by omega]
  obtain ⟨θ, hθ, hθ', hθm, hθx, hθA, hθB⟩ := exists_interpolation (L := L') (x := x) (δ := δ)
    (A := -(11 / 5)) (B := 3) hn hδ hx (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [hL'k 1 le_rfl hn]
        simp only [hL', if_pos]
        exact max_lt (hmono zero_lt_one) (by linarith)
      rw [hL'k k hk0 hk]
      rcases hk.eq_or_lt with rfl | hkn
      · simp only [hL', if_neg (Nat.succ_ne_zero k), if_pos]
        exact lt_min (hmono (Nat.lt_succ_self k)) (by linarith)
      · rw [hL'k (k + 1) (by omega) hkn]
        exact hmono (Nat.lt_succ_self k)) hA hB
  simp only [hL', if_pos, if_neg (Nat.succ_ne_zero n)] at hθA hθB
  set a := θ (-(11 / 5)) with ha
  set b := θ 3 with hb
  have ha' : L 0 < a ∧ L 1 - η < a := max_lt_iff.1 hθA
  have hb' : b < L (n + 1) ∧ b < L 1 + 2 * Real.pi - η := lt_min_iff.1 hθB
  have hθk : ∀ k, 1 ≤ k → k ≤ n → θ (x k) = L k := fun k h1 h2 =>
    (hθx k h1 h2).trans (hL'k k h1 h2)
  have hxm : Monotone x := monotone_nat_of_le_succ fun k => by linarith [hx k]
  have hcr : ∀ s ∈ Icc a b, γ s ∈ P.crossings → ∃ k, 1 ≤ k ∧ k ≤ n ∧ s = L k := fun s hs h =>
    exists_eq_lenSum P (ha'.1.trans_le hs.1) (hs.2.trans_lt hb'.1) (by rw [he]; exact h)
  -- the crossing curves
  have hlow' : ∀ k : Finset.Icc 1 n, ∃ (j : Fin d) (α : ℝ) (τ : Bool),
      P.path false j α = γ (L k) ∧ 0 < signedArea (curveVelocity γ (L k))
        (curveVelocity (fun t => P.path false j (α + sgn τ * t)) 0) := fun k => by
    have hmem : γ (L k) ∈ P.union false := by
      obtain ⟨hf, -, hi, hx'⟩ := P.path_lenSum e k
      have h := P.path_angleOf (P.dartMap.east^[k] e)
      rw [hf, he, hi, P.path_congr hx'] at h
      refine (show γ (L k) ∈ P.crossings from ?_).1
      show P.path true l (θe + σ * L k) ∈ _
      rw [h]
      exact (P.dartMap.east^[(k : ℕ)] e).1.2
    obtain ⟨j, α, hα⟩ := P.exists_path_eq hmem
    obtain ⟨τ, hτ⟩ := exists_sgn_mul_pos
      (mul_ne_zero (sgn_ne_zero v) (P.crosses_not (c := true) hα.symm))
    refine ⟨j, α, τ, hα, ?_⟩
    rw [hγ, curveVelocity_path_affine, curveVelocity_path_affine, mul_zero, add_zero]
    refine hτ.trans_eq ?_
    simp only [signedArea, Complex.real_smul, mul_re, mul_im, ofReal_re, ofReal_im, conj_re,
      conj_im, Bool.not_true, σ]
    ring
  choose j α τ hα hτ using hlow'
  have : Nonempty (Finset.Icc 1 n) := ⟨⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩⟩
  obtain ⟨h, Ψ, hh, hΨ, hΨγ, hΨN, hΨm⟩ := exists_bandDisc hγsm hper hγne hinj
    (a := a) (b := b) (by linarith [ha'.2, hb'.2])
    (c := fun k t => P.path false (j k) (α k + sgn (τ k) * t))
    (fun k => (hlow (j k)).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff)
    (r := fun k => L k) (fun k => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 k.2
      rw [← hθk k h1 h2]
      exact ⟨(hθm (hA.trans_le (hxm h1))).le, (hθm ((hxm h2).trans_lt hB)).le⟩)
    (fun k => by simpa using hα k) hτ
    (fun k k' hkk => Subtype.ext (hmono.injective hkk))
    (A := P.union true) (B := P.union false) (fun s => P.path_mem_union true l _)
    (P.isClosed_union false) hN (fun k => Eventually.of_forall fun t => P.path_mem_union _ _ _)
    (fun s _ δ hδ => by
      obtain ⟨V, hV, harc⟩ := P.exists_nhd_arc true l (θe + σ * s) hδ
      filter_upwards [hV] with p hp hpA
      obtain ⟨u, hu, hpu⟩ := harc p ⟨hp, hpA⟩
      refine ⟨s + σ * u, ?_, hpu.trans (P.path_congr (congrArg _ ?_))⟩
      · rw [add_sub_cancel_left, abs_mul]
        rcases hσ with h | h <;> simp [h, hu]
      · rw [mul_add, ← mul_assoc, show σ * σ = 1 from sgn_mul_self v]; ring)
    (fun s hs hsB => by
      obtain ⟨k, hk1, hk2, rfl⟩ := hcr s hs ⟨hsB, P.path_mem_union true l _⟩
      refine ⟨⟨k, Finset.mem_Icc.2 ⟨hk1, hk2⟩⟩, rfl, fun δ hδ => ?_⟩
      set k' : Finset.Icc 1 n := ⟨k, Finset.mem_Icc.2 ⟨hk1, hk2⟩⟩
      obtain ⟨V, hV, harc⟩ := P.exists_nhd_arc false (j k') (α k') hδ
      rw [← hα k']
      filter_upwards [hV] with p hp hpB
      obtain ⟨u, hu, hpu⟩ := harc p ⟨hp, hpB⟩
      refine ⟨sgn (τ k') * u, ?_, ?_⟩
      · rw [mem_Ioo, ← abs_lt, abs_mul]
        cases τ k' <;> simp [hu]
      · show P.path false (j k') (α k' + sgn (τ k') * (sgn (τ k') * u)) = p
        rw [← mul_assoc, sgn_mul_self, one_mul, hpu])
    (fun s _ hsN => disjoint_left.1 hNu hsN (P.path_mem_union true l _))
  set g : ℝ → ℝ := fun y => h / 8 * (y + 4) with hg
  have hmap : MapsTo (fun z : ℂ => (⟨θ z.re, g z.im⟩ : ℂ)) sidedBox (Ioo a b ×ℂ Ioo (-h) h) :=
    fun z hz => ⟨⟨hθm hz.1.1, hθm hz.1.2⟩, by
      constructor <;> simp only [hg] <;> nlinarith [hz.2.1, hz.2.2]⟩
  refine ⟨fun z => Ψ ⟨θ z.re, g z.im⟩, hΨ.comp_rectangle (isOpen_Ioo.reProdIm isOpen_Ioo) hθ hθ'
    (contDiff_const.mul (contDiff_id.add contDiff_const)) (fun t => ?_) hmap,
    hΨN.mono_left (by rintro _ ⟨z, hz, rfl⟩; exact ⟨_, hmap hz, rfl⟩), fun z hz => ?_,
    fun k hk t ht hkt htk => ?_⟩
  · have : HasDerivAt g (h / 8) t := by
      simpa [hg] using ((hasDerivAt_id t).add_const 4).const_mul (h / 8)
    rw [this.deriv]; positivity
  · obtain ⟨h1, h2⟩ := hΨm _ (hmap hz)
    refine ⟨h1.trans ⟨fun h0 => ?_, fun h0 => by simp [hg, h0]⟩, h2.trans ?_⟩
    · simp only [hg, mul_eq_zero] at h0
      linarith [h0.resolve_left (by positivity)]
    · constructor
      · rintro ⟨⟨k, hk⟩, hzk⟩
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hk
        exact ⟨k, h1, h2, hθm.injective (hzk.trans (hθk k h1 h2).symm)⟩
      · rintro ⟨k, h1, h2, hzk⟩
        exact ⟨⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩⟩, (congrArg θ hzk).trans (hθk k h1 h2)⟩
  -- the cell above the line
  set J := Ioo (max a (L k)) (min b (L (k + 1))) with hJ
  set H : Set S := Ψ '' (J ×ℂ Ioo 0 h)
  have hJab : J ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have htJ : θ t ∈ J := by
    refine ⟨max_lt (hθm ht.1) ?_, lt_min (hθm ht.2) ?_⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact ha'.1.trans (hθm ht.1)
      · rw [← hθk k hk0 hk]; exact hθm (hkt (by omega))
    · rcases hk.eq_or_lt with rfl | hkn
      · exact (hθm ht.2).trans hb'.1
      · rw [← hθk (k + 1) (by omega) hkn]; exact hθm (htk (by omega))
  have hsub : J ×ℂ Ioo 0 h ⊆ Ioo a b ×ℂ Ioo (-h) h := fun z hz =>
    ⟨hJab hz.1, ⟨by linarith [hz.2.1], hz.2.2⟩⟩
  have hoff : H ⊆ P.off := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hΨm z (hsub hz)
    refine P.mem_off_iff.2 fun c => ?_
    cases c
    · intro hB'
      obtain ⟨k', hk'⟩ := h2.1 hB'
      have hlo := (le_max_right _ _).trans_lt hz.1.1
      have hhi := hz.1.2.trans_le (min_le_right _ _)
      rw [hk'] at hlo hhi
      have h3 := hmono.lt_iff_lt.1 hlo
      have h4 := hmono.lt_iff_lt.1 hhi
      omega
    · exact fun hA' => hz.2.1.ne' (h1.1 hA')
  have hH : IsPreconnected H :=
    ((((convex_Ioo _ _).linear_preimage reLm).inter
      ((convex_Ioo _ _).linear_preimage imLm)).isPreconnected.image _
      (hΨ.contMDiffOn.continuousOn.mono hsub))
  have hq : Ψ ⟨θ t, g 0⟩ ∈ H := ⟨_, ⟨htJ, by constructor <;> simp only [hg] <;> linarith⟩, rfl⟩
  simp only [ofReal_re, ofReal_im]
  refine ⟨hoff hq, ?_⟩
  obtain ⟨hf, hv, hi, hexp⟩ := P.path_lenSum e k
  have hside := P.side_edge (P.dartMap.east^[k] e) (u := θ t - L k)
    ⟨by linarith [(le_max_right _ _).trans_lt htJ.1], by
      have := htJ.2.trans_le (min_le_right _ _)
      simp only [L, CurvePair.lenSum, Finset.sum_range_succ] at this ⊢
      linarith⟩ v
  rw [hf, he, hi, hv, if_pos rfl] at hside
  rw [← hside, side_congr P (θ' := θe + σ * θ t) (by
    rw [Circle.exp_add, hexp, ← Circle.exp_add]; congr 1; ring) v]
  refine (P.side_eq hH hoff hq ?_).symm
  have htab : (θ t : ℂ) ∈ Ioo a b ×ℂ Ioo (-h) h :=
    ⟨by simpa using hJab htJ, by simpa using hh⟩
  have hcurve : ∀ᶠ φ : ℝ in 𝓝 0,
      P.curve true l (Circle.exp (θe + σ * θ t) * Circle.exp φ) = Ψ ((θ t + σ * φ : ℝ) : ℂ) :=
    Eventually.of_forall fun φ => by
      rw [hΨγ, ← Circle.exp_add]
      show P.path true l (θe + σ * θ t + φ) = P.path true l (θe + σ * (θ t + σ * φ))
      congr 1
      rw [mul_add, ← mul_assoc, show σ * σ = 1 from sgn_mul_self v]
      ring
  filter_upwards [eventually_sidePoint_mem hΨ (c := P.curve true l) (θ₀ := θe + σ * θ t) htab hσ
    hcurve (U := J ×ℂ Ioo (-h) h)
    ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
      ⟨by rw [mem_preimage, ofReal_re]; exact htJ, by simpa using hh⟩)] with ε hε
  obtain ⟨z, ⟨hz, hz0⟩, hzε⟩ := hε
  exact ⟨z, ⟨hz.1, ⟨hz0, hz.2.2⟩⟩, hzε⟩


omit [RiemannSurface S] [CompactSpace S] in
/-- A push inside a region fixes regions and the two families. -/
theorem regionOf_apply_of_fixed {U : Set S} {x₀ : S} (hU : U ⊆ P.regionOf x₀) {e : S → S}
    (he : Injective e) (hfix : ∀ p ∉ U, e p = p) :
    (∀ c p, e p ∈ P.union c ↔ p ∈ P.union c) ∧
      ∀ p ∈ P.off, e p ∈ P.off ∧ P.regionOf (e p) = P.regionOf p := by
  have hmaps : ∀ p ∈ U, e p ∈ U := fun p hp => by
    by_contra h
    exact h ((he (hfix _ h)).symm ▸ hp)
  have hoff : U ⊆ P.off := fun p hp => connectedComponentIn_subset _ _ (hU hp)
  refine ⟨fun c p => ?_, fun p hp => ?_⟩
  · by_cases h : p ∈ U
    · exact iff_of_false (P.mem_off_iff.1 (hoff (hmaps p h)) c) (P.mem_off_iff.1 (hoff h) c)
    · rw [hfix p h]
  · by_cases h : p ∈ U
    · exact ⟨hoff (hmaps p h),
        (connectedComponentIn_eq (hU (hmaps p h))).symm.trans (connectedComponentIn_eq (hU h))⟩
    · rw [hfix p h]; exact ⟨hp, rfl⟩

/-- **Sided fingers at given points.**  In a diagram nice for its basepoints a point off the
circles, not a basepoint, is the tip of a sided finger which avoids the other points of a given
finite set, if these lie off the upper circles. -/
theorem exists_isSidedFinger (G : PointedDiagram)
    (hn : Manifold3.IsNiceDiagram (univ : Set G.Surface) G.lower G.upper (range G.w))
    {R : Set G.Surface} (hR : R.Finite) {q : G.Surface}
    (hq : q ∉ Manifold3.circleSet G.lower ∪ Manifold3.circleSet G.upper) (hqw : q ∉ range G.w)
    (hRu : Disjoint (R \ {q}) (Manifold3.circleSet G.upper)) :
    ∃ (φ : ℂ → G.Surface) (C : Finset ℝ) (j : Fin G.k),
      IsSidedFinger G (R \ {q}) φ C j ∧ φ 1 = q := by
  set P := cellPair G
  have hnP : P.IsNice (range G.w) := isNice_cellPair hn
  have hqoff : q ∈ P.off := hq
  have : LocallyConnectedSpace G.Surface := ChartedSpace.locallyConnectedSpace ℂ G.Surface
  have hQ : IsOpen (P.regionOf q) := P.isOpen_off.connectedComponentIn
  have hqQ : q ∈ P.regionOf q := mem_connectedComponentIn hqoff
  set N := range G.w ∪ (R \ {q}) with hN
  have hNf : N.Finite := (finite_range _).union (hR.subset sdiff_subset)
  have hqN : q ∉ N := fun h => h.elim hqw fun h => h.2 rfl
  have hsb : IsOpen sidedBox := isOpen_Ioo.reProdIm isOpen_Ioo
  by_cases hqW : Disjoint (P.regionOf q) (range G.w)
  swap
  · -- a small disc in the region of a basepoint
    obtain ⟨_, hmQ, m, rfl⟩ := not_disjoint_iff.1 hqW
    obtain ⟨ψ, O, hψ, hO, hψ0, hψW⟩ := exists_disc_within q
      ((hQ.sdiff hNf.isClosed).mem_nhds ⟨hqQ, hqN⟩)
    have hball : MapsTo (fun z : ℂ => (⟨(z.re - 1) / 10, z.im / 10⟩ : ℂ)) sidedBox
        (closedBall (0 : ℂ) 2) := fun z hz => by
      rw [mem_closedBall_zero_iff]
      refine (norm_le_abs_re_add_abs_im _).trans ?_
      have h1 : |(z.re - 1) / 10| ≤ 1 := abs_le.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      have h2 : |z.im / 10| ≤ 1 := abs_le.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      exact (add_le_add h1 h2).trans one_add_one_eq_two.le
    have hd : ∀ c : ℝ, ∀ t, 0 < deriv (fun s : ℝ => (s - c) / 10) t := fun c t => by
      rw [show deriv (fun s : ℝ => (s - c) / 10) t = 1 / 10 from
        (((hasDerivAt_id t).sub_const c).div_const 10).deriv]
      norm_num
    set φ : ℂ → G.Surface := fun z => ψ ⟨(z.re - 1) / 10, z.im / 10⟩
    have hφ : IsDisc φ sidedBox := hψ.comp_rectangle hsb
      ((contDiff_id.sub contDiff_const).div_const _) (hd 1) (contDiff_id.div_const _)
      (fun t => by simpa only [sub_zero, id] using hd 0 t) fun z hz => hO (hball hz)
    have hin : ∀ z ∈ sidedBox, φ z ∈ P.regionOf q \ N := fun z hz =>
      hψW (mem_image_of_mem ψ (hball hz))
    have hmem : ∀ z ∈ sidedBox, ∀ c, φ z ∉ P.union c := fun z hz =>
      P.mem_off_iff.1 (connectedComponentIn_subset _ _ (hin z hz).1)
    have h0 : (0 : ℂ) ∈ sidedBox := ⟨by norm_num, by norm_num⟩
    refine ⟨φ, ∅, m, ⟨hR.subset sdiff_subset, hφ, disjoint_left.2 ?_, fun z hz => ?_,
      fun z hz h => absurd h (hmem z hz true), fun h => absurd h Finset.not_nonempty_empty,
      by simp, by simp, Finset.notMem_empty _, ?_, fun x _ h => by simp at h,
      fun h => absurd h Finset.not_nonempty_empty, fun x _ y _ _ _ h => by simp at h⟩, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (hin z hz).2
    · simp only [Finset.notMem_empty, iff_false]
      exact hmem z hz false
    · show G.w m ∈ P.regionOf (φ ((0 : ℝ) : ℂ))
      rw [ofReal_zero, CurvePair.regionOf, ← connectedComponentIn_eq (hin 0 h0).1]
      exact hmQ
    · show ψ ⟨((1 : ℂ).re - 1) / 10, (1 : ℂ).im / 10⟩ = q
      rw [← hψ0]
      congr 1
      apply Complex.ext <;> simp
  -- the band along the chain of squares
  obtain ⟨e, n, i, hi, hin, hef, hem, hei, hsq, hlast, hdist⟩ :=
    hnP.exists_squareChain (range_w_subset_off G) (exists_w_mem_component G true) hqoff hqW
  have hn1 : 1 ≤ n := hi.trans hin
  have hne : ∀ k, 1 < k → k ≤ n → P.dartMap.east^[k] e ≠ P.dartMap.east^[1] e :=
    fun k h1 h2 h => hdist 1 k le_rfl h1 h2 (by rw [h])
  obtain ⟨_, hjm, j, rfl⟩ := not_disjoint_iff.1 hem
  set δ : ℝ := 1 / (20 * (n + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  set x : ℕ → ℝ := fun k => 1 + ((k : ℝ) - i - 1 / 2) * δ with hx
  have hxS : ∀ k, x (k + 1) = x k + δ := fun k => by simp only [hx]; push_cast; ring
  have hxb : ∀ k ≤ n, 9 / 10 < x k ∧ x k < 3 / 2 := fun k hk => by
    have h1 : |((k : ℝ) - i - 1 / 2)| ≤ n + 1 := by
      have : (k : ℝ) ≤ n := by exact_mod_cast hk
      have : (i : ℝ) ≤ n := by exact_mod_cast hin
      rw [abs_le]
      constructor <;> linarith [(k.cast_nonneg : (0 : ℝ) ≤ k), (i.cast_nonneg : (0 : ℝ) ≤ i)]
    have h2 : |((k : ℝ) - i - 1 / 2) * δ| ≤ 1 / 20 := by
      rw [abs_mul, abs_of_pos hδ0]
      refine (mul_le_mul_of_nonneg_right h1 hδ0.le).trans_eq ?_
      rw [hδ]; field_simp
    rw [abs_le] at h2
    simp only [hx]
    constructor <;> linarith [h2.1, h2.2]
  have hxm : StrictMono x := strictMono_nat_of_lt_succ fun k => by linarith [hxS k]
  have hNu : Disjoint N (P.union true) := disjoint_left.2 fun p hp hpu => hp.elim
    (fun hw => P.mem_off_iff.1 (range_w_subset_off G hw) true hpu)
    fun hR' => disjoint_left.1 hRu hR' hpu
  obtain ⟨φ₀, hφ₀, hφ₀N, hmem₀, hreg₀⟩ := exists_chainDisc P (fun l => G.contMDiff_lower l)
    (fun l => G.contMDiff_upper l) hef hn1 hne hδ0 hxS
    (by linarith [(hxb 1 hn1).1]) (by linarith [(hxb n le_rfl).2]) hNf.isClosed hNu
  -- the push
  have hbox : ∀ t ∈ Ioo (-(11 / 5) : ℝ) 3, (t : ℂ) ∈ sidedBox := fun t ht =>
    ⟨by simpa using ht, by simp⟩
  have h1box : (1 : ℝ) ∈ Ioo (-(11 / 5) : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hxi : x i < 1 ∧ 1 < x (i + 1) := by
    simp only [hx]; push_cast
    constructor <;> nlinarith
  obtain ⟨h1off, h1reg⟩ := hreg₀ i hin 1 h1box (fun _ => hxi.1) fun _ => hxi.2
  set U := P.regionOf q \ (R \ {q})
  have hpush : IsPushed U (φ₀ (1 : ℝ)) q := exists_diffeomorph_push
    (hQ.sdiff (hR.subset sdiff_subset).isClosed)
    (SurfaceHomogeneous.isPreconnected_diff_finite hQ isPreconnected_connectedComponentIn
      (hR.subset sdiff_subset))
    ⟨hei ▸ h1reg ▸ mem_connectedComponentIn h1off, fun h =>
      disjoint_left.1 hφ₀N ⟨_, hbox 1 h1box, rfl⟩ (Or.inr h)⟩ ⟨hqQ, fun h => h.2 rfl⟩
  obtain ⟨π, hπ, hπfix, hπ1⟩ := hpush
  obtain ⟨hπu, hπr⟩ := regionOf_apply_of_fixed P (x₀ := q) sdiff_subset π.injective hπfix
  have hπN : ∀ p, π p ∈ N → p ∈ N := fun p h => by
    have : π p ∉ U := fun hU => h.elim (fun hw => disjoint_left.1 hqW hU.1 hw) hU.2
    rwa [show π p = p from π.injective (hπfix _ this)] at h
  set φ := π ∘ φ₀
  set C := (Finset.Icc 1 n).image x with hC
  have hreg : ∀ k ≤ n, ∀ t ∈ Ioo (-(11 / 5) : ℝ) 3, (k ≠ 0 → x k < t) →
      (k ≠ n → t < x (k + 1)) → cellRegion G φ t = P.cornerRegion (P.dartMap.east^[k] e) :=
    fun k hk t ht h1 h2 => by
      obtain ⟨ho, hr⟩ := hreg₀ k hk t ht h1 h2
      exact ((hπr _ ho).2).trans hr
  have hgap : ∀ t ∉ C, ∃ k ≤ n, (k ≠ 0 → x k < t) ∧ (k ≠ n → t < x (k + 1)) := fun t ht =>
    exists_gap_index fun k h1 h2 h =>
      ht (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, h.symm⟩)
  have hCb : ∀ c ∈ C, 9 / 10 < c ∧ c < 3 / 2 := fun c hc => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    exact hxb k (Finset.mem_Icc.1 hk).2
  have hCpos : ∀ {t c : ℝ} {k : ℕ}, c ∈ C → c < t → (k ≠ n → t < x (k + 1)) → 1 ≤ k := by
    intro t c k hc hct hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.1 hm
    by_contra hk0
    have := hxm.monotone (show k + 1 ≤ m by omega)
    linarith [hk (by omega)]
  have hClt : ∀ {t c : ℝ} {k : ℕ}, c ∈ C → t < c → (k ≠ 0 → x k < t) → k < n := by
    intro t c k hc hct hk
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨-, hmn⟩ := Finset.mem_Icc.1 hm
    by_contra hkn
    have := hxm.monotone (show m ≤ k by omega)
    linarith [hk (by omega)]
  refine ⟨φ, C, j, ⟨hR.subset sdiff_subset, hφ₀.comp_diffeomorph π hπ, ?_, fun z hz => ?_,
    fun z hz h => ((hmem₀ z hz).1).1 ((hπu true _).1 h),
    fun _ z hz h => (hπu true _).2 ((hmem₀ z hz).1.2 h), fun c hc => (hCb c hc).1,
    fun c hc => (hCb c hc).2, ?_, ?_, fun t htC ⟨c, hc, hct⟩ ⟨c', hc', htc'⟩ => ?_,
    fun hCne h => ?_, fun t ht u hu htC huC ⟨c, hc, htc, hcu⟩ hd => ?_⟩, hπ1⟩
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ h
    exact disjoint_left.1 hφ₀N ⟨z, hz, rfl⟩ (hπN _ h)
  · refine ((hπu false _).trans (hmem₀ z hz).2).trans ?_
    simp only [hC, Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨k, h1, h2, h⟩ => ⟨k, ⟨h1, h2⟩, h.symm⟩,
      fun ⟨k, ⟨h1, h2⟩, h⟩ => ⟨k, h1, h2, h.symm⟩⟩
  · intro h1
    obtain ⟨k, -, hk⟩ := Finset.mem_image.1 h1
    rcases le_or_gt k i with h | h
    · linarith [hxm.monotone h, hxi.1]
    · linarith [hxm.monotone (show i + 1 ≤ k by omega), hxi.2]
  · rw [hreg 0 n.zero_le 0 ⟨by norm_num, by norm_num⟩ (fun h => absurd rfl h)
      fun _ => by linarith [(hxb 1 hn1).1]]
    exact hjm
  · obtain ⟨k, hk, h1, h2⟩ := hgap t htC
    have htI : t ∈ Ioo (-(11 / 5) : ℝ) 3 :=
      ⟨by linarith [(hCb c hc).1], by linarith [(hCb c' hc').2]⟩
    rw [hreg k hk t htI h1 h2]
    exact hsq k (hCpos hc hct h2) (hClt hc' htc' h1)
  · have e2 := hreg n le_rfl 2 ⟨by norm_num, by norm_num⟩ (fun _ => by linarith [(hxb n le_rfl).2])
      (fun h => absurd rfl h)
    rw [e2] at h ⊢
    exact hlast h
  · obtain ⟨k, hk, h1, h2⟩ := hgap t htC
    obtain ⟨k', hk', h1', h2'⟩ := hgap u huC
    rw [hreg k hk t ht h1 h2] at hd ⊢
    rw [hreg k' hk' u hu h1' h2']
    have hk0 : 1 ≤ k := by
      by_contra h0
      obtain rfl : k = 0 := by omega
      exact disjoint_left.1 hd hjm (mem_range_self j)
    refine hdist k k' hk0 ?_ hk'
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hc
    by_contra hkk
    have hkm : k < m := hxm.lt_iff_lt.1 ((h1 (by omega)).trans htc)
    have hmn := (Finset.mem_Icc.1 hm).2
    linarith [h2' (by omega), hxm.monotone (show k' + 1 ≤ m by omega)]

end FloerAnalysis.BP
