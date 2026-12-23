/-
Curves over a band of heights made straight by slides of the levels.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.RowMotion
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.LevelMove

/-!
# Straight sides in a band of heights

Finitely many curves over a band of heights that cross every level in the same order become
vertical over a smaller band by a slide of the levels.  The slide keeps the first coordinate, the
height and the order on every line across, fixes both ends of these lines and rests outside the
band; so what lies between two of the curves ends between their places, and a diagram keeps its
value.  With targets near one half this is the contraction of an inner part about the middle.

## Main results

* `FieldTheoryResults.Orbifold.exists_nodeShift`: a slide through given places at every level.
* `FieldTheoryResults.Orbifold.exists_bandShift`: the slide of a band.
* `FieldTheoryResults.Orbifold.fderiv_slideLevel_side`: a side that is straight after the slide.
* `FieldTheoryResults.Orbifold.exists_middleStraight`: the slid diagram, with the same value.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- **A shift of every level through given places.**  For nodes `e i h`, increasing from zero to
one, and values `s i`, increasing from zero to one, an increasing function of the line across
that depends smoothly on the level takes the node `e i h` to `s i`. -/
theorem exists_nodeShift (N : ℕ) {I : Set ℝ} {e : ℕ → ℝ → ℝ}
    (he : ∀ i, ContDiffOn ℝ ∞ (e i) I) (hlt : ∀ h ∈ I, ∀ i < N, e i h < e (i + 1) h)
    (he0 : ∀ h ∈ I, e 0 h = 0) (heN : ∀ h ∈ I, e N h = 1) {s : ℕ → ℝ}
    (hs : ∀ i < N, s i < s (i + 1)) (hs0 : s 0 = 0) :
    ∃ G : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ G (univ ×ˢ I) ∧
      (∀ u, ∀ h ∈ I, ∃ d > 0, HasDerivAt (fun x => G (x, h)) d u) ∧
      ∀ h ∈ I, ∀ k ≤ N, G (e k h, h) = s k := by
  obtain ⟨ε, hε, hεpos⟩ : ∃ ε, (∀ i ∈ Finset.range N, ε ≤ s (i + 1) - s i) ∧ 0 < ε :=
    ((((Finset.range N).eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun i hi =>
      (eventually_le_nhds (sub_pos.2 (hs i (Finset.mem_range.1 hi)))).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
  set d : ℕ → ℝ → ℝ := fun i h => e (i + 1) h - e i h
  set T : ℕ → ℝ × ℝ → ℝ := fun i z =>
    (s (i + 1) - s i - ε * d i z.2) * Real.smoothTransition ((z.1 - e i z.2) / d i z.2)
  have hd : ∀ h ∈ I, ∀ i < N, 0 < d i h := fun h hh i hi => sub_pos.2 (hlt h hh i hi)
  have hmono : ∀ h ∈ I, ∀ i j, i ≤ j → j ≤ N → e i h ≤ e j h := fun h hh i j hij hj => by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hlt h hh j (by omega)).le
  refine ⟨fun z => ε * z.1 + ∑ i ∈ Finset.range N, T i z, ?_, fun u h hh => ?_,
    fun h hh k hk => ?_⟩
  · have he2 : ∀ i, ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => e i z.2) (univ ×ˢ I) := fun i =>
      (he i).comp contDiffOn_snd fun z hz => hz.2
    refine (contDiffOn_const.mul contDiffOn_fst).add (ContDiffOn.sum fun i hi => ?_)
    exact (contDiffOn_const.sub (contDiffOn_const.mul ((he2 _).sub (he2 _)))).mul
      (Real.smoothTransition.contDiff.comp_contDiffOn ((contDiffOn_fst.sub (he2 i)).div
        ((he2 _).sub (he2 _)) fun z hz => (hd z.2 hz.2 i (Finset.mem_range.1 hi)).ne'))
  · have hS : ∀ y, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition y) y := fun y =>
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
    refine ⟨ε + ∑ i ∈ Finset.range N, (s (i + 1) - s i - ε * d i h) *
      (deriv Real.smoothTransition ((u - e i h) / d i h) * (1 / d i h)), ?_, ?_⟩
    · refine lt_add_of_pos_of_le hεpos (Finset.sum_nonneg fun i hi => mul_nonneg ?_ ?_)
      · have hi' := Finset.mem_range.1 hi
        have h1 : d i h ≤ 1 := by
          have ha := hmono h hh 0 i (Nat.zero_le i) hi'.le
          have hb := hmono h hh (i + 1) N hi' le_rfl
          rw [he0 h hh] at ha
          rw [heN h hh] at hb
          simp only [d]
          linarith
        linarith [hε i hi, mul_le_of_le_one_right hεpos.le h1]
      · exact mul_nonneg Real.smoothTransition.monotone.deriv_nonneg
          (one_div_nonneg.2 (hd h hh i (Finset.mem_range.1 hi)).le)
    · refine (((hasDerivAt_id' u).const_mul ε).congr_deriv (mul_one ε)).add
        (HasDerivAt.fun_sum fun i _ => ?_)
      exact ((hS _).comp u (((hasDerivAt_id' u).sub_const (e i h)).div_const (d i h))).const_mul
        (s (i + 1) - s i - ε * d i h)
  · have h₁ : ∀ i ∈ Finset.range k, T i (e k h, h) = s (i + 1) - s i - ε * d i h := fun i hi => by
      have hi' := Finset.mem_range.1 hi
      have hp := hd h hh i (hi'.trans_le hk)
      simp only [T]
      rw [Real.smoothTransition.one_of_one_le ((one_le_div₀ hp).2 ?_), mul_one]
      have := hmono h hh (i + 1) k hi' hk
      simp only [d]
      linarith
    have h₂ : ∀ i ∈ Finset.range N, i ∉ Finset.range k → T i (e k h, h) = 0 := fun i hi hi' => by
      rw [Finset.mem_range, not_lt] at hi'
      simp only [T]
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
        (hd h hh i (Finset.mem_range.1 hi)).le), mul_zero]
      exact sub_nonpos.2 (hmono h hh k i hi' (Finset.mem_range.1 hi).le)
    show ε * e k h + ∑ i ∈ Finset.range N, T i (e k h, h) = s k
    rw [← Finset.sum_subset (Finset.range_subset_range.2 hk) h₂, Finset.sum_congr rfl h₁,
      Finset.sum_sub_distrib, Finset.sum_range_sub, ← Finset.mul_sum,
      Finset.sum_range_sub (fun i => e i h), he0 h hh, hs0]
    ring

/-- **The shift of a band.**  Curves over an open band that keep their order between zero and one
are carried to given places over a compact part of the band by a shift of the levels that is
strictly increasing on every line across, fixes its ends and vanishes outside a compact part of
the band. -/
theorem exists_bandShift {n : ℕ} {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') {c : Fin n → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Ioo a' b'))
    (hc01 : ∀ i, ∀ h ∈ Ioo a' b', c i h ∈ Ioo (0 : ℝ) 1)
    (hcm : ∀ h ∈ Ioo a' b', StrictMono fun i => c i h) {t : Fin n → ℝ} (ht : StrictMono t)
    (ht01 : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    ∃ ξ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ξ ∧
      (∀ z : ℝ × ℝ, z.2 ∉ Ioo a' b' → ξ =ᶠ[𝓝 z] fun _ => 0) ∧
      (∀ h, ξ (0, h) = 0 ∧ ξ (1, h) = 0) ∧ (∀ z, 0 < 1 + fderiv ℝ ξ z (1, 0)) ∧
      ∀ h ∈ Icc a b, ∀ᶠ r in 𝓝 h, ∀ i, c i r + ξ (c i r, r) = t i := by
  set e : ℕ → ℝ → ℝ := fun k h =>
    if k = 0 then 0 else if hk : k - 1 < n then c ⟨k - 1, hk⟩ h else 1
  set s : ℕ → ℝ := fun k => if k = 0 then 0 else if hk : k - 1 < n then t ⟨k - 1, hk⟩ else 1
  have hes : ∀ i : Fin n, (∀ h, e (i + 1) h = c i h) ∧ s (i + 1) = t i := fun i => by
    simp [e, s, i.2]
  obtain ⟨G, hG, hGd, hGe⟩ := exists_nodeShift (n + 1) (I := Ioo a' b') (e := e) (s := s)
    (fun k => by
      by_cases h0 : k = 0
      · simpa [e, h0] using contDiffOn_const
      · by_cases hk : k - 1 < n
        · simpa [e, h0, hk] using hc ⟨k - 1, hk⟩
        · simpa [e, h0, hk] using contDiffOn_const)
    (fun h hh k hk => by
      by_cases h0 : k = 0
      · subst h0
        by_cases hn : 0 < n
        · simpa [e, hn] using (hc01 ⟨0, hn⟩ h hh).1
        · simp [e, hn]
      · have hk1 : k - 1 < n := by omega
        by_cases hk2 : k < n
        · simpa [e, h0, hk1, hk2] using hcm h hh (show (⟨k - 1, hk1⟩ : Fin n) < ⟨k, hk2⟩ from
            show k - 1 < k by omega)
        · simpa [e, h0, hk1, hk2] using (hc01 ⟨k - 1, hk1⟩ h hh).2)
    (fun h _ => by simp [e]) (fun h _ => by simp [e])
    (fun k hk => by
      by_cases h0 : k = 0
      · subst h0
        by_cases hn : 0 < n
        · simpa [s, hn] using (ht01 ⟨0, hn⟩).1
        · simp [s, hn]
      · have hk1 : k - 1 < n := by omega
        by_cases hk2 : k < n
        · simpa [s, h0, hk1, hk2] using ht (show (⟨k - 1, hk1⟩ : Fin n) < ⟨k, hk2⟩ from
            show k - 1 < k by omega)
        · simpa [s, h0, hk1, hk2] using (ht01 ⟨k - 1, hk1⟩).2)
    (by simp [s])
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_contDiff_one_nhds_of_subset_interior
    (s := Icc a b) (t := Icc ((a' + a) / 2) ((b + b') / 2)) isClosed_Icc
    (by rw [interior_Icc]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hsub : Icc ((a' + a) / 2) ((b + b') / 2) ⊆ Ioo a' b' := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  set ξ : ℝ × ℝ → ℝ := fun z => χ z.2 * (G z - z.1)
  have hout : ∀ z : ℝ × ℝ, z.2 ∉ Icc ((a' + a) / 2) ((b + b') / 2) → ξ =ᶠ[𝓝 z] fun _ => 0 :=
    fun z hz => by
      filter_upwards [(isClosed_Icc.isOpen_compl.preimage continuous_snd).mem_nhds hz] with w hw
      simp [ξ, hχ0 _ hw]
  have hξ : ContDiff ℝ ∞ ξ := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z.2 ∈ Ioo a' b'
    · exact (hχ.comp contDiff_snd).contDiffAt.mul ((hG.contDiffAt
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hz⟩)).sub contDiffAt_fst)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z fun h => hz (hsub h))
  refine ⟨ξ, hξ, fun z hz => hout z fun h => hz (hsub h), fun h => ?_, fun z => ?_,
    fun h hh => ?_⟩
  · by_cases hh : h ∈ Ioo a' b'
    · have h0 := hGe h hh 0 (Nat.zero_le _)
      have h1 := hGe h hh (n + 1) le_rfl
      simp only [e, s, if_true, Nat.add_sub_cancel, lt_self_iff_false, dite_false,
        Nat.add_one_ne_zero, if_false] at h0 h1
      simp [ξ, h0, h1]
    · exact ⟨(hout (0, h) fun x => hh (hsub x)).eq_of_nhds,
        (hout (1, h) fun x => hh (hsub x)).eq_of_nhds⟩
  · by_cases hz : z.2 ∈ Ioo a' b'
    · obtain ⟨d, hd, hder⟩ := hGd z.1 z.2 hz
      have hline : HasDerivAt (fun x : ℝ => (x, z.2)) ((1 : ℝ), (0 : ℝ)) z.1 :=
        (hasDerivAt_id z.1).prodMk (hasDerivAt_const _ _)
      have e₁ : HasDerivAt (fun x => ξ (x, z.2)) (fderiv ℝ ξ z (1, 0)) z.1 :=
        HasFDerivAt.comp_hasDerivAt (l := ξ) (f := fun x => (x, z.2)) z.1
          (hξ.differentiable (by simp) (z.1, z.2)).hasFDerivAt hline
      have e₂ : HasDerivAt (fun x => ξ (x, z.2)) (χ z.2 * (d - 1)) z.1 :=
        (hder.sub (hasDerivAt_id' z.1)).const_mul (χ z.2)
      rw [e₁.unique e₂]
      rcases (hχ01 z.2).2.eq_or_lt with h1 | h1
      · rw [h1]; linarith
      · nlinarith [mul_nonneg (hχ01 z.2).1 hd.le]
    · rw [(hout z fun h => hz (hsub h)).fderiv_eq]
      simp
  · filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hh),
      isOpen_Ioo.mem_nhds (show h ∈ Ioo a' b' from ⟨ha.trans_le hh.1, hh.2.trans_lt hb⟩)]
      with r hr hr' i
    have := hGe r hr' (i + 1) (by omega)
    rw [(hes i).1, (hes i).2] at this
    simp [ξ, hr, this]

/-- **A straightened side has vertical velocity.**  Where a curve over the heights is constant
after a slide, the slide takes its velocity to a vertical vector and keeps the first
component. -/
theorem fderiv_slideLevel_side {ξ : ℝ × ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) {c : ℝ → ℝ} {h t : ℝ}
    (hc : DifferentiableAt ℝ c h) (ht : ∀ᶠ r in 𝓝 h, c r + ξ (c r, r) = t) (x v w : ℝ) :
    slideLevel ξ 1 (x, c h, h) = (x, t, h) ∧
      fderiv ℝ (slideLevel ξ 1) (x, c h, h) (v, w * deriv c h, w) = (v, 0, w) := by
  refine ⟨by simp [slideLevel, ht.self_of_nhds], ?_⟩
  have h0 : deriv c h + fderiv ℝ ξ (c h, h) (deriv c h, 1) = 0 :=
    (hc.hasDerivAt.add ((hξ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt h
      (hc.hasDerivAt.prodMk (hasDerivAt_id' h)))).unique
      ((hasDerivAt_const h t).congr_of_eventuallyEq ht)
  rw [fderiv_slideLevel hξ, one_mul]
  show (v, w * deriv c h + fderiv ℝ ξ (c h, h) (w * deriv c h, w), w) = _
  rw [show ((w * deriv c h, w) : ℝ × ℝ) = w • (deriv c h, 1) by simp, map_smul, smul_eq_mul,
    ← mul_add, h0, mul_zero]

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C]

/-- **Straight sides in a band.**  Curves over a band of heights, in the same order at every
level, become vertical at given places over a compact part of the band by a slide of the levels
under which a diagram keeps its value; the slide is increasing on every line across and rests
outside the band. -/
theorem exists_middleStraight {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {A B : Boundary C}
    (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B) {n : ℕ} {a' a b b' : ℝ}
    (ha0 : 0 ≤ a') (ha : a' < a) (hb : b < b') (hb1 : b' ≤ 1) {c : Fin n → ℝ → ℝ}
    (hc : ∀ i, ContDiffOn ℝ ∞ (c i) (Ioo a' b'))
    (hc01 : ∀ i, ∀ h ∈ Ioo a' b', c i h ∈ Ioo (0 : ℝ) 1)
    (hcm : ∀ h ∈ Ioo a' b', StrictMono fun i => c i h) {t : Fin n → ℝ} (ht : StrictMono t)
    (ht01 : ∀ i, t i ∈ Ioo (0 : ℝ) 1) :
    ∃ (ξ : ℝ × ℝ → ℝ) (D' : Diagram A B), ContDiff ℝ ∞ ξ ∧
      D'.figure = D.figure.map (slideLevel ξ 1) ∧
      D'.presentedVal hθ hA hB = D.presentedVal hθ hA hB ∧
      (∀ h, StrictMono fun u => u + ξ (u, h)) ∧ (∀ h, ξ (0, h) = 0 ∧ ξ (1, h) = 0) ∧
      (∀ p : ℝ × ℝ × ℝ, p.2.2 ∉ Ioo a' b' → slideLevel ξ 1 =ᶠ[𝓝 p] id) ∧
      ∀ h ∈ Icc a b, ∀ᶠ r in 𝓝 h, ∀ i, c i r + ξ (c i r, r) = t i := by
  obtain ⟨ξ, hξ, hout, hend, hpos, hval⟩ := exists_bandShift ha hb hc hc01 hcm ht ht01
  have hposl : ∀ l ∈ Icc (0 : ℝ) 1, ∀ z, 0 < 1 + l * fderiv ℝ ξ z (1, 0) := fun l hl z => by
    rcases le_or_gt 0 (fderiv ℝ ξ z (1, 0)) with h | h
    · nlinarith [hl.1]
    · nlinarith [hpos z, hl.2]
  have hmono : ∀ l ∈ Icc (0 : ℝ) 1, ∀ h, StrictMono fun u => u + l * ξ (u, h) := fun l hl h =>
    strictMono_of_hasDerivAt_pos (f' := fun u => 1 + l * fderiv ℝ ξ (u, h) (1, 0))
      (fun u => (hasDerivAt_id' u).add (((hξ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        u ((hasDerivAt_id u).prodMk (hasDerivAt_const _ _))).const_mul l)) fun u => hposl l hl _
  have hrest : ∀ p : ℝ × ℝ × ℝ, p.2.2 ∉ Ioo a' b' → ∀ᶠ x in 𝓝 p, ∀ l,
      slideLevel ξ l x = x := fun p hp => by
    filter_upwards [(continuous_snd.tendsto p).eventually (hout p.2 hp)] with x hx l
    simp [slideLevel, hx]
  have hzero : slideLevel ξ 0 = id := funext fun p => by simp [slideLevel]
  have hsm : ContDiff ℝ ∞ (Function.uncurry (slideLevel ξ)) :=
    contDiff_snd.fst.prodMk ((contDiff_snd.snd.fst.add
      (contDiff_fst.mul (hξ.comp contDiff_snd.snd))).prodMk contDiff_snd.snd.snd)
  obtain ⟨D', hfig, hv⟩ := exists_levelMoved hθ hA hB D (O := univ) isOpen_univ
    (F := slideLevel ξ) hsm.contDiffOn (fun l _ x _ => rfl)
    (fun l hl x _ y _ e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₂, e₃⟩ := Prod.mk.inj e₂
      obtain ⟨x₁, x₂, x₃⟩ := x
      obtain ⟨y₁, y₂, y₃⟩ := y
      obtain rfl : x₃ = y₃ := e₃
      obtain rfl : x₂ = y₂ := (hmono l hl x₃).injective e₂
      exact Prod.ext e₁ rfl)
    (fun l hl x _ => ne_of_gt (by
      simp only [fderiv_slideLevel hξ, det3]
      rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, map_zero]
      simpa using hposl l hl x.2))
    (T := D.figure) D.isCompact_support (subset_univ _)
    ⟨fun z hz => D.fst_mem_support_of_mem_figure hz,
      fun q hq e => D.apply_mem_support_of_mem_figure hq e⟩
    (by rw [hzero]; simp [Figure.map])
    (fun l hl x _ hx => by
      rw [hzero] at hx
      obtain ⟨⟨hx₁, hx₂⟩, hx₃⟩ := hx
      refine ⟨⟨hx₁, ?_, ?_⟩, hx₃⟩
      · have := hmono l hl x.2.2 hx₂.1
        simpa [slideLevel, (hend x.2.2).1] using this
      · have := hmono l hl x.2.2 hx₂.2
        simpa [slideLevel, (hend x.2.2).2] using this)
    (fun top a' ha' e _ he => by
      rw [hzero] at he
      refine (hrest e ?_).mono fun x hx l _ => by rw [hx l, hx 0]
      rw [show e = _ from he]
      cases top <;> simp [level] <;> intros <;> linarith)
  refine ⟨ξ, D', hξ, hfig, hv, fun h => by simpa using hmono 1 ⟨zero_le_one, le_rfl⟩ h, hend,
    fun p hp => (hrest p hp).mono fun x hx => hx 1, hval⟩

end FieldTheoryResults.Orbifold

end
