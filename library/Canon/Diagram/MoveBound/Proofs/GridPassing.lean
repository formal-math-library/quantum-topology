/-
A part passing another one costs at most one move more than there are rows.
-/
import Canon.Diagram.MoveBound.Proofs.Simplifies
import Canon.Lemmas.LowDimensionalTopology.Moves.TripleCount
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Isotopy
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridPicture.Passing.Events

/-!
# The moves of a passing part

The pictures of the data in which the passing part stands `3/2` on either side of the other part
are joined by at most `n + 1` Reidemeister steps, one for each event of the bent isotopy.  Only
the tangency changes the number of crossings, so no diagram between has more than the two ends.

* `LowDimensionalTopology.GridPicture.simplifiesWithin_of_events`: the count for an isotopy whose events
  but one are triple points.
* `LowDimensionalTopology.GridPicture.IsPassing.simplifiesWithin`: the bound.
-/

open Real Set Grid.RoundStair Diagram Diagram.PlaneDiagram

open scoped Real ContDiff Manifold

namespace LowDimensionalTopology.GridPicture

variable {m m' n : ℕ} {K c T : ℝ} {a b lev : ℤ → ℝ} {g : ℝ → ℝ} {q₀ q₁ : ℤ}
  {D D' : PlaneDiagram 1} {S : Set ℝ}

/-- The later diagram of two timed ones is reached from the earlier one in `m` steps through no
more crossings than the two have, and has equally many of them if no time of `S` lies between. -/
def IsTimedBound (S : Set ℝ) (m : ℕ) (x y : ℝ × PlaneDiagram 1) : Prop :=
  (x.1 ≤ y.1 ∧ x.1 ∉ S ∧ y.1 ∉ S) ∧
    (Disjoint (Icc x.1 y.1) S → y.2.crossingNumber = x.2.crossingNumber) ∧
    ∀ B, x.2.crossingNumber ≤ B → y.2.crossingNumber ≤ B → SimplifiesWithin m B x.2 y.2

/-- When `S` has at most one time, bounds over adjacent intervals compose. -/
theorem IsTimedBound.trans (hS : S.Subsingleton) {x y z : ℝ × PlaneDiagram 1}
    (h : IsTimedBound S m x y) (h' : IsTimedBound S m' y z) : IsTimedBound S (m + m') x z := by
  obtain ⟨⟨hxy, hx, hy⟩, e, f⟩ := h
  obtain ⟨⟨hyz, -, hz⟩, e', f'⟩ := h'
  refine ⟨⟨hxy.trans hyz, hx, hz⟩, fun hd => ?_, fun B hB hB' => ?_⟩
  · rw [e' (hd.mono_left (Icc_subset_Icc_left hxy)), e (hd.mono_left (Icc_subset_Icc_right hyz))]
  · have hmid : y.2.crossingNumber ≤ B := by
      by_cases hd : Disjoint (Icc x.1 y.1) S
      · exact (e hd).le.trans hB
      · rw [← e' ?_]
        · exact hB'
        obtain ⟨u, hu, huS⟩ := not_disjoint_iff.1 hd
        refine disjoint_left.2 fun v hv hvS => hy ?_
        rwa [le_antisymm (hv.1.trans (hS hvS huS).le) hu.2]
    exact (f B hB hmid).trans (f' B hmid hB')

/-- More steps may be allowed. -/
theorem IsTimedBound.mono {x y : ℝ × PlaneDiagram 1} (hm : m ≤ m') (h : IsTimedBound S m x y) :
    IsTimedBound S m' x y :=
  ⟨h.1, h.2.1, fun B hB hB' => (h.2.2 B hB hB').mono hm le_rfl⟩

/-- **An isotopy whose events but one are triple points.**  The diagrams at the two ends of an
isotopy with `N` events, at most one of which is no triple point, differ by at most `N` steps
through diagrams with no more crossings than the two. -/
theorem simplifiesWithin_of_events
    (F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2) {U : Set ℝ} (hU : U.Finite)
    (hS : S.Subsingleton) (hSU : S ⊆ U) {u v : ℝ} (huv : u ≤ v) (hu : u ∉ U) (hv : v ∉ U)
    (hgen : ∀ w, u ≤ w → w ≤ v → w ∉ U →
      Reidemeister.IsGeneric (2 * π) fun i t => vertProj (F w i t))
    (hev : ∀ e ∈ U, u < e → e < v →
      ∃ x, IsEventTimeAt (fun w i t => vertProj (F w i t)) e x)
    (htri : ∀ e ∈ U, e ∉ S → u < e → e < v →
      ∃ i j k r s t, IsTripleTime (fun w i t => vertProj (F w i t)) e i j k r s t)
    (hD : D.IsProjectionOf (F u)) (hD' : D'.IsProjectionOf (F v)) {B : ℕ}
    (hB : D.crossingNumber ≤ B) (hB' : D'.crossingNumber ≤ B) :
    SimplifiesWithin hU.toFinset.card B D D' := by
  let P : ℝ → ℝ × PlaneDiagram 1 → Prop := fun w p =>
    p.1 = w ∧ w ∉ S ∧ p.2.IsProjectionOf (F w)
  refine ((Moves.rel_card_of_finite_events (r := IsTimedBound S) (IsTimedBound.trans hS)
    IsTimedBound.mono P hU ?_ ?_ ?_ huv hu hv (u, D) (v, D') ⟨rfl, fun h => hu (hSU h), hD⟩
    ⟨rfl, fun h => hv (hSU h), hD'⟩).2.2 B hB hB')
  · intro w huw hwv hw
    obtain ⟨E, hE⟩ := exists_isProjectionOf_of_isGeneric (F w) (hgen w huw hwv hw)
    exact ⟨(w, E), rfl, fun h => hw (hSU h), hE⟩
  · rintro _ _ hus hst htv hfree ⟨s, E⟩ ⟨t, E'⟩ ⟨rfl, hs, hE⟩ ⟨rfl, ht, hE'⟩
    simp only at hus hst htv hfree hs ht hE hE'
    have hex : ∀ w, ∃ G : PlaneDiagram 1, w ∈ Icc s t → G.IsProjectionOf (F w) := by
      intro w
      by_cases hw : w ∈ Icc s t
      · obtain ⟨G, hG⟩ := exists_isProjectionOf_of_isGeneric (F w)
          (hgen w (hus.trans hw.1) (hw.2.trans htv) (hfree w hw.1 hw.2))
        exact ⟨G, fun _ => hG⟩
      · exact ⟨E, fun h => absurd h hw⟩
    choose G hG using hex
    have key := numberedIsotopic_of_family F hF hst G hG
    rw [(hG s (left_mem_Icc.2 hst)).diagram_eq hE,
      (hG t (right_mem_Icc.2 hst)).diagram_eq hE'] at key
    have key' := Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic key
    exact ⟨⟨hst, hs, ht⟩, fun _ => key'.crossingNumber_eq,
      fun B hB _ => SimplifiesWithin.of_planeIsotopic key' hB⟩
  · intro e he hue hev'
    obtain ⟨x, hx⟩ := hev e he hue hev'
    obtain ⟨δ, hδ, hstep⟩ := Moves.exists_forall_reidemeisterStep_of_isEventTimeAt F hF hx
    obtain ⟨δ', hδ', hcount⟩ : ∃ δ' > 0, ∀ s t, e - δ' < s → s < e → e < t → t < e + δ' → e ∉ S →
        ∀ E E' : PlaneDiagram 1, E.IsProjectionOf (F s) → E'.IsProjectionOf (F t) →
          E'.crossingNumber = E.crossingNumber := by
      by_cases heS : e ∈ S
      · exact ⟨1, one_pos, fun _ _ _ _ _ _ h => absurd heS h⟩
      obtain ⟨i, j, k, r, s, t, ht⟩ := htri e he heS hue hev'
      obtain ⟨δ', hδ', h⟩ := Moves.exists_forall_crossingNumber_eq_of_isTripleTime F hF ht
      exact ⟨δ', hδ', fun s t h₁ h₂ h₃ h₄ _ => h s t h₁ h₂ h₃ h₄⟩
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    rintro _ _ h₁ h₂ h₃ h₄ ⟨s, E⟩ ⟨t, E'⟩ ⟨rfl, hs, hE⟩ ⟨rfl, ht, hE'⟩
    simp only at h₁ h₂ h₃ h₄ hs ht hE hE'
    have := min_le_left δ δ'
    have := min_le_right δ δ'
    refine ⟨⟨(h₂.trans h₃).le, hs, ht⟩, fun hd => ?_, fun B hB hB' =>
      SimplifiesWithin.of_step (hstep s t (by linarith) h₂ h₃ (by linarith) E E' hE hE') hB hB'⟩
    exact hcount s t (by linarith) h₂ h₃ (by linarith)
      (disjoint_left.1 hd ⟨h₂.le, h₃.le⟩) E E' hE hE'

/-- Displaced data with the two parts one apart are loose. -/
theorem IsPassing.isLoose_pass (h : IsPassing n K a b q₀ q₁) {d : ℝ} (hd : |d| ≤ 2)
    (hd' : 1 ≤ |d|) : IsLoose n K (pass n a q₀ d) b where
  periodic_fst q := by simp only [pass, h.periodic_fst, classBump_add]
  periodic_snd := h.periodic_snd
  step_fst q := ⟨by linarith [(h.step_pass hd q).1], (h.step_pass hd q).2⟩
  step_snd q := ⟨by linarith [(h.step_snd q).1], (h.step_snd q).2⟩
  sep_snd q q' hq := Or.inl (h.sep_snd q q' (by linarith))
  sep_fst q q' hq := by
    refine (h.sep_pass hd hq).imp_right fun e => e.resolve_right fun hp => ?_
    have key : ∀ {u v : ℤ}, (n : ℤ) ∣ u - q₀ → (n : ℤ) ∣ v - q₁ →
        pass n a q₀ d u - pass n a q₀ d v = d := by
      intro u v hu hv
      have hv' : ¬ (n : ℤ) ∣ v - q₀ := fun e => h.not_dvd (by
        rw [show q₁ - q₀ = (v - q₀) - (v - q₁) by ring]
        exact dvd_sub e hv)
      simp only [pass, classBump_of_dvd hu, classBump_of_not_dvd hv']
      rw [IsPassing.congr_of_dvd h.periodic_fst hu, IsPassing.congr_of_dvd h.periodic_fst hv,
        h.eq_fst]
      ring
    rcases hp with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [key hu hv] at hq
      linarith
    · rw [← abs_neg, neg_sub, key hv hu] at hq
      linarith

/-- With the parts one apart, every bend gives a curve in general position. -/
theorem IsPassing.isGeneric_of_apart (h : IsPassing n K a b q₀ q₁) (hgs : ContDiff ℝ ∞ g)
    (hgb : ∀ τ, |g (stair b τ)| ≤ 1 / 2) (hT : |T| = 3 / 2) (hn : 0 < n) (hc : IsSmall K c)
    (hc' : 0 < c) :
    Reidemeister.IsGeneric (2 * π) fun _ : Fin 1 => bentCurve n c a b q₀ g T where
  period_pos := by positivity
  contDiff _ := by
    have := (contDiff_bentCurve (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) hgs
      (contDiff_const (c := T)) (contDiff_const (c := 1))).comp
      (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun s : ℝ => ((0 : ℝ), s))
    simp only [Function.comp_def, one_mul] at this
    exact this.of_le (by exact_mod_cast le_top)
  periodic _ := periodic_bentCurve h hn c g T
  deriv_ne_zero _ := deriv_bentCurve_ne_zero h hgs hgb hT.le hn hc hc'
  transversal i j s t hst := by
    obtain ⟨hx, hy⟩ := bentCurve_eq hst.1
    obtain ⟨X, Y, hX, hY, -⟩ := h.exists_velocity hgs hgb hT.le hc hc' (s / (π / n))
    obtain ⟨X', Y', hX', hY', -⟩ := h.exists_velocity hgs hgb hT.le hc hc' (t / (π / n))
    show planeDet (deriv (bentCurve n c a b q₀ g T) s) (deriv (bentCurve n c a b q₀ g T) t) ≠ 0
    rw [(hasDerivAt_bentCurve hX hY).deriv, (hasDerivAt_bentCurve hX' hY').deriv, planeDet]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show X * (π / n)⁻¹ * (Y' * (π / n)⁻¹) - Y * (π / n)⁻¹ * (X' * (π / n)⁻¹) =
      (X * Y' - Y * X') * ((π / n)⁻¹ * (π / n)⁻¹) by ring]
    have hsc : (π / n)⁻¹ ≠ 0 := inv_ne_zero (div_ne_zero pi_pos.ne' (Nat.cast_ne_zero.2 hn.ne'))
    refine mul_ne_zero ?_ (mul_ne_zero hsc hsc)
    generalize hd₀ : T + g (stair b (shift c (s / (π / n) + 1))) = d
    have hd : |d| ≤ 2 := hd₀ ▸ abs_disp_le hT.le hgb _
    have hd' : 1 ≤ |d| := by
      have := abs_sub_abs_le_abs_sub T (-g (stair b (shift c (s / (π / n) + 1))))
      rw [abs_neg, sub_neg_eq_add, hd₀] at this
      linarith [hgb (shift c (s / (π / n) + 1))]
    have hl := h.isLoose_pass hd hd'
    rw [bentX_eq, bentX_eq, ← hy, hd₀] at hx
    have he : curve n (pass n a q₀ d) b c s = curve n (pass n a q₀ d) b c t := by
      rw [curve, curve, hx, hy]
    rcases sameParam_or_crossingAt hl hn hc hc' he with hk | ⟨q, p, u, v, hcase, hcr⟩
    · exact absurd ⟨Subsingleton.elim i j, hk⟩ hst.2
    obtain ⟨dA, dB, ⟨E, hE, hE'⟩, D, hD, hD'⟩ := hcr.exists_hasDerivAt hl hc hc'
    have hgd := hgs.differentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have val : ∀ {x : ℝ}, (x = s / (π / n) ∨ x = t / (π / n)) →
        T + g (stair b (shift c (x + 1))) = d := by
      rintro x (rfl | rfl)
      · exact hd₀
      · rw [← hy, hd₀]
    have E0 : E ≠ 0 := fun e => by simp [e] at hE'
    have D0 : D ≠ 0 := fun e => by simp [e] at hD'
    rcases hcase with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rw [← e₁] at dA hE
      rw [← e₂] at dB hD
      rw [← val (Or.inl rfl)] at dA
      rw [← val (Or.inr rfl)] at hD
      rw [hY.unique hE, hY'.unique dB, hX'.unique (hasDerivAt_bentX hgd hD dB)]
      simp [E0, D0]
    · rw [← e₁] at dA hE
      rw [← e₂] at dB hD
      rw [← val (Or.inr rfl)] at dA
      rw [← val (Or.inl rfl)] at hD
      rw [hY'.unique hE, hY.unique dB, hX.unique (hasDerivAt_bentX hgd hD dB)]
      simp [E0, D0]
  no_triple i j k s t u h₁ h₂ := by
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨n₁, n₂, n₃⟩ := hcon
    obtain ⟨x₁, y₁⟩ := bentCurve_eq h₁
    obtain ⟨x₂, y₂⟩ := bentCurve_eq h₂
    obtain ⟨-, -, -, -, -, -, -, hd, -⟩ := h.triple_cases hT.le hgb hc hc' x₁ x₂ y₁ y₂
      (not_exists_div hn fun hk => n₁ ⟨Subsingleton.elim i j, hk⟩)
      (not_exists_div hn fun hk => n₂ ⟨Subsingleton.elim j k, hk⟩)
      (not_exists_div hn fun hk => n₃ ⟨Subsingleton.elim i k, hk⟩)
    have := hgb (shift c (s / (π / n) + 1))
    rw [show T = -g (stair b (shift c (s / (π / n) + 1))) by linarith, abs_neg] at hT
    linarith

/-- A moving family of knots over bent curves is smooth. -/
theorem contDiff_bentKnot {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1} {f l : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hl : ContDiff ℝ ∞ l)
    (hF : ∀ u s, F u 0 s = !₂[bentCurve n c a b q₀ (fun y => l u * g y) (f u) s 0,
      bentCurve n c a b q₀ (fun y => l u * g y) (f u) s 1, level lev c (s / (π / n))])
    (i : Fin 1) : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 i x.2 := by
  rw [Subsingleton.elim i 0]
  simp only [hF]
  have hc := contDiff_bentCurve (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) hg hf hl
  have ht : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 / (π / n) := contDiff_snd.div_const _
  have hsh : ∀ {φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ fun x => shift c (φ x) :=
    fun hφ => contDiff_shift.comp (contDiff_const.prodMk hφ)
  have hw : ContDiff ℝ ∞ fun x : ℝ × ℝ => weight c (x.2 / (π / n)) :=
    smoothTransition.contDiff.comp
      (contDiff_const.add ((contDiff_sin.comp (contDiff_const.mul ht)).div_const _))
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · exact contDiff_euclidean.1 hc 0
  · exact contDiff_euclidean.1 hc 1
  · exact (hw.mul ((contDiff_stair _).comp (hsh ht))).add
      ((contDiff_const.sub hw).mul ((contDiff_stair _).comp (hsh (ht.add contDiff_const))))

/-- With the parts one apart the bend can be undone: the knot over the bent curve projects onto a
picture of the displaced data, up to isotopy of the plane. -/
theorem IsPassing.planeIsotopic_of_apart (h : IsPassing n K a b q₀ q₁) (hgs : ContDiff ℝ ∞ g)
    (hgb : ∀ τ, |g (stair b τ)| ≤ 1 / 2) (hl : IsHeightApart n a b lev q₀ q₁)
    (hT : |T| = 3 / 2) (hn : 0 < n) (hc : IsSmall K c) (hc' : 0 < c)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ s, L 0 s = !₂[bentCurve n c a b q₀ g T s 0, bentCurve n c a b q₀ g T s 1,
      level lev c (s / (π / n))])
    (hD : D.IsProjectionOf L) (hD' : IsPicture n (pass n a q₀ T) b lev D') :
    D.PlaneIsotopic D' := by
  let w : ℝ → ℝ := fun u => 1 - smoothTransition u
  have hw : ∀ u, w u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨sub_nonneg.2 (smoothTransition.le_one u), sub_le_self _ (smoothTransition.nonneg u)⟩
  have hws : ContDiff ℝ ∞ w := contDiff_const.sub smoothTransition.contDiff
  have hb : ∀ u τ, |w u * g (stair b τ)| ≤ 1 / 2 := fun u τ => by
    rw [abs_mul, abs_of_nonneg (hw u).1]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (hw u).2) (hgb τ)
  have hs : ∀ u, ContDiff ℝ ∞ fun y => w u * g y := fun u => contDiff_const.mul hgs
  choose F hF using fun u => exists_bentLink (g := fun y => w u * g y) (T := T) h (hs u) (hb u) hl
    hT.le hn hc hc'
  choose E hE using fun u => exists_isProjectionOf_of_isGeneric (F u)
    (by simpa only [vertProj_eq_bentCurve (hF u)] using
      h.isGeneric_of_apart (hs u) (hb u) hT hn hc hc')
  have hsm := contDiff_bentKnot (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) (lev := lev)
    (F := F) hgs (contDiff_const (c := T)) hws hF
  have key := numberedIsotopic_of_family F hsm zero_le_one E fun u _ => hE u
  have e₀ : F 0 = L := Knot.Link.ext fun j t => by
    rw [Subsingleton.elim j 0, hF, hL]
    simp [w, smoothTransition.zero]
  have e₁ : ∀ s, F 1 0 s = !₂[curve n (pass n a q₀ T) b c s 0, curve n (pass n a q₀ T) b c s 1,
      level lev c (s / (π / n))] := fun s => by
    rw [hF]
    simp [w, smoothTransition.one, bentCurve, curve, bentX_eq]
  have hT2 : |T| ≤ 2 := by rw [hT]; norm_num
  have hT1 : 1 ≤ |T| := by rw [hT]; norm_num
  have hE₁ : IsPicture n (pass n a q₀ T) b lev (E 1) :=
    ⟨K, c, F 1, hn, hc', hc, h.isLoose_pass hT2 hT1,
      ⟨hl.periodic, fun q p hx => hl.plain T hT2 q p hx⟩, e₁, hE 1⟩
  rw [(e₀ ▸ hE 0 : (E 0).IsProjectionOf L).diagram_eq hD] at key
  exact (Diagram.PlaneDiagram.NumberedIsotopic.planeIsotopic key).trans (hE₁.planeIsotopic hD')

/-- **A part passes another one in at most `n + 1` steps.** -/
theorem IsPassing.simplifiesWithin (h : IsPassing n K a b q₀ q₁) (hB : IsBend a b q₀ q₁ g)
    (hl : IsHeightApart n a b lev q₀ q₁) (hn : 0 < n)
    (hD : IsPicture n (pass n a q₀ (-(3 / 2))) b lev D)
    (hD' : IsPicture n (pass n a q₀ (3 / 2)) b lev D') {B : ℕ}
    (hcr : D.crossingNumber ≤ B) (hcr' : D'.crossingNumber ≤ B) :
    SimplifiesWithin (n + 1) B D D' := by
  obtain ⟨c, hc', hsmall⟩ := exists_isSmall K
  have hc := hsmall c hc'.le le_rfl
  choose F hF using fun u => exists_bentLink (g := g) (T := passDisp u) h hB.smooth hB.bound hl
    (abs_passDisp_le u) hn hc hc'
  have hsm := contDiff_bentKnot (n := n) (c := c) (a := a) (b := b) (q₀ := q₀) (lev := lev)
    (F := F) hB.smooth (contDiff_const.mul Real.contDiff_sin) (contDiff_const (c := (1 : ℝ)))
    (fun u s => by simp only [one_mul]; exact hF u s)
  -- the times of the events
  set U : Set ℝ := (fun T => Real.arcsin (T * (2 / 3))) '' passEvents a b g q₀ q₁ with hU
  obtain ⟨hfin, hcard⟩ := finite_passEvents h hB hn
  have hUfin : U.Finite := hfin.image _
  have hmem : ∀ u, -(π / 2) ≤ u → u ≤ π / 2 → passDisp u ∈ passEvents a b g q₀ q₁ → u ∈ U := by
    intro u h₁ h₂ hu
    refine ⟨_, hu, ?_⟩
    simp only [passDisp, show 3 / 2 * Real.sin u * (2 / 3) = Real.sin u by ring]
    exact Real.arcsin_sin h₁ h₂
  have hval : ∀ e ∈ U, passDisp e ∈ passEvents a b g q₀ q₁ := by
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨l₁, l₂⟩ := abs_le.1 (abs_le_of_mem_passEvents h hB hc hS)
    rw [passDisp, Real.sin_arcsin (by linarith) (by linarith)]
    rwa [show 3 / 2 * (S * (2 / 3)) = S by ring]
  have hend : ∀ u, |passDisp u| = 3 / 2 → u ∉ U := fun u hu hmemU => by
    have := abs_le_of_mem_passEvents h hB hc (hval u hmemU)
    linarith
  have ha : |passDisp (-(π / 2))| = 3 / 2 := by norm_num [passDisp]
  have hb : |passDisp (π / 2)| = 3 / 2 := by norm_num [passDisp]
  have hgen : ∀ u, -(π / 2) ≤ u → u ≤ π / 2 → u ∉ U →
      Reidemeister.IsGeneric (2 * π) fun i t => vertProj (F u i t) := by
    intro u h₁ h₂ hu
    simpa only [vertProj_eq_bentCurve (hF u)] using
      isGeneric_bentCurve h hB (abs_passDisp_le u) hn hc hc' fun e => hu (hmem u h₁ h₂ e)
  obtain ⟨D₀, hD₀⟩ := exists_isProjectionOf_of_isGeneric (F (-(π / 2)))
    (hgen _ le_rfl (by linarith [pi_pos]) (hend _ ha))
  obtain ⟨D₁, hD₁⟩ := exists_isProjectionOf_of_isGeneric (F (π / 2))
    (hgen _ (by linarith [pi_pos]) le_rfl (hend _ hb))
  have hsin : ∀ {e y : ℝ}, -(π / 2) < e → e < π / 2 → passDisp e = -g y →
      Real.arcsin (-g y * (2 / 3)) = e := fun h₁ h₂ he => by
    rw [← he, passDisp, show 3 / 2 * Real.sin _ * (2 / 3) = Real.sin _ by ring]
    exact Real.arcsin_sin h₁.le h₂.le
  set S : Set ℝ := (fun y => Real.arcsin (-g y * (2 / 3))) '' passCrit b g q₀ q₁ with hS
  have hSU : S ⊆ U := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨-g y, ⟨y, Or.inr hy, rfl⟩, rfl⟩
  have hS1 : S.Subsingleton := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    simp only [hB.crit_unique y z hy.1 hz.1]
  have key := fun {B : ℕ} (h₀ : D₀.crossingNumber ≤ B) (h₁ : D₁.crossingNumber ≤ B) =>
    simplifiesWithin_of_events F hsm hUfin hS1 hSU (by linarith [pi_pos]) (hend _ ha) (hend _ hb)
      hgen ?_ ?_ hD₀ hD₁ h₀ h₁
  rotate_left
  · intro e he h₁ h₂
    have hcos : Real.cos e ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨h₁, h₂⟩).ne'
    simpa only [funext fun u => funext fun i => funext fun t =>
      vertProj_eq_bentCurve (hF u) i t] using
      isEventTimeAt_bentCurve h hB hn hc hc' hcos (hval e he)
  · intro e he heS h₁ h₂
    have hcos : Real.cos e ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨h₁, h₂⟩).ne'
    obtain ⟨y, hy | hy, e'⟩ := hval e he
    · obtain ⟨r, s, t, ht⟩ := isTripleTime_of_row h hB hn hc hc' hcos hy e'.symm
      exact ⟨0, 0, 0, r, s, t, by
        simpa only [funext fun u => funext fun i => funext fun t =>
          vertProj_eq_bentCurve (hF u) i t] using ht⟩
    · exact absurd ⟨y, hy, hsin h₁ h₂ e'.symm⟩ heS
  have hcount : hUfin.toFinset.card ≤ n + 1 := by
    rw [← ncard_eq_toFinset_card U hUfin]
    exact (ncard_image_le hfin).trans hcard
  have i₀ : D₀.PlaneIsotopic D := h.planeIsotopic_of_apart hB.smooth hB.bound hl (T := -(3 / 2))
    (by norm_num) hn hc hc' (L := F (-(π / 2)))
    (fun s => by rw [hF]; simp [passDisp]) hD₀ hD
  have i₁ : D₁.PlaneIsotopic D' := h.planeIsotopic_of_apart hB.smooth hB.bound hl (T := 3 / 2)
    (by norm_num) hn hc hc' (L := F (π / 2)) (fun s => by rw [hF]; simp [passDisp]) hD₁ hD'
  have e₀ := i₀.crossingNumber_eq
  have e₁ := i₁.crossingNumber_eq
  have hall := ((SimplifiesWithin.of_planeIsotopic (m := 0) i₀.symm hcr).trans
    ((key (B := B) (by omega) (by omega)).mono hcount le_rfl)).trans
    (SimplifiesWithin.of_planeIsotopic (m := 0) i₁ (show D₁.crossingNumber ≤ B by omega))
  simpa only [zero_add, add_zero] using hall

end LowDimensionalTopology.GridPicture
