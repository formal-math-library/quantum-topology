/-
The lift of a crossing in standard position.
-/
import Canon.Bridge.Proofs.MullerSkein.TripleSmoothing
import Canon.Lemmas.Skein.GridAnalysis

/-!
# The lift of a crossing in standard position

At a crossing of a link seen in a window, the window is straightened so that both strands run
through its centre at constant speed.  With heights which are those of a line field outside and
two opposite hills at the crossing, the lift meets a ball over the window in the standard
crossing of two ribbons.

## Main definitions and results

* `Canon.MarkedSurface.IsCrossingLift`: a lift in standard position at a crossing;
* `Canon.MarkedSurface.exists_isCrossingLift`: it exists.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open ShiftBoxes (loopOf arcOf loopOf_isArc arcOf_isArc LoopIndex ArcIndex)

variable {S : MarkedSurface}

/-- The square of half side `3 * k`. -/
def crossingBox (k : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) := {z | ∀ i, |z i| ≤ 3 * k}

/-- The heights `h` give, at the width `r`, a lift of the link `L` in standard position at a
crossing of the window `χ`: after the straightening `F` the two strands run through the box of
scale `k` as the ribbons of the standard crossing, and outside the box the heights are the
values of the field `G`. -/
structure IsCrossingLift (hS : S.BoundaryMarked) (χ : (EuclideanSpace ℝ (Fin 2)) → S.carrier)
    (L : Link S)
    (G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ) (r k : ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (h : Fin L.numCurves → ℝ → ℝ) :
    Prop where
  scale_pos : 0 < k
  scale_le : k ≤ 1 / 12
  isSquareMove : IsSquareMove F
  axes : F 1 '' (crossingShape ∩ modelSquare) = crossingShape ∩ modelSquare
  isLiftHeight : IsLiftHeight L h r
  end_eq : ∀ i, L.isArc i = true → ∀ b, h i (endParam b) = fieldHeight G L i (endParam b)
  outside : ∀ y ∉ χ '' (F 1 '' crossingBox k), ∀ t : ℝ,
    (y, t) ∈ (liftTangle hS isLiftHeight).1.1 ↔ ∃ u ∈ L.directions y, |t - G y u| ≤ r
  inside : ∀ z ∈ crossingBox k, ∀ t : ℝ,
    (χ (F 1 z), t) ∈ (liftTangle hS isLiftHeight).1.1 ↔
      (z 1 = 0 ∧ |t - 4 * r * _root_.Skein.hill (z 0 / k)| ≤ r) ∨
        (z 0 = 0 ∧ |t + 4 * r * _root_.Skein.hill (z 1 / k)| ≤ r)
  over_strip : _root_.Skein.IsCrossStrip (liftLoop L h r) (windowBall (χ ∘ F 1) k 0 (4 * r))
      _root_.Skein.overRibbon ∨
    _root_.Skein.IsArcCrossStrip (liftArc L h r) (windowBall (χ ∘ F 1) k 0 (4 * r))
      _root_.Skein.overRibbon
  under_strip : _root_.Skein.IsCrossStrip (liftLoop L h r) (windowBall (χ ∘ F 1) k 0 (4 * r))
      _root_.Skein.underRibbon ∨
    _root_.Skein.IsArcCrossStrip (liftArc L h r) (windowBall (χ ∘ F 1) k 0 (4 * r))
      _root_.Skein.underRibbon

/-- A train of hills read along an affine parameter is the hill. -/
lemma hillWave_mul_add_int {ρ k : ℝ} (hρ : ρ ≠ 0) (hk : 0 < k) (hsmall : 3 * (|ρ| * k) ≤ 1 / 2)
    {X : ℝ} (hX : |X| ≤ 3) (n : ℤ) :
    _root_.Skein.hillWave (|ρ| * k) (ρ * (k * X) + n) = _root_.Skein.hill X := by
  have hpos : 0 < |ρ| := abs_pos.2 hρ
  have hc : 0 < |ρ| * k := mul_pos hpos hk
  rw [_root_.Skein.hillWave_eq hc (by linarith) n (by
    rw [add_sub_cancel_right, abs_mul, abs_mul, abs_of_pos hk]
    nlinarith [mul_le_mul_of_nonneg_left hX hc.le]), add_sub_cancel_right]
  rcases hρ.lt_or_gt with h | h
  · rw [abs_of_neg h, show ρ * (k * X) / (-ρ * k) = -X by field_simp, _root_.Skein.hill_neg]
  · rw [abs_of_pos h, show ρ * (k * X) / (ρ * k) = X by field_simp]

namespace CurveDiagram

/-- Where a train of hills about a parameter does not vanish, the curve is near that parameter
up to a period. -/
lemma exists_of_hillWave_ne_zero {D : CurveDiagram S} {i : Fin D.numCurves} {t₀ ρ k : ℝ}
    (hρ : ρ ≠ 0) (hk : 0 < k)
    (hin : ∀ X : ℝ, |X| ≤ 3 → t₀ + ρ * (k * X) ∈ innerDomain (D.isArc i)) {t : ℝ}
    (ht : t ∈ paramDomain (D.isArc i))
    (hne : _root_.Skein.hillWave (|ρ| * k) (t - t₀) ≠ 0) :
    ∃ X : ℝ, |X| < 1 ∧ (∃ n : ℤ, t = t₀ + ρ * (k * X) + n) ∧
      D.curve i t = D.curve i (t₀ + ρ * (k * X)) := by
  have hc : 0 < |ρ| * k := mul_pos (abs_pos.2 hρ) hk
  set n := round (t - t₀)
  have hlt : |t - t₀ - n| < |ρ| * k :=
    not_le.1 fun h => hne (_root_.Skein.hillWave_eq_zero hc h)
  have hval : ρ * (k * ((t - t₀ - n) / (ρ * k))) = t - t₀ - n := by field_simp
  have hX : |(t - t₀ - n) / (ρ * k)| < 1 := by
    rw [abs_div, abs_mul, abs_of_pos hk, div_lt_one hc]
    exact hlt
  refine ⟨_, hX, ⟨n, by rw [hval]; ring⟩, ?_⟩
  have hm := hin _ (hX.le.trans (by norm_num))
  rw [hval, show t₀ + (t - t₀ - n) = t - (n : ℝ) by ring] at hm ⊢
  rcases hi : D.isArc i with _ | _
  · simpa using ((D.isTransverse.periodic hi).int_mul n (t - n))
  · rw [hi] at ht hm
    have h1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.2, hm.1]
    have h2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [ht.1, hm.2]
    rw [Int.cast_lt] at h1 h2
    have hn0 : n = 0 := by omega
    rw [hn0]
    simp

end CurveDiagram

/-- The heights read from a line field are periodic on loops. -/
lemma fieldHeight_periodic (G : S.carrier → (EuclideanSpace ℝ (Fin 2)) → ℝ) (L : Link S)
    {i : Fin L.numCurves}
    (hi : L.isArc i = false) : Function.Periodic (fieldHeight G L i) 1 := fun t => by
  have h := L.toCurveDiagram.curveVelocityWithin_add_int hi t 1
  rw [Int.cast_one] at h
  simp only [fieldHeight, hi, L.isTransverse.periodic hi t, h]

variable {χ : (EuclideanSpace ℝ (Fin 2)) → S.carrier} {L : Link S}
    {G : S.carrier → EuclideanSpace ℝ (Fin 2) → ℝ}

/-- **The lift of a crossing in standard position exists**, for a width below the gaps of the
field at the other crossings and at the ends. -/
theorem exists_isCrossingLift (hS : S.BoundaryMarked) (hχ : IsPlanarWindow S χ)
    (hD : L.image ∩ χ '' modelSquare = χ '' (crossingShape ∩ modelSquare))
    (hno : ∀ x ∈ χ '' modelSquare, x ∈ L.crossingPoints → x = χ 0)
    {I : Fin 2 → Fin L.numCurves} {T : Fin 2 → ℝ}
    (hT : ∀ l, T l ∈ innerDomain (L.isArc (I l))) (hI : ∀ l, L.curve (I l) (T l) = χ 0)
    (hu : ∀ l, L.IsStrandDirection (I l) (T l)
      (mfderiv (𝓡 2) (𝓡∂ 2) χ 0 (EuclideanSpace.single l 1)))
    (hlt : L.height (I 1) (T 1) < L.height (I 0) (T 0))
    (hG : IsLineField S G) (hG0 : ∀ z ∈ modelSquare, ∀ u, G (χ z) u = 0) {r : ℝ} (hr : 0 < r)
    (hcr : ∀ i j, ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc j),
      L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      L.curve i s ∉ χ '' modelSquare →
      0 < (fieldHeight G L i s - fieldHeight G L j t) * (L.height i s - L.height j t) ∧
        2 * r < |fieldHeight G L i s - fieldHeight G L j t|)
    (hend : ∀ i, L.isArc i = true → ∀ a j, L.isArc j = true → ∀ b,
      L.curve i (endParam a) = L.curve j (endParam b) → ¬(i = j ∧ a = b) →
      2 * r < |fieldHeight G L i (endParam a) - fieldHeight G L j (endParam b)|) :
    ∃ k F h, IsCrossingLift hS χ L G r k F h := by
  classical
  choose ρ g W hρ hW h0W hg hg0 hg1 hgW using fun l =>
    CurveDiagram.exists_axisStrand hχ hD (hT l) (hI l) (hu l)
  obtain ⟨F, hF, hax, ρ', hρ', hFeq⟩ :=
    exists_isSquareMove_straighten (g := g) hW h0W hg hg0 hg1
  -- the scale
  choose w hw hwW using fun l => Metric.isOpen_iff.1 (hW l) 0 (h0W l)
  obtain ⟨k, hk, hk1, hkρ, hkw, hkl⟩ : ∃ k : ℝ, 0 < k ∧ k ≤ 1 / 12 ∧ 3 * k ≤ ρ' ∧
      (∀ l, 3 * k < w l) ∧ ∀ l, 3 * (|ρ l| * k) ≤ 1 / 2 := by
    have hev : ∀ᶠ k : ℝ in 𝓝 0, k < 1 / 12 ∧ 3 * k < ρ' ∧ (∀ l, 3 * k < w l) ∧
        ∀ l, 3 * (|ρ l| * k) < 1 / 2 := by
      refine (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 12)).and
        (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (gt_mem_nhds hρ') |>.and ((eventually_all.2 fun l => ?_).and
            (eventually_all.2 fun l => ?_)))
      · exact ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (gt_mem_nhds (hw l))
      · exact ((continuous_const.mul (continuous_const.mul continuous_id)).tendsto'
          (0 : ℝ) 0 (by simp)).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨a, b, c, d⟩ := hball (show dist (ε / 2) 0 < ε by simp [abs_of_pos hε, hε])
    exact ⟨ε / 2, half_pos hε, a.le, b.le, c, fun l => (d l).le⟩
  have hbox : crossingBox k ⊆ modelSquare := fun z hz i => by linarith [hz i]
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hFbox : χ '' (F 1 '' crossingBox k) ⊆ χ '' modelSquare := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact mem_image_of_mem χ ((hF.mem_modelSquare_iff hone).2 (hbox hz))
  have hinjω : ∀ {z z' : (EuclideanSpace ℝ (Fin 2))}, χ (F 1 z) = χ (F 1 z') → z = z' := fun e =>
    hF.injective 1 hone (hχ.2.1 e)
  have hsingle : ∀ {l : Fin 2} {X : ℝ}, |X| ≤ 3 →
      EuclideanSpace.single l (k * X) ∈ crossingBox k := fun {l X} hX m => by
    by_cases hm : m = l <;> simp [hm, abs_mul, abs_of_pos hk]
    · nlinarith
    · linarith
  -- the two strands in the box
  have hin : ∀ l, ∀ X : ℝ, |X| ≤ 3 → T l + ρ l * (k * X) ∈ innerDomain (L.isArc (I l)) ∧
      L.curve (I l) (T l + ρ l * (k * X)) = χ (F 1 (EuclideanSpace.single l (k * X))) := by
    intro l X hX
    have hXW : k * X ∈ W l := hwW l (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hk]
      nlinarith [hkw l])
    obtain ⟨h1, h2⟩ := hgW l _ hXW
    refine ⟨h1, h2.trans (congrArg χ ?_)⟩
    rw [hFeq _ fun m => ((hsingle (l := l) hX) m).trans hkρ]
    ext m
    fin_cases l <;> fin_cases m <;> simp [hg0]
  have hF0 : F 1 0 = 0 := by
    rw [hFeq 0 fun m => by simpa using hρ'.le]
    ext m
    fin_cases m <;> simp [hg0]
  have hperh : ∀ (i : Fin L.numCurves) (s : ℝ) (n : ℤ), L.isArc i = true ∧ n ≠ 0 ∨
      L.height i (s + n) = L.height i s := by
    intro i s n
    rcases hi : L.isArc i with _ | _
    · exact .inr (by simpa using (L.periodic_height i hi).int_mul n s)
    · by_cases hn : n = 0
      · exact .inr (by simp [hn])
      · exact .inl ⟨rfl, hn⟩
  have hne2 : ∀ {l l' : Fin 2}, l ≠ l' → ¬(I l = I l' ∧ ∃ n : ℤ, T l' = T l + n) := by
    suffices key : ¬(I 0 = I 1 ∧ ∃ n : ℤ, T 1 = T 0 + n) by
      intro l l' hll
      fin_cases l <;> fin_cases l'
      · exact absurd rfl hll
      · exact key
      · rintro ⟨e, n, hn⟩
        exact key ⟨e.symm, -n, by push_cast; simp at hn ⊢; linarith⟩
      · exact absurd rfl hll
    rintro ⟨e, n, hn⟩
    rcases hperh (I 0) (T 0) n with ⟨hi, hn0⟩ | h
    · have hs0 := hT 0
      have hs1 := hT 1
      rw [hi] at hs0
      rw [← e, hi, hn] at hs1
      have h1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs1.2, hs0.1]
      have h2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hs1.1, hs0.2]
      rw [Int.cast_lt] at h1 h2
      omega
    · rw [← hn] at h
      rw [← h, e] at hlt
      exact lt_irrefl _ hlt
  -- the parameters of a point of the box
  have hplace : ∀ (i : Fin L.numCurves) (t : ℝ), t ∈ paramDomain (L.isArc i) → ∀ (l : Fin 2)
      (X : ℝ), |X| ≤ 3 → L.curve i t = χ (F 1 (EuclideanSpace.single l (k * X))) →
      ∃ l' X', |X'| ≤ 3 ∧ i = I l' ∧ (∃ n : ℤ, t = T l' + ρ l' * (k * X') + n) ∧
        EuclideanSpace.single l' (k * X') = EuclideanSpace.single l (k * X) := by
    intro i t ht l X hX e
    have hti : t ∈ innerDomain (L.isArc i) :=
      CurveDiagram.mem_innerDomain_of_notMem_marked ht (e ▸ (hχ.2.2 _).2.1)
    by_cases hX0 : X = 0
    · subst hX0
      have hs0 : ∀ m, EuclideanSpace.single m (k * (0 : ℝ)) = (0 : (EuclideanSpace ℝ (Fin 2))) :=
          fun m => by
        rw [mul_zero]; ext q; by_cases hq : q = m <;> simp [hq]
      rw [hs0, hF0] at e
      rcases CurveDiagram.eq_param_of_three (hT 0) (hT 1) hti ((hI 0).trans (hI 1).symm)
        ((hI 1).trans e.symm) (hne2 (by decide)) with ⟨hk', n, hn⟩ | ⟨hk', n, hn⟩
      · exact ⟨0, 0, by norm_num, hk', ⟨n, by rw [hn]; ring⟩, by rw [hs0, hs0]⟩
      · exact ⟨1, 0, by norm_num, hk', ⟨n, by rw [hn]; ring⟩, by rw [hs0, hs0]⟩
    · obtain ⟨hin', hc⟩ := hin l X hX
      have hnc : L.curve (I l) (T l + ρ l * (k * X)) ∉ L.crossingPoints := fun hx => by
        have hsq := (hF.mem_modelSquare_iff hone).2 (hbox (hsingle (l := l) hX))
        have h' := hχ.2.1 (hc.symm.trans (hno _ (hc ▸ mem_image_of_mem χ hsq) hx))
        rw [← hF0] at h'
        have := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v l) (hF.injective 1 hone h')
        simp [hk.ne', hX0] at this
      obtain ⟨h1, n, hn⟩ :=
        CurveDiagram.eq_param_of_notMem_crossingPoints hin' hti (hc.trans e.symm) hnc
      exact ⟨l, X, hX, h1.symm, ⟨n, hn⟩, rfl⟩
  -- heights
  set σ : Fin 2 → ℝ := ![1, -1]
  let bump : Fin L.numCurves → ℝ → ℝ := fun i t => 4 * r * ∑ l, σ l *
    if i = I l then _root_.Skein.hillWave (|ρ l| * k) (t - T l) else 0
  set h : Fin L.numCurves → ℝ → ℝ := fun i t => fieldHeight G L i t + bump i t
  have hbump0 : ∀ i, ∀ t ∈ paramDomain (L.isArc i), L.curve i t ∉ χ '' (F 1 '' crossingBox k) →
      bump i t = 0 := by
    intro i t ht hout
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun l _ => ?_)
    split_ifs with hi
    · subst hi
      by_contra hne
      obtain ⟨X, hX, -, e⟩ := CurveDiagram.exists_of_hillWave_ne_zero (hρ l) hk
        (fun X hX => (hin l X hX).1) ht (right_ne_zero_of_mul hne)
      have hX3 : |X| ≤ 3 := hX.le.trans (by norm_num)
      exact hout (by
        rw [e, (hin l X hX3).2]
        exact mem_image_of_mem χ (mem_image_of_mem _ (hsingle hX3)))
    · exact mul_zero _
  have hbump : ∀ l, ∀ X : ℝ, |X| ≤ 3 → ∀ n : ℤ,
      T l + ρ l * (k * X) + n ∈ paramDomain (L.isArc (I l)) →
      h (I l) (T l + ρ l * (k * X) + n) = σ l * (4 * r * _root_.Skein.hill X) := by
    intro l X hX n hp
    have hval : L.curve (I l) (T l + ρ l * (k * X) + n) =
        χ (F 1 (EuclideanSpace.single l (k * X))) := by
      rw [← (hin l X hX).2]
      rcases hi : L.isArc (I l) with _ | _
      · simpa using (L.isTransverse.periodic hi).int_mul n (T l + ρ l * (k * X))
      · have h1 := (hin l X hX).1
        rw [hi] at hp h1
        have e1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hp.2, h1.1]
        have e2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hp.1, h1.2]
        rw [Int.cast_lt] at e1 e2
        obtain rfl : n = 0 := by omega
        simp
    have hG' : fieldHeight G L (I l) (T l + ρ l * (k * X) + n) = 0 := by
      rw [fieldHeight, hval]
      exact hG0 _ ((hF.mem_modelSquare_iff hone).2 (hbox (hsingle hX))) _
    show fieldHeight G L _ _ + bump _ _ = _
    rw [hG', zero_add]
    simp only [bump]
    rw [Finset.sum_eq_single l]
    · rw [if_pos rfl, show T l + ρ l * (k * X) + n - T l = ρ l * (k * X) + n by ring,
        hillWave_mul_add_int (hρ l) hk (hkl l) hX n]
      ring
    · intro l' _ hll
      split_ifs with hi
      · by_contra hne
        have hp' : T l + ρ l * (k * X) + n ∈ paramDomain (L.isArc (I l')) := hi ▸ hp
        obtain ⟨Y, hY, ⟨m, hm⟩, e⟩ := CurveDiagram.exists_of_hillWave_ne_zero (hρ l') hk
          (fun X hX => (hin l' X hX).1) hp' (right_ne_zero_of_mul hne)
        rw [(hin l' Y (hY.le.trans (by norm_num))).2, ← hi, hval] at e
        have e' := hinjω e
        have eX := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v l) e'
        have eY := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v l') e'
        simp [hll, hll.symm, hk.ne'] at eX eY
        exact hne2 hll.symm ⟨hi, n - m, by
          simp only [eX, eY, mul_zero, add_zero] at hm
          push_cast
          linarith⟩
      · exact mul_zero _
    · simp
  -- heights at a crossing
  have hcross : ∀ i j, ∀ s ∈ innerDomain (L.isArc i), ∀ t ∈ innerDomain (L.isArc j),
      L.curve i s = L.curve j t → ¬(i = j ∧ ∃ k : ℤ, t = s + k) →
      0 < (h i s - h j t) * (L.height i s - L.height j t) ∧ 2 * r < |h i s - h j t| := by
    intro i j s hs t ht e hne
    by_cases hsq : L.curve i s ∈ χ '' modelSquare
    rotate_left
    · have hout : L.curve i s ∉ χ '' (F 1 '' crossingBox k) := fun h => hsq (hFbox h)
      simp only [h, hbump0 i s (innerDomain_subset _ hs) hout,
        hbump0 j t (innerDomain_subset _ ht) (e ▸ hout), add_zero]
      exact hcr i j s hs t ht e hne hsq
    have hx := hno _ hsq ⟨i, j, s, hs, t, ht, rfl, e.symm, hne⟩
    have hpl : ∀ {m : Fin L.numCurves} {q : ℝ}, q ∈ innerDomain (L.isArc m) →
        L.curve m q = χ 0 → ∃ l, m = I l ∧ (∃ n : ℤ, q = T l + n) ∧
          h m q = σ l * (4 * r) ∧ L.height m q = L.height (I l) (T l) := by
      intro m q hq hqx
      have hor : ∃ l, m = I l ∧ ∃ n : ℤ, q = T l + n := by
        rcases CurveDiagram.eq_param_of_three (hT 0) (hT 1) hq ((hI 0).trans (hI 1).symm)
          ((hI 1).trans hqx.symm) (hne2 (by decide)) with h' | h'
        exacts [⟨0, h'⟩, ⟨1, h'⟩]
      obtain ⟨l, rfl, n, rfl⟩ := hor
      refine ⟨l, rfl, ⟨n, rfl⟩, ?_, ?_⟩
      · have := hbump l 0 (by norm_num) n (by simpa using innerDomain_subset _ hq)
        simpa [_root_.Skein.hill_zero] using this
      · rcases hperh (I l) (T l) n with ⟨hi, hn⟩ | h'
        · have h1 := hT l
          rw [hi] at hq h1
          have e1 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hq.2, h1.1]
          have e2 : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hq.1, h1.2]
          rw [Int.cast_lt] at e1 e2
          omega
        · exact h'
    obtain ⟨l, rfl, ⟨n, rfl⟩, h1, h2⟩ := hpl hs hx
    obtain ⟨l', rfl, ⟨n', rfl⟩, h1', h2'⟩ := hpl ht (e.symm.trans hx)
    have hll : l ≠ l' := fun hll => hne ⟨congrArg I hll, n' - n, by
      subst hll; push_cast; ring⟩
    rw [h1, h1', h2, h2']
    fin_cases l <;> fin_cases l'
    · exact absurd rfl hll
    · simp [σ] at hlt ⊢
      exact ⟨by nlinarith, by rw [abs_of_pos (by linarith)]; linarith⟩
    · simp [σ] at hlt ⊢
      exact ⟨by nlinarith, by rw [abs_of_neg (by linarith)]; linarith⟩
    · exact absurd rfl hll
  have hendh : ∀ i, L.isArc i = true → ∀ b, h i (endParam b) = fieldHeight G L i (endParam b) :=
    fun i hi b => by
      have hm := L.isTransverse.end_mem_marked hi b
      simp only [h, hbump0 i _ (by rw [hi]; exact endParam_mem_paramDomain b) fun hb => by
        obtain ⟨z, -, e⟩ := hFbox hb
        exact (hχ.2.2 z).2.1 (e ▸ hm), add_zero]
  have hcl : ∀ l, |ρ l| * k < 1 / 2 := fun l => by
    have := hkl l
    nlinarith [mul_nonneg (abs_nonneg (ρ l)) hk.le]
  have H : IsLiftHeight L h r :=
    { contDiffOn := fun i => (hG.contDiffOn _ _ (L.isTransverse.contMDiffOn i)
        (L.isTransverse.2.2.1 i)).add (ContDiff.contDiffOn (contDiff_const.mul
          (ContDiff.sum fun l _ => contDiff_const.mul (by
            split_ifs
            · exact (_root_.Skein.contDiff_hillWave (mul_pos (abs_pos.2 (hρ l)) hk)
                (hcl l)).comp (contDiff_id.sub contDiff_const)
            · exact contDiff_const))))
      periodic := fun i hi t => by
        show fieldHeight G L i (t + 1) + bump i (t + 1) = fieldHeight G L i t + bump i t
        rw [fieldHeight_periodic G L hi t]
        simp only [bump]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
        split_ifs
        · rw [show t + 1 - T l = t - T l + ((1 : ℤ) : ℝ) by push_cast; ring,
            _root_.Skein.hillWave_add_int]
        · rfl
      crossing := fun i j s hs t ht e hne => (hcross i j s hs t ht e hne).1
      end_ne := fun i hi a j hj b e hne heq => by
        rw [hendh i hi, hendh j hj] at heq
        have := hend i hi a j hj b e hne
        rw [heq, sub_self, abs_zero] at this
        linarith
      width_pos := hr
      crossing_gap := fun i j s hs t ht e hne => (hcross i j s hs t ht e hne).2
      end_gap := fun i hi a j hj b e hne => by
        rw [hendh i hi, hendh j hj]
        exact hend i hi a j hj b e hne }
  -- the band over a strand in the box
  have hband : ∀ l, ∀ X : ℝ, |X| ≤ 3 → ∀ s : ℝ,
      liftBand L h r (I l) (T l + ρ l * k * X, s) =
        (χ (F 1 (EuclideanSpace.single l (k * X))),
          σ l * (4 * r * _root_.Skein.hill X) + r * s) := by
    intro l X hX s
    obtain ⟨h1, h2⟩ := hin l X hX
    rw [mul_assoc]
    refine Prod.ext h2 ?_
    have := hbump l X hX 0 (by simpa using innerDomain_subset _ h1)
    rw [Int.cast_zero, add_zero] at this
    show h (I l) _ + r * s = _
    rw [this]
  have hstrip : ∀ l, ∀ P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ X : ℝ, |X| ≤ 3 → ∀ s : ℝ, windowBall (χ ∘ F 1) k 0 (4 * r) (P (X, s)) =
        (χ (F 1 (EuclideanSpace.single l (k * X))),
          σ l * (4 * r * _root_.Skein.hill X) + r * s)) →
      _root_.Skein.IsCrossStrip (liftLoop L h r) (windowBall (χ ∘ F 1) k 0 (4 * r)) P ∨
      _root_.Skein.IsArcCrossStrip (liftArc L h r) (windowBall (χ ∘ F 1) k 0 (4 * r)) P := by
    intro l P hP
    have hc : ρ l * k ≠ 0 := mul_ne_zero (hρ l) hk.ne'
    rcases hi : L.isArc (I l) with _ | _
    · refine .inl ⟨Fintype.equivFin (LoopIndex L) ⟨I l, hi⟩, T l, ρ l * k, 1, hc, by simp,
        fun X hX s _ => ?_⟩
      have e : loopOf L (Fintype.equivFin (LoopIndex L) ⟨I l, hi⟩) = I l := by simp [loopOf]
      rw [hP X (abs_le.2 hX), ← hband l X (abs_le.2 hX), one_mul]
      show liftBand L h r (loopOf L _) _ = _
      rw [e]
    · refine .inr ⟨Fintype.equivFin (ArcIndex L) ⟨I l, hi⟩, T l, ρ l * k, 1, hc, by simp,
        fun X hX s _ => ?_⟩
      have e : arcOf L (Fintype.equivFin (ArcIndex L) ⟨I l, hi⟩) = I l := by simp [arcOf]
      obtain ⟨h1, -⟩ := hin l X (abs_le.2 hX)
      rw [hi, ← mul_assoc] at h1
      refine ⟨h1.1.le, h1.2.le, ?_⟩
      rw [hP X (abs_le.2 hX), ← hband l X (abs_le.2 hX), one_mul]
      show liftBand L h r (arcOf L _) _ = _
      rw [e]
  refine ⟨k, F, h, hk, hk1, hF, hax, H, hendh, fun y hy t => ?_, fun z hz t => ?_, ?_, ?_⟩
  · exact mem_liftTangle_iff_of_heights_eq hS hG H fun i t' ht' e => by
      simp only [h, hbump0 i t' ht' (e ▸ hy), add_zero]
  · constructor
    · intro hmem
      obtain ⟨i, q, hq, s, hs, e⟩ := (mem_liftTangle_iff hS H).1 hmem
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      have hsq := (hF.mem_modelSquare_iff hone).2 (hbox hz)
      obtain ⟨w, hw, ew⟩ := hD.le ⟨e1 ▸ CurveDiagram.apply_mem_image i hq, mem_image_of_mem χ hsq⟩
      obtain ⟨z', hz', ez⟩ := hax.ge hw
      obtain rfl : z' = z := hinjω ((congrArg χ ez).trans ew)
      obtain ⟨l, X, hX, hzl⟩ : ∃ l X, |X| ≤ 3 ∧ z' = EuclideanSpace.single l (k * X) := by
        have hx0 : ∀ l, |z' l / k| ≤ 3 := fun l => by
          rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
          exact hz l
        have hmul : ∀ l, k * (z' l / k) = z' l := fun l => by field_simp
        rcases mul_eq_zero.1 (show z' 0 * z' 1 = 0 from hz'.1) with h | h
        · refine ⟨1, z' 1 / k, hx0 1, ?_⟩
          rw [hmul]
          ext m; fin_cases m <;> simp [h]
        · refine ⟨0, z' 0 / k, hx0 0, ?_⟩
          rw [hmul]
          ext m; fin_cases m <;> simp [h]
      obtain ⟨l', X', hX', rfl, ⟨n, rfl⟩, hs'⟩ := hplace i q hq l X hX (hzl ▸ e1)
      rw [hzl, ← hs']
      rw [show h (I l') _ = _ from hbump l' X' hX' n hq] at e2
      have habs := (abs_sub_le_iff_exists_add_mul hr).2 ⟨s, hs, e2⟩
      have hval : k * X' / k = X' := by field_simp
      fin_cases l'
      · refine .inl ⟨by simp, ?_⟩
        simpa [σ, hval] using habs
      · refine .inr ⟨by simp, ?_⟩
        simpa [σ, hval] using habs
    · intro hor
      obtain ⟨l, hz0, hle⟩ : ∃ l : Fin 2, z = EuclideanSpace.single l (k * (z l / k)) ∧
          |t - σ l * (4 * r * _root_.Skein.hill (z l / k))| ≤ r := by
        have hmul : ∀ l, k * (z l / k) = z l := fun l => by field_simp
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨0, by rw [hmul]; ext m; fin_cases m <;> simp [h1], by simpa [σ] using h2⟩
        · exact ⟨1, by rw [hmul]; ext m; fin_cases m <;> simp [h1],
            by simpa [σ, sub_neg_eq_add] using h2⟩
      obtain ⟨s, hs, e⟩ := (abs_sub_le_iff_exists_add_mul hr).1 hle
      have hX : |z l / k| ≤ 3 := by
        rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
        exact hz l
      refine (mem_liftTangle_iff hS H).2 ⟨I l, T l + ρ l * k * (z l / k),
        innerDomain_subset _ (by rw [mul_assoc]; exact (hin l _ hX).1), s, hs, ?_⟩
      rw [hband l _ hX, ← hz0, e]
  · exact hstrip 0 _ fun X _ s => Prod.ext (congrArg χ (congrArg (F 1) (by
      ext m; fin_cases m <;> simp [_root_.Skein.overRibbon])))
      (by simp [windowBall, _root_.Skein.overRibbon, σ]; ring)
  · exact hstrip 1 _ fun X _ s => Prod.ext (congrArg χ (congrArg (F 1) (by
      ext m; fin_cases m <;> simp [_root_.Skein.underRibbon])))
      (by simp [windowBall, _root_.Skein.underRibbon, σ]; ring)

end Canon.MarkedSurface
