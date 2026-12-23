import Canon.DefectTQFT.AGS.FatGraph
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A product of two loops of the pair of pants that is not simple from the boundary

The surface of two annuli, one after the other, lies in the plane, with holes round `h₁` and `h₂`.
The quotient `(q - h₁) / (q - h₂)` maps it into the plane less `0` and `1`, and the loop of `b a`
has a closed logarithm.  A simple such loop differs from no value of its own shifted by `2πi` or
`-2πi`, so its windings about its start shifted by the one and by the other are opposite.  If it
avoids the cilium, which runs on to infinity, these are its windings about `2πi` and `-2πi`.  But
for `b a` the one is `0` and the other is not.

## Main definitions

* `DefectTQFT.AGS.crossRatio`: the quotient of the displacements from the holes.
* `DefectTQFT.AGS.Tracks`: where the logarithms along a path start and end.

## Main results

* `DefectTQFT.AGS.rise_add_rise_eq_zero`: the opposite windings.
* `DefectTQFT.AGS.not_isSimpleLoopWord_annuli`: `b a` is not simple at the boundary.
-/

open Set Topology unitInterval Complex FactorizationHomology
open scoped Real

noncomputable section

namespace DefectTQFT.AGS

/-- Two logarithms of functions in a constant ratio differ by a constant. -/
theorem sub_eq_sub_of_exp_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) {c : ℂ} (h : ∀ x, exp (f x) = c * exp (g x))
    (x y : X) : f x - f y = g x - g y := by
  have e := isCoveringMap_exp.const_of_comp (g := fun x => f x - g x) (hf.sub hg)
    (fun a b => Subtype.ext (show exp (f a - g a) = exp (f b - g b) by
      rw [Complex.exp_sub, Complex.exp_sub, h, h, mul_div_cancel_right₀ _ (exp_ne_zero _),
        mul_div_cancel_right₀ _ (exp_ne_zero _)])) x y
  linear_combination e

/-- A function without zeros on the plane has a logarithm. -/
theorem exists_log (F : C(ℝ × ℝ, ℂ)) (hF : ∀ q, F q ≠ 0) :
    ∃ L : C(ℝ × ℝ, ℂ), L (0, 0) = log (F (0, 0)) ∧ ∀ q, exp (L q) = F q := by
  obtain ⟨L, ⟨h0, hL⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0, 0)) (exp_log (hF (0, 0))) hF
  exact ⟨L, h0, congrFun hL⟩

/-- A closed curve none of whose chords is `k` rises by opposite amounts about its start shifted by
`k` and by `-k`. -/
theorem rise_add_rise_eq_zero (z : C(ℝ, ℂ)) (hz : z 0 = z 1) {k : ℂ} (h : ∀ a b, z b - z a ≠ k)
    (A B : C(ℝ, ℂ)) (hA : ∀ t, exp (A t) = z t - z 0 - k) (hB : ∀ t, exp (B t) = z t - z 0 + k) :
    A 1 - A 0 + (B 1 - B 0) = 0 := by
  obtain ⟨L, -, hL⟩ := exists_log ⟨fun q => z q.2 - z q.1 - k, by fun_prop⟩
    fun q => sub_ne_zero.2 (h _ _)
  simp only [ContinuousMap.coe_mk] at hL
  have e₁ := sub_eq_sub_of_exp_eq (f := fun t : ℝ => L (0, t)) (g := A) (c := 1) (by fun_prop)
    (by fun_prop) (fun t => by rw [hL, hA, one_mul]) 1 0
  have e₂ := sub_eq_sub_of_exp_eq (f := fun t : ℝ => L (t, 1)) (g := B) (c := -1) (by fun_prop)
    (by fun_prop) (fun t => by rw [hL, hB, ← hz]; ring) 1 0
  have e₃ := sub_eq_sub_of_exp_eq (f := fun t : ℝ => L (t, t)) (g := fun _ => (0 : ℂ)) (c := -k)
    (by fun_prop) (by fun_prop) (fun t => by rw [hL, Complex.exp_zero]; ring) 1 0
  linear_combination e₃ - e₁ - e₂

/-- A continuous real function on the interval that avoids two values and starts between them
stays between them. -/
theorem mem_Ioo_of_avoid {f : I → ℝ} (hf : Continuous f) {a b : ℝ} (ha : ∀ t, f t ≠ a)
    (hb : ∀ t, f t ≠ b) (h0 : f 0 ∈ Ioo a b) (t : I) : f t ∈ Ioo a b := by
  have hc := (isPreconnected_univ (α := I)).image f hf.continuousOn
  constructor
  · refine lt_of_not_ge fun h => ?_
    obtain ⟨s, -, hs⟩ := hc.Icc_subset (mem_image_of_mem f (mem_univ t))
      (mem_image_of_mem f (mem_univ 0)) ⟨h, h0.1.le⟩
    exact ha s hs
  · refine lt_of_not_ge fun h => ?_
    obtain ⟨s, -, hs⟩ := hc.Icc_subset (mem_image_of_mem f (mem_univ 0))
      (mem_image_of_mem f (mem_univ t)) ⟨h0.2.le, h⟩
    exact hb s hs

/-- A point of the plane as a complex number. -/
def planeCoord : C(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ⟨fun q => equivRealProdCLM.symm (q 0, q 1), by fun_prop⟩

theorem planeCoord_re (q : EuclideanSpace ℝ (Fin 2)) : (planeCoord q).re = q 0 := by
  simp [planeCoord]

theorem planeCoord_im (q : EuclideanSpace ℝ (Fin 2)) : (planeCoord q).im = q 1 := by
  simp [planeCoord]

/-- The quotient of the displacements from the holes at `1 - i/2` and `3 - i/2`. -/
def crossRatio (q : ℂ) : ℂ :=
  (q - ⟨1, -1 / 2⟩) / (q - ⟨3, -1 / 2⟩)

/-- The signs of the parts of a logarithm of the quotient. -/
theorem crossRatio_signs {q l : ℂ} (h : exp l = crossRatio q) :
    (-1 / 2 < q.im → Real.sin l.im < 0) ∧ (q.im < -1 / 2 → 0 < Real.sin l.im) ∧
      (q.re < 2 → l.re < 0) ∧ (2 < q.re → 0 < l.re) ∧
      (Real.sin l.im = 0 → q.im = -1 / 2 ∧
        (q.re < 1 ∨ 3 < q.re → 0 < Real.cos l.im) ∧
        (1 < q.re → q.re < 3 → Real.cos l.im < 0)) := by
  have hne : q - ⟨3, -1 / 2⟩ ≠ 0 := fun e => exp_ne_zero l (by
    rw [h, crossRatio, e, div_zero])
  rw [crossRatio, eq_div_iff hne] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [mul_re, mul_im, exp_re, exp_im, sub_re, sub_im] at hr hi
  set e := Real.exp l.re with he
  set c := Real.cos l.im
  set s := Real.sin l.im
  set y := q.im - -1 / 2 with hy
  have he0 : 0 < e := Real.exp_pos _
  have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hD : 0 < (q.re - 3) ^ 2 + y ^ 2 := by
    have := normSq_pos.2 hne
    rw [normSq_apply] at this
    simp only [sub_re, sub_im] at this
    rw [sq, sq]
    exact this
  have hs : e * s * ((q.re - 3) ^ 2 + y ^ 2) = -2 * y := by
    linear_combination (q.re - 3) * hi - y * hr
  have hc : e * c * ((q.re - 3) ^ 2 + y ^ 2) = (q.re - 1) * (q.re - 3) + y ^ 2 := by
    linear_combination (q.re - 3) * hr + y * hi
  have he2 : e ^ 2 * ((q.re - 3) ^ 2 + y ^ 2) = (q.re - 1) ^ 2 + y ^ 2 := by
    linear_combination (e * c * (q.re - 3) - e * s * y + (q.re - 1)) * hr +
      (e * s * (q.re - 3) + e * c * y + y) * hi - e ^ 2 * ((q.re - 3) ^ 2 + y ^ 2) * hsc
  refine ⟨fun hq => ?_, fun hq => ?_, fun hq => ?_, fun hq => ?_, fun h0 => ?_⟩
  · by_contra hn
    have : 0 ≤ e * s * ((q.re - 3) ^ 2 + y ^ 2) :=
      mul_nonneg (mul_nonneg he0.le (not_lt.1 hn)) hD.le
    linarith [hy]
  · by_contra hn
    have : e * s * ((q.re - 3) ^ 2 + y ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he0.le (not_lt.1 hn)) hD.le
    linarith [hy]
  · by_contra hn
    have h1 : 1 ≤ e := Real.one_le_exp (not_lt.1 hn)
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ h1 : 1 ≤ e ^ 2) hD.le
    nlinarith
  · by_contra hn
    have h1 : e ≤ 1 := Real.exp_le_one_iff.2 (not_lt.1 hn)
    have := mul_le_mul_of_nonneg_right (pow_le_one₀ he0.le h1 : e ^ 2 ≤ 1) hD.le
    nlinarith
  · rw [h0, mul_zero, zero_mul] at hs
    have hy0 : y = 0 := by linarith
    rw [hy0] at hc hD
    refine ⟨by linarith [hy], fun hq => ?_, fun hq hq' => ?_⟩
    · have : 0 < e * c * ((q.re - 3) ^ 2 + 0 ^ 2) := by
        rw [hc]; rcases hq with hq | hq <;> nlinarith
      exact pos_of_mul_pos_right (pos_of_mul_pos_left this hD.le) he0.le
    · by_contra hn
      have : 0 ≤ e * c * ((q.re - 3) ^ 2 + 0 ^ 2) :=
        mul_nonneg (mul_nonneg he0.le (not_lt.1 hn)) hD.le
      nlinarith

/-- Along the path every logarithm of the quotient that starts in `a` stays below the real axis
and ends in `c`, and one of its sum with `2πi` that starts in `b` ends in `d`. -/
def Tracks {x y : EuclideanSpace ℝ (Fin 2)} (p : Path x y) (a b c d : Set ℝ) : Prop :=
  ∀ L A : C(I, ℂ), (∀ t, exp (L t) = crossRatio (planeCoord (p t))) →
    (∀ t, exp (A t) = L t + 2 * π * Complex.I) → (L 0).im ∈ a → (A 0).im ∈ b →
    (∀ t, (L t).im < 0) ∧ (L 1).im ∈ c ∧ (A 1).im ∈ d

theorem Tracks.trans {x y z : EuclideanSpace ℝ (Fin 2)} {p : Path x y} {q : Path y z}
    {a b c d e f : Set ℝ} (hp : Tracks p a b c d) (hq : Tracks q c d e f) :
    Tracks (p.trans q) a b e f := by
  intro L A hL hA ha hb
  let fst : C(I, I) := ⟨fun t => ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
    by fun_prop⟩
  let snd : C(I, I) := ⟨fun t => ⟨((t : ℝ) + 1) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩,
    by fun_prop⟩
  have hf : ∀ t, p.trans q (fst t) = p t := fun t => by
    rw [Path.trans_apply]
    split_ifs with h
    · exact congrArg p (Subtype.ext (show 2 * ((t : ℝ) / 2) = t by ring))
    · exact absurd (show (t : ℝ) / 2 ≤ 1 / 2 by linarith [t.2.2]) h
  have hs : ∀ t, p.trans q (snd t) = q t := fun t => by
    rw [Path.trans_apply]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (le_antisymm
        (show (t : ℝ) ≤ 0 by have : ((t : ℝ) + 1) / 2 ≤ 1 / 2 := h; linarith) t.2.1)
      subst ht
      rw [q.source]
      exact (congrArg p (Subtype.ext (by norm_num [snd]))).trans p.target
    · exact congrArg q (Subtype.ext (show 2 * (((t : ℝ) + 1) / 2) - 1 = t by ring))
  have e0 : fst 0 = 0 := Subtype.ext (by norm_num [fst])
  have e1 : fst 1 = snd 0 := Subtype.ext (by norm_num [fst, snd])
  have e2 : snd 1 = 1 := Subtype.ext (by norm_num [snd])
  obtain ⟨h₁, hc, hd⟩ := hp (L.comp fst) (A.comp fst) (fun t => by simp [hL, hf])
    (fun t => hA _) (by simpa [e0] using ha) (by simpa [e0] using hb)
  obtain ⟨h₂, he, hf'⟩ := hq (L.comp snd) (A.comp snd) (fun t => by simp [hL, hs])
    (fun t => hA _) (by simpa [e1] using hc) (by simpa [e1] using hd)
  refine ⟨fun t => ?_, by simpa [e2] using he, by simpa [e2] using hf'⟩
  rcases le_total (t : ℝ) (1 / 2) with ht | ht
  · have := h₁ ⟨2 * t, by constructor <;> linarith [t.2.1]⟩
    simpa [fst] using this
  · have := h₂ ⟨2 * t - 1, by constructor <;> linarith [t.2.2]⟩
    simpa [snd] using this

/-- A segment: the logarithm avoids the ends of its interval, its sum with `2πi` those of the
other, and at the far end both are as said. -/
theorem tracks_segment {x y : EuclideanSpace ℝ (Fin 2)} {a₁ a₂ b₁ b₂ : ℝ} {c d : Set ℝ}
    (ha : a₂ ≤ 0)
    (hL : ∀ (r : ℝ) (l : ℂ), 0 ≤ r → r ≤ 1 →
      exp l = crossRatio ⟨x 0 + r * (y 0 - x 0), x 1 + r * (y 1 - x 1)⟩ →
      l.im ≠ a₁ ∧ l.im ≠ a₂)
    (hA : ∀ (r : ℝ) (l m : ℂ), 0 ≤ r → r ≤ 1 →
      exp l = crossRatio ⟨x 0 + r * (y 0 - x 0), x 1 + r * (y 1 - x 1)⟩ →
      l.im ∈ Ioo a₁ a₂ → exp m = l + 2 * π * Complex.I → m.im ≠ b₁ ∧ m.im ≠ b₂)
    (hend : ∀ l m : ℂ, exp l = crossRatio ⟨y 0, y 1⟩ → l.im ∈ Ioo a₁ a₂ →
      exp m = l + 2 * π * Complex.I → m.im ∈ Ioo b₁ b₂ → l.im ∈ c ∧ m.im ∈ d)
    {a b : Set ℝ} (hab : a ⊆ Ioo a₁ a₂) (hbb : b ⊆ Ioo b₁ b₂) :
    Tracks (Path.segment x y) a b c d := by
  intro L A hLt hAt h0 h0'
  have hq : ∀ t : I, planeCoord (Path.segment x y t) =
      ⟨x 0 + t * (y 0 - x 0), x 1 + t * (y 1 - x 1)⟩ := fun t => by
    apply Complex.ext
    · rw [planeCoord_re]; simp [Path.segment_apply, AffineMap.lineMap_apply_module]; ring
    · rw [planeCoord_im]; simp [Path.segment_apply, AffineMap.lineMap_apply_module]; ring
  simp only [hq] at hLt
  have hl := mem_Ioo_of_avoid (f := fun t => (L t).im) (by fun_prop)
    (fun t => (hL t _ t.2.1 t.2.2 (hLt t)).1) (fun t => (hL t _ t.2.1 t.2.2 (hLt t)).2) (hab h0)
  have hm := mem_Ioo_of_avoid (f := fun t => (A t).im) (by fun_prop)
    (fun t => (hA t _ _ t.2.1 t.2.2 (hLt t) (hl t) (hAt t)).1)
    (fun t => (hA t _ _ t.2.1 t.2.2 (hLt t) (hl t) (hAt t)).2) (hbb h0')
  refine ⟨fun t => (hl t).2.trans_le ha, hend _ _ ?_ (hl 1) (hAt 1) (hm 1)⟩
  rw [hLt 1]
  congr 1
  apply Complex.ext <;> simp

/-- A logarithm of the quotient avoids a multiple of `π`. -/
theorem im_ne_of_sin_eq_zero {q l : ℂ} (h : exp l = crossRatio q) {c : ℝ}
    (hs : Real.sin c = 0)
    (hq : q.im = -1 / 2 →
      (Real.cos c ≤ 0 ∧ (q.re < 1 ∨ 3 < q.re)) ∨ (0 ≤ Real.cos c ∧ 1 < q.re ∧ q.re < 3)) :
    l.im ≠ c := by
  rintro rfl
  obtain ⟨hy, h1, h2⟩ := (crossRatio_signs h).2.2.2.2 hs
  rcases hq hy with ⟨hc, hx⟩ | ⟨hc, hx, hx'⟩
  · exact absurd (h1 hx) (not_lt.2 hc)
  · exact absurd (h2 hx hx') (not_lt.2 hc)

/-- The signs of the parts of the logarithm shifted by `2πi`. -/
theorem shift_signs {l m : ℂ} (h : exp m = l + 2 * π * Complex.I) :
    (0 < l.re → 0 < Real.cos m.im) ∧ (l.re < 0 → Real.cos m.im < 0) ∧
      (-2 * π < l.im → 0 < Real.sin m.im) ∧ (l.im < -2 * π → Real.sin m.im < 0) := by
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [exp_re, exp_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    re_ofNat, im_ofNat, mul_zero, mul_one, zero_mul, sub_zero, add_zero] at hr hi
  have he := Real.exp_pos m.re
  refine ⟨fun hl => ?_, fun hl => ?_, fun hl => ?_, fun hl => ?_⟩ <;> nlinarith

/-- Along `b`, then along `a`, the logarithms end as said. -/
theorem tracks_annuli :
    Tracks ((planeLoop (standardPattern 0 2) (1 : Fin (2 * 0 + 2))).trans
      (planeLoop (standardPattern 0 2) (0 : Fin (2 * 0 + 2))))
      (Ioo (-π) 0) (Ioo (π / 2) π) (Ioo (-π) 0) (Ioo (-(3 * π / 2)) (-π / 2)) := by
  have hp : (((standardPattern 0 2).toEquiv (.inl (0 : Fin (2 * 0 + 2))) : ℕ) = 0 ∧
      ((standardPattern 0 2).toEquiv (.inr (0 : Fin (2 * 0 + 2))) : ℕ) = 1) ∧
      ((standardPattern 0 2).toEquiv (.inl (1 : Fin (2 * 0 + 2))) : ℕ) = 2 ∧
      ((standardPattern 0 2).toEquiv (.inr (1 : Fin (2 * 0 + 2))) : ℕ) = 3 := by decide
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hp
  have hπ := Real.pi_pos
  have s2 : Real.sin (-2 * π) = 0 ∧ Real.cos (-2 * π) = 1 := by simp [neg_mul]
  have s3 : Real.sin (-3 * π) = 0 ∧ Real.cos (-3 * π) = -1 := by
    rw [show -3 * π = -π - 2 * π by ring, Real.sin_sub_two_pi, Real.cos_sub_two_pi]
    simp
  have s1 : Real.sin (-π) = 0 ∧ Real.cos (-π) = -1 := by simp
  have s0 : Real.sin (0 : ℝ) = 0 ∧ Real.cos (0 : ℝ) = 1 := by simp
  have c1 : Real.cos (π / 2) = 0 ∧ Real.cos (-π / 2) = 0 ∧ Real.cos (-(3 * π / 2)) = 0 := by
    refine ⟨Real.cos_pi_div_two, by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two], ?_⟩
    rw [Real.cos_neg, show 3 * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  -- where the sine is negative, and where it is positive
  have low : ∀ {u : ℝ}, 0 < Real.sin u → u ∈ Ioo (-2 * π) 0 → u ∈ Ioo (-2 * π) (-π) :=
    fun {u} h hu => ⟨hu.1, lt_of_not_ge fun h' =>
      absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le hu.2.le h') (not_le.2 h)⟩
  have high : ∀ {u : ℝ}, Real.sin u < 0 → u ∈ Ioo (-2 * π) 0 → u ∈ Ioo (-π) 0 :=
    fun {u} h hu => ⟨lt_of_not_ge fun h' => absurd (Real.sin_nonneg_of_nonneg_of_le_pi
      (x := u + 2 * π) (by linarith [hu.1]) (by linarith)) (by rw [Real.sin_add_two_pi]; linarith),
      hu.2⟩
  unfold planeLoop footVec baseVec
  rw [a0, a1, b0, b1]
  refine Tracks.trans (c := Ioo (-3 * π) (-2 * π)) (d := Ioo (-π) (-π / 2))
    (Tracks.trans (c := Ioo (-3 * π) (-2 * π)) (d := Ioo (-π / 2) 0)
      (Tracks.trans (c := Ioo (-2 * π) (-π)) (d := Ioo (-π / 2) (π / 2))
        (Tracks.trans (c := Ioo (-2 * π) (-π)) (d := Ioo (-π / 2) (π / 2))
          (Tracks.trans (c := Ioo (-π) 0) (d := Ioo 0 (π / 2)) ?_ ?_) ?_) ?_) ?_)
    (Tracks.trans (c := Ioo (-π) 0) (d := Ioo (-(3 * π / 2)) (-π / 2))
      (Tracks.trans (c := Ioo (-2 * π) (-π)) (d := Ioo (-(3 * π / 2)) (-π / 2))
        (Tracks.trans (c := Ioo (-2 * π) (-π)) (d := Ioo (-(3 * π / 2)) (-π / 2))
          (Tracks.trans (c := Ioo (-3 * π) (-2 * π)) (d := Ioo (-(3 * π / 2)) (-π / 2))
            ?_ ?_) ?_) ?_) ?_)
  -- the first loop: to the right leg
  · refine tracks_segment (a₁ := -π) (a₂ := 0) (b₁ := 0) (b₂ := π) le_rfl
      (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_) (fun l m hl hi hm hj => ?_)
      subset_rfl (Ioo_subset_Ioo (by linarith) le_rfl)
    · refine ⟨im_ne_of_sin_eq_zero hl s1.1 fun h => ?_, im_ne_of_sin_eq_zero hl s0.1 fun h => ?_⟩
        <;> norm_num at h
    · have := (shift_signs hm).2.2.1 (by linarith [hi.1])
      constructor <;> rintro e <;> rw [e] at this <;> simp at this
    · refine ⟨hi, hj.1, lt_of_not_ge fun h => ?_⟩
      have := (shift_signs hm).1 ((crossRatio_signs hl).2.2.2.1 (by norm_num))
      exact absurd (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hj.2])) (not_le.2 this)
  · -- down it
    refine tracks_segment (a₁ := -2 * π) (a₂ := 0) (b₁ := -π / 2) (b₂ := π / 2) le_rfl
      (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_) (fun l m hl hi hm hj => ?_)
      (Ioo_subset_Ioo (by linarith) le_rfl) (Ioo_subset_Ioo (by linarith) le_rfl)
    · refine ⟨im_ne_of_sin_eq_zero hl s2.1 fun h => .inr ?_,
        im_ne_of_sin_eq_zero hl s0.1 fun h => .inr ?_⟩ <;> norm_num [s2.2]
    · have := (shift_signs hm).1 ((crossRatio_signs hl).2.2.2.1 (by norm_num))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
    · exact ⟨low ((crossRatio_signs hl).2.1 (by norm_num)) hi, hj⟩
  · -- under it
    refine tracks_segment (a₁ := -2 * π) (a₂ := -π) (b₁ := -π / 2) (b₂ := π / 2) (by linarith)
      (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_) (fun l m hl hi hm hj => ⟨hi, hj⟩)
      subset_rfl subset_rfl
    · refine ⟨im_ne_of_sin_eq_zero hl s2.1 fun h => ?_, im_ne_of_sin_eq_zero hl s1.1 fun h => ?_⟩
        <;> norm_num at h
    · have := (shift_signs hm).1 ((crossRatio_signs hl).2.2.2.1 (by norm_num; linarith))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
  · -- up its end
    refine tracks_segment (a₁ := -3 * π) (a₂ := -π) (b₁ := -π / 2) (b₂ := π / 2) (by linarith)
      (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_) (fun l m hl hi hm hj => ?_)
      (Ioo_subset_Ioo (by linarith) le_rfl) subset_rfl
    · refine ⟨im_ne_of_sin_eq_zero hl s3.1 fun h => .inl ?_,
        im_ne_of_sin_eq_zero hl s1.1 fun h => .inl ?_⟩
      · rw [s3.2]; norm_num
      · rw [s1.2]; norm_num
    · have := (shift_signs hm).1 ((crossRatio_signs hl).2.2.2.1 (by norm_num))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
    · have hs := (crossRatio_signs hl).1 (by norm_num)
      have hl' : l.im < -2 * π := lt_of_not_ge fun h => absurd
        (Real.sin_nonneg_of_nonneg_of_le_pi (x := l.im + 2 * π) (by linarith) (by linarith [hi.2]))
        (by rw [Real.sin_add_two_pi]; linarith)
      refine ⟨⟨hi.1, hl'⟩, hj.1, lt_of_not_ge fun h => ?_⟩
      exact absurd ((shift_signs hm).2.2.2 hl')
        (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [hj.2])))
  · -- back to the vertex
    refine tracks_segment (a₁ := -3 * π) (a₂ := -2 * π) (b₁ := -π) (b₂ := 0) (by linarith)
      (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_) (fun l m hl hi hm hj => ?_)
      subset_rfl (Ioo_subset_Ioo (by linarith) le_rfl)
    · refine ⟨im_ne_of_sin_eq_zero hl s3.1 fun h => ?_, im_ne_of_sin_eq_zero hl s2.1 fun h => ?_⟩
        <;> norm_num at h
    · have := (shift_signs hm).2.2.2 hi.2
      constructor <;> rintro e <;> rw [e] at this <;> simp at this
    · refine ⟨hi, hj.1, lt_of_not_ge fun h => ?_⟩
      have := (shift_signs hm).2.1 ((crossRatio_signs hl).2.2.1 (by norm_num))
      exact absurd (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [hj.2]⟩) (not_le.2 this)
  -- the second loop
  · refine tracks_segment (a₁ := -3 * π) (a₂ := -2 * π) (b₁ := -(3 * π / 2)) (b₂ := -π / 2)
      (by linarith) (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_)
      (fun l m hl hi hm hj => ⟨hi, hj⟩) subset_rfl (Ioo_subset_Ioo (by linarith) le_rfl)
    · refine ⟨im_ne_of_sin_eq_zero hl s3.1 fun h => ?_, im_ne_of_sin_eq_zero hl s2.1 fun h => ?_⟩
        <;> norm_num at h
    · have := (shift_signs hm).2.1 ((crossRatio_signs hl).2.2.1 (by norm_num; linarith))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
  · refine tracks_segment (a₁ := -3 * π) (a₂ := -π) (b₁ := -(3 * π / 2)) (b₂ := -π / 2)
      (by linarith) (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_)
      (fun l m hl hi hm hj => ?_) (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl
    · refine ⟨im_ne_of_sin_eq_zero hl s3.1 fun h => .inl ?_,
        im_ne_of_sin_eq_zero hl s1.1 fun h => .inl ?_⟩
      · rw [s3.2]; norm_num
      · rw [s1.2]; norm_num
    · have := (shift_signs hm).2.1 ((crossRatio_signs hl).2.2.1 (by norm_num))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
    · have hs := (crossRatio_signs hl).2.1 (by norm_num)
      refine ⟨⟨lt_of_not_ge fun h => ?_, hi.2⟩, hj⟩
      have h' := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := l.im + 2 * π) (by linarith)
        (by linarith [hi.1])
      rw [Real.sin_add_two_pi] at h'
      linarith
  · refine tracks_segment (a₁ := -2 * π) (a₂ := -π) (b₁ := -(3 * π / 2)) (b₂ := -π / 2)
      (by linarith) (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_)
      (fun l m hl hi hm hj => ⟨hi, hj⟩) subset_rfl subset_rfl
    · refine ⟨im_ne_of_sin_eq_zero hl s2.1 fun h => ?_, im_ne_of_sin_eq_zero hl s1.1 fun h => ?_⟩
        <;> norm_num at h
    · have := (shift_signs hm).2.1 ((crossRatio_signs hl).2.2.1 (by norm_num; linarith))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
  · refine tracks_segment (a₁ := -2 * π) (a₂ := 0) (b₁ := -(3 * π / 2)) (b₂ := -π / 2)
      le_rfl (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_)
      (fun l m hl hi hm hj => ⟨high ((crossRatio_signs hl).1 (by norm_num)) hi, hj⟩)
      (Ioo_subset_Ioo le_rfl (by linarith)) subset_rfl
    · refine ⟨im_ne_of_sin_eq_zero hl s2.1 fun h => .inr ?_,
        im_ne_of_sin_eq_zero hl s0.1 fun h => .inr ?_⟩ <;> norm_num [s2.2]
    · have := (shift_signs hm).2.1 ((crossRatio_signs hl).2.2.1 (by norm_num))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this
  · refine tracks_segment (a₁ := -π) (a₂ := 0) (b₁ := -(3 * π / 2)) (b₂ := -π / 2)
      le_rfl (fun r l h0 h1 hl => ?_) (fun r l m h0 h1 hl hi hm => ?_)
      (fun l m hl hi hm hj => ⟨hi, hj⟩) subset_rfl subset_rfl
    · refine ⟨im_ne_of_sin_eq_zero hl s1.1 fun h => ?_, im_ne_of_sin_eq_zero hl s0.1 fun h => ?_⟩
        <;> norm_num at h
    · have := (shift_signs hm).2.1 ((crossRatio_signs hl).2.2.1 (by norm_num; linarith))
      constructor <;> rintro e <;> rw [e] at this <;> simp [c1] at this

/-- On two annuli the product `b a` is not the class of a simple loop that meets the cilium only
at the vertex. -/
theorem not_isSimpleLoopWord_annuli :
    ¬ IsSimpleLoopWord (standardPattern 0 2)
      (FreeGroup.of (1 : Fin (2 * 0 + 2)) * FreeGroup.of 0) := by
  rintro ⟨γ, hγ, hinj, hcil⟩
  let P := standardPattern 0 2
  have hp : ((P.toEquiv (.inl (0 : Fin (2 * 0 + 2))) : ℕ) = 0 ∧
      (P.toEquiv (.inr (0 : Fin (2 * 0 + 2))) : ℕ) = 1) ∧
      (P.toEquiv (.inl (1 : Fin (2 * 0 + 2))) : ℕ) = 2 ∧
      (P.toEquiv (.inr (1 : Fin (2 * 0 + 2))) : ℕ) = 3 := by decide
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hp
  let c : GluingPattern.Carrier.{0} P → ℂ := fun m => planeCoord m.down.1.1
  have hc : Continuous c := planeCoord.continuous.comp
    (continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown))
  -- a point below the strip is in one of the bands
  have hband : ∀ m : GluingPattern.Carrier.{0} P, m.down.1.1 1 ≤ 0 →
      (m.down.1.2 = m.down.1.1 1 ∧ m.down.1.1 0 ∈ Ioo (1 / 4 : ℝ) (7 / 4) ∨
        m.down.1.2 = 2 * m.down.1.1 1 ∧ m.down.1.1 0 ∈ Ioo (9 / 4 : ℝ) (15 / 4)) ∧
      (-1 ≤ m.down.1.1 1 → m.down.1.1 0 ≠ 1 ∧ m.down.1.1 0 ≠ 3) := by
    intro m hy
    rcases m.down.2 with ⟨h, -, -⟩ | ⟨i, ⟨-, hb⟩, hz⟩
    · linarith
    rw [min_eq_left hy] at hz
    match i with
    | 0 =>
      rw [a0, a1] at hb
      norm_num at hb hz
      rcases hb with ⟨-, ⟨h, h'⟩ | ⟨h, h'⟩⟩ | ⟨h'', h, h'⟩ <;>
        refine ⟨Or.inl ⟨hz, by linarith, by linarith⟩, fun _ => ⟨?_, ?_⟩⟩ <;>
        intro e <;> linarith
    | 1 =>
      rw [b0, b1] at hb
      norm_num at hb hz
      rcases hb with ⟨-, ⟨h, h'⟩ | ⟨h, h'⟩⟩ | ⟨h'', h, h'⟩ <;>
        refine ⟨Or.inr ⟨hz, by linarith, by linarith⟩, fun _ => ⟨?_, ?_⟩⟩ <;>
        intro e <;> linarith
  have hne : ∀ m, c m ≠ ⟨1, -1 / 2⟩ ∧ c m ≠ ⟨3, -1 / 2⟩ := fun m => by
    constructor <;> intro e <;> have hr := congrArg Complex.re e <;>
      have hi := congrArg Complex.im e <;> simp only [c, planeCoord_re, planeCoord_im] at hr hi <;>
      have h := (hband m (by linarith)).2 (by linarith)
    · exact h.1 hr
    · exact h.2 hr
  have hlt : ∀ m : GluingPattern.Carrier.{0} P, m.down.1.1 1 < 1 := fun m => by
    rcases m.down.2 with ⟨-, h, -⟩ | ⟨i, ⟨-, h | h⟩, -⟩
    · exact h
    · exact h.1
    · linarith [h.1]
  let F : C(GluingPattern.Carrier.{0} P, ℂ) := ⟨fun m => crossRatio (c m),
    (hc.sub continuous_const).div₀ (hc.sub continuous_const) fun m => sub_ne_zero.2 (hne m).2⟩
  have hF : ∀ m, F m ≠ 0 ∧ F m ≠ 1 := fun m => by
    refine ⟨div_ne_zero (sub_ne_zero.2 (hne m).1) (sub_ne_zero.2 (hne m).2), fun e => ?_⟩
    have := congrArg Complex.re ((div_eq_one_iff_eq (sub_ne_zero.2 (hne m).2)).1 e)
    simp at this
  have hcinj : ∀ q q' : ℂ, q' ≠ ⟨3, -1 / 2⟩ → q ≠ ⟨3, -1 / 2⟩ →
      crossRatio q = crossRatio q' → q = q' := fun q q' h' h e => by
    rw [crossRatio, crossRatio, div_eq_div_iff (sub_ne_zero.2 h) (sub_ne_zero.2 h')] at e
    have hd : ((⟨1, -1 / 2⟩ : ℂ) - ⟨3, -1 / 2⟩) ≠ 0 := fun e => by
      have := congrArg Complex.re e
      norm_num at this
    exact sub_eq_zero.1 ((mul_eq_zero.1 (show (⟨1, -1 / 2⟩ - ⟨3, -1 / 2⟩) * (q - q') = 0 by
      linear_combination e)).resolve_left hd)
  have hFinj : ∀ m m', F m = F m' → m = m' := fun m m' e => by
    have hq := hcinj _ _ (hne m').2 (hne m).2 e
    have h0 : m.down.1.1 0 = m'.down.1.1 0 := by
      simpa [c, planeCoord_re] using congrArg Complex.re hq
    have h1 : m.down.1.1 1 = m'.down.1.1 1 := by
      simpa [c, planeCoord_im] using congrArg Complex.im hq
    refine ULift.ext _ _ (Subtype.ext (Prod.ext (PiLp.ext fun j => ?_) ?_))
    · fin_cases j <;> assumption
    rcases le_or_gt (m.down.1.1 1) 0 with hy | hy
    · rcases (hband m hy).1 with ⟨hz, hx, hx'⟩ | ⟨hz, hx, hx'⟩ <;>
        rcases (hband m' (h1 ▸ hy)).1 with ⟨hz', hw, hw'⟩ | ⟨hz', hw, hw'⟩ <;> linarith
    · have key : ∀ n : GluingPattern.Carrier.{0} P, 0 < n.down.1.1 1 → n.down.1.2 = 0 :=
          fun n h => by
        rcases n.down.2 with ⟨-, -, hz⟩ | ⟨i, -, hz⟩
        · exact hz
        · rw [hz, min_eq_right h.le, mul_zero]
      rw [key m hy, key m' (h1 ▸ hy)]
  -- the homotopy to the composite of the loops, and a logarithm on it
  let ℓ := (handleLoop P (1 : Fin (2 * 0 + 2))).trans (handleLoop P (0 : Fin (2 * 0 + 2)))
  have hhom : γ.Homotopic ℓ := by
    refine Path.Homotopic.Quotient.eq.1
      (congrArg FundamentalGroup.toPath (MulOpposite.op_injective (hγ.trans ?_)))
    rw [map_mul, graphClassHom, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FundamentalGroup.Concat.mk_mul_mk]
    rfl
  obtain ⟨H⟩ := hhom
  let pr : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have pr0 : pr 0 = 0 := projIcc_left zero_le_one
  have pr1 : pr 1 = 1 := projIcc_right zero_le_one
  obtain ⟨L, hL00, hL⟩ := exists_log ⟨fun q => F (H (pr q.1, pr q.2)), by fun_prop⟩
    fun q => (hF _).1
  simp only [ContinuousMap.coe_mk] at hL hL00
  set z₀ := L (0, 0) with hz₀
  have hb : c (basePoint P) = ⟨0, 1 / 2⟩ := by
    apply Complex.ext <;> simp [c, planeCoord_re, planeCoord_im, basePoint, baseVec]
  have hez₀ : exp z₀ = crossRatio ⟨0, 1 / 2⟩ := by
    rw [hz₀, hL, pr0, H.apply_zero]
    exact (congrArg F γ.source).trans (congrArg crossRatio hb)
  have hs0 : ∀ s, L (s, 0) = z₀ := fun s => by
    have := sub_eq_sub_of_exp_eq (f := fun s : ℝ => L (s, 0)) (g := fun _ => (0 : ℂ))
      (c := crossRatio ⟨0, 1 / 2⟩) (by fun_prop) (by fun_prop) (fun s => by
        rw [hL, pr0, H.source, Complex.exp_zero, mul_one]
        exact congrArg crossRatio hb) s 0
    exact sub_eq_zero.1 (this.trans (sub_self _))
  have him : z₀.im ∈ Ioo (-π) 0 := by
    have h := (crossRatio_signs hez₀).1 (by norm_num)
    have h1 : -π < z₀.im ∧ z₀.im ≤ π := by
      rw [hL00]; exact ⟨neg_pi_lt_log_im _, log_im_le_pi _⟩
    exact ⟨h1.1, lt_of_not_ge fun h' =>
      absurd (Real.sin_nonneg_of_nonneg_of_le_pi h' h1.2) (not_le.2 h)⟩
  -- the logarithm along the composite
  let m₁ : C(I, ℂ) := ⟨fun t => L (1, t), by fun_prop⟩
  have hprI : ∀ t : I, pr t = t := fun t => projIcc_val zero_le_one t
  have hm₁ : ∀ t : I, exp (m₁ t) = crossRatio (planeCoord
      (((planeLoop P (1 : Fin (2 * 0 + 2))).trans (planeLoop P (0 : Fin (2 * 0 + 2)))) t)) :=
    fun t => by
    show exp (L (1, t)) = _
    rw [hL, pr1, hprI, H.apply_one]
    show crossRatio (planeCoord (ℓ t).down.1.1) = _
    simp only [ℓ, Path.trans_apply]
    split_ifs <;> rfl
  have hw : ∀ (s t : ℝ) (k : ℂ), exp k = 1 → L (s, t) - k ≠ 0 := fun s t k hk e => by
    have := hL (s, t)
    rw [sub_eq_zero.1 e, hk] at this
    exact (hF _).2 this.symm
  have hk : exp (2 * π * Complex.I) = 1 ∧ exp (-(2 * π * Complex.I)) = 1 := by
    rw [Complex.exp_neg, exp_two_pi_mul_I]
    exact ⟨rfl, inv_one⟩
  obtain ⟨W, hW0, hW⟩ := exists_log ⟨fun q => L q + 2 * π * Complex.I, by fun_prop⟩
    fun q e => hw q.1 q.2 _ hk.2 (by rwa [sub_neg_eq_add])
  simp only [ContinuousMap.coe_mk] at hW hW0
  have hrise : ∀ s, W (s, 1) - W (s, 0) = W (0, 1) - W (0, 0) := fun s => by
    have e1 := sub_eq_sub_of_exp_eq (f := fun s : ℝ => W (s, 1))
      (g := fun _ => (0 : ℂ)) (c := L (0, 1) + 2 * π * Complex.I) (by fun_prop) (by fun_prop)
      (fun s => by
        have : L (s, 1) = L (0, 1) := by
          have := sub_eq_sub_of_exp_eq (f := fun s : ℝ => L (s, 1)) (g := fun _ => (0 : ℂ))
            (c := crossRatio ⟨0, 1 / 2⟩) (by fun_prop) (by fun_prop) (fun s => by
              rw [hL, pr1, H.target, Complex.exp_zero, mul_one]
              exact congrArg crossRatio hb) s 0
          exact sub_eq_zero.1 (this.trans (sub_self _))
        rw [hW, this, Complex.exp_zero, mul_one]) s 0
    have e2 := sub_eq_sub_of_exp_eq (f := fun s : ℝ => W (s, 0))
      (g := fun _ => (0 : ℂ)) (c := z₀ + 2 * π * Complex.I) (by fun_prop) (by fun_prop)
      (fun s => by rw [hW, hs0, Complex.exp_zero, mul_one]) s 0
    linear_combination e1 - e2
  have hA0 : (W (1, 0)).im ∈ Ioo (π / 2) π := by
    have e : W (1, 0) = W (0, 0) := by
      have := sub_eq_sub_of_exp_eq (f := fun s : ℝ => W (s, 0))
        (g := fun _ => (0 : ℂ)) (c := z₀ + 2 * π * Complex.I) (by fun_prop) (by fun_prop)
        (fun s => by rw [hW, hs0, Complex.exp_zero, mul_one]) 1 0
      exact sub_eq_zero.1 (this.trans (sub_self _))
    have hm : exp (W (0, 0)) = z₀ + 2 * π * Complex.I := hW (0, 0)
    have h1 : -π < (W (0, 0)).im ∧ (W (0, 0)).im ≤ π := by
      rw [hW0]; exact ⟨neg_pi_lt_log_im _, log_im_le_pi _⟩
    have hsin := (shift_signs hm).2.2.1 (by linarith [him.1, Real.pi_pos])
    have hcos := (shift_signs hm).2.1 ((crossRatio_signs hez₀).2.2.1 (by norm_num))
    rw [e]
    refine ⟨lt_of_not_ge fun h => ?_, lt_of_le_of_ne h1.2 fun h => by simp [h] at hsin⟩
    rcases le_total 0 (W (0, 0)).im with h' | h'
    · exact absurd (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h⟩) (not_le.2 hcos)
    · exact absurd (Real.sin_nonpos_of_nonpos_of_neg_pi_le h' h1.1.le) (not_le.2 hsin)
  obtain ⟨hneg, hend, hA1⟩ := tracks_annuli m₁ ⟨fun t => W (1, t), by fun_prop⟩ hm₁
    (fun t => hW (1, t)) (by show (L (1, ((0 : I) : ℝ))).im ∈ _; rw [Icc.coe_zero, hs0]; exact him)
    (by show (W (1, ((0 : I) : ℝ))).im ∈ _; rw [Icc.coe_zero]; exact hA0)
  change (L (1, ((1 : I) : ℝ))).im ∈ _ at hend
  change (W (1, ((1 : I) : ℝ))).im ∈ _ at hA1
  rw [Icc.coe_one] at hend hA1
  have hclosed : L (1, 1) = z₀ := by
    refine exp_inj_of_neg_pi_lt_of_le_pi (hend.1) (by linarith [hend.2, Real.pi_pos])
      him.1 (by linarith [him.2, Real.pi_pos]) ?_
    rw [hL, hez₀, pr1, H.target]
    exact congrArg crossRatio hb
  have hs1 : ∀ s, L (s, 1) = z₀ := fun s => by
    have := sub_eq_sub_of_exp_eq (f := fun s : ℝ => L (s, 1)) (g := fun _ => (0 : ℂ))
      (c := crossRatio ⟨0, 1 / 2⟩) (by fun_prop) (by fun_prop) (fun s => by
        rw [hL, pr1, H.target, Complex.exp_zero, mul_one]
        exact congrArg crossRatio hb) s 1
    exact (sub_eq_zero.1 (this.trans (sub_self _))).trans hclosed
  -- no chord of the simple loop is a multiple of `2πi` other than `0`
  let z : C(ℝ, ℂ) := ⟨fun t => L (0, pr t), by fun_prop⟩
  have hzz : z 0 = z₀ ∧ z 1 = z₀ := by
    simp only [z, ContinuousMap.coe_mk, pr0, pr1, Icc.coe_zero, Icc.coe_one, hs1, hz₀, and_self]
  have hez : ∀ t, exp (z t) = F (γ (pr t)) := fun t => by
    show exp (L (0, (pr t : ℝ))) = _
    rw [hL, pr0, hprI, H.apply_zero]
    rfl
  have hends : ∀ t : I, γ t = basePoint P → t = 0 ∨ t = 1 := fun t h => by
    rcases eq_or_ne t 1 with h' | h'
    · exact Or.inr h'
    · exact Or.inl (hinj ⟨t.2.1, lt_of_le_of_ne t.2.2 h'⟩ ⟨le_rfl, zero_lt_one⟩
        (h.trans γ.source.symm))
  have hval : ∀ {t : ℝ}, pr t = 0 ∨ pr t = 1 → z t = z₀ := fun {t} h => by
    show L (0, (pr t : ℝ)) = _
    rcases h with h | h <;> rw [h]
    · exact (congrArg L (by norm_num)).trans (hs0 0)
    · exact (congrArg L (by norm_num)).trans (hs1 0)
  have hchord : ∀ k : ℂ, exp k = 1 → k ≠ 0 → ∀ a b, z b - z a ≠ k := fun k hk hk0 a b e => by
    have heq : γ (pr b) = γ (pr a) := hFinj _ _ (by
      rw [← hez, ← hez, sub_eq_iff_eq_add.1 e, Complex.exp_add, hk, one_mul])
    refine hk0 (e.symm.trans (sub_eq_zero.2 ?_))
    rcases eq_or_ne (pr a) 1 with ha | ha
    · rw [hval (Or.inr ha)]
      exact hval (hends _ (heq.trans (by rw [ha, γ.target])))
    rcases eq_or_ne (pr b) 1 with hb' | hb'
    · rw [hval (Or.inr hb')]
      exact (hval (hends _ (heq.symm.trans (by rw [hb', γ.target])))).symm
    · show L (0, (pr b : ℝ)) = L (0, (pr a : ℝ))
      rw [hinj ⟨(pr b).2.1, lt_of_le_of_ne (pr b).2.2 hb'⟩
        ⟨(pr a).2.1, lt_of_le_of_ne (pr a).2.2 ha⟩ heq]
  -- the cilium, on to infinity
  let num : C(ℝ, ℂ) := ⟨fun r => (1 - (pr r : ℝ) : ℂ) * ⟨-1, 1⟩ + (pr r : ℝ) * Complex.I,
    by fun_prop⟩
  let den : C(ℝ, ℂ) := ⟨fun r => (1 - (pr r : ℝ) : ℂ) * ⟨-3, 1⟩ + (pr r : ℝ) * Complex.I,
    by fun_prop⟩
  have hden : ∀ r, den r ≠ 0 := fun r e => by
    have := congrArg Complex.im e
    simp [den] at this
  have hslit : ∀ r, num r / den r ∈ slitPlane := fun r => by
    rcases eq_or_ne (pr r) 1 with h | h
    · left
      simp [num, den, h]
    · right
      have h1 : 0 < 1 - (pr r : ℝ) :=
        sub_pos.2 (lt_of_le_of_ne (pr r).2.2 fun e => h (Subtype.ext e))
      have hN := normSq_pos.2 (hden r)
      rw [div_im, ← sub_div]
      refine (div_neg_of_neg_of_pos ?_ hN).ne
      simp [num, den]
      nlinarith
  let cil : C(ℝ, ℂ) := ⟨fun r => log (num r / den r),
    ((num.continuous.div₀ den.continuous hden).clog hslit)⟩
  have hcil0 : cil 0 = z₀ := by
    show log _ = _
    rw [hL00, pr0, H.apply_zero]
    show log _ = log (F (γ 0))
    rw [γ.source]
    refine congrArg log ((?_ : _ = crossRatio (c (basePoint P))))
    rw [hb]
    simp only [num, den, crossRatio, ContinuousMap.coe_mk, pr0, Icc.coe_zero]
    congr 1 <;> apply Complex.ext <;> norm_num
  have hcil1 : cil 1 = 0 := by
    show log _ = _
    simp [num, den, pr1]
  have havoid : ∀ k : ℂ, exp k = 1 → k ≠ 0 → ∀ r t, z t - cil r - k ≠ 0 := fun k hk hk0 r t e => by
    have he : F (γ (pr t)) = num r / den r := by
      rw [← hez, show z t = cil r + k by linear_combination e, Complex.exp_add, hk, mul_one]
      exact exp_log (slitPlane_ne_zero (hslit r))
    rcases eq_or_ne (pr r) 1 with h | h
    · exact (hF _).2 (by rw [he]; simp [num, den, h])
    have h1 : (0 : ℝ) < 1 - (pr r : ℝ) :=
      sub_pos.2 (lt_of_le_of_ne (pr r).2.2 fun e => h (Subtype.ext e))
    let q : ℂ := ⟨0, 1 / 2 + (pr r : ℝ) / (1 - (pr r : ℝ))⟩
    have hq3 : q ≠ ⟨3, -1 / 2⟩ := fun e => by
      have := congrArg Complex.re e
      norm_num [q] at this
    have hqc : crossRatio q = num r / den r := by
      rw [crossRatio, div_eq_div_iff (sub_ne_zero.2 hq3) (hden r)]
      apply Complex.ext <;> simp [q, num, den] <;> field_simp <;> ring
    have hpt := hcinj _ _ hq3 (hne _).2 (he.trans hqc.symm)
    have hx := congrArg Complex.re hpt
    have hy := congrArg Complex.im hpt
    simp only [c, q, planeCoord_re, planeCoord_im] at hx hy
    have hnn : 0 ≤ (pr r : ℝ) / (1 - (pr r : ℝ)) := div_nonneg (pr r).2.1 h1.le
    have htz := hcil (pr t) ⟨by linarith, hx⟩
    have hbase : γ (pr t) = basePoint P := by
      rcases htz with h | h <;> rw [h]
      · exact γ.source
      · exact γ.target
    rw [hbase] at hy
    simp [basePoint, baseVec] at hy
    rcases hy with hy | hy
    · refine hk0 ?_
      have hr0 : pr r = 0 := hy
      have : cil r = z₀ := by
        rw [← hcil0]
        show log _ = log _
        simp [num, den, hr0, pr0]
      rw [hval htz, this, sub_self, zero_sub, neg_eq_zero] at e
      exact e
    · linarith
  -- the rise about the start shifted by `k` is that about `k`
  have hshift : ∀ k : ℂ, exp k = 1 → k ≠ 0 → ∀ A B : C(ℝ, ℂ),
      (∀ t, exp (A t) = z t - z 0 - k) → (∀ t, exp (B t) = z t - k) →
      A 1 - A 0 = B 1 - B 0 := fun k hk hk0 A B hA hB => by
    obtain ⟨V, -, hV⟩ := exists_log ⟨fun q => z q.2 - cil q.1 - k, by fun_prop⟩
      fun q => havoid k hk hk0 _ _
    simp only [ContinuousMap.coe_mk] at hV
    have e1 := sub_eq_sub_of_exp_eq (f := fun t : ℝ => V (0, t)) (g := A) (c := 1) (by fun_prop)
      (by fun_prop) (fun t => by rw [hV, hA, one_mul, hcil0, hzz.1]) 1 0
    have e2 := sub_eq_sub_of_exp_eq (f := fun t : ℝ => V (1, t)) (g := B) (c := 1) (by fun_prop)
      (by fun_prop) (fun t => by rw [hV, hB, one_mul, hcil1, sub_zero]) 1 0
    have e3 := sub_eq_sub_of_exp_eq (f := fun r : ℝ => V (r, 1)) (g := fun r : ℝ => V (r, 0))
      (c := 1) (by fun_prop) (by fun_prop) (fun r => by rw [hV, hV, one_mul, hzz.1, hzz.2]) 1 0
    linear_combination e2 - e1 - e3
  -- the rises about `2πi` and `-2πi`
  set k : ℂ := 2 * π * Complex.I with hkdef
  have hk0 : k ≠ 0 := two_pi_I_ne_zero
  obtain ⟨U, -, hU⟩ := exists_log ⟨fun q => L q - k, by fun_prop⟩ fun q => hw q.1 q.2 _ hk.1
  simp only [ContinuousMap.coe_mk] at hU
  obtain ⟨P₁, -, hP₁⟩ := exists_log ⟨fun q => z q.2 - z 0 - k, by fun_prop⟩
    fun q => hchord k hk.1 hk0 0 q.2 ∘ sub_eq_zero.1
  obtain ⟨P₂, -, hP₂⟩ := exists_log ⟨fun q => z q.2 - z 0 + k, by fun_prop⟩
    fun q e => hchord (-k) hk.2 (neg_ne_zero.2 hk0) 0 q.2
      (by simp only [ContinuousMap.coe_mk] at e; linear_combination e)
  simp only [ContinuousMap.coe_mk] at hP₁ hP₂
  let row (V : C(ℝ × ℝ, ℂ)) : C(ℝ, ℂ) := ⟨fun t => V (0, t), by fun_prop⟩
  let rowU : C(ℝ, ℂ) := ⟨fun t => U (0, pr t), by fun_prop⟩
  let rowW : C(ℝ, ℂ) := ⟨fun t => W (0, pr t), by fun_prop⟩
  have e := rise_add_rise_eq_zero z (hzz.1.trans hzz.2.symm) (hchord k hk.1 hk0) (row P₁) (row P₂)
    (fun t => hP₁ (0, t)) (fun t => hP₂ (0, t))
  have eU := hshift k hk.1 hk0 (row P₁) rowU (fun t => hP₁ (0, t)) fun t => hU (0, pr t)
  have eW := hshift (-k) hk.2 (neg_ne_zero.2 hk0) (row P₂) rowW
    (fun t => (hP₂ (0, t)).trans (sub_neg_eq_add _ _).symm)
    fun t => (hW (0, pr t)).trans (sub_neg_eq_add _ _).symm
  simp only [row, rowU, rowW, ContinuousMap.coe_mk, pr0, pr1, Icc.coe_zero, Icc.coe_one] at e eU eW
  -- about `2πi` the composite does not rise
  have hlog : U (1, 1) - U (1, 0) = 0 := by
    have him' : ∀ t : ℝ, (L (1, (pr t : ℝ)) - k).im < 0 := fun t => by
      have := hneg (pr t)
      simp [m₁, k] at this ⊢
      linarith [Real.pi_pos]
    have hs : ∀ t : ℝ, L (1, (pr t : ℝ)) - k ∈ slitPlane := fun t => Or.inr (him' t).ne
    have := sub_eq_sub_of_exp_eq (f := fun t : ℝ => U (1, (pr t : ℝ)))
      (g := fun t : ℝ => log (L (1, (pr t : ℝ)) - k)) (c := 1) (by fun_prop)
      ((Continuous.sub (by fun_prop) continuous_const).clog hs)
      (fun t => by rw [hU, one_mul, exp_log (slitPlane_ne_zero (hs t))]) 1 0
    simp only [pr0, pr1, Icc.coe_zero, Icc.coe_one, hs0, hs1, sub_self] at this
    exact this
  have hU0 : U (0, 1) - U (0, 0) = 0 := by
    have := sub_eq_sub_of_exp_eq (f := fun s : ℝ => U (s, 1)) (g := fun s : ℝ => U (s, 0))
      (c := 1) (by fun_prop) (by fun_prop) (fun s => by rw [hU, hU, one_mul, hs0, hs1]) 1 0
    linear_combination hlog - this
  have hW1 : (W (1, 1) - W (1, 0)).im < 0 := by
    rw [Complex.sub_im]
    linarith [hA0.1, hA1.2, Real.pi_pos]
  have h0 : W (1, 1) - W (1, 0) = 0 := by
    linear_combination hrise 1 + e - eU - eW - hU0
  rw [h0, Complex.zero_im] at hW1
  exact lt_irrefl _ hW1

end DefectTQFT.AGS
