/-
Regions next to a stretch of a curve that is straightened in a compact set.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.InnerFace
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree

/-!
# The regions next to a straightened stretch

Let two drawings agree outside a compact set, and let a map of values send the winding numbers at
a point outside the set to those at the same point.  At a point of an arc outside the set it sends
the region on the right to the region there in the second drawing.  When the curve passes two
crossings in the set and the second drawing has none there, the regions on one side before and
behind them go to one region.

## Main results

* `Diagram.RawPD.ComplexDrawing.PartData.eventually_eq_regionMap`;
* `Diagram.RawPD.ComplexDrawing.PartData.regionMap_eq_of_straight`.
-/

open Set Filter ComplexCurve
open scoped Topology

noncomputable section

namespace Diagram.RawPD.ComplexDrawing.PartData

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'}
  {ι ι' : Type} {L L' : ℕ} (M : A.PartData ι L) (M' : B.PartData ι' L')
  [DecidableEq ι] [Finite ι] {K : Set ℂ}
  {g : (ι ⊕ Fin L → (P.Dart → ℤ) → ℤ) → (ι' ⊕ Fin L' → (P'.Dart → ℤ) → ℤ)}

/-- Next to a point of an arc outside the set lies the image of the region on the right. -/
theorem eventually_eq_regionMap (hK : IsClosed K)
    (hg : ∀ x, (∀ p, x ∉ M.partSet p) → x ∉ K → (∀ p, x ∉ M'.partSet p) ∧
      g (fun p => M.partWinding p x) = fun p => M'.partWinding p x)
    {d : P.Dart} {θ : ℝ} (hθ : θ ∈ Ioo 0 (A.len d)) (hout : A.arcPoint d θ ∉ K) {w : ℂ}
    (hw : cross (o.sgn d * A.velocity (A.comp d) (A.par d + o.sgn d * θ)) w < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ p, A.arcPoint d θ + ε * w ∉ M'.partSet p) ∧
      (fun p => M'.partWinding p (A.arcPoint d θ + ε * w)) = g (M.sideValue d) := by
  have hlim : Tendsto (fun ε : ℝ => A.arcPoint d θ + ε * w) (𝓝[>] 0)
      (𝓝 (A.arcPoint d θ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [M.eventually_partWinding_eq_sideValue hθ hw,
    hlim.eventually (hK.isOpen_compl.mem_nhds hout)] with ε hε hεK
  obtain ⟨h₁, h₂⟩ := hg _ hε.1 hεK
  refine ⟨h₁, ?_⟩
  rw [← funext hε.2]
  exact h₂.symm

variable [DecidableEq ι'] [Finite ι']

omit [DecidableEq ι'] in
/-- **The sides before and behind two crossings that are straightened away.** -/
theorem regionMap_eq_of_straight (hK : IsClosed K)
    (hg : ∀ x, (∀ p, x ∉ M.partSet p) → x ∉ K → (∀ p, x ∉ M'.partSet p) ∧
      g (fun p => M.partWinding p x) = fun p => M'.partWinding p x)
    (e : Fin k ≃ Fin k')
    (hag : ∀ i t, A.curve i t ∉ K ∨ B.curve (e i) t ∉ K → B.curve (e i) t = A.curve i t)
    (hB : ∀ i t, B.curve i t ∈ K → B.IsSimple i t) {x : P.Dart} (hx : A.point x ∈ K)
    (hy : A.point (P.edge x) ∈ K) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Ioo 0 (A.len (P.opp x)))
    (hout₀ : A.arcPoint (P.opp x) θ₀ ∉ K) {θ₁ : ℝ}
    (hθ₁ : θ₁ ∈ Ioo 0 (A.len (P.opp (P.edge x))))
    (hout₁ : A.arcPoint (P.opp (P.edge x)) θ₁ ∉ K) :
    g (M.sideValue (P.edge (P.opp x))) = g (M.sideValue (P.opp (P.edge x))) := by
  set i := A.comp x
  set s := o.sgn x
  set t₀ := A.par x - s * θ₀
  set t₁ := A.par x + s * (A.len x + θ₁)
  have hss : s * s = 1 := o.sgn_mul_self x
  obtain ⟨hyc, m, hm⟩ := A.sameParam_arc x (A.len x)
  rw [sub_self, mul_zero, add_zero] at hm
  -- the two points outside
  have hp₀ : SameParam (A.comp (P.edge (P.opp x))) i
      (A.par (P.edge (P.opp x)) + o.sgn (P.edge (P.opp x)) * (A.len (P.opp x) - θ₀)) t₀ := by
    have h := (A.sameParam_arc (P.opp x) θ₀).symm
    rw [A.comp_opp, A.par_opp, o.sgn_opp] at h
    simpa [t₀, s, sub_eq_add_neg] using h
  have hp₁ : SameParam (A.comp (P.opp (P.edge x))) i
      (A.par (P.opp (P.edge x)) + o.sgn (P.opp (P.edge x)) * θ₁) t₁ := by
    rw [A.comp_opp, A.par_opp, o.sgn_opp, o.sgn_edge, neg_neg]
    exact ⟨hyc.symm, -m, by push_cast; simp only [t₁, s]; linarith⟩
  have hs₀ : o.sgn (P.edge (P.opp x)) = s := by rw [o.sgn_edge, o.sgn_opp, neg_neg]
  have hs₁ : o.sgn (P.opp (P.edge x)) = s := by rw [o.sgn_opp, o.sgn_edge, neg_neg]
  have hθ₀' : A.len (P.opp x) - θ₀ ∈ Ioo 0 (A.len (P.edge (P.opp x))) := by
    rw [A.len_edge]; constructor <;> linarith [hθ₀.1, hθ₀.2]
  have hc₀ : A.curve i t₀ ∉ K := by
    rw [← A.curve_eq_of_sameParam hp₀]
    rwa [show A.curve (A.comp (P.edge (P.opp x))) _ = A.arcPoint (P.opp x) θ₀ from
      A.arcPoint_edge _ _]
  have hc₁ : A.curve i t₁ ∉ K := by
    rw [← A.curve_eq_of_sameParam hp₁]
    exact hout₁
  have hv : ∀ {t}, A.curve i t ∉ K → B.velocity (e i) t = A.velocity i t := fun ht =>
    velocity_eq_of_agree hK (fun u hu => hag i u (.inl hu)) ht
  set v₀ : ℂ := s * A.velocity i t₀
  set v₁ : ℂ := s * A.velocity i t₁
  have hright : ∀ t, cross (s * A.velocity i t) (-((s * A.velocity i t) * Complex.I)) < 0 := by
    intro t
    rw [cross_neg_right, cross_mul_self_left, Complex.I_im, mul_one, neg_lt_zero]
    refine Complex.normSq_pos.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => ?_)
      (A.velocity_ne_zero _ _))
    rw [h0] at hss
    norm_num at hss
  -- the stretch is simple in the second drawing
  have hsimple : ∀ u ∈ Ioo (-A.len (P.opp x)) (A.len x + A.len (P.opp (P.edge x))),
      B.IsSimple (e i) (A.par x + s * u) := by
    intro u hu
    by_cases hin : B.curve (e i) (A.par x + s * u) ∈ K
    · exact hB _ _ hin
    have heq := hag i _ (.inr hin)
    have hnot : A.curve i (A.par x + s * u) ∉ K := heq ▸ hin
    have hA : A.IsSimple i (A.par x + s * u) := by
      rcases lt_trichotomy u 0 with h | rfl | h
      · have h' := A.isSimple_arc (P.opp x) (θ := -u) ⟨by linarith, by linarith [hu.1]⟩
        rw [A.comp_opp, A.par_opp, o.sgn_opp] at h'
        simpa [s] using h'
      · exact absurd (by simpa [point] using hx) hnot
      rcases lt_trichotomy u (A.len x) with h' | rfl | h'
      · exact A.isSimple_arc x ⟨h, h'⟩
      · exact absurd hy fun hK' => hnot (by
          rw [A.curve_eq_of_sameParam (A.sameParam_arc x (A.len x))]
          simpa [point] using hK')
      · have h'' := A.isSimple_arc (P.opp (P.edge x)) (θ := u - A.len x)
          ⟨by linarith, by linarith [hu.2]⟩
        rw [A.comp_opp, A.par_opp, o.sgn_opp, o.sgn_edge, neg_neg] at h''
        exact h''.of_sameParam ⟨hyc, m, by simp only [s]; linarith⟩
    intro j u' hj
    obtain ⟨j, rfl⟩ := e.surjective j
    have hj' := hag j u' (.inr (hj ▸ hin))
    obtain ⟨hc, hm'⟩ := hA j u' (hj'.symm.trans (hj.trans heq))
    exact ⟨congrArg e hc, hm'⟩
  -- the region is one along the stretch
  set S : Set ℂ := {q | (∀ p, q ∉ M'.partSet p) ∧
    (fun p => M'.partWinding p q) = g (M.sideValue (P.edge (P.opp x)))}
  have hcomp : ∀ T : Set ℂ, IsPreconnected T → T ⊆ B.supportᶜ →
      ∀ a ∈ T, ∀ b ∈ T, a ∈ S → b ∈ S := by
    intro T hT hsub a ha b hb haS
    have hdj : ∀ p, Disjoint T (M'.partSet p) := fun p =>
      disjoint_left.2 fun q hq hq' => hsub hq (M'.partSet_subset_support p hq')
    exact ⟨fun p h => (hdj p).le_bot ⟨hb, h⟩,
      (M'.partWinding_eq_of_isPreconnected hT hdj hb ha).trans haS.2⟩
  set w₀ := -(v₀ * Complex.I)
  set w₁ := -(v₁ * Complex.I)
  have h₀ : ∀ᶠ ε : ℝ in 𝓝[>] 0, B.curve (e i) t₀ + ε * w₀ ∈ S := by
    have h := M.eventually_eq_regionMap M' hK hg hθ₀'
      (by
        show A.arcPoint (P.edge (P.opp x)) _ ∉ K
        rwa [A.arcPoint_edge]) (w := w₀)
      (by rw [A.velocity_eq_of_sameParam hp₀, hs₀]; exact hright t₀)
    rw [show A.arcPoint (P.edge (P.opp x)) (A.len (P.opp x) - θ₀) = B.curve (e i) t₀ from
      (A.curve_eq_of_sameParam hp₀).trans (hag i t₀ (.inl hc₀)).symm] at h
    exact h
  have hcr : ∀ t, A.curve i t ∉ K →
      0 < -s * cross (B.velocity (e i) t) (-((s * A.velocity i t) * Complex.I)) := fun t ht => by
    have h := hright t
    rw [cross_real_mul_left] at h
    rw [hv ht]
    linarith
  have hrange : ∀ u ∈ Ioo (-A.len (P.opp x)) (A.len x + A.len (P.opp (P.edge x))),
      A.par x + s * u ∈ Ioo (min (A.par x - s * A.len (P.opp x))
          (A.par x + s * (A.len x + A.len (P.opp (P.edge x)))))
        (max (A.par x - s * A.len (P.opp x))
          (A.par x + s * (A.len x + A.len (P.opp (P.edge x))))) := by
    intro u hu
    rcases o.sgn_eq_or x with h | h <;> simp only [s, h] <;>
      refine ⟨min_lt_iff.2 ?_, lt_max_iff.2 ?_⟩
    exacts [.inl (by linarith [hu.1]), .inr (by linarith [hu.2]), .inr (by linarith [hu.2]),
      .inl (by linarith [hu.1])]
  have hsimple' : ∀ t ∈ Ioo (min (A.par x - s * A.len (P.opp x))
          (A.par x + s * (A.len x + A.len (P.opp (P.edge x)))))
        (max (A.par x - s * A.len (P.opp x))
          (A.par x + s * (A.len x + A.len (P.opp (P.edge x))))), B.IsSimple (e i) t := by
    intro t ht
    have h := hsimple (s * (t - A.par x)) ?_
    · rwa [← mul_assoc, hss, one_mul, add_sub_cancel] at h
    have := A.len_pos (P.opp x)
    have := A.len_pos x
    have := A.len_pos (P.opp (P.edge x))
    rcases o.sgn_eq_or x with h | h <;> simp only [s, h] at ht ⊢
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)] at ht
      constructor <;> linarith [ht.1, ht.2]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)] at ht
      constructor <;> linarith [ht.1, ht.2]
  have hlx := A.len_pos x
  have hmove := eventually_mem_iff_of_simple hsimple' hcomp (σ := -s) (t := t₀) (t' := t₁)
    (w := w₀) (w' := w₁)
    (by
      have := hrange (-θ₀) ⟨by linarith [hθ₀.2], by linarith [hθ₀.1, hθ₁.1, hθ₁.2]⟩
      simpa [t₀, sub_eq_add_neg] using this)
    (hrange (A.len x + θ₁) ⟨by linarith [hθ₀.1, hθ₀.2, hθ₁.1], by linarith [hθ₁.2]⟩)
    (hcr t₀ hc₀) (hcr t₁ hc₁) h₀
  have h₁ := M.eventually_eq_regionMap M' hK hg hθ₁ hout₁ (w := w₁)
    (by rw [A.velocity_eq_of_sameParam hp₁, hs₁]; exact hright t₁)
  rw [show A.arcPoint (P.opp (P.edge x)) θ₁ = B.curve (e i) t₁ from
    (A.curve_eq_of_sameParam hp₁).trans (hag i t₁ (.inl hc₁)).symm] at h₁
  obtain ⟨ε, hε, hε'⟩ := (hmove.and h₁).exists
  exact hε.2.symm.trans hε'.2

end Diagram.RawPD.ComplexDrawing.PartData

end
