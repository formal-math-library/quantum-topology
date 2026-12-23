import Canon.Lemmas.Export.Skein.FoldedTriangle
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Data.Set.Card
import Mathlib.Topology.Homotopy.Lifting

/-!
# Least numbers of crossings of arcs and of the circle round the puncture

* An arc that meets a set at most in its ends meets it no more often than any arc with these ends.
* Every loop homotopic to the circle round the puncture of the folded triangle meets the folded
  edge.
-/

open Set
open scoped Real unitInterval

noncomputable section

namespace Export

/-- An arc meeting `A` only in its ends does so no more often than any arc with the same ends. -/
theorem encard_mem_le_of_ends {X : Type*} {f g : ℝ → X} {A : Set X} {p : ℝ → Prop}
    (h0 : g 0 = f 0) (h1 : g 1 = f 1) (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ A → t = 0 ∨ t = 1) :
    {t | t ∈ Icc (0 : ℝ) 1 ∧ p t ∧ f t ∈ A}.encard ≤
      {t | t ∈ Icc (0 : ℝ) 1 ∧ p t ∧ g t ∈ A}.encard :=
  encard_le_encard fun t ⟨ht, hp, hf⟩ => ⟨ht, hp, by
    rcases h t ht hf with rfl | rfl
    · rwa [h0]
    · rwa [h1]⟩

/-- A loop in the punctured plane homotopic to a circle round the origin meets the positive ray. -/
theorem exists_pos_real_of_homotopy {F : C(I × I, ℂ)} (hne : ∀ p, F p ≠ 0)
    (hloop : ∀ u, F (u, 1) = F (u, 0))
    (hstart : ∀ t : I, F (0, t) = Complex.exp (Real.log (1 / 2) + 2 * π * (t : ℝ) * Complex.I)) :
    ∃ t : I, (t : ℝ) < 1 ∧ 0 < (F (1, t)).re ∧ (F (1, t)).im = 0 := by
  by_contra hno
  push Not at hno
  let G : C(I × I, {z : ℂ // z ≠ 0}) := ⟨fun q => ⟨F q, hne q⟩, by fun_prop⟩
  let f : C(I, ℂ) :=
    ⟨fun t => Real.log (1 / 2) + 2 * π * (t : ℝ) * Complex.I, by fun_prop⟩
  have hf : ∀ t, G (0, t) = ⟨Complex.exp (f t), Complex.exp_ne_zero _⟩ := fun t =>
    Subtype.ext (hstart t)
  let L := Complex.isCoveringMap_exp.liftHomotopy G f hf
  have hexp : ∀ q, Complex.exp (L q) = F q := fun q =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts G f hf) q)
  have hzero : ∀ t, L (0, t) = f t := fun t =>
    Complex.isCoveringMap_exp.liftHomotopy_zero G f hf t
  have hD : ∀ u, L (u, 1) = L (0, 1) - L (0, 0) + L (u, 0) := by
    have hint : ∀ u, ∃ k : ℤ, L (u, 1) - L (u, 0) = k * (2 * π * Complex.I) := fun u => by
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        ((hexp (u, 1)).trans ((hloop u).trans (hexp (u, 0)).symm))
      exact ⟨k, by rw [hk]; ring⟩
    choose k hk using hint
    have hc : Continuous fun u : I => ((k u : ℤ) : ℝ) := by
      have : (fun u : I => ((k u : ℤ) : ℝ)) = fun u => (L (u, 1) - L (u, 0)).im / (2 * π) :=
        funext fun u => by rw [hk u]; simp
      rw [this]
      fun_prop
    intro u
    have := hk u
    rw [PreconnectedSpace.constant inferInstance
      (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hc) (x := u) (y := 0), ← hk 0]
      at this
    linear_combination this
  have hslit : ∀ t : I, -F (1, t) ∈ Complex.slitPlane := fun t => by
    suffices h : ¬ (0 < (F (1, t)).re ∧ (F (1, t)).im = 0) by
      rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_ne_zero]
      by_contra hneg
      push Not at hneg
      refine h ⟨lt_of_le_of_ne (by linarith [hneg.1]) fun hre => hne (1, t) ?_, hneg.2⟩
      exact Complex.ext hre.symm hneg.2
    rintro ⟨hre, him⟩
    rcases t.2.2.lt_or_eq with ht | ht
    · exact hno t ht hre him
    · obtain rfl : t = 1 := Subtype.ext ht
      rw [hloop] at hre him
      exact hno 0 zero_lt_one hre him
  have hint : ∀ t : I, ∃ k : ℤ,
      L (1, t) = Complex.log (-F (1, t)) + π * Complex.I + k * (2 * π * Complex.I) := fun t => by
    refine Complex.exp_eq_exp_iff_exists_int.1 ?_
    rw [hexp, Complex.exp_add, Complex.exp_pi_mul_I,
      Complex.exp_log (neg_ne_zero.2 (hne _)), mul_neg_one, neg_neg]
  choose k hk using hint
  have hc : Continuous fun t : I => ((k t : ℤ) : ℝ) := by
    have : (fun t : I => ((k t : ℤ) : ℝ)) =
        fun t => ((L (1, t)).im - (Complex.log (-F (1, t))).im - π) / (2 * π) :=
      funext fun t => by rw [hk t]; simp; field_simp; ring
    rw [this]
    refine ((Continuous.sub ?_ (Complex.continuous_im.comp ?_)).sub continuous_const).div_const _
    · fun_prop
    · exact continuous_iff_continuousAt.2 fun t =>
        (continuousAt_clog (hslit t)).comp (f := fun s : I => -F (1, s)) (by fun_prop)
  have h1 := hD 1
  rw [hzero, hzero, hk, hk, hloop, PreconnectedSpace.constant inferInstance
    (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hc) (x := 1) (y := 0)] at h1
  have := congrArg Complex.im h1
  simp [f] at this

namespace FoldedTriangle

/-- The points of the ray `x > 1`, `y = 0` lie on the edge `1`. -/
theorem mem_edgeSet_one_of_ray {u : surface} (h0 : 1 < u.1.val 0) (h1 : u.1.val 1 = 0) :
    u ∈ triangulation.edgeSet 1 := by
  obtain ⟨X, hX⟩ : ∃ X, u.1.val 0 = X := ⟨_, rfl⟩
  rw [hX] at h0
  obtain ⟨r, hr⟩ : ∃ r, r = (X - 1) / (X + 1) := ⟨_, rfl⟩
  have hr0 : 0 < r := hr ▸ div_pos (by linarith) (by linarith)
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; linarith
  let x : Surface.idealTriangle := ⟨![r, 0, 1 - r],
    ⟨fun i => by fin_cases i <;> simp <;> linarith, by simp [Fin.sum_univ_three]⟩,
    fun i => by fin_cases i <;> simp <;> linarith⟩
  refine ⟨(), 2, x, show side () 2 = 1 from rfl, rfl, ?_⟩
  obtain ⟨e0, e1⟩ := faceMap_val () x
  have hf : fold x.1 = -(r : ℂ) := by
    rw [fold_of_side (x := x) (Or.inr rfl)]
    simp [x]
  refine Subtype.ext (EuclideanHalfSpace.ext _ _ ?_)
  ext i
  fin_cases i
  · show (triangulation.faceMap () x).1.val 0 = u.1.val 0
    rw [e0, hX, hf, cayley_re]
    simp [Complex.normSq_apply]
    have hden : (1 : ℝ) + -r ≠ 0 := by linarith
    field_simp
    rw [hr]
    field_simp
    ring
  · show (triangulation.faceMap () x).1.val 1 = u.1.val 1
    rw [e1, h1, hf, cayley_im]
    simp

variable {g : ℝ → ℝ} (hg : ∀ s, |g s| ≤ 1 / 4)

/-- A loop homotopic to the circle round the puncture meets the folded edge. -/
theorem exists_mem_edgeSet_one_of_homotopy (h0 : g 0 = 0) {H : ℝ × ℝ → surface}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (hstart : ∀ t, H (0, t) = circle hg t)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H (u, t + 1) = H (u, t)) :
    ∃ t ∈ Ico (0 : ℝ) 1, H (1, t) ∈ triangulation.edgeSet 1 := by
  have hz : Continuous fun v : surface => coord v.1 - 1 := by
    have hv : ∀ i : Fin 2, Continuous fun v : surface => v.1.val i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((hv 0).prodMk (hv 1))).sub
      continuous_const
  let F : C(I × I, ℂ) := ⟨fun q => coord (H (q.1, q.2)).1 - 1, hz.comp
    (hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, mem_univ _⟩)⟩
  suffices hF : (∀ q, F q ≠ 0) ∧ (∀ u, F (u, 1) = F (u, 0)) ∧ ∀ t : I,
      F (0, t) = Complex.exp (Real.log (1 / 2) + 2 * π * (t : ℝ) * Complex.I) by
    obtain ⟨t, ht, hre, him⟩ := exists_pos_real_of_homotopy hF.1 hF.2.1 hF.2.2
    refine ⟨t, ⟨t.2.1, ht⟩, mem_edgeSet_one_of_ray ?_ ?_⟩
    · simpa [F, coord] using hre
    · simpa [F, coord] using him
  refine ⟨fun q h => ?_, fun u => ?_, fun t => ?_⟩
  · refine mem_surface_iff.1 (H (q.1, q.2)).2 ?_
    have h' : coord (H (q.1, q.2)).1 = 1 := sub_eq_zero.1 h
    exact ⟨congrArg Complex.re h', congrArg Complex.im h'⟩
  · show coord (H (u, ((1 : I) : ℝ))).1 - 1 = coord (H (u, ((0 : I) : ℝ))).1 - 1
    have := hper u u.2 0
    rw [zero_add] at this
    simp [this]
  · show coord (H (0, (t : ℝ))).1 - 1 = _
    rw [hstart, Complex.exp_add, Complex.ofReal_log (by norm_num), Complex.exp_log (by norm_num)]
    apply Complex.ext
    · simp [coord, circle, loopPoint_val_zero, loopX, radius, h0, Complex.mul_re,
        Complex.exp_re, Complex.exp_im]
    · simp [coord, circle, loopPoint_val_one, loopY, radius, h0, Complex.mul_im,
        Complex.exp_re, Complex.exp_im]

/-- The circle meets every edge no more often than any loop homotopic to it. -/
theorem encard_circle_le (h0 : g 0 = 0) {H : ℝ × ℝ → surface}
    (hH : ContinuousOn H (Icc 0 1 ×ˢ univ)) (hstart : ∀ t, H (0, t) = circle hg t)
    (hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, H (u, t + 1) = H (u, t)) (e : Fin 2) :
    {t | t < 1 ∧ 0 ≤ t ∧ circle hg t ∈ triangulation.edgeSet e}.encard ≤
      {t | t < 1 ∧ 0 ≤ t ∧ H (1, t) ∈ triangulation.edgeSet e}.encard := by
  have hsub : {t | t < 1 ∧ 0 ≤ t ∧ circle hg t ∈ triangulation.edgeSet e} ⊆
      {t : ℝ | e = 1 ∧ t = 0} := fun t ⟨ht1, ht0, ht⟩ => by
    obtain ⟨he, k, rfl⟩ := (circle_mem_edgeSet_iff hg h0 t e).1 ht
    have a : k < 1 := by exact_mod_cast ht1
    have b : 0 ≤ k := by exact_mod_cast ht0
    obtain rfl : k = 0 := by omega
    exact ⟨he, by simp⟩
  by_cases he : e = 1
  · subst he
    refine (encard_le_encard hsub).trans ?_
    obtain ⟨t, ⟨ht0, ht1⟩, ht⟩ := exists_mem_edgeSet_one_of_homotopy hg h0 hH hstart hper
    refine le_trans ?_ (one_le_encard_iff_nonempty.2 ⟨t, ht1, ht0, ht⟩)
    simp
  · refine (encard_le_encard hsub).trans ?_
    simp [he]

end FoldedTriangle

end Export

end
