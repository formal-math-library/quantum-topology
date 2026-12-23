/-
The framed first Reidemeister move on plane diagrams does not change the link.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Diagram.CornerChart
import Canon.Lemmas.Diagram.MoveLink
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PresentsMoves
import Canon.Lemmas.Diagram.RegularHomotopy

/-!
# The framed first move does not change the link

If a plane diagram `D'` is obtained from a plane diagram `D` by a framed first Reidemeister move,
that is by adding two curls on one arc, on the same side of the strand and with crossings of
opposite signs, then the links in `ℝ³` with the diagram `D` are the links with the diagram `D'`.
Together with the invariance under the second and third moves and under isotopies of the plane
this gives: two links whose diagrams are related by framed Reidemeister moves are isotopic.

One of the two curls is entered along the overcrossing and the other along the undercrossing, so
no height function is monotone along the arc of `D'`, and the straight-line isotopy over the disc
of the move, which settles the three Reidemeister moves, does not apply directly.  The isotopy is
made of three straight-line isotopies.  Let `M` be the curves of `D'` with the loop of the second
curl cut off: near the crossing of the second curl `M` turns the corner from the incoming to the
outgoing branch (`Diagram.PlaneCurve.corner`).

1. With a height which is monotone along the arc, the arc of `D` is moved to the arc of `M`
   (`Diagram.isotopic_of_eq_off_convex`).
2. Over the fixed curves `M`, the height is changed to one which orders the two branches of the
   first curl in the same way, is monotone along a window round the second curl and takes there
   values that it takes nowhere else on the arc (`Diagram.isotopic_of_vertProj_eq`).
3. With this height, the window of `M` is moved to the window of `D'`, which puts the second
   curl back (`Diagram.isotopic_of_eq_off_convex_of_height`).

## Main results

* `Diagram.PlaneDiagram.AddsTwoCurls.exists_cut_curves`: the curves `M`.
* `Diagram.PlaneDiagram.AddsTwoCurls.exists_curl_heights`: the two height functions.
* `Diagram.PlaneDiagram.AddsTwoCurls.exists_isotopic_links`,
  `Diagram.PlaneDiagram.AddsTwoCurls.isDiagramOf_iff`: two curls added to a diagram do not change
  the link.
* `Diagram.PlaneDiagram.IsFOmega1.isDiagramOf_iff`: the framed first move keeps the links of a
  diagram.
* `Diagram.PlaneDiagram.FramedReidemeisterEquivalent.exists_isDiagramOf_iff`: so does a sequence
  of framed Reidemeister moves and plane isotopies, up to the numbering of the components.
* `Diagram.PlaneDiagram.FramedReidemeisterEquivalent.isDiagramOf_iff`,
  `Diagram.PlaneDiagram.FramedReidemeisterEquivalent.isotopic`: knots with framed Reidemeister
  equivalent diagrams are isotopic.
-/

open scoped Manifold ContDiff Topology

open Set

/-! ### Two functions of one variable -/

namespace MonotoneInterpolation

/-- **A change of parameter which skips an interval.**  For `s < t` and `ε > 0` there is a smooth
function `w` on the line with everywhere positive derivative which is `x ↦ x - s` up to `s - ε`
and `x ↦ x - t` from `t + ε` on: it maps the interval `[s - ε, t + ε]` onto `[-ε, ε]`. -/
theorem exists_contDiff_deriv_pos_skip {s t ε : ℝ} (hst : s < t) (hε : 0 < ε) :
    ∃ w : ℝ → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, 0 < deriv w x) ∧ (∀ x, x ≤ s - ε → w x = x - s) ∧
      ∀ x, t + ε ≤ x → w x = x - t := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ε / 2 / ((t - s) / 2 + ε) := ⟨_, rfl⟩
  have hden : 0 < (t - s) / 2 + ε := by linarith
  have hl0 : 0 < l := by rw [hl]; positivity
  have hlm : l * ((t - s) / 2 + ε) = ε / 2 := by rw [hl, div_mul_cancel₀ _ hden.ne']
  have hd0 : ∀ x : ℝ, deriv (fun x : ℝ => x - s) x = 1 := fun x => by
    simp
  have hd1 : ∀ x : ℝ, deriv (fun x : ℝ => x - t) x = 1 := fun x => by
    simp
  have hdl : ∀ x : ℝ, deriv (fun x : ℝ => l * (x - (s + t) / 2)) x = l := fun x => by
    have h := ((hasDerivAt_id x).sub_const ((s + t) / 2)).const_mul l
    rw [mul_one] at h
    exact h.deriv
  obtain ⟨w₁, hw₁s, hw₁d, hw₁l, hw₁r⟩ := exists_contDiff_deriv_pos_of_le
    (a := s - ε) (b := s - ε / 2) (by linarith) (f₀ := fun x => x - s)
    (f₁ := fun x => l * (x - (s + t) / 2)) isOpen_univ isOpen_univ (subset_univ _)
    (subset_univ _) (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x - s).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => l * (x - (s + t) / 2)).contDiffOn
    (fun x _ => by rw [hd0]; exact one_pos) (fun x _ => by rw [hdl]; exact hl0)
    (fun x hx => by
      have h1 : l * (s - ε - (s + t) / 2) ≤ l * (x - (s + t) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) hl0.le
      have h2 : l * (s - ε - (s + t) / 2) = -(ε / 2) := by
        rw [← hlm]; ring
      show x - s ≤ l * (x - (s + t) / 2)
      linarith [hx.2])
  obtain ⟨w, hws, hwd, hwl, hwr⟩ := exists_contDiff_deriv_pos_of_le
    (a := t + ε / 2) (b := t + ε) (by linarith) (f₀ := w₁) (f₁ := fun x => x - t)
    isOpen_univ isOpen_univ (subset_univ _) (subset_univ _) hw₁s.contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x - t).contDiffOn
    (fun x _ => hw₁d x) (fun x _ => by rw [hd1]; exact one_pos)
    (fun x hx => by
      rw [hw₁r x (by linarith [hx.1])]
      have h1 : l * (x - (s + t) / 2) ≤ l * (t + ε - (s + t) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) hl0.le
      have h2 : l * (t + ε - (s + t) / 2) = ε / 2 := by
        rw [← hlm]; ring
      show l * (x - (s + t) / 2) ≤ x - t
      linarith [hx.1])
  refine ⟨w, hws, hwd, fun x hx => ?_, fun x hx => hwr x hx⟩
  rw [hwl x (by linarith), hw₁l x hx]

/-- **A profile with one minimum.**  For `x₀ < S` there is a smooth function `φ` on the line which
is `(x - x₀) ^ 2` up to `x₀`, is strictly increasing from `x₀` on, with positive derivative after
`x₀`, and is at least `1` from `S` on. -/
theorem exists_contDiff_profile {x₀ S : ℝ} (h : x₀ < S) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, x ≤ x₀ → φ x = (x - x₀) ^ 2) ∧
      (∀ x y, x₀ ≤ x → x < y → φ x < φ y) ∧ (∀ x, S ≤ x → 1 ≤ φ x) ∧
      ∀ x, x₀ < x → 0 < deriv φ x := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 / (S - x₀) ^ 2 := ⟨_, rfl⟩
  have hS : 0 < (S - x₀) ^ 2 := pow_pos (by linarith) 2
  have hK0 : 0 < K := by rw [hK]; positivity
  have hKS : (S - x₀) ^ 2 * K = 1 := by rw [hK, mul_one_div, div_self hS.ne']
  have hsw : ContDiff ℝ ∞ (switch x₀ S) := contDiff_switch x₀ S
  refine ⟨fun x => (x - x₀) ^ 2 * (1 + K * switch x₀ S x), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_id.sub contDiff_const).pow 2).mul (contDiff_const.add (contDiff_const.mul hsw))
  · intro x hx
    simp only
    rw [switch_of_le h hx, mul_zero, add_zero, mul_one]
  · intro x y hx hxy
    have h1 : (x - x₀) ^ 2 < (y - x₀) ^ 2 := by nlinarith
    have h2 : switch x₀ S x ≤ switch x₀ S y := monotone_switch h hxy.le
    have h3 := switch_nonneg x₀ S x
    have h4 : 1 + K * switch x₀ S x ≤ 1 + K * switch x₀ S y := by
      have := mul_le_mul_of_nonneg_left h2 hK0.le
      linarith
    have h5 : 0 < 1 + K * switch x₀ S y := by
      have := mul_nonneg hK0.le (switch_nonneg x₀ S y)
      linarith
    calc (x - x₀) ^ 2 * (1 + K * switch x₀ S x)
        ≤ (x - x₀) ^ 2 * (1 + K * switch x₀ S y) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ < (y - x₀) ^ 2 * (1 + K * switch x₀ S y) := mul_lt_mul_of_pos_right h1 h5
  · intro x hx
    simp only
    rw [switch_of_ge h hx, mul_one]
    have h1 : (S - x₀) ^ 2 ≤ (x - x₀) ^ 2 := by nlinarith
    have h2 : (S - x₀) ^ 2 * (1 + K) ≤ (x - x₀) ^ 2 * (1 + K) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    nlinarith
  · intro x hx
    have hd1 : HasDerivAt (fun x : ℝ => (x - x₀) ^ 2) (2 * (x - x₀)) x := by
      have := ((hasDerivAt_id x).sub_const x₀).fun_pow 2
      simpa using this
    have hd2 : HasDerivAt (fun x : ℝ => 1 + K * switch x₀ S x) (K * deriv (switch x₀ S) x) x :=
      (((hsw.differentiable (by simp) x).hasDerivAt).const_mul K).const_add 1
    rw [(hd1.fun_mul hd2).deriv]
    have h1 := switch_nonneg x₀ S x
    have h2 := deriv_switch_nonneg h x
    have h3 : 0 < 2 * (x - x₀) * (1 + K * switch x₀ S x) :=
      mul_pos (by linarith) (by have := mul_nonneg hK0.le h1; linarith)
    have h4 : 0 ≤ (x - x₀) ^ 2 * (K * deriv (switch x₀ S) x) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg hK0.le h2)
    linarith

end MonotoneInterpolation

/-! ### Heights with a prescribed profile along an arc -/

namespace CircleArc

/-- **A height function with a prescribed profile along an arc.**  Let `z₀` be a smooth
`2π`-periodic function, `[a, b]` an arc of the circle of length less than `2π`, and `Q` a set of
points of the circle, finite modulo `2π`, outside the arc.  For every smooth function `φ` there is
a smooth `2π`-periodic function which agrees with `z₀` on `Q` and which near the arc is the
composition of `φ` with the function `CircleArc.bump` of the distance from the midpoint of the
arc, a function which is strictly increasing along the arc. -/
theorem exists_height_comp_bump (z₀ : ℝ → ℝ) (hz₀ : ContDiff ℝ ∞ z₀)
    (hper : Function.Periodic z₀ (2 * Real.pi)) {a b : ℝ} (hab : a ≤ b)
    (hb : b < a + 2 * Real.pi) (Q : Set ℝ) (hQfin : (Q ∩ Ico 0 (2 * Real.pi)).Finite)
    (hQper : ∀ u ∈ Q, ∀ k : ℤ, u + k * (2 * Real.pi) ∈ Q) (hQ : ∀ u ∈ Q, u ∉ Icc a b)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ∃ z : ℝ → ℝ, ContDiff ℝ ∞ z ∧ Function.Periodic z (2 * Real.pi) ∧ (∀ u ∈ Q, z u = z₀ u) ∧
      ∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) →
        z =ᶠ[𝓝 u] fun v => φ (bump ((b - a) / 2) (v - (a + b) / 2)) := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  set m : ℝ := (a + b) / 2 with hm
  set w : ℝ := (b - a) / 2 with hw
  have hw0 : 0 ≤ w := by rw [hw]; linarith
  have hwpi : w < Real.pi := by rw [hw]; linarith
  have harc : ∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) ↔
      Real.cos w ≤ Real.cos (u - m) := fun u => exists_int_mem_Icc_iff_cos hab hb
  have hcont : Continuous fun u => Real.cos (u - m) :=
    Real.continuous_cos.comp (continuous_id.sub continuous_const)
  -- a threshold separating the arc from the set `Q`
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β < Real.cos w, ∀ u ∈ Q, Real.cos (u - m) ≤ β := by
    obtain ⟨β, hβ1, hβ2⟩ := exists_lt_forall_le_of_isCompact hQfin.isCompact hcont
      (C := Real.cos w) (by
        rintro u ⟨hu, -⟩
        by_contra hc
        obtain ⟨k, hk⟩ := (harc u).2 (not_lt.1 hc)
        exact hQ _ (hQper u hu k) hk)
    refine ⟨β, hβ1, fun u hu => ?_⟩
    have hmem := sub_toIcoDiv_zsmul_mem_Ico hp 0 u
    rw [zero_add, zsmul_eq_mul] at hmem
    have hQ' : u - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) ∈ Q := by
      have := hQper u hu (-toIcoDiv hp 0 u)
      push_cast at this
      rwa [neg_mul, ← sub_eq_add_neg] at this
    have h1 := hβ2 _ ⟨hQ', hmem⟩
    have h2 : Real.cos (u - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) - m) = Real.cos (u - m) := by
      rw [show u - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) - m =
        u - m - (toIcoDiv hp 0 u : ℝ) * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
    rw [← h2]
    exact h1
  set b' : ℝ := (β + Real.cos w) / 2 with hb'
  set a' : ℝ := (b' + Real.cos w) / 2 with ha'
  have hβb : β < b' := by rw [hb']; linarith
  have hba : b' < a' := by rw [ha', hb']; linarith
  have haw : a' < Real.cos w := by rw [ha', hb']; linarith
  set g : ℝ → ℝ := fun v => φ (bump w (v - m)) with hg
  have hgs : ContDiff ℝ ∞ g :=
    hφ.comp ((contDiff_bump hw0 hwpi).comp (contDiff_id.sub contDiff_const))
  have hgp : Function.Periodic g (2 * Real.pi) := by
    intro u
    simp only [hg]
    rw [show u + 2 * Real.pi - m = u - m + 2 * Real.pi by ring, periodic_bump]
  refine ⟨fun u => z₀ u + cutoff m a' b' u * (g u - z₀ u), ?_, ?_, ?_, ?_⟩
  · exact hz₀.add ((contDiff_cutoff _ _ _).mul (hgs.sub hz₀))
  · intro u
    simp only
    rw [hper u, periodic_cutoff, hgp u]
  · intro u hu
    simp only
    rw [cutoff_eq_zero hba ((hβ2 u hu).trans hβb.le), zero_mul, add_zero]
  · intro u hu
    have hu' := (harc u).1 hu
    have h1 : ∀ᶠ v in 𝓝 u, a' < Real.cos (v - m) :=
      hcont.continuousAt.eventually (lt_mem_nhds (lt_of_lt_of_le haw hu'))
    filter_upwards [h1] with v hv
    rw [cutoff_eq_one hba hv.le]
    ring

end CircleArc

namespace Diagram

variable {n : ℕ}

/-! ### Links from plane curves and heights -/

/-- **Lifting plane curves by height functions.**  A family of smooth `2π`-periodic immersed plane
curves and smooth `2π`-periodic height functions which take different values at any two different
points of the circles with the same image in the plane are the vertical projection and the heights
of a parametrized link in `ℝ³`. -/
theorem exists_link_of_height (M : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (h : Fin n → ℝ → ℝ)
    (hM : ∀ i, ContDiff ℝ ∞ (M i)) (hMp : ∀ i, Function.Periodic (M i) (2 * Real.pi))
    (hMd : ∀ i t, deriv (M i) t ≠ 0)
    (h1 : ∀ i, ContDiff ℝ ∞ (h i)) (h2 : ∀ i, Function.Periodic (h i) (2 * Real.pi))
    (h3 : ∀ i j s t, M i s = M j t → h i s = h j t → SameParam i j s t) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, vertProj (L i t) = M i t) ∧ ∀ i t, L i t 2 = h i t := by
  have hx : ∀ i, ContDiff ℝ ∞ fun t => M i t 0 := fun i => contDiff_euclidean.1 (hM i) 0
  have hy : ∀ i, ContDiff ℝ ∞ fun t => M i t 1 := fun i => contDiff_euclidean.1 (hM i) 1
  have hsmooth : ∀ i, ContDiff ℝ ∞
      fun t => (!₂[M i t 0, M i t 1, h i t] : EuclideanSpace ℝ (Fin 3)) := by
    intro i
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa using hx i
    · simpa using hy i
    · simpa using h1 i
  have hproj : ∀ i t,
      vertProj (!₂[M i t 0, M i t 1, h i t] : EuclideanSpace ℝ (Fin 3)) = M i t := by
    intro i t
    ext k
    fin_cases k <;> simp [vertProj]
  refine ⟨Knot.Link.ofContDiff (fun i t => !₂[M i t 0, M i t 1, h i t]) hsmooth ?_ ?_ ?_,
    ?_, ?_⟩
  · intro i t
    show (!₂[M i (t + 2 * Real.pi) 0, M i (t + 2 * Real.pi) 1, h i (t + 2 * Real.pi)] :
      EuclideanSpace ℝ (Fin 3)) = !₂[M i t 0, M i t 1, h i t]
    rw [hMp i t, h2 i t]
  · intro i t h0
    apply hMd i t
    have hd : DifferentiableAt ℝ
        (fun t => (!₂[M i t 0, M i t 1, h i t] : EuclideanSpace ℝ (Fin 3))) t :=
      (hsmooth i).differentiable (by simp) t
    have hD : DifferentiableAt ℝ (M i) t := (hM i).differentiable (by simp) t
    have e0 := deriv_euclidean_apply hd 0
    have e1 := deriv_euclidean_apply hd 1
    rw [h0] at e0 e1
    ext k
    fin_cases k
    · rw [deriv_euclidean_apply hD]
      simpa using e0.symm
    · rw [deriv_euclidean_apply hD]
      simpa using e1.symm
  · intro i j s t heq
    have hst : M i s = M j t := by
      rw [← hproj i s, ← hproj j t, heq]
    refine h3 i j s t hst ?_
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) heq
    simpa using e2
  · intro i t
    exact hproj i t
  · intro i t
    show (!₂[M i t 0, M i t 1, h i t] : EuclideanSpace ℝ (Fin 3)) 2 = h i t
    simp

/-- Every real number has a translate by a multiple of `T` in the open interval `(b - T, a + T)`
round an interval `[a, b]` shorter than `T`. -/
theorem exists_translate_mem_Ioo {a b T : ℝ} (hab : a ≤ b) (hT : b - a < T) (t : ℝ) :
    ∃ k : ℤ, t + k * T ∈ Ioo (b - T) (a + T) := by
  have hT0 : 0 < T := by linarith
  have hmem := toIcoMod_mem_Ico hT0 ((a + b - T) / 2) t
  refine ⟨-toIcoDiv hT0 ((a + b - T) / 2) t, ?_⟩
  have : t + (-toIcoDiv hT0 ((a + b - T) / 2) t : ℤ) * T = toIcoMod hT0 ((a + b - T) / 2) t := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  rw [this]
  exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

namespace PlaneDiagram

namespace AddsTwoCurls

variable {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : Fin n}
  {a b : ℝ} {p q : ℝ × ℝ}

/-! ### The second curl cut off -/

/-- **Cutting off the second curl.**  Let the plane diagram `D'` be a plane diagram with two curls
added on the arc `[a, b]` of the `i`-th circle.  Then there are a window `[lo, hi]` inside the arc,
after the first curl and around the second one, and a smooth immersed plane curve `E` which agrees
with the `i`-th curve of `D'` outside the open window, stays in the open disc of the move on the
window, and has on the arc `[a, b]` the double point of the first curl and no other: the curve `E`
turns the corner at the crossing of the second curl instead of running through its loop. -/
theorem exists_cut_arc (h : AddsTwoCurls D D' c r i a b p q) :
    ∃ (E : ℝ → EuclideanSpace ℝ (Fin 2)) (lo hi : ℝ), p.2 < lo ∧ lo < q.1 ∧ q.2 < hi ∧ hi < b ∧
      ContDiff ℝ ∞ E ∧ (∀ t, t ≤ lo ∨ hi ≤ t → E t = D' i t) ∧ (∀ t, deriv E t ≠ 0) ∧
      (∀ t ∈ Icc lo hi, E t ∈ Metric.ball c r) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → E s = E t → (s, t) = p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.parameters
  have hab := h.lt_add_two_pi
  have hq := h.snd_mem_arcSelfMeet
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2), γ = D' i := ⟨_, rfl⟩
  have hγs : ContDiff ℝ ∞ γ := by rw [hγ]; exact D'.contDiff i
  -- the two branches through the crossing of the second curl
  obtain ⟨u, hu⟩ : ∃ u : ℝ → EuclideanSpace ℝ (Fin 2), u = fun x => γ (q.1 + x) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ → EuclideanSpace ℝ (Fin 2), v = fun y => γ (q.2 + y) := ⟨_, rfl⟩
  have hus : ContDiff ℝ ∞ u := by rw [hu]; exact hγs.comp (contDiff_const.add contDiff_id)
  have hvs : ContDiff ℝ ∞ v := by rw [hv]; exact hγs.comp (contDiff_const.add contDiff_id)
  have hux : ∀ x, u x = γ (q.1 + x) := fun x => by rw [hu]
  have hvx : ∀ y, v y = γ (q.2 + y) := fun y => by rw [hv]
  have huv0 : u 0 = v 0 := by
    rw [hux, hvx, add_zero, add_zero, hγ]
    exact hq.2.2.2
  have hdu : deriv u 0 = deriv γ q.1 := by
    rw [hu, deriv_comp_const_add, add_zero]
  have hdv : deriv v 0 = deriv γ q.2 := by
    rw [hv, deriv_comp_const_add, add_zero]
  have hneq : ¬ SameParam i i q.1 q.2 := fun hs =>
    hq.2.2.1.ne (eq_of_sameParam_of_mem_Icc hab hq.1 hq.2.1 hs)
  have hli : LinearIndependent ℝ ![deriv u 0, deriv v 0] := by
    rw [hdu, hdv, hγ]
    exact D'.transversal hq.2.2.2 hneq
  obtain ⟨ε₀, hε₀, hchart, hind⟩ := PlaneCurve.exists_isChart hus hvs hli
  -- the chart round the crossing
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2),
      Φ = fun z => u z.1 + v z.2 - u 0 := ⟨_, rfl⟩
  have hΦc : Continuous Φ := by
    rw [hΦ]
    exact ((hus.continuous.comp continuous_fst).add (hvs.continuous.comp continuous_snd)).sub
      continuous_const
  have hΦ0 : Φ (0, 0) = γ q.1 := by
    rw [hΦ]
    simp only
    rw [← huv0, add_sub_cancel_right, hux, add_zero]
  -- the part of the arc away from the crossing stays away from it
  obtain ⟨K, hK⟩ : ∃ K : Set ℝ, K = Icc a b ∩ ({t | ε₀ ≤ |t - q.1|} ∩ {t | ε₀ ≤ |t - q.2|}) :=
    ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    refine isCompact_Icc.inter_right ((isClosed_le continuous_const ?_).inter
      (isClosed_le continuous_const ?_))
    · exact continuous_abs.comp (continuous_id.sub continuous_const)
    · exact continuous_abs.comp (continuous_id.sub continuous_const)
  have hKq : γ q.1 ∉ γ '' K := by
    rintro ⟨t, ht, hte⟩
    rw [hK] at ht
    obtain ⟨ht, ht1, ht2⟩ := ht
    have ht1 : ε₀ ≤ |t - q.1| := ht1
    have ht2 : ε₀ ≤ |t - q.2| := ht2
    rw [hγ] at hte
    rcases lt_trichotomy t q.1 with hlt | heq | hgt
    · have hmem : (t, q.1) ∈ D'.arcSelfMeet i a b := ⟨ht, hq.1, hlt, hte⟩
      rw [h.2.2.1] at hmem
      rcases hmem with hmem | hmem
      · have h6 : (t, q.1).2 = p.2 := congrArg Prod.snd hmem
        simp only at h6
        linarith
      · have h6 : (t, q.1).2 = q.2 := congrArg Prod.snd (mem_singleton_iff.1 hmem)
        simp only at h6
        linarith
    · rw [heq, sub_self, abs_zero] at ht1
      linarith
    · have hmem : (q.1, t) ∈ D'.arcSelfMeet i a b := ⟨hq.1, ht, hgt, hte.symm⟩
      rw [h.2.2.1] at hmem
      rcases hmem with hmem | hmem
      · have h6 : (q.1, t).1 = p.1 := congrArg Prod.fst hmem
        simp only at h6
        linarith
      · have h6 : (q.1, t).2 = q.2 := congrArg Prod.snd (mem_singleton_iff.1 hmem)
        simp only at h6
        rw [h6, sub_self, abs_zero] at ht2
        linarith
  have hnhds : Φ ⁻¹' ((γ '' K)ᶜ ∩ Metric.ball c r) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
    refine hΦc.continuousAt.preimage_mem_nhds
      (((hKc.image hγs.continuous).isClosed.isOpen_compl.inter Metric.isOpen_ball).mem_nhds ?_)
    rw [hΦ0]
    refine ⟨hKq, ?_⟩
    rw [hγ]
    exact h.apply_mem_ball.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hmem : ∀ x y : ℝ, |x| ≤ ρ / 2 → |y| ≤ ρ / 2 →
      (x, y) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ := by
    intro x y hx hy
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (by linarith) (by linarith)
  -- the size of the corner
  obtain ⟨ε, hε, hε1, hε2, hε3, hε4⟩ : ∃ ε > 0, 3 * ε ≤ ε₀ ∧ 3 * ε ≤ ρ / 2 ∧ p.2 < q.1 - ε ∧
      q.2 + ε < b := by
    refine ⟨min (min (ε₀ / 3) (ρ / 6)) (min ((q.1 - p.2) / 2) ((b - q.2) / 2)), ?_, ?_, ?_, ?_, ?_⟩
    · exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    · linarith [(min_le_left (min (ε₀ / 3) (ρ / 6)) (min ((q.1 - p.2) / 2) ((b - q.2) / 2))).trans
        (min_le_left _ _)]
    · linarith [(min_le_left (min (ε₀ / 3) (ρ / 6)) (min ((q.1 - p.2) / 2) ((b - q.2) / 2))).trans
        (min_le_right _ _)]
    · linarith [(min_le_right (min (ε₀ / 3) (ρ / 6)) (min ((q.1 - p.2) / 2) ((b - q.2) / 2))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right (min (ε₀ / 3) (ρ / 6)) (min ((q.1 - p.2) / 2) ((b - q.2) / 2))).trans
        (min_le_right _ _)]
  -- the arc meets the chart only along the two branches
  have haxes : ∀ x y : ℝ, |x| ≤ 3 * ε → |y| ≤ 3 * ε → ∀ t ∈ Icc a b, γ t = Φ (x, y) →
      (t = q.1 + x ∧ y = 0) ∨ (t = q.2 + y ∧ x = 0) := by
    intro x y hx hy t ht hte
    have hx0 : |x| ≤ ε₀ := hx.trans hε1
    have hy0 : |y| ≤ ε₀ := hy.trans hε1
    have hnK : t ∉ K := fun hK' =>
      (hball (hmem x y (hx.trans hε2) (hy.trans hε2))).1 ⟨t, hK', hte⟩
    have hnear : |t - q.1| < ε₀ ∨ |t - q.2| < ε₀ := by
      by_contra hcon
      rw [not_or, not_lt, not_lt] at hcon
      exact hnK (by rw [hK]; exact ⟨ht, hcon.1, hcon.2⟩)
    have hte' : γ t + u 0 = u x + v y := by
      rw [hte, hΦ]
      simp only
      abel
    rcases hnear with h6 | h6
    · left
      have e : u (t - q.1) + v 0 = u x + v y := by
        rw [← hte', ← huv0, hux (t - q.1), add_sub_cancel]
      obtain ⟨e1, e2⟩ := hchart _ _ _ _ h6.le (by rw [abs_zero]; exact hε₀.le) hx0 hy0 e
      exact ⟨by linarith, e2.symm⟩
    · right
      have e : u 0 + v (t - q.2) = u x + v y := by
        rw [← hte', hvx (t - q.2), add_sub_cancel, add_comm]
      obtain ⟨e1, e2⟩ := hchart _ _ _ _ (by rw [abs_zero]; exact hε₀.le) h6.le hx0 hy0 e
      exact ⟨by linarith, e1.symm⟩
  -- the change of parameter which skips the loop
  obtain ⟨w, hws, hwd, hwl, hwr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_skip hq.2.2.1 hε
  have hwmono : StrictMono w := strictMono_of_deriv_pos hwd
  have hwlo : w (q.1 - ε) = -ε := by rw [hwl _ le_rfl]; ring
  have hwhi : w (q.2 + ε) = ε := by rw [hwr _ le_rfl]; ring
  -- the cut curve
  obtain ⟨E, hE⟩ : ∃ E : ℝ → EuclideanSpace ℝ (Fin 2),
      E = fun t => PlaneCurve.corner ε u v (w t) := ⟨_, rfl⟩
  have hEt : ∀ t, E t = PlaneCurve.corner ε u v (w t) := fun t => by rw [hE]
  have hEl : ∀ t, t ≤ q.1 - ε → E t = γ t := by
    intro t ht
    rw [hEt, PlaneCurve.corner_of_le hε huv0 (by rw [hwl t ht]; linarith), hwl t ht, hux,
      add_sub_cancel]
  have hEr : ∀ t, q.2 + ε ≤ t → E t = γ t := by
    intro t ht
    rw [hEt, PlaneCurve.corner_of_ge hε (by rw [hwr t ht]; linarith), hwr t ht, hvx,
      add_sub_cancel]
  have hEs : ContDiff ℝ ∞ E := by
    rw [hE]
    exact (PlaneCurve.contDiff_corner ε hus hvs).comp hws
  have hwin : ∀ t ∈ Icc (q.1 - ε) (q.2 + ε), |w t| ≤ 3 * ε := by
    intro t ht
    rw [abs_le]
    have e1 := hwmono.monotone ht.1
    have e2 := hwmono.monotone ht.2
    rw [hwlo] at e1
    rw [hwhi] at e2
    exact ⟨by linarith, by linarith⟩
  have hpar : ∀ t ∈ Icc (q.1 - ε) (q.2 + ε),
      |w t - Real.softPos ε (w t)| ≤ 3 * ε ∧ |Real.softPos ε (w t)| ≤ 3 * ε := fun t ht =>
    PlaneCurve.abs_softPos_le hε le_rfl (hwin t ht)
  have hEΦ : ∀ t, E t = Φ (w t - Real.softPos ε (w t), Real.softPos ε (w t)) := by
    intro t
    rw [hEt, hΦ]
    rfl
  -- a point of the curve inside the window is not a point of the arc outside it
  have hmixed : ∀ s ∈ Ioo (q.1 - ε) (q.2 + ε), ∀ t ∈ Icc a b, t ∉ Ioo (q.1 - ε) (q.2 + ε) →
      E s ≠ E t := by
    intro s hs t ht htW hst
    have e1 := hwmono hs.1
    have e2 := hwmono hs.2
    rw [hwlo] at e1
    rw [hwhi] at e2
    have hy : 0 < Real.softPos ε (w s) := Real.softPos_pos hε e1
    have hx : w s < Real.softPos ε (w s) := Real.lt_softPos hε e2
    have hEγ : E t = γ t := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at htW
      rcases htW with h6 | h6
      · exact hEl t h6
      · exact hEr t h6
    obtain ⟨e3, e4⟩ := hpar s (Ioo_subset_Icc_self hs)
    rcases haxes _ _ e3 e4 t ht (by rw [← hEγ, ← hst, hEΦ]) with ⟨-, h6⟩ | ⟨-, h6⟩
    · linarith
    · linarith
  refine ⟨E, q.1 - ε, q.2 + ε, hε3, by linarith, by linarith, hε4, hEs, ?_, ?_, ?_, ?_⟩
  · rintro t (ht | ht)
    · rw [hEl t ht, hγ]
    · rw [hEr t ht, hγ]
  · intro t
    by_cases ht : t ∈ Icc (q.1 - ε) (q.2 + ε)
    · have h6 : HasDerivAt (PlaneCurve.corner ε u v) (deriv (PlaneCurve.corner ε u v) (w t))
          (w t) :=
        ((PlaneCurve.contDiff_corner ε hus hvs).differentiable (by simp) _).hasDerivAt
      have h7 : HasDerivAt w (deriv w t) t := (hws.differentiable (by simp) t).hasDerivAt
      have h8 : HasDerivAt E (deriv w t • deriv (PlaneCurve.corner ε u v) (w t)) t := by
        rw [hE]
        exact h6.scomp t h7
      rw [h8.deriv]
      obtain ⟨e1, e2⟩ := hpar t ht
      exact smul_ne_zero (hwd t).ne'
        (PlaneCurve.deriv_corner_ne_zero ε hus hvs (hind _ _ (e1.trans hε1) (e2.trans hε1)))
    · have hev : E =ᶠ[𝓝 t] γ := by
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht | ht
        · filter_upwards [gt_mem_nhds ht] with x hx using hEl x hx.le
        · filter_upwards [lt_mem_nhds ht] with x hx using hEr x hx.le
      rw [hev.deriv_eq, hγ]
      exact D'.deriv_ne_zero i t
  · intro t ht
    obtain ⟨e1, e2⟩ := hpar t ht
    rw [hEΦ]
    exact (hball (hmem _ _ (e1.trans hε2) (e2.trans hε2))).2
  · intro s hs t ht hst hEst
    by_cases hsW : s ∈ Ioo (q.1 - ε) (q.2 + ε)
    · by_cases htW : t ∈ Ioo (q.1 - ε) (q.2 + ε)
      · exfalso
        rw [hEt, hEt] at hEst
        have h6 := hchart.corner_injective hε hε1
          ((hwin s (Ioo_subset_Icc_self hsW)).trans hε1)
          ((hwin t (Ioo_subset_Icc_self htW)).trans hε1) hEst
        exact hst.ne (hwmono.injective h6)
      · exact absurd hEst (hmixed s hsW t ht htW)
    · by_cases htW : t ∈ Ioo (q.1 - ε) (q.2 + ε)
      · exact absurd hEst.symm (hmixed t htW s hs hsW)
      · have hEγ : ∀ x, x ∉ Ioo (q.1 - ε) (q.2 + ε) → E x = γ x := by
          intro x hx
          rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
          rcases hx with h6 | h6
          · exact hEl x h6
          · exact hEr x h6
        rw [hEγ s hsW, hEγ t htW, hγ] at hEst
        have hmem' : (s, t) ∈ D'.arcSelfMeet i a b := ⟨hs, ht, hst, hEst⟩
        rw [h.2.2.1] at hmem'
        rcases hmem' with hmem' | hmem'
        · exact hmem'
        · exfalso
          have h6 : (s, t).1 = q.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem')
          simp only at h6
          exact hsW ⟨by linarith, by linarith⟩

/-- **The diagram with the second curl cut off.**  Let the plane diagram `D'` be a plane diagram
with two curls added on the arc `[a, b]` of the `i`-th circle.  Then there are a window `[lo, hi]`
inside the arc, after the first curl and around the second one, and smooth `2π`-periodic immersed
plane curves `M j` which agree with the curves of `D'` outside the open window of the `i`-th
circle, such that `M i` stays in the open disc of the move on the window and has on the arc
`[a, b]` the double point of the first curl and no other. -/
theorem exists_cut_curves (h : AddsTwoCurls D D' c r i a b p q) :
    ∃ (M : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (lo hi : ℝ), p.2 < lo ∧ lo < q.1 ∧ q.2 < hi ∧
      hi < b ∧ (∀ j, ContDiff ℝ ∞ (M j)) ∧ (∀ j, Function.Periodic (M j) (2 * Real.pi)) ∧
      (∀ j t, deriv (M j) t ≠ 0) ∧
      (∀ j t, ¬ (j = i ∧ ∃ k : ℤ, t + k * (2 * Real.pi) ∈ Ioo lo hi) → M j t = D' j t) ∧
      (∀ t ∈ Icc lo hi, M i t ∈ Metric.ball c r) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → M i s = M i t → (s, t) = p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.parameters
  have hab := h.lt_add_two_pi
  obtain ⟨E, lo, hi, hlo, hloq, hqhi, hhi, hEs, hEoff, hEd, hEball, hEdp⟩ := h.exists_cut_arc
  have hlohi : lo ≤ hi := by linarith
  have hT : hi - lo < 2 * Real.pi := by linarith
  -- the periodic correction
  have hΔ : ContDiff ℝ ∞ fun z : ℝ × ℝ => E z.2 - D' i z.2 :=
    (hEs.comp contDiff_snd).sub ((D'.contDiff i).comp contDiff_snd)
  obtain ⟨Δ', hΔ's, hΔ'p, hΔ'e⟩ := RegularHomotopy.exists_periodic_of_eq_zero hΔ hlohi hT
    (fun u s hs => by
      have : s ≤ lo ∨ hi ≤ s := by
        by_contra hcon
        rw [not_or, not_le, not_le] at hcon
        exact hs ⟨hcon.1.le, hcon.2.le⟩
      simp only
      rw [hEoff s this, sub_self])
  obtain ⟨M, hM⟩ : ∃ M : Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      M = fun j t => D' j t + if j = i then Δ' (0, t) else 0 := ⟨_, rfl⟩
  have hMi : ∀ t, M i t = D' i t + Δ' (0, t) := fun t => by rw [hM]; simp
  have hMj : ∀ j, j ≠ i → ∀ t, M j t = D' j t := fun j hj t => by rw [hM]; simp [hj]
  have hCs : ContDiff ℝ ∞ fun t : ℝ => Δ' (0, t) := hΔ's.comp (contDiff_const.prodMk contDiff_id)
  have hME : ∀ t (k : ℤ), t + k * (2 * Real.pi) ∈ Ioo (hi - 2 * Real.pi) (lo + 2 * Real.pi) →
      M i t = E (t + k * (2 * Real.pi)) := by
    intro t k hk
    rw [hMi, hΔ'e 0 t k hk]
    simp only
    rw [(D'.periodic i).int_mul k t]
    abel
  have hME0 : ∀ t ∈ Icc a b, M i t = E t := by
    intro t ht
    have := hME t 0 (by
      simp only [Int.cast_zero, zero_mul, add_zero]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simpa using this
  refine ⟨M, lo, hi, hlo, hloq, hqhi, hhi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj
      have : M j = fun t => D' j t + Δ' (0, t) := funext hMi
      rw [this]
      exact (D'.contDiff j).add hCs
    · have : M j = D' j := funext (hMj j hj)
      rw [this]
      exact D'.contDiff j
  · intro j t
    by_cases hj : j = i
    · subst hj
      rw [hMi, hMi, D'.periodic j t, hΔ'p]
    · rw [hMj j hj, hMj j hj, D'.periodic j t]
  · intro j t
    by_cases hj : j = i
    · subst hj
      obtain ⟨k, hk⟩ := exists_translate_mem_Ioo hlohi hT t
      have hev : M j =ᶠ[𝓝 t] fun x => E (x + k * (2 * Real.pi)) := by
        have hopen : IsOpen {x : ℝ | x + k * (2 * Real.pi) ∈
            Ioo (hi - 2 * Real.pi) (lo + 2 * Real.pi)} :=
          isOpen_Ioo.preimage (continuous_id.add continuous_const)
        filter_upwards [hopen.mem_nhds hk] with x hx using hME x k hx
      rw [hev.deriv_eq, deriv_comp_add_const]
      exact hEd _
    · have : M j = D' j := funext (hMj j hj)
      rw [this]
      exact D'.deriv_ne_zero j t
  · intro j t hjt
    by_cases hj : j = i
    · subst hj
      obtain ⟨k, hk⟩ := exists_translate_mem_Ioo hlohi hT t
      rw [hME t k hk, hEoff, (D'.periodic j).int_mul k t]
      by_contra hcon
      rw [not_or, not_le, not_le] at hcon
      exact hjt ⟨rfl, k, hcon.1, hcon.2⟩
    · exact hMj j hj t
  · intro t ht
    rw [hME0 t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact hEball t ht
  · intro s hs t ht hst hMst
    rw [hME0 s hs, hME0 t ht] at hMst
    exact hEdp s hs t ht hst hMst

/-! ### The heights -/

/-- **Heights for a framed first move.**  Let the plane diagram `D'` be the plane diagram `D` with
two curls added on the arc `[a, b]` of the `i`-th circle, and let `[lo, hi]` be a window inside
the arc, after the first curl and around the second one.  Then there are two families of smooth
`2π`-periodic height functions `Z₁` and `Z₂` on the circles such that: at the crossings of `D`
both are larger on the overcrossing and they agree; `Z₁` is strictly monotone along the arc;
`Z₂` is strictly monotone along the window, where it takes values that it takes nowhere else on
the arc; `Z₂` is larger on the overcrossing at the crossings of the two curls; and `Z₁` and `Z₂`
order the two branches of the first curl in the same way. -/
theorem exists_curl_heights (h : AddsTwoCurls D D' c r i a b p q) {lo hi : ℝ} (hlo : p.2 < lo)
    (hloq : lo < q.1) (hqhi : q.2 < hi) (hhi : hi < b) :
    ∃ Z₁ Z₂ : Fin n → ℝ → ℝ,
      (∀ j, ContDiff ℝ ∞ (Z₁ j)) ∧ (∀ j, Function.Periodic (Z₁ j) (2 * Real.pi)) ∧
      (∀ j, ContDiff ℝ ∞ (Z₂ j)) ∧ (∀ j, Function.Periodic (Z₂ j) (2 * Real.pi)) ∧
      (∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t →
        (D.IsOver j s ↔ Z₁ j' t < Z₁ j s) ∧ Z₂ j s = Z₁ j s ∧ Z₂ j' t = Z₁ j' t) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Z₁ i s = Z₁ i t → s = t) ∧
      (∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) → deriv (Z₁ i) u ≠ 0) ∧
      (∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, Z₂ i s = Z₂ i t → s = t) ∧
      (∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc lo hi) → deriv (Z₂ i) u ≠ 0) ∧
      (∀ s ∈ Icc lo hi, ∀ t ∈ Icc a b, t ∉ Icc lo hi → Z₂ i s ≠ Z₂ i t) ∧
      (D'.IsOver i p.1 ↔ Z₂ i p.2 < Z₂ i p.1) ∧ (D'.IsOver i q.1 ↔ Z₂ i q.2 < Z₂ i q.1) ∧
      0 < (Z₁ i p.1 - Z₁ i p.2) * (Z₂ i p.1 - Z₂ i p.2) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.parameters
  have hab := h.lt_add_two_pi
  have hable : a ≤ b := by linarith
  obtain ⟨hoff, hD, hD'⟩ := h.1
  have hw0 : 0 ≤ (b - a) / 2 := by linarith
  have hwpi : (b - a) / 2 < Real.pi := by linarith
  -- a coordinate which increases along the arc
  obtain ⟨β, hβ⟩ : ∃ β : ℝ → ℝ,
      β = fun v => CircleArc.bump ((b - a) / 2) (v - (a + b) / 2) := ⟨_, rfl⟩
  have hβv : ∀ v, β v = CircleArc.bump ((b - a) / 2) (v - (a + b) / 2) := fun v => by rw [hβ]
  have hβmono : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → β s < β t := by
    intro s hs t ht hst
    rw [hβv, hβv]
    exact CircleArc.strictMonoOn_bump hw0 hwpi ⟨by linarith [hs.1], by linarith [hs.2]⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith)
  have hβinj : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, β s = β t → s = t := by
    intro s hs t ht hst
    rcases lt_trichotomy s t with h6 | h6 | h6
    · exact absurd hst (hβmono s hs t ht h6).ne
    · exact h6
    · exact absurd hst (hβmono t ht s hs h6).ne'
  have hβs : ContDiff ℝ ∞ β := by
    rw [hβ]
    exact (CircleArc.contDiff_bump hw0 hwpi).comp (contDiff_id.sub contDiff_const)
  have hβper : Function.Periodic β (2 * Real.pi) := by
    intro v
    rw [hβv, hβv, show v + 2 * Real.pi - (a + b) / 2 = v - (a + b) / 2 + 2 * Real.pi by ring,
      CircleArc.periodic_bump]
  have hβd : ∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) → 0 < deriv β u := by
    intro u hu
    have e : deriv β u = deriv (CircleArc.bump ((b - a) / 2)) (u - (a + b) / 2) := by
      rw [hβ, deriv_comp_sub_const]
    rw [e]
    exact CircleArc.deriv_bump_pos hw0 hwpi
      ((CircleArc.exists_int_mem_Icc_iff_cos hable hab).1 hu)
  have hβabs : ∀ v, |β v| ≤ 1 / 4 := fun v => by
    rw [hβv]
    exact CircleArc.abs_bump_le hw0 hwpi _
  have hp1 : p.1 ∈ Icc a b := ⟨h1.le, by linarith⟩
  have hp2 : p.2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hloI : lo ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hq1 : q.1 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hq2 : q.2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hwinI : ∀ t ∈ Icc lo hi, t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the profile of the second height along the arc, and the sign
  obtain ⟨φ, hφs, hφl, hφm, hφS, hφd⟩ :=
    MonotoneInterpolation.exists_contDiff_profile (hβmono p.2 hp2 lo hloI hlo)
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = if D'.IsOver i p.1 then 1 else -1 := ⟨_, rfl⟩
  have hσ0 : σ ≠ 0 := by
    rw [hσ]
    split_ifs <;> norm_num
  have hσsq : σ * σ = 1 := by
    rw [hσ]
    split_ifs <;> norm_num
  -- the heights of the crossings of `D`, which all lie off the arc
  obtain ⟨z₀, hz₀s, hz₀p, hz₀⟩ := D.exists_height
  obtain ⟨Q, hQdef⟩ : ∃ Q : Set ℝ, Q = {u | (∃ j t, D i u = D j t ∧ ¬ SameParam i j u t) ∧
      ¬ OnArc i a b i u} := ⟨_, rfl⟩
  have hQfin : (Q ∩ Ico 0 (2 * Real.pi)).Finite := by
    rw [hQdef]
    refine (D.finite_crossingParams.preimage (f := fun s : ℝ => (i, s))
      (fun s _ s' _ hss => (Prod.mk.inj hss).2)).subset ?_
    rintro u ⟨⟨hu, -⟩, hmem⟩
    exact ⟨hmem, hu⟩
  have hQper : ∀ u ∈ Q, ∀ k : ℤ, u + k * (2 * Real.pi) ∈ Q := by
    intro u hu k
    rw [hQdef] at hu ⊢
    obtain ⟨⟨j, t, hut, hne⟩, hnC⟩ := hu
    refine ⟨⟨j, t, ?_, ?_⟩, ?_⟩
    · rw [(D.periodic i).int_mul k u]
      exact hut
    · intro hsame
      exact hne ((sameParam_add_int_mul k 0).1 (by simpa using hsame))
    · rintro ⟨-, l, hl⟩
      exact hnC ⟨rfl, k + l, by
        push_cast
        rw [show u + (↑k + ↑l) * (2 * Real.pi) = u + k * (2 * Real.pi) + l * (2 * Real.pi) by
          ring]
        exact hl⟩
  have hQarc : ∀ u ∈ Q, u ∉ Icc a b := by
    intro u hu hmem
    rw [hQdef] at hu
    exact hu.2 (onArc_of_mem hmem)
  obtain ⟨ζ₁, hζ₁s, hζ₁p, hζ₁Q, hζ₁arc⟩ := CircleArc.exists_height_comp_bump (z₀ i) (hz₀s i)
    (hz₀p i) hable hab Q hQfin hQper hQarc (fun x => -σ * x) (by fun_prop)
  obtain ⟨ζ₂, hζ₂s, hζ₂p, hζ₂Q, hζ₂arc⟩ := CircleArc.exists_height_comp_bump (z₀ i) (hz₀s i)
    (hz₀p i) hable hab Q hQfin hQper hQarc (fun x => σ * φ x) (contDiff_const.mul hφs)
  have hζ₁e : ∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) →
      ζ₁ =ᶠ[𝓝 u] fun v => -σ * β v := by
    intro u hu
    rw [hβ]
    exact hζ₁arc u hu
  have hζ₂e : ∀ u, (∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b) →
      ζ₂ =ᶠ[𝓝 u] fun v => σ * φ (β v) := by
    intro u hu
    rw [hβ]
    exact hζ₂arc u hu
  have hζ₁v : ∀ t ∈ Icc a b, ζ₁ t = -σ * β t := fun t ht =>
    (hζ₁e t ⟨0, by simpa using ht⟩).eq_of_nhds
  have hζ₂v : ∀ t ∈ Icc a b, ζ₂ t = σ * φ (β t) := fun t ht =>
    (hζ₂e t ⟨0, by simpa using ht⟩).eq_of_nhds
  obtain ⟨Z₁, hZ₁⟩ : ∃ Z₁ : Fin n → ℝ → ℝ, Z₁ = fun j => if j = i then ζ₁ else z₀ j := ⟨_, rfl⟩
  obtain ⟨Z₂, hZ₂⟩ : ∃ Z₂ : Fin n → ℝ → ℝ, Z₂ = fun j => if j = i then ζ₂ else z₀ j := ⟨_, rfl⟩
  have hZ₁i : Z₁ i = ζ₁ := by rw [hZ₁]; simp
  have hZ₂i : Z₂ i = ζ₂ := by rw [hZ₂]; simp
  have hZ₁j : ∀ j, j ≠ i → Z₁ j = z₀ j := fun j hj => by rw [hZ₁]; simp [hj]
  have hZ₂j : ∀ j, j ≠ i → Z₂ j = z₀ j := fun j hj => by rw [hZ₂]; simp [hj]
  -- at the crossings of `D` the new heights are the old ones
  have hcr : ∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t →
      Z₁ j s = z₀ j s ∧ Z₂ j s = z₀ j s := by
    intro j j' s t hst hne
    by_cases hj : j = i
    · subst hj
      have hsQ : s ∈ Q := by
        rw [hQdef]
        refine ⟨⟨j', t, hst, hne⟩, fun hon => ?_⟩
        exact hD.notMem_crossings h.2.1 ((hD.1 j s).2 hon) ⟨j, j', s, t, rfl, hst.symm, hne⟩
      rw [hZ₁i, hZ₂i]
      exact ⟨hζ₁Q s hsQ, hζ₂Q s hsQ⟩
    · rw [hZ₁j j hj, hZ₂j j hj]
      exact ⟨rfl, rfl⟩
  have hx0 : φ (β p.2) = 0 := by
    rw [hφl _ le_rfl, sub_self]
    norm_num
  have hφp1 : φ (β p.1) = (β p.1 - β p.2) ^ 2 := hφl _ (hβmono p.1 hp1 p.2 hp2 h2).le
  have hφp1pos : 0 < (β p.1 - β p.2) ^ 2 := by
    have h6 := sub_pos.2 (hβmono p.1 hp1 p.2 hp2 h2)
    nlinarith [mul_pos h6 h6]
  have hφq : φ (β q.1) < φ (β q.2) :=
    hφm _ _ (hβmono p.2 hp2 q.1 hq1 h3).le (hβmono q.1 hq1 q.2 hq2 h4)
  refine ⟨Z₁, Z₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [hZ₁i]
      exact hζ₁s
    · rw [hZ₁j j hj]
      exact hz₀s j
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [hZ₁i]
      exact hζ₁p
    · rw [hZ₁j j hj]
      exact hz₀p j
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [hZ₂i]
      exact hζ₂s
    · rw [hZ₂j j hj]
      exact hz₀s j
  · intro j
    by_cases hj : j = i
    · subst hj
      rw [hZ₂i]
      exact hζ₂p
    · rw [hZ₂j j hj]
      exact hz₀p j
  · intro j j' s t hst hne
    have hne' : ¬ SameParam j' j t s := fun hs => hne hs.symm
    obtain ⟨e1, e2⟩ := hcr j j' s t hst hne
    obtain ⟨e3, e4⟩ := hcr j' j t s hst.symm hne'
    refine ⟨?_, by rw [e1, e2], by rw [e3, e4]⟩
    rw [e1, e3]
    by_cases ho : D.IsOver j s
    · have ho' : ¬ D.IsOver j' t := (D.isOver_xor hst hne).1 ho
      rw [(hz₀ j s ⟨j', t, hst, hne⟩).1 ho, (hz₀ j' t ⟨j, s, hst.symm, hne'⟩).2 ho']
      simp [ho]
    · have ho' : D.IsOver j' t := by
        by_contra hc
        exact ho ((D.isOver_xor hst hne).2 hc)
      rw [(hz₀ j s ⟨j', t, hst, hne⟩).2 ho, (hz₀ j' t ⟨j, s, hst.symm, hne'⟩).1 ho']
      simp [ho]
  · intro s hs t ht hst
    rw [hZ₁i, hζ₁v s hs, hζ₁v t ht] at hst
    exact hβinj s hs t ht (mul_left_cancel₀ (neg_ne_zero.2 hσ0) hst)
  · intro u hu
    rw [hZ₁i, (hζ₁e u hu).deriv_eq, deriv_const_mul _ (hβs.differentiable (by simp) u)]
    exact mul_ne_zero (neg_ne_zero.2 hσ0) (hβd u hu).ne'
  · intro s hs t ht hst
    rw [hZ₂i, hζ₂v s (hwinI s hs), hζ₂v t (hwinI t ht)] at hst
    have hst' : φ (β s) = φ (β t) := mul_left_cancel₀ hσ0 hst
    have hge : ∀ x ∈ Icc lo hi, β p.2 ≤ β x := fun x hx =>
      (hβmono p.2 hp2 x (hwinI x hx) (by linarith [hx.1])).le
    rcases lt_trichotomy s t with h6 | h6 | h6
    · exact absurd hst' (hφm _ _ (hge s hs) (hβmono s (hwinI s hs) t (hwinI t ht) h6)).ne
    · exact h6
    · exact absurd hst' (hφm _ _ (hge t ht) (hβmono t (hwinI t ht) s (hwinI s hs) h6)).ne'
  · rintro u ⟨k, hk⟩
    have hu : ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc a b := ⟨k, hwinI _ hk⟩
    have hβu : β p.2 < β u := by
      rw [← hβper.int_mul k u]
      exact hβmono p.2 hp2 _ (hwinI _ hk) (by linarith [hk.1])
    have hd1 : HasDerivAt φ (deriv φ (β u)) (β u) :=
      (hφs.differentiable (by simp) _).hasDerivAt
    have hd2 : HasDerivAt β (deriv β u) u := (hβs.differentiable (by simp) u).hasDerivAt
    have hd3 : HasDerivAt (fun v => σ * φ (β v)) (σ * (deriv φ (β u) * deriv β u)) u :=
      (hd1.comp u hd2).const_mul σ
    rw [hZ₂i, (hζ₂e u hu).deriv_eq, hd3.deriv]
    exact mul_ne_zero hσ0 (mul_ne_zero (hφd _ hβu).ne' (hβd u hu).ne')
  · intro s hs t ht htW hst
    rw [hZ₂i, hζ₂v s (hwinI s hs), hζ₂v t ht] at hst
    have hst' : φ (β s) = φ (β t) := mul_left_cancel₀ hσ0 hst
    have hs1 : β lo ≤ β s := by
      rcases hs.1.eq_or_lt with h6 | h6
      · rw [h6]
      · exact (hβmono lo hloI s (hwinI s hs) h6).le
    have hs2 : β p.2 ≤ β s := (hβmono p.2 hp2 lo hloI hlo).le.trans hs1
    have hφs1 : 1 ≤ φ (β s) := hφS _ hs1
    rw [mem_Icc, not_and_or, not_le, not_le] at htW
    rcases htW with h6 | h6
    · rcases le_or_gt (β t) (β p.2) with h7 | h7
      · have e1 := abs_le.1 (hβabs t)
        have e2 := abs_le.1 (hβabs p.2)
        rw [hst', hφl _ h7] at hφs1
        nlinarith
      · exact absurd hst' (hφm _ _ h7.le ((hβmono t ht lo hloI h6).trans_le hs1)).ne'
    · have h7 : β s < β t := hβmono s (hwinI s hs) t ht (by linarith [hs.2])
      exact absurd hst' (hφm _ _ hs2 h7).ne
  · rw [hZ₂i, hζ₂v p.1 hp1, hζ₂v p.2 hp2, hx0, mul_zero, hφp1]
    by_cases ho : D'.IsOver i p.1
    · have hσ1 : σ = 1 := by rw [hσ, if_pos ho]
      rw [hσ1, one_mul]
      exact iff_of_true ho hφp1pos
    · have hσ1 : σ = -1 := by rw [hσ, if_neg ho]
      rw [hσ1]
      exact iff_of_false ho (by linarith)
  · rw [hZ₂i, hζ₂v q.1 hq1, hζ₂v q.2 hq2]
    by_cases ho : D'.IsOver i p.1
    · have hσ1 : σ = 1 := by rw [hσ, if_pos ho]
      rw [hσ1, one_mul, one_mul]
      exact iff_of_false (h.isOver_iff_not.1 ho) (by linarith)
    · have hσ1 : σ = -1 := by rw [hσ, if_neg ho]
      rw [hσ1]
      refine iff_of_true ?_ (by linarith)
      by_contra hc
      exact ho (h.isOver_iff_not.2 hc)
  · rw [hZ₁i, hZ₂i, hζ₁v p.1 hp1, hζ₁v p.2 hp2, hζ₂v p.1 hp1, hζ₂v p.2 hp2, hx0, hφp1]
    have e : (-σ * β p.1 - -σ * β p.2) * (σ * (β p.1 - β p.2) ^ 2 - σ * 0) =
        σ * σ * ((β p.2 - β p.1) * (β p.1 - β p.2) ^ 2) := by ring
    rw [e, hσsq, one_mul]
    exact mul_pos (by linarith [hβmono p.1 hp1 p.2 hp2 h2]) hφp1pos

/-! ### The isotopy -/

/-- **Two curls added to a plane diagram do not change the link.**  If the plane diagram `D'` is
the plane diagram `D` with two curls added on one arc, the two loops turning the same way and the
two crossings having opposite signs, then `D` and `D'` are the vertical projections of two
isotopic links.  The isotopy has three stages: with a height which is monotone along the arc, the
arc of `D` is moved to the arc of `D'` with the second curl cut off; over this curve the height
is changed to one which is monotone along the second curl and takes there values it takes
nowhere else on the arc; with this height the second curl is put back. -/
theorem exists_isotopic_links (h : AddsTwoCurls D D' c r i a b p q) :
    ∃ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      D.IsProjectionOf L ∧ D'.IsProjectionOf L' ∧ L.IsotopicB L' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.parameters
  have hab := h.lt_add_two_pi
  obtain ⟨hoff, hD, hD'⟩ := h.1
  obtain ⟨M, lo, hi, hlo, hloq, hqhi, hhi, hMs, hMp, hMd, hMoff, hMball, hMdp⟩ :=
    h.exists_cut_curves
  obtain ⟨Z₁, Z₂, hZ₁s, hZ₁p, hZ₂s, hZ₂p, hZD, hZ₁inj, hZ₁d, hZ₂inj, hZ₂d, hZ₂lev, hZp, hZq,
    hZpp⟩ := h.exists_curl_heights hlo hloq hqhi hhi
  have hlohi : lo ≤ hi := by linarith
  have hT : hi < lo + 2 * Real.pi := by linarith
  have hwinI : ∀ t ∈ Icc lo hi, t ∈ Icc a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hone : ∀ t ∈ Icc a b, ∀ k : ℤ, t + k * (2 * Real.pi) ∈ Icc a b →
      t + k * (2 * Real.pi) = t := fun t ht k hk =>
    eq_of_sameParam_of_mem_Icc (i := i) (j := i) hab hk ht ⟨rfl, k, by ring⟩
  -- the cut curve on the arc and off the arc
  have hMon : ∀ t ∈ Icc a b, M i t ∈ Metric.closedBall c r := by
    intro t ht
    by_cases htW : t ∈ Icc lo hi
    · exact Metric.ball_subset_closedBall (hMball t htW)
    · rw [hMoff i t]
      · exact (hD'.1 i t).2 (onArc_of_mem ht)
      · rintro ⟨-, k, hk⟩
        have e := hone t ht k (hwinI _ (Ioo_subset_Icc_self hk))
        rw [e] at hk
        exact htW (Ioo_subset_Icc_self hk)
  have hMoffarc : ∀ j t, ¬ OnArc i a b j t → M j t = D j t := by
    intro j t hjt
    rw [hMoff j t, (hoff j t (fun hin => hjt hin.onArc)).1]
    rintro ⟨hj, k, hk⟩
    exact hjt ⟨hj, k, hwinI _ (Ioo_subset_Icc_self hk)⟩
  -- the double points of the cut curves
  have hMcl : ∀ j j' s t, M j s = M j' t → ¬ SameParam j j' s t →
      D j s = D j' t ∨ (j = i ∧ j' = i ∧ ∃ k l : ℤ,
        (s + k * (2 * Real.pi) = p.1 ∧ t + l * (2 * Real.pi) = p.2) ∨
        (s + k * (2 * Real.pi) = p.2 ∧ t + l * (2 * Real.pi) = p.1)) := by
    intro j j' s t hst hne
    by_cases hs : OnArc i a b j s
    · by_cases ht : OnArc i a b j' t
      · right
        obtain ⟨hj, k, hk⟩ := hs
        obtain ⟨hj', l, hl⟩ := ht
        refine ⟨hj, hj', k, l, ?_⟩
        have hst' : M i (s + k * (2 * Real.pi)) = M i (t + l * (2 * Real.pi)) := by
          rw [(hMp i).int_mul k s, (hMp i).int_mul l t]
          rw [hj, hj'] at hst
          exact hst
        rcases lt_trichotomy (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) with h6 | h6 | h6
        · have e := hMdp _ hk _ hl h6 hst'
          left
          exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
        · exfalso
          exact hne ⟨hj.trans hj'.symm, l - k, by push_cast; linarith⟩
        · have e := hMdp _ hl _ hk h6 hst'.symm
          right
          exact ⟨congrArg Prod.snd e, congrArg Prod.fst e⟩
      · exfalso
        obtain ⟨hj, k, hk⟩ := hs
        have e1 : M j s ∈ Metric.closedBall c r := by
          rw [hj, ← (hMp i).int_mul k s]
          exact hMon _ hk
        rw [hst, hMoffarc j' t ht] at e1
        exact ht ((hD.1 j' t).1 e1)
    · by_cases ht : OnArc i a b j' t
      · exfalso
        obtain ⟨hj', l, hl⟩ := ht
        have e1 : M j' t ∈ Metric.closedBall c r := by
          rw [hj', ← (hMp i).int_mul l t]
          exact hMon _ hl
        rw [← hst, hMoffarc j s hs] at e1
        exact hs ((hD.1 j s).1 e1)
      · left
        rw [← hMoffarc j s hs, ← hMoffarc j' t ht]
        exact hst
  -- the heights separate the double points
  have hcross1 : ∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t → Z₁ j s ≠ Z₁ j' t := by
    intro j j' s t hst hne
    have hne' : ¬ SameParam j' j t s := fun hs => hne hs.symm
    by_cases ho : D.IsOver j s
    · exact (((hZD j j' s t hst hne).1).1 ho).ne'
    · have ho' : D.IsOver j' t := by
        by_contra hc
        exact ho ((D.isOver_xor hst hne).2 hc)
      exact (((hZD j' j t s hst.symm hne').1).1 ho').ne
  have hcross2 : ∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t → Z₂ j s ≠ Z₂ j' t := by
    intro j j' s t hst hne
    obtain ⟨-, e4, e5⟩ := hZD j j' s t hst hne
    rw [e4, e5]
    exact hcross1 j j' s t hst hne
  have hp12a : Z₁ i p.1 ≠ Z₁ i p.2 := fun e => by
    rw [e, sub_self, zero_mul] at hZpp
    exact lt_irrefl _ hZpp
  have hp12b : Z₂ i p.1 ≠ Z₂ i p.2 := fun e => by
    rw [e, sub_self, mul_zero] at hZpp
    exact lt_irrefl _ hZpp
  have hMinj : ∀ Z : Fin n → ℝ → ℝ, (∀ j, Function.Periodic (Z j) (2 * Real.pi)) →
      (∀ j j' s t, D j s = D j' t → ¬ SameParam j j' s t → Z j s ≠ Z j' t) →
      Z i p.1 ≠ Z i p.2 → ∀ j j' s t, M j s = M j' t → Z j s = Z j' t → SameParam j j' s t := by
    intro Z hZper hZcross hZp12 j j' s t hst hzz
    by_contra hne
    rcases hMcl j j' s t hst hne with h6 | ⟨hj, hj', k, l, h6 | h6⟩
    · exact hZcross j j' s t h6 hne hzz
    · apply hZp12
      rw [← h6.1, ← h6.2, (hZper i).int_mul k s, (hZper i).int_mul l t]
      rw [hj, hj'] at hzz
      exact hzz
    · apply hZp12
      rw [← h6.1, ← h6.2, (hZper i).int_mul k s, (hZper i).int_mul l t]
      rw [hj, hj'] at hzz
      exact hzz.symm
  -- the heights of the second kind are larger on the overcrossings of `D'`
  have harcD' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s < t → D' i s = D' i t →
      (D'.IsOver i s ↔ Z₂ i t < Z₂ i s) ∧ Z₂ i s ≠ Z₂ i t := by
    intro s hs t ht hst heq
    have hmem : (s, t) ∈ D'.arcSelfMeet i a b := ⟨hs, ht, hst, heq⟩
    rw [h.2.2.1] at hmem
    rcases hmem with hmem | hmem
    · have e1 : (s, t).1 = p.1 := congrArg Prod.fst hmem
      have e2 : (s, t).2 = p.2 := congrArg Prod.snd hmem
      simp only at e1 e2
      rw [e1, e2]
      exact ⟨hZp, hp12b⟩
    · have e1 : (s, t).1 = q.1 := congrArg Prod.fst (mem_singleton_iff.1 hmem)
      have e2 : (s, t).2 = q.2 := congrArg Prod.snd (mem_singleton_iff.1 hmem)
      simp only at e1 e2
      rw [e1, e2]
      refine ⟨hZq, fun e => h4.ne (hZ₂inj _ ⟨hloq.le, by linarith⟩ _ ⟨by linarith, hqhi.le⟩ e)⟩
  have hlegalD' : ∀ j j' s t, D' j s = D' j' t → ¬ SameParam j j' s t →
      (D'.IsOver j s ↔ Z₂ j' t < Z₂ j s) := by
    intro j j' s t hst hne
    have hne' : ¬ SameParam j' j t s := fun hs => hne hs.symm
    by_cases hs : OnArc i a b j s
    · have ht : OnArc i a b j' t := by
        rw [← hD'.1, ← hst, hD'.1]
        exact hs
      obtain ⟨hj, k, hk⟩ := hs
      obtain ⟨hj', l, hl⟩ := ht
      rw [hj, hj'] at hst ⊢
      have hst' : D' i (s + k * (2 * Real.pi)) = D' i (t + l * (2 * Real.pi)) := by
        rw [(D'.periodic i).int_mul k s, (D'.periodic i).int_mul l t]
        exact hst
      rw [← D'.isOver_add_int_mul i s k, ← (hZ₂p i).int_mul k s, ← (hZ₂p i).int_mul l t]
      rcases lt_trichotomy (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) with h6 | h6 | h6
      · exact (harcD' _ hk _ hl h6 hst').1
      · exfalso
        exact hne ⟨hj.trans hj'.symm, l - k, by push_cast; linarith⟩
      · obtain ⟨e1, e2⟩ := harcD' _ hl _ hk h6 hst'.symm
        have hne'' : ¬ SameParam i i (s + k * (2 * Real.pi)) (t + l * (2 * Real.pi)) := fun hs =>
          h6.ne' (eq_of_sameParam_of_mem_Icc hab hk hl hs)
        rw [D'.isOver_xor hst' hne'', e1]
        constructor
        · intro h7
          exact lt_of_le_of_ne (not_lt.1 h7) e2
        · intro h7
          exact not_lt.2 h7.le
    · have ht : ¬ OnArc i a b j' t := by
        rw [← hD'.1, ← hst, hD'.1]
        exact hs
      have e1 := hoff j s (fun hin => hs hin.onArc)
      have e2 := hoff j' t (fun hin => ht hin.onArc)
      have hstD : D j s = D j' t := by
        rw [← e1.1, ← e2.1]
        exact hst
      obtain ⟨e3, e4, e5⟩ := hZD j j' s t hstD hne
      rw [e1.2, e4, e5]
      exact e3
  -- the four links
  obtain ⟨L₁, hL₁, hL₁z⟩ := D.exists_isProjectionOf_of_height Z₁ hZ₁s hZ₁p
    (fun j j' s t hst hne => (hZD j j' s t hst hne).1)
  obtain ⟨L₂, hL₂p, hL₂z⟩ := exists_link_of_height M Z₁ hMs hMp hMd hZ₁s hZ₁p
    (hMinj Z₁ hZ₁p hcross1 hp12a)
  obtain ⟨L₃, hL₃p, hL₃z⟩ := exists_link_of_height M Z₂ hMs hMp hMd hZ₂s hZ₂p
    (hMinj Z₂ hZ₂p hcross2 hp12b)
  obtain ⟨L₄, hL₄, hL₄z⟩ := D'.exists_isProjectionOf_of_height Z₂ hZ₂s hZ₂p hlegalD'
  -- first stage: the arc is moved, with the first height
  have hA : L₁.IsotopicB L₂ := by
    refine isotopic_of_eq_off_convex L₁ L₂ (Metric.closedBall c r) (convex_closedBall c r)
      (fun j => {u | OnArc i a b j u}) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      have e : {u | OnArc i a b j u} = D j ⁻¹' Metric.closedBall c r := by
        ext u
        exact (hD.1 j u).symm
      rw [e]
      exact Metric.isClosed_closedBall.preimage (D.contDiff j).continuous
    · intro j u hu
      refine eq_of_vertProj_eq_of_height_eq ?_ ?_
      · rw [hL₂p, ← hL₁.1]
        exact hMoffarc j u hu
      · rw [hL₁z, hL₂z]
    · intro j u hu
      rw [← hL₁.1, hD.1]
      exact hu
    · intro j u hu
      rw [← hL₁.1, hL₂p]
      refine ⟨(hD.1 j u).2 hu, ?_⟩
      obtain ⟨hj, k, hk⟩ := hu
      rw [hj, ← (hMp i).int_mul k u]
      exact hMon _ hk
    · intro j u
      rw [hL₁z, hL₂z]
    · rintro j j' s t ⟨hj, k, hk⟩ ⟨hj', l, hl⟩ hst
      rw [hL₁z, hL₁z, hj, hj', ← (hZ₁p i).int_mul k s, ← (hZ₁p i).int_mul l t] at hst
      have e := hZ₁inj _ hk _ hl hst
      exact ⟨hj.trans hj'.symm, l - k, by push_cast; linarith⟩
    · rintro j u ⟨hj, hk⟩
      have e : (fun x => L₁ j x 2) = Z₁ i := funext fun x => by rw [hL₁z, hj]
      rw [e]
      exact hZ₁d u hk
  -- second stage: the height is changed over the cut curves
  have hB : L₂.IsotopicB L₃ := by
    refine isotopic_of_vertProj_eq L₂ L₃ (fun j t => by rw [hL₃p, hL₂p]) ?_ ?_
    · intro j t
      have hd : DifferentiableAt ℝ (L₂ j) t := (L₂.contDiff j).differentiable (by simp) t
      rw [← deriv_vertProj_comp hd]
      have e : (fun s => vertProj (L₂ j s)) = M j := funext fun s => hL₂p j s
      rw [e]
      exact hMd j t
    · intro j j' s t hst hlt
      rw [hL₂p, hL₂p] at hst
      rw [hL₂z, hL₂z] at hlt
      rw [hL₃z, hL₃z]
      have hne : ¬ SameParam j j' s t := by
        rintro ⟨hj, k, hk⟩
        have e : s = t + k * (2 * Real.pi) := by linarith
        rw [e, hj, (hZ₁p j').int_mul k t] at hlt
        exact lt_irrefl _ hlt
      have key : ∀ x y x' y' : ℝ, 0 < (x - y) * (x' - y') → x < y → x' < y' := by
        intro x y x' y' hpos hxy
        by_contra hcon
        exact absurd hpos
          (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
      refine key _ _ _ _ ?_ hlt
      rcases hMcl j j' s t hst hne with h6 | ⟨hj, hj', k, l, h6 | h6⟩
      · obtain ⟨-, e4, e5⟩ := hZD j j' s t h6 hne
        rw [e4, e5]
        exact mul_self_pos.2 (sub_ne_zero.2 (hcross1 j j' s t h6 hne))
      · rw [hj, hj', ← (hZ₁p i).int_mul k s, ← (hZ₁p i).int_mul l t, ← (hZ₂p i).int_mul k s,
          ← (hZ₂p i).int_mul l t, h6.1, h6.2]
        exact hZpp
      · rw [hj, hj', ← (hZ₁p i).int_mul k s, ← (hZ₁p i).int_mul l t, ← (hZ₂p i).int_mul k s,
          ← (hZ₂p i).int_mul l t, h6.1, h6.2]
        have e : (Z₁ i p.2 - Z₁ i p.1) * (Z₂ i p.2 - Z₂ i p.1) =
            (Z₁ i p.1 - Z₁ i p.2) * (Z₂ i p.1 - Z₂ i p.2) := by ring
        rw [e]
        exact hZpp
  -- third stage: the second curl is put back, with the second height
  have hC : L₃.IsotopicB L₄ := by
    refine isotopic_of_eq_off_convex_of_height L₃ L₄ (Metric.closedBall c r)
      (convex_closedBall c r)
      (fun j => {u | j = i ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc lo hi}) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro j
      by_cases hj : j = i
      · have e : {u : ℝ | j = i ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc lo hi} =
            {u | Real.cos ((hi - lo) / 2) ≤ Real.cos (u - (lo + hi) / 2)} := by
          ext u
          constructor
          · rintro ⟨-, hk⟩
            exact (CircleArc.exists_int_mem_Icc_iff_cos hlohi hT).1 hk
          · intro hu
            exact ⟨hj, (CircleArc.exists_int_mem_Icc_iff_cos hlohi hT).2 hu⟩
        rw [e]
        exact isClosed_le continuous_const
          (Real.continuous_cos.comp (continuous_id.sub continuous_const))
      · have e : {u : ℝ | j = i ∧ ∃ k : ℤ, u + k * (2 * Real.pi) ∈ Icc lo hi} = ∅ := by
          ext u
          constructor
          · rintro ⟨hj', -⟩
            exact absurd hj' hj
          · intro hu
            exact absurd hu (notMem_empty u)
        rw [e]
        exact isClosed_empty
    · intro j u hu
      refine eq_of_vertProj_eq_of_height_eq ?_ ?_
      · rw [← hL₄.1, hL₃p]
        refine (hMoff j u ?_).symm
        rintro ⟨hj, k, hk⟩
        exact hu ⟨hj, k, Ioo_subset_Icc_self hk⟩
      · rw [hL₃z, hL₄z]
    · rintro j' j s u ⟨hj', l, hl⟩ hu hzz
      rw [hL₃z, hL₃z] at hzz
      by_cases hon : OnArc i a b j u
      · exfalso
        obtain ⟨hj, k, hk⟩ := hon
        rw [hj, hj', ← (hZ₂p i).int_mul l s, ← (hZ₂p i).int_mul k u] at hzz
        exact hZ₂lev _ hl _ hk (fun hmem => hu ⟨hj, k, hmem⟩) hzz
      · rw [hL₃p, hMoffarc j u hon]
        exact fun hmem => hon ((hD.1 j u).1 hmem)
    · rintro j u ⟨hj, k, hk⟩
      rw [hL₃p, ← hL₄.1]
      constructor
      · rw [hj, ← (hMp i).int_mul k u]
        exact Metric.ball_subset_closedBall (hMball _ hk)
      · exact (hD'.1 j u).2 ⟨hj, k, hwinI _ hk⟩
    · intro j u
      rw [hL₃z, hL₄z]
    · rintro j j' s t ⟨hj, k, hk⟩ ⟨hj', l, hl⟩ hst
      rw [hL₃z, hL₃z, hj, hj', ← (hZ₂p i).int_mul k s, ← (hZ₂p i).int_mul l t] at hst
      have e := hZ₂inj _ hk _ hl hst
      exact ⟨hj.trans hj'.symm, l - k, by push_cast; linarith⟩
    · rintro j u ⟨hj, hk⟩
      have e : (fun x => L₃ j x 2) = Z₂ i := funext fun x => by rw [hL₃z, hj]
      rw [e]
      exact hZ₂d u hk
  exact ⟨L₁, L₄, hL₁, hL₄, (hA.trans hB).trans hC⟩

/-- **Two curls added to a plane diagram do not change the link.**  If the plane diagram `D'` is
the plane diagram `D` with two curls added on one arc, the two loops turning the same way and the
two crossings having opposite signs, then the links with the diagram `D` are the links with the
diagram `D'`. -/
theorem isDiagramOf_iff (h : AddsTwoCurls D D' c r i a b p q)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  obtain ⟨L₁, L₂, h1, h2, h12⟩ := h.exists_isotopic_links
  rw [h1.isDiagramOf_iff_isotopic, h2.isDiagramOf_iff_isotopic]
  exact ⟨fun h => h.trans h12, fun h => h.trans h12.symm⟩

end AddsTwoCurls

/-! ### Sequences of framed moves -/

/-- **The framed first move does not change the link.** -/
theorem IsFOmega1.isDiagramOf_iff {D D' : PlaneDiagram n} (h : D.IsFOmega1 D')
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) :
    D.IsDiagramOf L ↔ D'.IsDiagramOf L := by
  rcases h with ⟨c, r, i, a, b, p, q, h⟩ | ⟨c, r, i, a, b, p, q, h⟩
  · exact h.isDiagramOf_iff L
  · exact (h.isDiagramOf_iff L).symm

/-- **Framed Reidemeister equivalent diagrams have the same links**, up to the numbering of the
components.  If the plane diagrams `D` and `D'` can be transformed into each other by isotopies of
the plane, framed first moves and second and third Reidemeister moves, then there is a
permutation `σ` such that the links with the diagram `D` are the links whose relabelling by `σ`
has the diagram `D'`. -/
theorem FramedReidemeisterEquivalent.exists_isDiagramOf_iff {D D' : PlaneDiagram n}
    (h : D.FramedReidemeisterEquivalent D') :
    ∃ σ : Equiv.Perm (Fin n),
      ∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        D.IsDiagramOf L ↔ D'.IsDiagramOf (L.reindex σ) := by
  refine exists_isDiagramOf_iff_of_eqvGen (fun E E' hm L => ?_) h
  rcases hm with h1 | h1 | h1
  · exact h1.isDiagramOf_iff L
  · exact h1.isDiagramOf_iff L
  · exact h1.isDiagramOf_iff L

/-- **Framed Reidemeister equivalent knot diagrams have the same knots.**  If the plane diagrams
`D` and `D'` with one component can be transformed into each other by isotopies of the plane,
framed first moves and second and third Reidemeister moves, then the knots with the diagram `D`
are the knots with the diagram `D'`. -/
theorem FramedReidemeisterEquivalent.isDiagramOf_iff {D D' : PlaneDiagram 1}
    (h : D.FramedReidemeisterEquivalent D')
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    D.IsDiagramOf K ↔ D'.IsDiagramOf K := by
  obtain ⟨σ, hσ⟩ := h.exists_isDiagramOf_iff
  have h1 := hσ K
  rwa [Subsingleton.elim σ 1, Knot.Link.reindex_one] at h1

/-- **The framed moves keep the knot.**  Two knots in `ℝ³` whose vertical projections are plane
diagrams that can be transformed into each other by isotopies of the plane, framed first moves
and second and third Reidemeister moves are isotopic. -/
theorem FramedReidemeisterEquivalent.isotopic {D D' : PlaneDiagram 1}
    (h : D.FramedReidemeisterEquivalent D')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : D.IsProjectionOf K) (hK' : D'.IsProjectionOf K') : K.IsotopicB K' :=
  ((h.isDiagramOf_iff K).1 hK.isDiagramOf).isotopic hK'.isDiagramOf

end PlaneDiagram

end Diagram
