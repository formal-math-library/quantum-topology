import Canon.Lemmas.Braid.BoxTraversal
import Canon.Lemmas.Knot.StandardCurves
import Canon.Lemmas.Vassiliev.Curve

/-!
# Replacing the braid inside a knot

Let a knot `K` meet the box of the braids on `n` strands exactly in the geometric braid of a word
`w`. A family `Γ u` of braids on the same strands, with the same ends as the braid of `w`, is put
in the place of this braid: `Braid.BoxFamily.curve K w Γ u` is the closed curve that follows `K`
outside the box and runs through the strand `k` of `Γ u` where `K` runs through the strand `k` of
the braid of `w`, at the same height. Nothing is assumed on `K` outside the box.

## Main definitions

* `Braid.BoxFamily.IsBraidFamily w S Γ`: the family `Γ` is smooth, agrees with the braid of `w`
  above the top and below the bottom, and stays in the box for the parameters in `S`.
* `Braid.BoxFamily.curve K w Γ u`: the curve with the braid `Γ u` put in the place of the braid
  of `w`.
* `Braid.BoxFamily.wordCurve K w w'`: the curve with the geometric braid of the word `w'` put in
  the place of the braid of `w`.

## Main results

* `Braid.BoxFamily.contDiff_curve`: the curves depend smoothly on `u` and the parameter.
* `Braid.BoxFamily.deriv_curve_ne_zero`: their velocity vanishes nowhere.
* `Braid.BoxFamily.curve_eq_imp`: two parameters have the same image only if `K` has the same
  image at them or they lie on two strands of `Γ u` that meet.
* `Braid.BoxFamily.isEmbCurve_curve`: the curve is embedded when the strands of `Γ u` are
  disjoint.
* `Braid.BoxFamily.hasDerivAt_curve`: the velocity of the curve on a strand.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Braid

namespace BoxFamily

open Traversal BoxTraversal

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {U : Type*}

/-- The displacement, at the depth `s`, from the strand `k` of the braid of `w` to the strand `k`
of the braid `Γ u`. -/
def shift (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U) (k : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[(Γ u k s).re - (strand w k (w.length * s)).re,
    (Γ u k s).im - (strand w k (w.length * s)).im, 0]

open Classical in
/-- The displacement of the point of parameter `t` of the knot `K` that is due to the strand `k`:
the displacement from the strand `k` of the braid of `w` to the strand `k` of `Γ u`, at the
height of the point, if the point is on the strand `k` or on the vertical line through one of
its ends, and zero otherwise. -/
def strandShift (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U) (k : Fin n) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  if K 0 t = point w k (1 - K 0 t 2) then shift w Γ u k (1 - K 0 t 2) else 0

/-- The closed curve that follows the knot `K` outside the box and runs through the strand `k` of
the braid `Γ u` where `K` runs through the strand `k` of the braid of `w`. -/
def curve (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  K 0 t + ∑ k : Fin n, strandShift K w Γ u k t

/-- The closed curve that follows the knot `K` outside the box and runs through the strand `k` of
the geometric braid of the word `w'` where `K` runs through the strand `k` of the braid of `w`. -/
def wordCurve (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w w' : List (Fin (n - 1) × Bool)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  curve K w (fun (_ : ℝ) k s => strand w' k (w'.length * s)) 0

/-- The curve depends only on the braid of its parameter. -/
theorem curve_congr {U' : Type*} {Γ : U → Fin n → ℝ → ℂ} {Γ' : U' → Fin n → ℝ → ℂ} {u : U}
    {u' : U'} (h : ∀ k s, Γ u k s = Γ' u' k s) : curve K w Γ u = curve K w Γ' u' := by
  funext t
  simp only [curve, strandShift, shift, h]

theorem strandShift_of_eq (Γ : U → Fin n → ℝ → ℂ) (u : U) {k : Fin n} {t : ℝ}
    (h : K 0 t = point w k (1 - K 0 t 2)) :
    strandShift K w Γ u k t = shift w Γ u k (1 - K 0 t 2) :=
  if_pos h

theorem strandShift_of_ne (Γ : U → Fin n → ℝ → ℂ) (u : U) {k : Fin n} {t : ℝ}
    (h : K 0 t ≠ point w k (1 - K 0 t 2)) : strandShift K w Γ u k t = 0 :=
  if_neg h

theorem shift_apply_two (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U)
    (k : Fin n) (s : ℝ) : shift w Γ u k s 2 = 0 := by
  simp [shift]

theorem point_add_shift (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U)
    (k : Fin n) (s : ℝ) :
    point w k s + shift w Γ u k s = !₂[(Γ u k s).re, (Γ u k s).im, 1 - s] := by
  ext i
  fin_cases i <;> simp [point, shift]

/-- Where the knot is on the strand `k` of the braid of `w`, or on the vertical line through one
of its ends, the curve is at the point of the strand `k` of `Γ u` at the same height. -/
theorem curve_of_eq_point (Γ : U → Fin n → ℝ → ℂ) (u : U) {t : ℝ} {k : Fin n}
    (h : K 0 t = point w k (1 - K 0 t 2)) :
    curve K w Γ u t = !₂[(Γ u k (1 - K 0 t 2)).re, (Γ u k (1 - K 0 t 2)).im, K 0 t 2] := by
  rw [curve, Finset.sum_eq_single k]
  · rw [strandShift_of_eq Γ u h]
    have e := point_add_shift w Γ u k (1 - K 0 t 2)
    rw [← h, sub_sub_cancel] at e
    exact e
  · intro j _ hjk
    refine strandShift_of_ne Γ u fun hj => hjk ?_
    exact point_injective w (hj.symm.trans h)
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- The curve has the height of the knot. -/
theorem curve_apply_two (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U) (t : ℝ) :
    curve K w Γ u t 2 = K 0 t 2 := by
  have h : ∀ k : Fin n, strandShift K w Γ u k t 2 = 0 := by
    intro k
    by_cases hk : K 0 t = point w k (1 - K 0 t 2)
    · rw [strandShift_of_eq Γ u hk, shift_apply_two]
    · rw [strandShift_of_ne Γ u hk]
      rfl
  have e : (∑ k : Fin n, strandShift K w Γ u k t) 2 = ∑ k : Fin n, strandShift K w Γ u k t 2 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [curve, PiLp.add_apply, e, Finset.sum_eq_zero fun k _ => h k, add_zero]

theorem periodic_curve (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : List (Fin (n - 1) × Bool)) (Γ : U → Fin n → ℝ → ℂ) (u : U) :
    Function.Periodic (curve K w Γ u) (2 * Real.pi) := by
  intro t
  simp only [curve, strandShift, K.periodic 0 t]

/-- Where the knot is in the box, the curve is at the point of a strand of `Γ u`. -/
theorem curve_of_mem (hbox : K.carrier ∩ braidBox n = geometricBraid w) (Γ : U → Fin n → ℝ → ℂ)
    (u : U) {t : ℝ} (h : K 0 t ∈ braidBox n) :
    ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ K 0 t = point w k s ∧
      curve K w Γ u t = !₂[(Γ u k s).re, (Γ u k s).im, 1 - s] := by
  obtain ⟨k, hk, h0, h1⟩ := exists_eq_point hbox h
  refine ⟨k, 1 - K 0 t 2, h0, h1, hk, ?_⟩
  rw [curve_of_eq_point Γ u hk, sub_sub_cancel]

variable [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A family `Γ u` of braids that can be put in the place of the geometric braid of `w`: the
position `Γ u k s` of the strand `k` at the depth `s` is a smooth function of `u` and `s`, it is
the position of the strand `k` of the braid of `w` above the top (`s ≤ 0`) and below the bottom
(`1 ≤ s`), and for the parameters `u` of the set `S` it stays over the box. -/
structure IsBraidFamily (w : List (Fin (n - 1) × Bool)) (S : Set U)
    (Γ : U → Fin n → ℝ → ℂ) : Prop where
  smooth : ∀ k, ContDiff ℝ ∞ fun p : U × ℝ => Γ p.1 k p.2
  top : ∀ u k s, s ≤ 0 → Γ u k s = strand w k (w.length * s)
  bot : ∀ u k s, 1 ≤ s → Γ u k s = strand w k (w.length * s)
  re_mem : ∀ u ∈ S, ∀ k s, 0 ≤ (Γ u k s).re ∧ (Γ u k s).re ≤ (n : ℝ) - 1
  abs_im_le : ∀ u ∈ S, ∀ k s, |(Γ u k s).im| ≤ 1

variable {Γ : U → Fin n → ℝ → ℂ} {S : Set U}

theorem shift_of_nonpos (hΓ : IsBraidFamily w S Γ) (u : U) (k : Fin n) {s : ℝ} (hs : s ≤ 0) :
    shift w Γ u k s = 0 := by
  rw [shift, hΓ.top u k s hs]
  ext i
  fin_cases i <;> simp

theorem shift_of_one_le (hΓ : IsBraidFamily w S Γ) (u : U) (k : Fin n) {s : ℝ} (hs : 1 ≤ s) :
    shift w Γ u k s = 0 := by
  rw [shift, hΓ.bot u k s hs]
  ext i
  fin_cases i <;> simp

/-- Where the knot is outside the box, the curve is at the same point. -/
theorem curve_of_notMem (hΓ : IsBraidFamily w S Γ) (u : U) {t : ℝ} (h : K 0 t ∉ braidBox n) :
    curve K w Γ u t = K 0 t := by
  classical
  rw [curve, Finset.sum_eq_zero, add_zero]
  intro k _
  by_cases hk : K 0 t = point w k (1 - K 0 t 2)
  · rw [strandShift_of_eq Γ u hk]
    rcases le_or_gt (1 - K 0 t 2) 0 with h0 | h0
    · exact shift_of_nonpos hΓ u k h0
    · rcases le_or_gt 1 (1 - K 0 t 2) with h1 | h1
      · exact shift_of_one_le hΓ u k h1
      · exfalso
        apply h
        rw [hk]
        exact point_mem_braidBox w k h0.le h1.le
  · exact strandShift_of_ne Γ u hk

/-- The points of the strands of a braid family lie in the box. -/
theorem mk_mem_braidBox (hΓ : IsBraidFamily w S Γ) {u : U} (hu : u ∈ S) (k : Fin n) {s : ℝ}
    (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (!₂[(Γ u k s).re, (Γ u k s).im, 1 - s] : EuclideanSpace ℝ (Fin 3)) ∈ braidBox n := by
  have hre := hΓ.re_mem u hu k s
  have him := abs_le.1 (hΓ.abs_im_le u hu k s)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith

/-- The curve is in the box exactly where the knot is. -/
theorem curve_mem_braidBox_iff (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) {u : U} (hu : u ∈ S) (t : ℝ) :
    curve K w Γ u t ∈ braidBox n ↔ K 0 t ∈ braidBox n := by
  constructor
  · intro h
    by_contra hK
    rw [curve_of_notMem hΓ u hK] at h
    exact hK h
  · intro h
    obtain ⟨k, s, h0, h1, -, hc⟩ := curve_of_mem hbox Γ u h
    rw [hc]
    exact mk_mem_braidBox hΓ hu k h0 h1

/-- **Coincidences of the curve.** If the curve is at the same point at two parameters, then the
knot is at the same point at these parameters, or it is there on two different strands, at a
depth at which the corresponding strands of `Γ u` meet. -/
theorem curve_eq_imp (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) {u : U} (hu : u ∈ S) {t t' : ℝ}
    (h : curve K w Γ u t = curve K w Γ u t') :
    K 0 t = K 0 t' ∨ ∃ (k k' : Fin n) (s : ℝ), k ≠ k' ∧ 0 ≤ s ∧ s ≤ 1 ∧ K 0 t = point w k s ∧
      K 0 t' = point w k' s ∧ Γ u k s = Γ u k' s := by
  by_cases ht : K 0 t ∈ braidBox n
  · have ht' : K 0 t' ∈ braidBox n := by
      rw [← curve_mem_braidBox_iff hbox hΓ hu, ← h, curve_mem_braidBox_iff hbox hΓ hu]
      exact ht
    obtain ⟨k, s, h0, h1, hk, hc⟩ := curve_of_mem hbox Γ u ht
    obtain ⟨k', s', h0', h1', hk', hc'⟩ := curve_of_mem hbox Γ u ht'
    rw [hc, hc'] at h
    have e0 := congrFun (congrArg WithLp.ofLp h) 0
    have e1 := congrFun (congrArg WithLp.ofLp h) 1
    have e2 := congrFun (congrArg WithLp.ofLp h) 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e0 e1 e2
    have hs : s = s' := by linarith
    subst hs
    by_cases hkk : k = k'
    · left
      rw [hk, hk', hkk]
    · right
      exact ⟨k, k', s, hkk, h0, h1, hk, hk', Complex.ext e0 e1⟩
  · have ht' : K 0 t' ∉ braidBox n := by
      rw [← curve_mem_braidBox_iff hbox hΓ hu, ← h, curve_mem_braidBox_iff hbox hΓ hu]
      exact ht
    left
    rw [curve_of_notMem hΓ u ht, curve_of_notMem hΓ u ht'] at h
    exact h

/-! ### Smoothness -/

/-- The displacement of the strand `k` at the height of the knot is a smooth function of the
parameter of the family and of the parameter of the knot. -/
theorem contDiff_shift_comp (hΓ : IsBraidFamily w S Γ) (k : Fin n) :
    ContDiff ℝ ∞ fun p : U × ℝ => shift w Γ p.1 k (1 - K 0 p.2 2) := by
  have hd : ContDiff ℝ ∞ fun p : U × ℝ => 1 - K 0 p.2 2 :=
    contDiff_const.sub ((Knot.OneBridge.contDiff_coord K 2).comp contDiff_snd)
  have hΓ' : ContDiff ℝ ∞ fun p : U × ℝ => Γ p.1 k (1 - K 0 p.2 2) :=
    (hΓ.smooth k).comp (contDiff_fst.prodMk hd)
  have hs : ContDiff ℝ ∞ fun p : U × ℝ => strand w k (w.length * (1 - K 0 p.2 2)) :=
    (contDiff_strand w k).comp (contDiff_const.mul hd)
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (Complex.reCLM.contDiff.comp hΓ').sub (Complex.reCLM.contDiff.comp hs)
  · exact (Complex.imCLM.contDiff.comp hΓ').sub (Complex.imCLM.contDiff.comp hs)
  · exact contDiff_const

/-- The displacement due to one strand is a smooth function of the parameter of the family and
of the parameter of the knot. -/
theorem contDiff_strandShift (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) (k : Fin n) :
    ContDiff ℝ ∞ fun p : U × ℝ => strandShift K w Γ p.1 k p.2 := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  by_cases h : K 0 p₀.2 = point w k (1 - K 0 p₀.2 2)
  · have h2 : ∀ᶠ p : U × ℝ in 𝓝 p₀, 0 < 1 - K 0 p.2 2 → 1 - K 0 p.2 2 < 1 →
        K 0 p.2 = point w k (1 - K 0 p.2 2) :=
      (continuous_snd.tendsto p₀).eventually (eventually_eq_point_of_depth hbox h)
    have hev : (fun p : U × ℝ => strandShift K w Γ p.1 k p.2) =ᶠ[𝓝 p₀]
        fun p : U × ℝ => shift w Γ p.1 k (1 - K 0 p.2 2) := by
      filter_upwards [h2] with p hp
      by_cases hc : K 0 p.2 = point w k (1 - K 0 p.2 2)
      · exact strandShift_of_eq Γ p.1 hc
      · rw [strandShift_of_ne Γ p.1 hc]
        rcases le_or_gt (1 - K 0 p.2 2) 0 with h0 | h0
        · exact (shift_of_nonpos hΓ p.1 k h0).symm
        · rcases le_or_gt 1 (1 - K 0 p.2 2) with h1 | h1
          · exact (shift_of_one_le hΓ p.1 k h1).symm
          · exact absurd (hp h0 h1) hc
    exact (contDiff_shift_comp hΓ k).contDiffAt.congr_of_eventuallyEq hev
  · have hcl : IsClosed {t : ℝ | K 0 t = point w k (1 - K 0 t 2)} :=
      isClosed_eq (continuous_knot K) ((continuous_point w k).comp (continuous_depth K))
    have h2 : ∀ᶠ p : U × ℝ in 𝓝 p₀, K 0 p.2 ≠ point w k (1 - K 0 p.2 2) :=
      (continuous_snd.tendsto p₀).eventually (hcl.isOpen_compl.mem_nhds h)
    have hev : (fun p : U × ℝ => strandShift K w Γ p.1 k p.2) =ᶠ[𝓝 p₀]
        fun _ => (0 : EuclideanSpace ℝ (Fin 3)) := by
      filter_upwards [h2] with p hp
      exact strandShift_of_ne Γ p.1 hp
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- **The curves form a smooth family.** -/
theorem contDiff_curve (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) : ContDiff ℝ ∞ fun p : U × ℝ => curve K w Γ p.1 p.2 :=
  ((K.contDiff 0).comp contDiff_snd).add
    (ContDiff.sum fun k _ => contDiff_strandShift hbox hΓ k)

/-- Every curve of the family is smooth. -/
theorem contDiff_curve_apply (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) (u : U) : ContDiff ℝ ∞ (curve K w Γ u) :=
  (contDiff_curve hbox hΓ).comp (contDiff_const.prodMk contDiff_id)

/-! ### The velocity -/

/-- **The curves are immersed.** -/
theorem deriv_curve_ne_zero (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) (u : U) (t : ℝ) : deriv (curve K w Γ u) t ≠ 0 := by
  have hd : HasDerivAt (curve K w Γ u) (deriv (curve K w Γ u) t) t :=
    ((contDiff_curve_apply hbox hΓ u).differentiable (by simp) t).hasDerivAt
  by_cases hin : K 0 t ∈ braidBox n
  · intro hz
    have h2 := Knot.hasDerivAt_euclidean_iff.1 hd 2
    rw [hz] at h2
    have e : (fun s => curve K w Γ u s 2) = fun s => K 0 s 2 :=
      funext fun s => curve_apply_two K w Γ u s
    rw [e] at h2
    exact deriv_height_ne_zero hbox hin h2.deriv
  · have hopen : IsOpen {s : ℝ | K 0 s ∉ braidBox n} :=
      (isClosed_braidBox n).isOpen_compl.preimage (continuous_knot K)
    have hev : curve K w Γ u =ᶠ[𝓝 t] K 0 := by
      filter_upwards [hopen.mem_nhds hin] with s hs
      exact curve_of_notMem hΓ u hs
    rw [hev.deriv_eq]
    exact K.deriv_ne_zero 0 t

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- Near a parameter at which the knot is on the strand `k`, strictly between the top and the
bottom of the box, the curve runs through the strand `k` of `Γ u`. -/
theorem eventually_curve_eq (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (Γ : U → Fin n → ℝ → ℂ) (u : U) {t₀ : ℝ} {k : Fin n}
    (h : K 0 t₀ = point w k (1 - K 0 t₀ 2)) (h0 : 0 < 1 - K 0 t₀ 2) (h1 : 1 - K 0 t₀ 2 < 1) :
    ∀ᶠ t in 𝓝 t₀, curve K w Γ u t =
      !₂[(Γ u k (1 - K 0 t 2)).re, (Γ u k (1 - K 0 t 2)).im, K 0 t 2] := by
  have hin : K 0 t₀ ∈ braidBox n := by
    rw [h]
    exact point_mem_braidBox w k h0.le h1.le
  filter_upwards [eventually_mem_box hbox hin h0 h1, eventually_eq_point hbox h] with t ht1 ht2
  exact curve_of_eq_point Γ u (ht2 ht1)

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
/-- **The velocity of the curve on a strand.** At a parameter at which the knot is on the strand
`k`, strictly between the top and the bottom of the box, the velocity of the curve is the speed
at which the knot climbs times the vector `(-x, -y, 1)`, where `x + y i` is the velocity of the
strand `k` of `Γ u` with respect to the depth. -/
theorem hasDerivAt_curve (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (Γ : U → Fin n → ℝ → ℂ) (u : U) {t₀ : ℝ} {k : Fin n}
    (h : K 0 t₀ = point w k (1 - K 0 t₀ 2)) (h0 : 0 < 1 - K 0 t₀ 2) (h1 : 1 - K 0 t₀ 2 < 1)
    {v : ℂ} (hv : HasDerivAt (Γ u k) v (1 - K 0 t₀ 2)) :
    HasDerivAt (curve K w Γ u)
      (deriv (fun t => K 0 t 2) t₀ • (!₂[-v.re, -v.im, 1] : EuclideanSpace ℝ (Fin 3))) t₀ := by
  have hh := hasDerivAt_coord K 2 t₀
  have hdep : HasDerivAt (fun t => 1 - K 0 t 2) (-deriv (fun t => K 0 t 2) t₀) t₀ :=
    hh.const_sub 1
  have hc : HasDerivAt (fun t => Γ u k (1 - K 0 t 2))
      ((-deriv (fun t => K 0 t 2) t₀) • v) t₀ := hv.scomp t₀ hdep
  have hre : HasDerivAt (fun t => (Γ u k (1 - K 0 t 2)).re)
      (((-deriv (fun t => K 0 t 2) t₀) • v).re) t₀ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hc
  have him : HasDerivAt (fun t => (Γ u k (1 - K 0 t 2)).im)
      (((-deriv (fun t => K 0 t 2) t₀) • v).im) t₀ :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t₀ hc
  have hmk : HasDerivAt (fun t => (!₂[(Γ u k (1 - K 0 t 2)).re, (Γ u k (1 - K 0 t 2)).im,
      K 0 t 2] : EuclideanSpace ℝ (Fin 3)))
      (deriv (fun t => K 0 t 2) t₀ • (!₂[-v.re, -v.im, 1] : EuclideanSpace ℝ (Fin 3))) t₀ := by
    rw [Knot.hasDerivAt_euclidean_iff]
    intro i
    fin_cases i
    · simpa using hre
    · simpa using him
    · simpa using hh
  exact hmk.congr_of_eventuallyEq (eventually_curve_eq hbox Γ u h h0 h1)

/-! ### Embedded curves -/

/-- **The curve is embedded when the strands are disjoint.** If, at every depth, the strands of
`Γ u` are at distinct places, two parameters have the same image exactly when they are the same
point of the circle. -/
theorem curve_eq_iff (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) {u : U} (hu : u ∈ S)
    (hinj : ∀ s, Function.Injective fun k => Γ u k s) (s t : ℝ) :
    curve K w Γ u s = curve K w Γ u t ↔ Vassiliev.SamePt s t := by
  constructor
  · intro h
    rcases curve_eq_imp hbox hΓ hu h with h' | ⟨k, k', σ, hkk, -, -, -, -, he⟩
    · exact (K.injective h').2
    · exact absurd (hinj σ he) hkk
  · intro h
    exact h.apply_eq (periodic_curve K w Γ u)

/-- The curve with the braid `Γ u` in the place of the braid of `w` is an embedded closed curve
when the strands of `Γ u` are disjoint. -/
theorem isEmbCurve_curve (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (hΓ : IsBraidFamily w S Γ) {u : U} (hu : u ∈ S)
    (hinj : ∀ s, Function.Injective fun k => Γ u k s) :
    Vassiliev.IsEmbCurve (curve K w Γ u) :=
  ⟨contDiff_curve_apply hbox hΓ u, deriv_curve_ne_zero hbox hΓ u,
    curve_eq_iff hbox hΓ hu hinj⟩

end BoxFamily

end Braid
