/-
The last step to the model knot of a short-circuit closure: the depth.
-/
import Canon.Lemmas.Braid.ShortCircuitClosure.Model
import Canon.Lemmas.Knot.CoordMove

/-!
# The depth of the model knot of a short-circuit closure

The model knot of a short-circuit closure (`Braid.ShortCircuitClosure.model`) is reached from the
round form of a closed braid in two steps, each of which moves one coordinate along a segment.
This file is the second step, which moves the depth: a knot with the first coordinate and the
height of the model and with the depth `ρ sin (π u)` is isotopic to the model.  Here `u` is the
parameter of the serpentine and `ρ` is any function that is `2` plus the depth of the model
where the bulge of the way back vanishes.

Two points of the knot with the same first coordinate and the same height are inside the box, on
two strands of the braid at the same depth of the box.  The knot goes down the strands with an
even number, where the sine is positive, and up the strands with an odd number, where it is
negative.  So on two strands with an even number the two depths are the depths `y` and `y'` of
the model, shifted by `2` and multiplied with the same positive number; on a strand with an even
number and a strand with an odd one the first depth is positive and the second one negative,
which is the order of `y` and `y'` when the strands with an even number pass in front of the
strands with an odd number.

## Main results

* `Braid.ShortCircuitClosure.exists_isotopicB_curve_of_depth`: the isotopy to the model.
* `Braid.ShortCircuitClosure.exists_isotopicB_model`: the isotopy from the curve
  `Braid.ShortCircuitClosure.midCurve` to the model, for a braid in the box that carries a word.
-/

open scoped ContDiff Manifold

open Real

noncomputable section

namespace Braid

namespace ShortCircuitClosure

open OddSerpentine

variable {k : ℕ}

/-- The sine changes its sign from a stage to the next one. -/
theorem sin_stage (r : ℕ) (v : ℝ) : sin (π * (r + v)) = (-1) ^ r * sin (π * v) := by
  rw [← sin_add_nat_mul_pi]
  congr 1
  ring

/-- The sine is positive between the times `1 / 4` and `3 / 4` of a stage. -/
theorem sin_stage_pos {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v ≤ 3 / 4) : 0 < sin (π * v) := by
  have hπ := pi_pos
  exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

variable {Γ : Fin (2 * k + 1) → ℝ → ℂ}

/-- In the part of a stage in which the serpentine is inside the box, the height is between
the bottom and the top of the box. -/
theorem Z_mem_of_inside {r : ℕ} (hr : r ≤ 2 * k) {v : ℝ} (h1 : 1 / 3 ≤ v) (h2 : v ≤ 2 / 3) :
    0 ≤ Z k (r + v) ∧ Z k (r + v) ≤ 1 := by
  have h := pt_mem_braidBox hr h1 h2
  rw [pt, mem_braidBox_iff] at h
  exact ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The bulge vanishes on the flat parts of the stages. -/
theorem bulge_flat (hk : 1 ≤ k) {r : ℕ} (hr : r ≤ 2 * k) {v : ℝ} (h1 : 1 / 4 ≤ v)
    (h2 : v ≤ 3 / 4) : bulge k (r + v) = 0 := by
  by_cases h : r = 2 * k
  · rw [bulge_stage_last h h1 (by linarith), T_of_le h2, zero_mul]
  · exact bulge_stage hk (by omega) h h1 (by linarith)

/-- Outside the part of a stage in which the serpentine is inside the box, the model follows the
serpentine, outside the box. -/
theorem model_of_outside (hk : 1 ≤ k)
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {r : ℕ} (hr : r < 2 * k + 2) {v : ℝ} (h1 : 1 / 4 ≤ v) (h2 : v < 5 / 4)
    (h : ¬(r ≤ 2 * k ∧ 1 / 3 ≤ v ∧ v ≤ 2 / 3)) :
    model hk Γ (r + v) = pt k (r + v) ∧ pt k (r + v) ∉ braidBox (2 * k + 1) := by
  have hv : v < 1 / 3 ∨ 2 / 3 < v ∨ r = 2 * k + 1 := by
    by_contra hcon
    push Not at hcon
    exact h ⟨by omega, hcon.1, hcon.2.1⟩
  exact ⟨model_stage_eq_pt hk hΓ hr h1 h2 hv, pt_stage_notMem hk hr h1 h2 hv⟩

/-- A point of the model inside the box and a point of the model on the serpentine outside the
box do not have the same first coordinate and the same height. -/
theorem not_inside_outside (hk : 1 ≤ k)
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) {r : ℕ} (hr : r ≤ 2 * k) {v : ℝ} (h1 : 1 / 3 ≤ v) (h2 : v ≤ 2 / 3)
    {u' : ℝ} (hm : model hk Γ u' = pt k u') (hout : pt k u' ∉ braidBox (2 * k + 1))
    (hX : model hk Γ (r + v) 0 = model hk Γ u' 0) (hZ : Z k (r + v) = Z k u') : False := by
  apply hout
  have hre := hΓ.re_mem 0 (Set.mem_univ _) ⟨r, by omega⟩ (1 - Z k (r + v))
  have hz := Z_mem_of_inside hr h1 h2
  rw [hm, model_flat hk Γ hr (by linarith) (by linarith)] at hX
  have hX' : (Γ ⟨r, by omega⟩ (1 - Z k (r + v))).re = X k u' := hX
  rw [pt, mem_braidBox_iff, ← hX', ← hZ]
  have h3 := hre.2
  push_cast at h3 ⊢
  exact ⟨by linarith [hre.1], by linarith, by norm_num, by norm_num, hz.1, hz.2⟩

/-- **The order of the depths inside the box.**  At two points of the model inside the box with
the same first coordinate and the same height, the depths of the round form are in the order of
the depths of the model. -/
theorem depth_sep_inside (hk : 1 ≤ k)
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ))
    (hodd : ∀ r : Fin (2 * k + 1), Odd r.val → ∀ s, (Γ r s).re = r.val)
    (hover : ∀ r r' : Fin (2 * k + 1), Even r.val → Odd r'.val → ∀ s,
      (Γ r s).re = r'.val → (Γ r' s).im < (Γ r s).im)
    (hinj : ∀ s, Function.Injective fun r => Γ r s) {r r' : ℕ} (hr : r ≤ 2 * k)
    (hr' : r' ≤ 2 * k) {v v' : ℝ} (h1 : 1 / 3 ≤ v) (h2 : v ≤ 2 / 3) (h1' : 1 / 3 ≤ v')
    (h2' : v' ≤ 2 / 3) (hX : model hk Γ (r + v) 0 = model hk Γ (r' + v') 0)
    (hZ : Z k (r + v) = Z k (r' + v')) (hne : ¬(r = r' ∧ v = v')) :
    0 < ((2 + model hk Γ (r + v) 1) * sin (π * (r + v)) -
        (2 + model hk Γ (r' + v') 1) * sin (π * (r' + v'))) *
      (model hk Γ (r + v) 1 - model hk Γ (r' + v') 1) := by
  have hm := model_flat hk Γ hr (v := v) (by linarith) (by linarith)
  have hm' := model_flat hk Γ hr' (v := v') (by linarith) (by linarith)
  have hZf := Z_flat hr (v := v) (by linarith) (by linarith)
  have hZf' := Z_flat hr' (v := v') (by linarith) (by linarith)
  have hsin := sin_stage_pos (v := v) (by linarith) (by linarith)
  have hsin' := sin_stage_pos (v := v') (by linarith) (by linarith)
  rw [← hZ] at hm' hZf'
  generalize 1 - Z k (r + v) = s at hm hm'
  have hx : (Γ ⟨r, by omega⟩ s).re = (Γ ⟨r', by omega⟩ s).re := by
    rw [hm, hm'] at hX
    exact hX
  have hy : model hk Γ (r + v) 1 = (Γ ⟨r, by omega⟩ s).im := by
    rw [hm]
    rfl
  have hy' : model hk Γ (r' + v') 1 = (Γ ⟨r', by omega⟩ s).im := by
    rw [hm']
    rfl
  have him := abs_le.1 (hΓ.abs_im_le 0 (Set.mem_univ _) ⟨r, by omega⟩ s)
  have him' := abs_le.1 (hΓ.abs_im_le 0 (Set.mem_univ _) ⟨r', by omega⟩ s)
  rw [hy, hy', sin_stage, sin_stage]
  rcases Nat.even_or_odd r with he | ho <;> rcases Nat.even_or_odd r' with he' | ho'
  · -- two strands with an even number
    rw [he.neg_one_pow] at hZf
    rw [he'.neg_one_pow] at hZf'
    have hvv : v = v' :=
      eq_of_cos_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    subst hvv
    have hyne : (Γ ⟨r, by omega⟩ s).im - (Γ ⟨r', by omega⟩ s).im ≠ 0 := by
      intro h
      have h3 := hinj s (Complex.ext hx (sub_eq_zero.1 h))
      exact hne ⟨congrArg Fin.val h3, rfl⟩
    rw [he.neg_one_pow, he'.neg_one_pow]
    have e : ((2 + (Γ ⟨r, by omega⟩ s).im) * (1 * sin (π * v)) -
        (2 + (Γ ⟨r', by omega⟩ s).im) * (1 * sin (π * v))) *
        ((Γ ⟨r, by omega⟩ s).im - (Γ ⟨r', by omega⟩ s).im) =
        sin (π * v) * ((Γ ⟨r, by omega⟩ s).im - (Γ ⟨r', by omega⟩ s).im) ^ 2 := by
      ring
    rw [e]
    exact mul_pos hsin (by positivity)
  · -- a strand with an even number and a strand with an odd one
    have hlt := hover ⟨r, by omega⟩ ⟨r', by omega⟩ he ho' s (hx.trans (hodd ⟨r', by omega⟩ ho' s))
    rw [he.neg_one_pow, ho'.neg_one_pow]
    refine mul_pos ?_ (sub_pos.2 hlt)
    nlinarith [mul_pos (show 0 < 2 + (Γ ⟨r, by omega⟩ s).im by linarith) hsin,
      mul_pos (show 0 < 2 + (Γ ⟨r', by omega⟩ s).im by linarith) hsin']
  · -- a strand with an odd number and a strand with an even one
    have hlt := hover ⟨r', by omega⟩ ⟨r, by omega⟩ he' ho s
      (hx.symm.trans (hodd ⟨r, by omega⟩ ho s))
    rw [ho.neg_one_pow, he'.neg_one_pow]
    refine mul_pos_of_neg_of_neg ?_ (sub_neg.2 hlt)
    nlinarith [mul_pos (show 0 < 2 + (Γ ⟨r, by omega⟩ s).im by linarith) hsin,
      mul_pos (show 0 < 2 + (Γ ⟨r', by omega⟩ s).im by linarith) hsin']
  · -- two strands with an odd number are not over the same point
    have hrr : (r : ℝ) = r' :=
      (hodd ⟨r, by omega⟩ ho s).symm.trans (hx.trans (hodd ⟨r', by omega⟩ ho' s))
    have hrr' : r = r' := by exact_mod_cast hrr
    subst hrr'
    rw [ho.neg_one_pow] at hZf hZf'
    exact absurd ⟨rfl,
      eq_of_cos_eq (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)⟩ hne

/-- **The order of the depths.**  Let `ρ` be `2` plus the depth of the model where the bulge
vanishes.  At two points of the model with the same first coordinate and the same height, which
are not the same point of the circle, the numbers `ρ sin (π u)` are in the order of the depths of
the model. -/
theorem depth_sep (hk : 1 ≤ k)
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ))
    (hodd : ∀ r : Fin (2 * k + 1), Odd r.val → ∀ s, (Γ r s).re = r.val)
    (hover : ∀ r r' : Fin (2 * k + 1), Even r.val → Odd r'.val → ∀ s,
      (Γ r s).re = r'.val → (Γ r' s).im < (Γ r s).im)
    (hinj : ∀ s, Function.Injective fun r => Γ r s) {ρ : ℝ → ℝ}
    (hρ : ∀ u, bulge k u = 0 → ρ u = 2 + model hk Γ u 1) {u u' : ℝ}
    (hX : model hk Γ u 0 = model hk Γ u' 0) (hZ : Z k u = Z k u')
    (hne : ¬∃ m : ℤ, u - u' = m * (2 * k + 2)) :
    0 < (ρ u * sin (π * u) - ρ u' * sin (π * u')) * (model hk Γ u 1 - model hk Γ u' 1) := by
  obtain ⟨r, m, v, hr, hv, hv2, rfl⟩ := exists_stage k u
  obtain ⟨r', m', v', hr', hv', hv2', rfl⟩ := exists_stage k u'
  have hsin : ∀ (x : ℝ) (m : ℤ), sin (π * (x + m * (2 * k + 2))) = sin (π * x) := by
    intro x m
    have e : π * (x + m * (2 * k + 2)) = π * x + ((m * (k + 1) : ℤ) : ℝ) * (2 * π) := by
      push_cast
      ring
    rw [e, sin_add_int_mul_two_pi]
  have hne' : ¬(r = r' ∧ v = v') := by
    rintro ⟨rfl, rfl⟩
    exact hne ⟨m - m', by push_cast; ring⟩
  by_cases hin : r ≤ 2 * k ∧ 1 / 3 ≤ v ∧ v ≤ 2 / 3
  · by_cases hin' : r' ≤ 2 * k ∧ 1 / 3 ≤ v' ∧ v' ≤ 2 / 3
    · rw [hρ _ (by rw [bulge_add_int_mul, bulge_flat hk hin.1 (by linarith) (by linarith)]),
        hρ _ (by rw [bulge_add_int_mul, bulge_flat hk hin'.1 (by linarith) (by linarith)]),
        hsin, hsin]
      rw [model_add_int_mul, model_add_int_mul] at hX ⊢
      rw [Z_add_int_mul, Z_add_int_mul] at hZ
      exact depth_sep_inside hk hΓ hodd hover hinj hin.1 hin'.1 hin.2.1 hin.2.2 hin'.2.1
        hin'.2.2 hX hZ hne'
    · exfalso
      rw [model_add_int_mul, model_add_int_mul] at hX
      rw [Z_add_int_mul, Z_add_int_mul] at hZ
      obtain ⟨hm', hout'⟩ := model_of_outside hk hΓ hr' hv' hv2' hin'
      exact not_inside_outside hk hΓ hin.1 hin.2.1 hin.2.2 hm' hout' hX hZ
  · exfalso
    rw [model_add_int_mul, model_add_int_mul] at hX
    rw [Z_add_int_mul, Z_add_int_mul] at hZ
    obtain ⟨hm, hout⟩ := model_of_outside hk hΓ hr hv hv2 hin
    by_cases hin' : r' ≤ 2 * k ∧ 1 / 3 ≤ v' ∧ v' ≤ 2 / 3
    · exact not_inside_outside hk hΓ hin'.1 hin'.2.1 hin'.2.2 hm hout hX.symm hZ.symm
    · obtain ⟨hm', hout'⟩ := model_of_outside hk hΓ hr' hv' hv2' hin'
      rw [hm, hm'] at hX
      exact hne' (stage_injective hk hr hr' hv hv2 hv' hv2' hX hZ)

/-- **The projection of the model is regular.**  The first coordinate and the height of the
model knot are not both stationary. -/
theorem not_deriv_curve_eq_zero (hk : 1 ≤ k)
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ)) (t : ℝ)
    (h0 : deriv (fun τ => BoxFamily.curve (planar k hk)
      ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 τ 0) t = 0)
    (h2 : deriv (fun τ => BoxFamily.curve (planar k hk)
      ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 τ 2) t = 0) : False := by
  have hbox := planar_carrier_inter_braidBox hk
  have e : (fun τ => BoxFamily.curve (planar k hk) ([] : List (Fin (2 * k + 1 - 1) × Bool))
      (fun _ : ℝ => Γ) 0 τ 2) = fun τ => planar k hk 0 τ 2 :=
    funext fun τ => BoxFamily.curve_apply_two _ _ _ _ τ
  rw [e] at h2
  by_cases hin : planar k hk 0 t ∈ braidBox (2 * k + 1)
  · exact BoxTraversal.deriv_height_ne_zero hbox hin h2
  · have hopen : IsOpen {s : ℝ | planar k hk 0 s ∉ braidBox (2 * k + 1)} :=
      (Traversal.isClosed_braidBox _).isOpen_compl.preimage (Traversal.continuous_knot _)
    have hev : (fun τ => BoxFamily.curve (planar k hk) ([] : List (Fin (2 * k + 1 - 1) × Bool))
        (fun _ : ℝ => Γ) 0 τ 0) =ᶠ[nhds t] fun τ => planar k hk 0 τ 0 := by
      filter_upwards [hopen.mem_nhds hin] with s hs
      rw [BoxFamily.curve_of_notMem hΓ 0 hs]
    rw [hev.deriv_eq] at h0
    have hd : HasDerivAt (planar k hk 0) (deriv (planar k hk 0) t) t :=
      (((planar k hk).contDiff 0).differentiable (by simp) t).hasDerivAt
    have hd' := Knot.hasDerivAt_euclidean_iff.1 hd
    apply (planar k hk).deriv_ne_zero 0 t
    ext j
    fin_cases j
    · exact (hd' 0).deriv.symm.trans h0
    · exact (hd' 1).unique (hasDerivAt_const t (0 : ℝ))
    · exact (hd' 2).deriv.symm.trans h2

/-- **The depth of the model knot.**  Let the odd strands of the braid `Γ` be over the points
of their numbers, let the even strands pass in front of them, and let the strands of `Γ` be
disjoint.  Let `ρ` be `2` plus the depth of the model knot of `Γ` where the bulge vanishes.  Then
a knot with the first coordinate and the height of the model knot, and with the depth
`ρ sin (π u)`, where `u` is the parameter of the serpentine, is isotopic to the model knot. -/
theorem exists_isotopicB_curve_of_depth (hk : 1 ≤ k)
    (hΓ : BoxFamily.IsBraidFamily ([] : List (Fin (2 * k + 1 - 1) × Bool)) Set.univ
      (fun _ : ℝ => Γ))
    (hodd : ∀ (b : Fin k) (s : ℝ), (Γ (oddStrand k b) s).re = 2 * (b.val : ℝ) + 1)
    (hover : ∀ (a : Fin (k + 1)) (b : Fin k) (s : ℝ),
      (Γ (evenStrand k a) s).re = (Γ (oddStrand k b) s).re →
        (Γ (oddStrand k b) s).im < (Γ (evenStrand k a) s).im)
    (hinj : ∀ s, Function.Injective fun i => Γ i s) {ρ : ℝ → ℝ}
    (hρ : ∀ u, bulge k u = 0 → ρ u = 2 + model hk Γ u 1)
    (C : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hC : ∀ t, C 0 t = !₂[model hk Γ ((k + 1) * t / π) 0,
      ρ ((k + 1) * t / π) * sin (π * ((k + 1) * t / π)), Z k ((k + 1) * t / π)]) :
    ∃ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      C.IsotopicB L ∧ ∀ t, L 0 t = BoxFamily.curve (planar k hk)
        ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 t := by
  have hbox := planar_carrier_inter_braidBox hk
  have hπ := pi_pos
  have hk' : (0 : ℝ) < k + 1 := by positivity
  have hF := curve_eq_model hk Γ
  -- the hypotheses in terms of the parity of the numbers of the strands
  have hodd' : ∀ r : Fin (2 * k + 1), Odd r.val → ∀ s, (Γ r s).re = r.val := by
    intro r ho s
    obtain ⟨c, hc⟩ := ho
    have hr : r = oddStrand k ⟨c, by have := r.isLt; omega⟩ := Fin.ext hc
    rw [hr, hodd, oddStrand_val]
    push_cast
    rfl
  have hover' : ∀ r r' : Fin (2 * k + 1), Even r.val → Odd r'.val → ∀ s,
      (Γ r s).re = r'.val → (Γ r' s).im < (Γ r s).im := by
    intro r r' he ho s h
    obtain ⟨c, hc⟩ := he
    obtain ⟨c', hc'⟩ := ho
    have hr : r = evenStrand k ⟨c, by have := r.isLt; omega⟩ :=
      Fin.ext (by rw [evenStrand_val]; show r.val = 2 * c; omega)
    have hr' : r' = oddStrand k ⟨c', by have := r'.isLt; omega⟩ := Fin.ext hc'
    rw [← hodd' r' ⟨c', hc'⟩ s] at h
    rw [hr, hr'] at h ⊢
    exact hover _ _ s h
  have hC0 : ∀ t, C 0 t 0 = BoxFamily.curve (planar k hk)
      ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 t 0 := fun t => by
    rw [hC, hF]
    rfl
  have hC2 : ∀ t, C 0 t 2 = BoxFamily.curve (planar k hk)
      ([] : List (Fin (2 * k + 1 - 1) × Bool)) (fun _ : ℝ => Γ) 0 t 2 := fun t => by
    rw [hC, hF, model_apply_two]
    rfl
  have hC1 : ∀ t, C 0 t 1 = ρ ((k + 1) * t / π) * sin (π * ((k + 1) * t / π)) := fun t => by
    rw [hC]
    rfl
  obtain ⟨L, hL, hL'⟩ := Knot.Link.exists_isotopic_update_coord C 1
    (f := fun t => BoxFamily.curve (planar k hk) ([] : List (Fin (2 * k + 1 - 1) × Bool))
      (fun _ : ℝ => Γ) 0 t 1)
    (contDiff_euclidean.1 (BoxFamily.contDiff_curve_apply hbox hΓ 0) 1)
    (fun t => by
      simp only
      rw [BoxFamily.periodic_curve _ _ _ _ t])
    (fun s t hj hne => by
      have h0 := hj 0 (by decide)
      have h2 := hj 2 (by decide)
      rw [hC0, hC0, hF, hF] at h0
      rw [hC2, hC2, hF, hF, model_apply_two, model_apply_two] at h2
      simp only
      rw [hC1, hC1, hF, hF]
      refine depth_sep hk hΓ hodd' hover' hinj hρ h0 h2 ?_
      rintro ⟨m, hm⟩
      refine hne ⟨m, ?_⟩
      field_simp at hm
      linear_combination hm)
    (fun t hj => by
      exfalso
      refine not_deriv_curve_eq_zero hk hΓ t ?_ ?_
      · rw [← hj 0 (by decide)]
        congr 1
        exact funext fun τ => (hC0 τ).symm
      · rw [← hj 2 (by decide)]
        congr 1
        exact funext fun τ => (hC2 τ).symm)
  refine ⟨L, hL, fun t => ?_⟩
  rw [hL' t]
  ext j
  fin_cases j
  · simp [hC0]
  · simp
  · simp [hC2]

/-- **The depth step.**  For a braid `Γ` in the box that carries a word, a knot that runs
through the curve with the first coordinate and the height of the model and the depth of the
round curve is isotopic to a knot that runs through the model. -/
theorem exists_isotopicB_model (hk : 1 ≤ k) {v : List (Fin (k + 1 - 1) × Bool)} {σ : ℝ → ℝ}
    (h : IsBoxContent v σ Γ)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : ∀ t, L 0 t = midCurve hk Γ ((k + 1) * t / π)) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' ∧ ∀ t, L' 0 t = model hk Γ ((k + 1) * t / π) := by
  obtain ⟨L', iso, hL'⟩ := exists_isotopicB_curve_of_depth hk h.isBraidFamily h.re_oddStrand
    h.im_oddStrand_lt h.injective (ρ := radius hk Γ) (fun u hu => by rw [radius, hu, add_zero])
    L hL
  exact ⟨L', iso, fun t => by rw [hL', curve_eq_model]⟩

end ShortCircuitClosure

end Braid
