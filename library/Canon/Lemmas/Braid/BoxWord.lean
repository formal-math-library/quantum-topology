import Canon.Lemmas.Braid.BoxFamily
import Canon.Lemmas.Vassiliev.CurveVal

/-!
# The knot with a braid word in the box depends only on the braid

Let a knot `K` meet the box of the braids on `n` strands exactly in the geometric braid of a word
`w`; nothing is assumed on `K` outside the box. For a word `w'` with the permutation of `w`, the
curve `Braid.BoxFamily.wordCurve K w w'` that follows `K` outside the box and runs through the
geometric braid of `w'` in the box is an embedded closed curve, and an isotopy invariant takes
the same value on the curves of two words of the same braid. The isotopy of braids between the
two words is first made flat, so that it stays inside the box and away from the rest of the knot.

## Main results

* `Braid.BoxFamily.wordCurve_self`: the curve of the word `w` is the knot `K`.
* `Braid.BoxFamily.isEmbCurve_wordCurve`: the curve of a word with the permutation of `w` is
  embedded; `Braid.BoxFamily.wordCurve_of_notMem`, `Braid.BoxFamily.wordCurve_mem_geometricBraid`:
  it follows the knot outside the box and the braid of the word inside.
* `Braid.BoxFamily.curveVal_wordCurve_eq_of_mk_eq`: words of the same braid give the same value
  of every isotopy invariant.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Braid

namespace BoxFamily

open Traversal BoxTraversal Vassiliev

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The curve with the braid of `w` in the place of the braid of `w` is the knot. -/
theorem wordCurve_self (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (w : List (Fin (n - 1) × Bool)) : wordCurve K w w = K 0 := by
  funext t
  have h : ∀ k : Fin n,
      strandShift K w (fun (_ : ℝ) k s => strand w k (w.length * s)) 0 k t = 0 := by
    intro k
    by_cases hk : K 0 t = point w k (1 - K 0 t 2)
    · rw [strandShift_of_eq _ _ hk]
      ext i
      fin_cases i <;> simp [shift]
    · exact strandShift_of_ne _ _ hk
  rw [wordCurve, curve, Finset.sum_eq_zero fun k _ => h k, add_zero]

/-- The plane squeezed towards the real axis by the factor `c`. -/
def squeeze (c : ℝ) (z : ℂ) : ℂ := ⟨z.re, c * z.im⟩

theorem squeeze_one (z : ℂ) : squeeze 1 z = z := by
  apply Complex.ext
  · rfl
  · show 1 * z.im = z.im
    rw [one_mul]

theorem squeeze_natCast (c : ℝ) (m : ℕ) : squeeze c (m : ℂ) = (m : ℂ) := by
  apply Complex.ext
  · rfl
  · show c * ((m : ℂ)).im = ((m : ℂ)).im
    rw [Complex.natCast_im, mul_zero]

theorem squeeze_injective {c : ℝ} (hc : c ≠ 0) : Function.Injective (squeeze c) := by
  intro z z' h
  have h1 : (squeeze c z).re = (squeeze c z').re := congrArg Complex.re h
  have h2 : (squeeze c z).im = (squeeze c z').im := congrArg Complex.im h
  exact Complex.ext h1 (mul_left_cancel₀ hc h2)

/-- A family of squeezed points is smooth when the points and the factors are. -/
theorem contDiff_squeeze {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    {f : E → ℂ} (hc : ContDiff ℝ ∞ c) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x => squeeze (c x) (f x) :=
  Complex.equivRealProdCLM.symm.contDiff.comp
    ((Complex.reCLM.contDiff.comp hf).prodMk (hc.mul (Complex.imCLM.contDiff.comp hf)))

/-- The geometric braid of a word with the permutation of `w`, squeezed towards the plane of the
picture by factors between `0` and `1`, can be put in the place of the braid of `w`. -/
theorem isBraidFamily_squeeze {w' : List (Fin (n - 1) × Bool)}
    (hperm : strandPerm w' = strandPerm w) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c)
    (hc1 : ∀ τ, |c τ| ≤ 1) :
    IsBraidFamily w univ fun τ k s => squeeze (c τ) (strand w' k (w'.length * s)) where
  smooth k := contDiff_squeeze (hc.comp contDiff_fst)
    ((contDiff_strand w' k).comp (contDiff_const.mul contDiff_snd))
  top τ k s hs := by
    rw [strand_of_nonpos w' k (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs),
      strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs),
      squeeze_natCast]
  bot τ k s hs := by
    rw [strand_of_length_le w' k (le_mul_of_one_le_right (Nat.cast_nonneg _) hs),
      strand_of_length_le w k (le_mul_of_one_le_right (Nat.cast_nonneg _) hs),
      squeeze_natCast, hperm]
  re_mem τ _ k s := strand_re_mem w' k _
  abs_im_le τ _ k s := by
    show |c τ * (strand w' k (w'.length * s)).im| ≤ 1
    rw [abs_mul]
    have h1 := strand_abs_im_le w' k (w'.length * s)
    have h2 := hc1 τ
    nlinarith [abs_nonneg (c τ), abs_nonneg (strand w' k (w'.length * s)).im]

/-- The geometric braid of a word with the permutation of `w` can be put in the place of the braid
of `w`. -/
theorem isBraidFamily_word {w' : List (Fin (n - 1) × Bool)}
    (hperm : strandPerm w' = strandPerm w) :
    IsBraidFamily w univ fun (_ : ℝ) k s => strand w' k (w'.length * s) where
  smooth k := (contDiff_strand w' k).comp (contDiff_const.mul contDiff_snd)
  top τ k s hs := by
    rw [strand_of_nonpos w' k (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs),
      strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs)]
  bot τ k s hs := by
    rw [strand_of_length_le w' k (le_mul_of_one_le_right (Nat.cast_nonneg _) hs),
      strand_of_length_le w k (le_mul_of_one_le_right (Nat.cast_nonneg _) hs), hperm]
  re_mem τ _ k s := strand_re_mem w' k _
  abs_im_le τ _ k s := (strand_abs_im_le w' k _).trans (by norm_num)

/-- The curve with the geometric braid of a word with the permutation of `w` in the place of the
braid of `w` is an embedded closed curve. -/
theorem isEmbCurve_wordCurve (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    {w' : List (Fin (n - 1) × Bool)} (hperm : strandPerm w' = strandPerm w) :
    IsEmbCurve (wordCurve K w w') :=
  isEmbCurve_curve hbox (isBraidFamily_word hperm) (mem_univ _) fun _ => strand_injective w' _

/-- Where the knot is outside the box, the curve of a word is at the same point. -/
theorem wordCurve_of_notMem {w' : List (Fin (n - 1) × Bool)}
    (hperm : strandPerm w' = strandPerm w) {t : ℝ} (h : K 0 t ∉ braidBox n) :
    wordCurve K w w' t = K 0 t :=
  curve_of_notMem (isBraidFamily_word hperm) 0 h

/-- Where the knot is in the box, the curve of a word is on the geometric braid of the word. -/
theorem wordCurve_mem_geometricBraid (hbox : K.carrier ∩ braidBox n = geometricBraid w)
    (w' : List (Fin (n - 1) × Bool)) {t : ℝ} (h : K 0 t ∈ braidBox n) :
    wordCurve K w w' t ∈ geometricBraid w' := by
  obtain ⟨k, s, h0, h1, -, hc⟩ :=
    curve_of_mem hbox (fun (_ : ℝ) k s => strand w' k (w'.length * s)) 0 h
  exact ⟨k, s, h0, h1, hc⟩

/-- **Isotopy along a braid family.** An isotopy invariant takes the same value on the curves at
the two ends of a family of braids with disjoint strands that is put in the place of the braid
of `w`. -/
theorem curveVal_curve_zero_eq_one {A : Type*} [Zero A]
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L')
    (hbox : K.carrier ∩ braidBox n = geometricBraid w) {Γ : ℝ → Fin n → ℝ → ℂ}
    (hΓ : IsBraidFamily w univ Γ) (hinj : ∀ τ s, Function.Injective fun k => Γ τ k s) :
    curveVal v (curve K w Γ 0) = curveVal v (curve K w Γ 1) :=
  isIsotopyInvariant_curveVal hv (fun τ => curve K w Γ τ) (contDiff_curve hbox hΓ)
    fun τ _ => isEmbCurve_curve hbox hΓ (mem_univ τ) (hinj τ)

/-- An isotopy invariant takes the same value on the curve of a word and on the curve of its
braid squeezed towards the plane of the picture. -/
theorem curveVal_wordCurve_eq_squeeze {A : Type*} [Zero A]
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L')
    (hbox : K.carrier ∩ braidBox n = geometricBraid w) {w' : List (Fin (n - 1) × Bool)}
    (hperm : strandPerm w' = strandPerm w) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    curveVal v (wordCurve K w w') =
      curveVal v (curve K w (fun (_ : ℝ) k s => squeeze c (strand w' k (w'.length * s))) 0) := by
  set φ : ℝ → ℝ := fun τ => 1 - (1 - c) * Real.smoothTransition τ with hφ
  have hφs : ContDiff ℝ ∞ φ :=
    contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)
  have hφ0 : φ 0 = 1 := by simp [hφ, Real.smoothTransition.zero]
  have hφ1 : φ 1 = c := by simp [hφ, Real.smoothTransition.one]
  have hφpos : ∀ τ, 0 < φ τ := by
    intro τ
    have h1 := Real.smoothTransition.le_one τ
    have h2 := Real.smoothTransition.nonneg τ
    show 0 < 1 - (1 - c) * Real.smoothTransition τ
    nlinarith
  have hφle : ∀ τ, |φ τ| ≤ 1 := by
    intro τ
    have h2 := Real.smoothTransition.nonneg τ
    rw [abs_of_pos (hφpos τ)]
    show 1 - (1 - c) * Real.smoothTransition τ ≤ 1
    nlinarith
  have hΓ := isBraidFamily_squeeze (w := w) hperm hφs hφle
  have h := curveVal_curve_zero_eq_one hv hbox hΓ
    (fun τ s => (squeeze_injective (hφpos τ).ne').comp (strand_injective w' _))
  have e0 : wordCurve K w w' =
      curve K w (fun (τ : ℝ) k s => squeeze (φ τ) (strand w' k (w'.length * s))) 0 :=
    curve_congr fun k s => by rw [hφ0, squeeze_one]
  have e1 : curve K w (fun (τ : ℝ) k s => squeeze (φ τ) (strand w' k (w'.length * s))) 1 =
      curve K w (fun (_ : ℝ) k s => squeeze c (strand w' k (w'.length * s))) 0 :=
    curve_congr fun k s => by rw [hφ1]
  rw [e0, h, e1]

/-- The second coordinates of the strands of a jointly continuous family of braids are bounded
over the unit square of the parameter and the depth. -/
theorem exists_abs_im_le {Γ : ℝ → Fin n → ℝ → ℂ}
    (hΓ : ∀ k, Continuous fun p : ℝ × ℝ => Γ p.1 k p.2) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n), ∀ s ∈ Icc (0 : ℝ) 1,
      |(Γ v k s).im| ≤ M := by
  have hk : ∀ k : Fin n, ∃ C : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      ‖(Γ p.1 k p.2).im‖ ≤ C := fun k =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (Complex.continuous_im.comp (hΓ k)).continuousOn
  choose C hC using hk
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun v hv k s hs => ?_⟩
  have h1 := hC k (v, s) ⟨hv, hs⟩
  rw [Real.norm_eq_abs] at h1
  exact h1.trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))

/-- **Words of the same braid give the same value.** Let the knot `K` meet the box of the braids
on `n` strands exactly in the geometric braid of `w`. If two words `w'` and `w''`, with the
permutation of `w`, represent the same braid, then every isotopy invariant takes the same value
on the curves with the braids of `w'` and of `w''` in the box. -/
theorem curveVal_wordCurve_eq_of_mk_eq {A : Type*} [Zero A]
    {v : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 → A}
    (hv : ∀ L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L' → v L = v L')
    (hbox : K.carrier ∩ braidBox n = geometricBraid w) {w' w'' : List (Fin (n - 1) × Bool)}
    (hperm : strandPerm w' = strandPerm w)
    (h : BraidGroup.mk n (FreeGroup.mk w') = BraidGroup.mk n (FreeGroup.mk w'')) :
    curveVal v (wordCurve K w w') = curveVal v (wordCurve K w w'') := by
  have hperm' : strandPerm w'' = strandPerm w := by
    rw [← hperm, strandPerm_eq_toPerm_inv, strandPerm_eq_toPerm_inv, h]
  obtain ⟨Γ, hΓ, h0, h1, htop, hbot, hinj, hre⟩ := exists_smooth_isotopy_geometricBraid_of_mk_eq h
  obtain ⟨M, hM0, hM⟩ := exists_abs_im_le fun k => (hΓ k).continuous
  set c : ℝ := 1 / (M + 1) with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by linarith)]
    linarith
  have hφ : ∀ τ : ℝ, Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 := fun τ =>
    ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
  have hfam : IsBraidFamily w univ
      fun (τ : ℝ) k s => squeeze c (Γ (Real.smoothTransition τ) k s) := by
    refine ⟨fun k => ?_, fun τ k s hs => ?_, fun τ k s hs => ?_, fun τ _ k s => ?_,
      fun τ _ k s => ?_⟩
    · have e : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
        (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
      exact contDiff_squeeze contDiff_const ((hΓ k).comp e)
    · rw [htop _ (hφ τ).1 (hφ τ).2 k s hs, squeeze_natCast,
        strand_of_nonpos w k (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hs)]
    · rw [hbot _ (hφ τ).1 (hφ τ).2 k s hs, h0, mul_one, strand_length, squeeze_natCast,
        strand_of_length_le w k (le_mul_of_one_le_right (Nat.cast_nonneg _) hs), hperm]
    · exact hre _ (hφ τ).1 (hφ τ).2 k s
    · show |c * (Γ (Real.smoothTransition τ) k s).im| ≤ 1
      rcases le_or_gt s 0 with hs | hs
      · rw [htop _ (hφ τ).1 (hφ τ).2 k s hs, Complex.natCast_im, mul_zero, abs_zero]
        exact zero_le_one
      · rcases le_or_gt 1 s with hs' | hs'
        · rw [hbot _ (hφ τ).1 (hφ τ).2 k s hs', h0, mul_one, strand_length, Complex.natCast_im,
            mul_zero, abs_zero]
          exact zero_le_one
        · have hb := hM _ (hφ τ) k s ⟨hs.le, hs'.le⟩
          rw [abs_mul, abs_of_pos hc0, hc, div_mul_eq_mul_div, one_mul,
            div_le_one (by linarith)]
          linarith
  have hmid := curveVal_curve_zero_eq_one hv hbox hfam
    (fun τ s => (squeeze_injective hc0.ne').comp (hinj _ (hφ τ).1 (hφ τ).2 s))
  have e0 : curve K w (fun (τ : ℝ) k s => squeeze c (Γ (Real.smoothTransition τ) k s)) 0 =
      curve K w (fun (_ : ℝ) k s => squeeze c (strand w' k (w'.length * s))) 0 :=
    curve_congr fun k s => by rw [Real.smoothTransition.zero, h0]
  have e1 : curve K w (fun (τ : ℝ) k s => squeeze c (Γ (Real.smoothTransition τ) k s)) 1 =
      curve K w (fun (_ : ℝ) k s => squeeze c (strand w'' k (w''.length * s))) 0 :=
    curve_congr fun k s => by rw [Real.smoothTransition.one, h1]
  rw [curveVal_wordCurve_eq_squeeze hv hbox hperm hc0 hc1,
    curveVal_wordCurve_eq_squeeze hv hbox hperm' hc0 hc1, ← e0, ← e1]
  exact hmid

end BoxFamily

end Braid
