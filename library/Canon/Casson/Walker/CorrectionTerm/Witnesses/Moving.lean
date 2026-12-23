/-
Walker's correction term for a first set that moves.
-/
import Canon.Lemmas.Walker.LensSpace.CorrectionTerm
import Canon.Lemmas.Walker.LensSpace.Plane
import Canon.Lemmas.Walker.LensSpace.Turn

/-!
# The correction term records the movement of the first set

In the hermitian plane of normal vectors at the trivial character of a torus, the Lagrangian lines
are the real ones.  Let the first set turn, so that its line makes `k` half turns against the one of
the second set.  It comes back to its place, but the correction term of the trivial character is
`k`.

## Main results

* `Moving.normalVectors_plane`: the line of the set `plane c φ`.
* `Moving.isCorrectionTerm_turn_iff`: the correction term after `k` half turns is `k`.
-/

open Matrix Set unitInterval
open scoped ComplexConjugate Real

noncomputable section

namespace ComparisonTheorems.Walker.Moving

open Torus

variable {F : Type*} [Group F] (c : FreeGroupBasis (Fin (2 * 1)) F)

/-- The normal vectors of the surface at the trivial representation form a real line. -/
theorem normalVectors_plane {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    normalVectors (plane c x y) 1 = {z | IsCrossed 1 z ∧ y * z (c 0) = x * z (c 1)} :=
  Set.ext fun _ => exists_curve_iff c hxy

/-- The unitary frame at the trivial character in which the line of the crossed homomorphisms that
vanish at the second generator is the graph of `1`. -/
def frame : Fin 1 ⊕ Fin 1 → F → ℂ :=
  Sum.elim (fun _ => crossed c 1 (1 / √2) (Complex.I / √2))
    (fun _ => crossed c 1 (1 / √2) (-Complex.I / √2))

/-- The square of `√2` is `2`. -/
theorem sqrt_two_sq : (√2 : ℂ) ^ 2 = 2 := by
  have : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  exact_mod_cast this

/-- The number `√2` is not zero. -/
theorem sqrt_two_ne_zero : (√2 : ℂ) ≠ 0 := by
  intro h
  have := sqrt_two_sq
  rw [h] at this
  norm_num at this

/-- The frame is unitary. -/
theorem isUnitaryFrame_frame :
    IsUnitaryFrame (fun _ : Fin 1 => c 0) (fun _ => c 1) 1 (frame c) := by
  refine ⟨fun k => by rcases k with k | k <;> exact crossed_mul c _ _ _, ?_⟩
  have h2 := sqrt_two_ne_zero
  ext (k | k) (l | l) <;> obtain rfl := Subsingleton.elim k l
  all_goals
    simp only [of_apply, frame, Sum.elim_inl, Sum.elim_inr,
      hermitianForm_eq c (crossed_mul c _ _ _) (crossed_mul c _ _ _),
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      one_apply_eq, Matrix.zero_apply, Matrix.neg_apply, Torus.crossed_zero, Torus.crossed_one,
      map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, _root_.map_one,
      MonoidHom.one_apply, Circle.coe_one]
    field_simp
  · linear_combination (-4) * Complex.I_sq - 2 * sqrt_two_sq
  · ring
  · ring
  · linear_combination 4 * Complex.I_sq + 2 * sqrt_two_sq

/-- The line of the surface with the angle `φ` is the graph of `exp (2 i φ)`. -/
theorem isGraph_plane (φ : ℝ) : IsGraph (frame c) (unitaryOne (Circle.exp (2 * φ)))
    (normalVectors (plane c (Real.cos φ) (Real.sin φ)) 1) := by
  have h2 := sqrt_two_ne_zero
  have hE : (Circle.exp φ : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have hE' : (Circle.exp (2 * φ) : ℂ) = (Circle.exp φ : ℂ) ^ 2 := by
    rw [two_mul, Circle.exp_add, Circle.coe_mul, pow_two]
  have hcos : (Circle.exp φ : ℂ) = Real.cos φ + Real.sin φ * Complex.I := by
    rw [Circle.coe_exp, Complex.exp_mul_I]
    push_cast
    rfl
  have hone : (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  rw [normalVectors_plane c (Real.cos_sq_add_sin_sq φ)]
  ext z
  simp only [mem_ofPred_eq, mem_range, Fin.sum_univ_one, unitaryOne, mulVec_diagonal, hE']
  generalize (Real.cos φ : ℂ) = x at *
  generalize (Real.sin φ : ℂ) = y at *
  generalize (Circle.exp φ : ℂ) = E at *
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨fun _ => (x * z (c 0) + y * z (c 1)) * (x - y * Complex.I) / √2,
      crossed_ext c (isCrossed_add (crossed_mul c _ _ _) (crossed_mul c _ _ _) _ _) hz
        (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
    all_goals
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frame, Sum.elim_inl, Sum.elim_inr,
        Torus.crossed_zero, Torus.crossed_one, hcos]
      field_simp
    · have e : (x - y * Complex.I) * (1 + (x + y * Complex.I) ^ 2) = 2 * x := by
        linear_combination (x + y * Complex.I) * hone - (x + y * Complex.I) * y ^ 2 * Complex.I_sq
      linear_combination (x * z (c 0) + y * z (c 1)) * e - z (c 0) * sqrt_two_sq - 2 * y * h +
        2 * z (c 0) * hone
    · have e : Complex.I * (x - y * Complex.I) * (1 - (x + y * Complex.I) ^ 2) = 2 * y := by
        linear_combination (-Complex.I * (x + y * Complex.I)) * hone +
          (Complex.I * (x + y * Complex.I) * y ^ 2 - 2 * y) * Complex.I_sq
      linear_combination (x * z (c 0) + y * z (c 1)) * e - z (c 1) * sqrt_two_sq + 2 * x * h +
        2 * z (c 1) * hone
  · rintro ⟨w, rfl⟩
    refine ⟨isCrossed_add (crossed_mul c _ _ _) (crossed_mul c _ _ _) _ _, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, frame, Sum.elim_inl, Sum.elim_inr,
      Torus.crossed_zero, Torus.crossed_one, hcos]
    field_simp
    linear_combination w 0 * Complex.I * (x + y * Complex.I) * hone + w 0 * (y +
      (x + y * Complex.I) ^ 2 * y - Complex.I * (x + y * Complex.I) * y ^ 2) * Complex.I_sq

/-- **The correction term after `k` half turns.**  The line of the second set has the angle `0`, and
that of the first one turns from the angle `π / 2` to the angle `π / 2 + k π`. -/
theorem isCorrectionTerm_turn (k : ℤ) :
    IsCorrectionTerm c
      (fun s => plane c (Real.cos (π / 2 + k * π * s)) (Real.sin (π / 2 + k * π * s)))
      (plane c (Real.cos 0) (Real.sin 0)) 1 k := by
  have h1 : character (0 : Additive F →+ ℝ) = 1 := by
    ext γ
    simp [LensSpace.character_apply]
  have hχ : ∀ s t : I, character ((s : ℝ) • (0 : Additive F →+ ℝ) - (t : ℝ) • 0) = 1 := by
    intro s t
    rw [smul_zero, smul_zero, sub_zero, h1]
  have hone : abelianRep (1 : F →* Circle) = 1 := by
    ext γ
    simp [abelianRep]
  have hsq : ∀ m : ℤ, unitaryOne (Circle.exp (2 * (π / 2 + m * π))) ^ 2 = 1 := by
    intro m
    refine unitaryOne_sq _ ?_
    rw [pow_two, ← Circle.exp_add]
    exact Circle.exp_eq_one.2 ⟨2 * m + 1, by push_cast; ring⟩
  simp only [IsCorrectionTerm, LensSpace.evenTerms_eq, LensSpace.oddTerms_eq]
  refine ⟨0, 0, 2 * k, fun s => ?_, h1, fun s => ?_, h1, ?_, ?_⟩
  · rw [smul_zero, h1, hone]
    exact one_mem_plane c _ _
  · rw [smul_zero, h1, hone]
    exact one_mem_plane c _ _
  · refine ⟨.const _ (frame c),
      ⟨fun s => unitaryOne (Circle.exp (2 * (π / 2 + k * π * s))),
        continuous_unitaryOne.comp (by fun_prop)⟩,
      ⟨fun s => unitaryOne (Circle.exp (2 * (π / 2 + k * π * (1 - s)))),
        continuous_unitaryOne.comp (by fun_prop)⟩,
      ⟨fun s => k * (2 * s - 1), by fun_prop⟩, fun s t => ?_, fun t => ?_, fun s => ?_,
      ⟨?_, ?_, ?_, ?_⟩, fun s => ?_, ?_⟩
    · simp only [hχ]
      exact isUnitaryFrame_frame c
    · have h := isGraph_plane c 0
      rw [mul_zero, Circle.exp_zero, unitaryOne_one] at h
      simp only [hχ]
      exact ⟨h, h⟩
    · simp only [hχ]
      exact ⟨isGraph_plane c _, isGraph_plane c _⟩
    · simpa using hsq 0
    · simpa using hsq k
    · simpa using hsq k
    · simpa using hsq 0
    · simp only [ContinuousMap.coe_mk, unitaryOne_det, ← Circle.coe_mul, ← Circle.exp_add]
      congr 2
      ring
    · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero]
      push_cast
      ring
  · simp [intersectionForm]

/-- **The correction term after `k` half turns is `k`** and no other number, for every frame. -/
theorem isCorrectionTerm_turn_iff {k : ℤ} {r : ℝ} : IsCorrectionTerm c
    (fun s => plane c (Real.cos (π / 2 + k * π * s)) (Real.sin (π / 2 + k * π * s)))
    (plane c (Real.cos 0) (Real.sin 0)) 1 r ↔ r = k := by
  refine ⟨?_, fun h => h ▸ isCorrectionTerm_turn c k⟩
  rintro ⟨v₁, v₂, N, h₁, -, h₂, -, ⟨e, U₀, U₁, θ, he, hQ₂, hQ₁, ⟨i₁, i₂, i₃, i₄⟩, hθ, hN⟩, rfl⟩
  obtain rfl := eq_zero_of_forall_mem_plane c (e := character) (fun _ _ => rfl) h₁
  obtain rfl := eq_zero_of_forall_mem_plane c (e := character) (fun _ _ => rfl) h₂
  have hχ : ∀ s t : I, character ((s : ℝ) • (0 : Additive F →+ ℝ) - (t : ℝ) • 0) = 1 := by
    intro s t
    ext γ
    simp [character]
  simp only [hχ] at he hQ₂ hQ₁
  have hform : ∀ (p : I × I) k l, Complex.I * (e p k (c 0) * conj (e p l (c 1)) -
      e p k (c 1) * conj (e p l (c 0))) = fromBlocks 1 0 0 (-1) k l := by
    intro p k l
    change Complex.I * (e p k (Casson.IsCassonOrientation.evenTerms c 0) *
      conj (e p l (Casson.IsCassonOrientation.oddTerms c 0)) -
        e p k (Casson.IsCassonOrientation.oddTerms c 0) *
          conj (e p l (Casson.IsCassonOrientation.evenTerms c 0))) = _
    have hk := (he p.1 p.2).1 k
    have hl := (he p.1 p.2).1 l
    rw [← congrFun (congrFun (he p.1 p.2).2 k) l]
    simp [hermitianForm, cupForm, cup, SU2Rep.commutatorProd, isCrossed_one hk, isCrossed_one hl,
      isCrossed_inv hk, isCrossed_inv hl, hk _ _, hl _ _]
    ring
  have hline : ∀ {p : I × I} {U : unitaryGroup (Fin 1) ℂ} {φ : ℝ},
      IsGraph (e p) U (normalVectors (plane c (Real.cos φ) (Real.sin φ)) 1) →
      Real.sin φ * (e p (.inl 0) (c 0) + U.1 0 0 * e p (.inr 0) (c 0)) =
        Real.cos φ * (e p (.inl 0) (c 1) + U.1 0 0 * e p (.inr 0) (c 1)) := by
    intro p U φ hU
    have h1 : e p (.inl 0) + U.1 0 0 • e p (.inr 0) ∈
        normalVectors (plane c (Real.cos φ) (Real.sin φ)) 1 := by
      rw [hU]
      exact ⟨1, by simp [mulVec, dotProduct]⟩
    exact ((exists_curve_iff c (Real.cos_sq_add_sin_sq φ)).1 h1).2
  have hsq : ∀ {U : unitaryGroup (Fin 1) ℂ}, U ^ 2 = 1 → U.1 0 0 ^ 2 = 1 := by
    intro U hU
    have h1 := congrArg (fun V : unitaryGroup (Fin 1) ℂ => V.1 0 0) hU
    simpa [pow_two, Matrix.mul_apply] using h1
  have hc : ∀ k i, Continuous fun p => e p k (c i) := fun k i =>
    (continuous_apply (c i)).comp ((continuous_apply k).comp e.continuous)
  have key := Turn.sub_eq_of_angles (hc (.inl 0) 0) (hc (.inl 0) 1) (hc (.inr 0) 0) (hc (.inr 0) 1)
    (fun p => (hform p _ _).trans (by simp)) (fun p => (hform p _ _).trans (by simp))
    (fun p => (hform p _ _).trans (by simp))
    (fun t => by simpa using (hline (hQ₂ t).1).symm)
    (fun t => by simpa using (hline (hQ₂ t).2).symm)
    (φ₀ := fun s => π / 2 + k * π * s) (φ₁ := fun s => π / 2 + k * π * (1 - s)) (θ := θ)
    (by fun_prop) (by fun_prop) θ.continuous (u₀ := fun s => (U₀ s).1 0 0)
    (u₁ := fun s => (U₁ s).1 0 0) (fun s => hline (hQ₁ s).1) (fun s => hline (hQ₁ s).2)
    (fun s => by simpa only [det_fin_one] using hθ s) (fun s hs => by
      have h3 : Real.cos (π / 2 + k * π) = 0 :=
        Real.cos_eq_zero_iff.2 ⟨k, by ring⟩
      rcases hs with rfl | rfl <;> refine ⟨⟨hsq ?_, hsq ?_⟩, ?_, ?_⟩ <;>
        simp [h3, i₁, i₂, i₃, i₄])
  simp only [Icc.coe_one, Icc.coe_zero] at key
  have h5 : (N : ℝ) = 2 * k :=
    mul_left_cancel₀ Real.pi_ne_zero (by rw [hN, key]; ring)
  simp [h5, intersectionForm]

end ComparisonTheorems.Walker.Moving
