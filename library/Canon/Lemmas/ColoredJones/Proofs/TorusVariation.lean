/-
The derivative of the volume of a representation on a chain which bounds a torus.
-/
import Canon.Lemmas.ColoredJones.Witnesses.IdealChainVolume
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# The variation of the volume on a chain which bounds a torus

Let a chain of a group bound a torus, up to left translation, and let a path of representations in
`SL(2, ℂ)` fix the point at infinity on the fundamental group of the torus.  The volume of the chain
varies as the eigenvalues of the two generators prescribe.  The derivative of the volume of an ideal
simplex is a sum over its faces, so only the boundary of the chain contributes.

## Main definition and result

* `ColoredJones.BoundsTorus`: chains which bound a torus.
* `ColoredJones.BoundsTorus.hasDerivAt_chainVolume`: the variation of the volume.
-/

noncomputable section

open Filter Hyperbolic Published2 Published2.KleinModel
open scoped MatrixGroups OnePoint Topology

namespace ColoredJones

/-- `log ‖f‖` and the derivative of the argument of `f`. -/
private def polar (f : ℝ → ℂ) (t : ℝ) : ℝ × ℝ := (Real.log ‖f t‖, (logDeriv f t).im)

/-- The alternating form on these pairs. -/
private def wedge (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - y.1 * x.2

section Polar

variable {f g : ℝ → ℂ} {t : ℝ}

/-- The pair depends on the germ of the function. -/
private theorem polar_congr (h : f =ᶠ[𝓝 t] g) : polar f t = polar g t := by
  rw [polar, polar, logDeriv_apply, logDeriv_apply, h.deriv_eq, h.self_of_nhds]

/-- Constant factors of norm one do not change the pair. -/
private theorem polar_const_mul {c : ℂ} (hc : ‖c‖ = 1) (f : ℝ → ℂ) :
    polar (fun s => c * f s) t = polar f t := by
  rw [polar, polar, logDeriv_const_mul _ _ fun e => by simp [e] at hc, norm_mul, hc, one_mul]

variable (hf' : DifferentiableAt ℝ f t) (hg' : DifferentiableAt ℝ g t) (hf : f t ≠ 0) (hg : g t ≠ 0)

include hf' hg' hf hg

/-- The pair of a product is the sum of the pairs. -/
private theorem polar_mul : polar (fun s => f s * g s) t = polar f t + polar g t :=
  Prod.ext ((congrArg Real.log (norm_mul _ _)).trans (Real.log_mul (norm_ne_zero_iff.2 hf)
    (norm_ne_zero_iff.2 hg))) (congrArg Complex.im (logDeriv_mul t hf hg hf' hg'))

/-- The pair of a quotient is the difference of the pairs. -/
private theorem polar_div : polar (fun s => f s / g s) t = polar f t - polar g t :=
  Prod.ext ((congrArg Real.log (norm_div _ _)).trans (Real.log_div (norm_ne_zero_iff.2 hf)
    (norm_ne_zero_iff.2 hg))) (congrArg Complex.im (logDeriv_div t hf hg hf' hg'))

end Polar

/-- The derivative of the Bloch–Wigner function along a path. -/
private theorem hasDerivAt_blochWigner {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t)
    (h0 : f t ≠ 0) (h1 : f t ≠ 1) : HasDerivAt (fun s => Complex.blochWigner (f s))
      (wedge (polar f t) (polar (fun s => 1 - f s) t)) t := by
  refine ((RegulatorForm.Sanity.hasFDerivAt_blochWigner h0 h1).comp_hasDerivAt t
    hf.hasDerivAt).congr_deriv ?_
  rw [RegulatorForm.Sanity.regulatorForm_one_sub]
  simp [wedge, polar, logDeriv_apply]

section Faces

variable {G : Type*} [Group G] (ρ : ℝ → G →* SL(2, ℂ)) (t : ℝ) (P : Subgroup G)

/-- The determinant of two vertices. -/
private def side (g : G) : ℝ × ℝ := polar (fun s => (ρ s g).1 1 0) t

/-- The eigenvalue of an element which fixes `∞`. -/
private def scale (g : G) : ℝ × ℝ := polar (fun s => (ρ s g).1 0 0) t

open Classical in
/-- The contribution of a face to the derivative of the volume. -/
private def face (x : Fin 3 → G) : ℝ :=
  if (x 0)⁻¹ * x 1 ∈ P ∧ (x 0)⁻¹ * x 2 ∈ P then
    wedge (scale ρ t ((x 0)⁻¹ * x 2)) (scale ρ t ((x 0)⁻¹ * x 1))
  else wedge (side ρ t ((x 0)⁻¹ * x 1)) (side ρ t ((x 1)⁻¹ * x 2)) +
    wedge (side ρ t ((x 1)⁻¹ * x 2)) (side ρ t ((x 0)⁻¹ * x 2)) +
    wedge (side ρ t ((x 0)⁻¹ * x 2)) (side ρ t ((x 0)⁻¹ * x 1))

variable {ρ t P} (hd : ∀ g i j, DifferentiableAt ℝ (fun s => (ρ s g).1 i j) t)
  (hP : ∀ p ∈ P, ∀ᶠ s in 𝓝 t, (ρ s p).1 1 0 = 0) {p q g : G}

include hP

/-- Elements which fix `∞` have no side. -/
private theorem side_of_mem (hp : p ∈ P) : side ρ t p = 0 := by
  rw [side, polar_congr (hP p hp), polar, logDeriv_const]
  simp

/-- The eigenvalue of an element which fixes `∞` does not vanish. -/
private theorem scale_ne_zero (hp : p ∈ P) : (ρ t p).1 0 0 ≠ 0 := fun e => by
  have h := (ρ t p).det_coe
  rw [Matrix.det_fin_two, e, (hP p hp).self_of_nhds] at h
  simp at h

include hd

/-- The eigenvalues of elements which fix `∞` multiply. -/
private theorem scale_mul (hp : p ∈ P) (hq : q ∈ P) :
    scale ρ t (p * q) = scale ρ t p + scale ρ t q := by
  refine (polar_congr ((hP q hq).mono fun s h => ?_)).trans (polar_mul (hd p 0 0) (hd q 0 0)
    (scale_ne_zero hP hp) (scale_ne_zero hP hq))
  rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, h, mul_zero,
    add_zero]

/-- The eigenvalue of an inverse. -/
private theorem scale_inv (hp : p ∈ P) : scale ρ t p⁻¹ = -scale ρ t p := by
  have h := scale_mul hd hP (P.inv_mem hp) hp
  rw [inv_mul_cancel] at h
  refine eq_neg_of_add_eq_zero_left (h.symm.trans ?_)
  simp [scale, polar, logDeriv_apply]

/-- An element which fixes `∞` scales the sides at its vertex. -/
private theorem side_inv_mul (hp : p ∈ P) (hg : (ρ t g).1 1 0 ≠ 0) :
    side ρ t (p⁻¹ * g) = scale ρ t p + side ρ t g := by
  refine (polar_congr ((hP p hp).mono fun s h => ?_)).trans (polar_mul (hd p 0 0) (hd g 1 0)
    (scale_ne_zero hP hp) hg)
  rw [map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply]
  simp [h]

omit hd hP in
/-- The sides do not depend on the order of their ends. -/
private theorem side_inv : side ρ t g⁻¹ = side ρ t g := by
  refine Eq.trans (congrArg (polar · t) (funext fun s => ?_))
    (polar_const_mul (c := -1) (by simp) _)
  rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp

omit hd hP in
/-- A face whose vertices all agree at infinity. -/
private theorem face_of_mem {x y z : G} (h : x⁻¹ * y ∈ P ∧ x⁻¹ * z ∈ P) :
    face ρ t P ![x, y, z] = wedge (scale ρ t (x⁻¹ * z)) (scale ρ t (x⁻¹ * y)) :=
  if_pos h

omit hd hP in
/-- A face whose vertices do not all agree at infinity. -/
private theorem face_of_notMem {x y z : G} (h : ¬(x⁻¹ * y ∈ P ∧ x⁻¹ * z ∈ P)) :
    face ρ t P ![x, y, z] = wedge (side ρ t (x⁻¹ * y)) (side ρ t (y⁻¹ * z)) +
      wedge (side ρ t (y⁻¹ * z)) (side ρ t (x⁻¹ * z)) +
        wedge (side ρ t (x⁻¹ * z)) (side ρ t (x⁻¹ * y)) :=
  if_neg h

omit hd hP in
open Classical in
/-- The contribution of a face is invariant under left translation. -/
private theorem face_smul (x : G) (y : Fin 3 → G) :
    face ρ t P (fun i => x * y i) = face ρ t P y := by
  have e (i j : Fin 3) : (x * y i)⁻¹ * (x * y j) = (y i)⁻¹ * y j := by group
  simp only [face, e]

omit hd hP in
/-- Exchanging the last two vertices of a face changes the sign. -/
private theorem face_swap_right (x y z : G) : face ρ t P ![x, z, y] = -face ρ t P ![x, y, z] := by
  by_cases h : x⁻¹ * y ∈ P ∧ x⁻¹ * z ∈ P
  · rw [face_of_mem h, face_of_mem h.symm, wedge, wedge]
    ring
  · have h1 := side_inv (ρ := ρ) (t := t) (g := y⁻¹ * z)
    rw [mul_inv_rev, inv_inv] at h1
    rw [face_of_notMem h, face_of_notMem fun h' => h h'.symm, h1]
    simp only [wedge]
    ring

/-- Exchanging the first two vertices of a face changes the sign. -/
private theorem face_swap_left (x y z : G) : face ρ t P ![y, x, z] = -face ρ t P ![x, y, z] := by
  have h1 : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  have h2 : y⁻¹ * z = (x⁻¹ * y)⁻¹ * (x⁻¹ * z) := by group
  by_cases h : x⁻¹ * y ∈ P ∧ x⁻¹ * z ∈ P
  · rw [face_of_mem h, face_of_mem ⟨h1 ▸ P.inv_mem h.1, h2 ▸ P.mul_mem (P.inv_mem h.1) h.2⟩, h1, h2,
      scale_mul hd hP (P.inv_mem h.1) h.2, scale_inv hd hP h.1]
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ring
  · rw [face_of_notMem h, face_of_notMem fun h' => h ?_, h1, side_inv]
    · simp only [wedge]
      ring
    · rw [h1, h2, P.inv_mem_iff] at h'
      exact ⟨h'.1, (P.mul_mem_cancel_left (P.inv_mem h'.1)).1 h'.2⟩

/-- Faces of a simplex whose first two vertices agree at infinity. -/
private theorem face_mul {x y z : G} (hp : p ∈ P) (hy : (ρ t (x⁻¹ * y)).1 1 0 = 0 → x⁻¹ * y ∈ P)
    (hz : (ρ t (x⁻¹ * z)).1 1 0 = 0 → x⁻¹ * z ∈ P) :
    face ρ t P ![x * p, y, z] - face ρ t P ![x, y, z] + face ρ t P ![x, x * p, z] -
      face ρ t P ![x, x * p, y] = 0 := by
  have e (y : G) : (x * p)⁻¹ * y = p⁻¹ * (x⁻¹ * y) := by group
  have m (y : G) : p⁻¹ * (x⁻¹ * y) ∈ P ↔ x⁻¹ * y ∈ P := P.mul_mem_cancel_left (P.inv_mem hp)
  have hp' : x⁻¹ * (x * p) ∈ P := by simpa using hp
  have s := side_of_mem hP hp
  by_cases h1 : x⁻¹ * y ∈ P <;> by_cases h2 : x⁻¹ * z ∈ P
  · rw [face_of_mem ⟨e y ▸ (m y).2 h1, e z ▸ (m z).2 h2⟩, face_of_mem ⟨h1, h2⟩,
      face_of_mem ⟨hp', h2⟩, face_of_mem ⟨hp', h1⟩, e, e, inv_mul_cancel_left,
      scale_mul hd hP (P.inv_mem hp) h1, scale_mul hd hP (P.inv_mem hp) h2, scale_inv hd hP hp]
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    ring
  · have e1 : y⁻¹ * z = (x⁻¹ * y)⁻¹ * (x⁻¹ * z) := by group
    rw [face_of_notMem fun h => h2 ((m z).1 (e z ▸ h.2)), face_of_notMem fun h => h2 h.2,
      face_of_notMem fun h => h2 h.2, face_of_mem ⟨hp', h1⟩, e, e, inv_mul_cancel_left, e1, s,
      side_of_mem hP h1, side_of_mem hP ((m y).2 h1), side_inv_mul hd hP h1 (mt hz h2),
      side_inv_mul hd hP hp (mt hz h2)]
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring
  · have e1 : y⁻¹ * z = ((x⁻¹ * z)⁻¹ * (x⁻¹ * y))⁻¹ := by group
    rw [face_of_notMem fun h => h1 ((m y).1 (e y ▸ h.1)), face_of_notMem fun h => h1 h.1,
      face_of_mem ⟨hp', h2⟩, face_of_notMem fun h => h1 h.2, e, e, inv_mul_cancel_left, e1, s,
      side_inv, side_of_mem hP h2, side_of_mem hP ((m z).2 h2), side_inv_mul hd hP h2 (mt hy h1),
      side_inv_mul hd hP hp (mt hy h1)]
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring
  · rw [face_of_notMem fun h => h1 ((m y).1 (e y ▸ h.1)), face_of_notMem fun h => h1 h.1,
      face_of_notMem fun h => h2 h.2, face_of_notMem fun h => h1 h.2, e, e, inv_mul_cancel_left, s,
      side_inv_mul hd hP hp (mt hy h1), side_inv_mul hd hP hp (mt hz h2)]
    simp only [wedge, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
    ring

omit hd hP in
/-- The alternating sum over the faces of a simplex, written out. -/
private theorem sum_face (g : Fin 4 → G) :
    ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * face ρ t P (g ∘ i.succAbove) =
      face ρ t P ![g 1, g 2, g 3] - face ρ t P ![g 0, g 2, g 3] + face ρ t P ![g 0, g 1, g 3] -
        face ρ t P ![g 0, g 1, g 2] := by
  have h (x y : Fin 3 → G) (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y :=
    funext fun i => by fin_cases i <;> assumption
  rw [Fin.sum_univ_four, h (g ∘ (0 : Fin 4).succAbove) ![g 1, g 2, g 3] rfl rfl rfl,
    h (g ∘ (1 : Fin 4).succAbove) ![g 0, g 2, g 3] rfl rfl rfl,
    h (g ∘ (2 : Fin 4).succAbove) ![g 0, g 1, g 3] rfl rfl rfl,
    h (g ∘ (3 : Fin 4).succAbove) ![g 0, g 1, g 2] rfl rfl rfl]
  simp
  ring

/-- **Degenerate simplices** contribute nothing. -/
private theorem sum_face_eq_zero {g : Fin 4 → G}
    (hg : ∀ i j, (ρ t ((g i)⁻¹ * g j)).1 1 0 = 0 → (g i)⁻¹ * g j ∈ P) {i j : Fin 4} (hij : i < j)
    (h : (g i)⁻¹ * g j ∈ P) :
    ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * face ρ t P (g ∘ i.succAbove) = 0 := by
  have key (i j k l : Fin 4) (h : (g i)⁻¹ * g j ∈ P) := face_mul hd hP h (hg i k) (hg i l)
  have a (i j k : Fin 4) := face_swap_left hd hP (g i) (g j) (g k)
  have b (i j k : Fin 4) := face_swap_right (ρ := ρ) (t := t) (P := P) (g i) (g j) (g k)
  simp only [mul_inv_cancel_left] at key
  rw [sum_face]
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  · exact key 0 1 2 3 h
  · linarith [key 0 2 1 3 h, a 1 2 3, b 0 1 2]
  · linarith [key 0 3 1 2 h, a 1 3 2, b 1 2 3, b 0 2 3, b 0 1 3]
  · linarith [key 1 2 0 3 h, a 0 2 3, a 0 1 3, b 1 0 2, a 0 1 2]
  · linarith [key 1 3 0 2 h, a 0 3 2, b 0 2 3, a 0 1 2, b 1 2 3, b 1 0 3, a 0 1 3]
  · linarith [key 2 3 0 1 h, a 0 3 1, b 0 1 3, a 0 2 1, b 0 1 2, b 2 1 3, a 1 2 3, b 2 0 3, a 0 2 3]

/-- **The derivative of the volume of a simplex** is the sum over its faces. -/
private theorem hasDerivAt_simplex {g : Fin 4 → G}
    (hg : ∀ i j, (ρ t ((g i)⁻¹ * g j)).1 1 0 = 0 → (g i)⁻¹ * g j ∈ P) :
    HasDerivAt (fun s => Complex.blochWigner
      ((ρ s ((g 3)⁻¹ * g 0)).1 1 0 * (ρ s ((g 2)⁻¹ * g 1)).1 1 0 /
        ((ρ s ((g 3)⁻¹ * g 1)).1 1 0 * (ρ s ((g 2)⁻¹ * g 0)).1 1 0)))
      (∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * face ρ t P (g ∘ i.succAbove)) t := by
  obtain ⟨c, hc⟩ : ∃ c : Fin 4 → Fin 4 → ℝ → ℂ, ∀ i j s, (ρ s ((g i)⁻¹ * g j)).1 1 0 = c i j s :=
    ⟨_, fun _ _ _ => rfl⟩
  have h1 (i j : Fin 4) (s : ℝ) : c i j s = -c j i s := by
    rw [← hc, ← hc, map_mul, map_mul, map_inv, map_inv, inv_mul_apply, inv_mul_apply]
    ring
  have h2 (s : ℝ) : c 3 1 s * c 2 0 s - c 3 0 s * c 2 1 s = c 3 2 s * c 1 0 s := by
    simp only [← hc, map_mul, map_inv, inv_mul_apply]
    ring
  simp only [hc]
  by_cases h : ∃ i j, i < j ∧ (g i)⁻¹ * g j ∈ P
  · obtain ⟨i, j, hij, h⟩ := h
    rw [sum_face_eq_zero hd hP hg hij h]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ((hP _ h).mono fun s h3 => ?_)
    rw [hc] at h3
    have h4 : c 3 0 s * c 2 1 s = 0 ∨ c 3 1 s * c 2 0 s = 0 ∨
        c 3 0 s * c 2 1 s = c 3 1 s * c 2 0 s := by
      have h5 := h1 j i s
      rw [h3, neg_zero] at h5
      fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
      · exact .inr (.inr (sub_eq_zero.1 ((h2 s).trans (mul_eq_zero_of_right _ h5))).symm)
      · exact .inr (.inl (mul_eq_zero_of_right _ h5))
      · exact .inl (mul_eq_zero_of_left h5 _)
      · exact .inl (mul_eq_zero_of_right _ h5)
      · exact .inr (.inl (mul_eq_zero_of_left h5 _))
      · exact .inr (.inr (sub_eq_zero.1 ((h2 s).trans (mul_eq_zero_of_left h5 _))).symm)
    have h0 := FurtherTheory.QuadType.blochWigner_ofReal 0
    have h6 := FurtherTheory.QuadType.blochWigner_ofReal 1
    push_cast at h0 h6
    beta_reduce
    obtain h4 | h4 | h4 := h4
    · rwa [h4, zero_div]
    · rwa [h4, div_zero]
    · rw [h4]
      rcases eq_or_ne (c 3 1 s * c 2 0 s) 0 with h5 | h5
      · rwa [h5, div_zero]
      · rwa [div_self h5]
  · push Not at h
    have n (i j : Fin 4) (hij : i < j) : c i j t ≠ 0 ∧ c j i t ≠ 0 := by
      have h3 : c i j t ≠ 0 := fun e => h i j hij (hg i j ((hc i j t).trans e))
      exact ⟨h3, fun e => h3 ((h1 i j t).trans (neg_eq_zero.2 e))⟩
    have d (i j : Fin 4) : DifferentiableAt ℝ (c i j) t := funext (hc i j) ▸ hd _ 1 0
    have e (i j : Fin 4) : side ρ t ((g i)⁻¹ * g j) = polar (c i j) t :=
      congrArg (polar · t) (funext (hc i j))
    have e' (i j : Fin 4) : polar (c j i) t = polar (c i j) t := by
      rw [← e, ← e, ← side_inv, mul_inv_rev, inv_inv]
    have n30 := (n 0 3 (by decide)).2
    have n21 := (n 1 2 (by decide)).2
    have n31 := (n 1 3 (by decide)).2
    have n20 := (n 0 2 (by decide)).2
    have n32 := (n 2 3 (by decide)).2
    have n10 := (n 0 1 (by decide)).2
    have nD := mul_ne_zero n31 n20
    refine (hasDerivAt_blochWigner (((d 3 0).fun_mul (d 2 1)).fun_div ((d 3 1).fun_mul (d 2 0)) nD)
      (div_ne_zero (mul_ne_zero n30 n21) nD) fun h3 => ?_).congr_deriv ?_
    · rw [div_eq_one_iff_eq nD] at h3
      exact mul_ne_zero n32 n10 ((h2 t).symm.trans (sub_eq_zero.2 h3.symm))
    · have h3 : (fun s => 1 - c 3 0 s * c 2 1 s / (c 3 1 s * c 2 0 s)) =ᶠ[𝓝 t]
          fun s => c 3 2 s * c 1 0 s / (c 3 1 s * c 2 0 s) := by
        filter_upwards [((d 3 1).fun_mul (d 2 0)).continuousAt.eventually_ne nD] with s hs
        rw [← h2 s, sub_div, div_self hs]
      rw [polar_congr h3, polar_div ((d 3 0).fun_mul (d 2 1)) ((d 3 1).fun_mul (d 2 0))
        (mul_ne_zero n30 n21) nD, polar_div ((d 3 2).fun_mul (d 1 0)) ((d 3 1).fun_mul (d 2 0))
        (mul_ne_zero n32 n10) nD, polar_mul (d 3 0) (d 2 1) n30 n21,
        polar_mul (d 3 1) (d 2 0) n31 n20, polar_mul (d 3 2) (d 1 0) n32 n10, sum_face,
        face_of_notMem fun h' => h 1 2 (by decide) h'.1,
        face_of_notMem fun h' => h 0 2 (by decide) h'.1,
        face_of_notMem fun h' => h 0 1 (by decide) h'.1,
        face_of_notMem fun h' => h 0 1 (by decide) h'.1]
      simp only [e, e' 0 3, e' 1 2, e' 1 3, e' 0 2, e' 2 3, e' 0 1, wedge, Prod.fst_add,
        Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring

end Faces

variable {G : Type*} [Group G] {μ lam : G} {z : (Fin 4 → G) →₀ ℤ} {N : ℕ}

variable (μ lam z N) in
/-- The boundary of the chain `z` is, up to left translation, `N` times the torus of two commuting
elements, which consists of the triangles `(1, μ, μ lam)` and `(1, lam, lam μ)` with opposite
signs. -/
def BoundsTorus : Prop :=
  (z.sum fun g k => ∑ i : Fin 4, Finsupp.single (g ∘ i.succAbove) ((-1) ^ (i : ℕ) * k)) -
      N • (Finsupp.single ![1, μ, μ * lam] 1 - Finsupp.single ![1, lam, lam * μ] 1) ∈
    AddSubgroup.closure (Set.range fun p : G × (Fin 3 → G) =>
      Finsupp.single (fun i => p.1 * p.2 i) (1 : ℤ) - Finsupp.single p.2 1)

/-- Invariant functions of the triangles. -/
private theorem BoundsTorus.sum_eq (h : BoundsTorus μ lam z N) {f : (Fin 3 → G) → ℝ}
    (hf : ∀ g x, f (fun i => g * x i) = f x) :
    (z.sum fun g k => k * ∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) * f (g ∘ i.succAbove)) =
      N * (f ![1, μ, μ * lam] - f ![1, lam, lam * μ]) := by
  let φ := Finsupp.linearCombination ℤ f
  have h1 := (AddSubgroup.closure_le φ.toAddMonoidHom.ker).2 (by
    rintro _ ⟨p, rfl⟩
    simp [φ, AddMonoidHom.mem_ker, hf]) h
  have h2 : φ _ = 0 := h1
  rw [map_sub, map_nsmul, map_sub, map_finsuppSum, sub_eq_zero] at h2
  simp only [map_sum, φ, Finsupp.linearCombination_single, one_smul, nsmul_eq_mul,
    zsmul_eq_mul] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun g _ => (Finset.mul_sum ..).trans ?_
  exact Finset.sum_congr rfl fun i _ => by push_cast; ring

/-- **The variation of the volume** on a chain which bounds a torus. -/
theorem BoundsTorus.hasDerivAt_chainVolume (hz : BoundsTorus μ lam z N) {ρ : ℝ → G →* SL(2, ℂ)}
    {t : ℝ} (hd : ∀ g i j, DifferentiableAt ℝ (fun s => (ρ s g).1 i j) t)
    (h0 : ∀ᶠ s in 𝓝 t, (ρ s μ).1 1 0 = 0 ∧ (ρ s lam).1 1 0 = 0)
    (hs : ∀ g ∈ z.support, ∀ i j, (ρ t ((g i)⁻¹ * g j)).1 1 0 = 0 →
      (g i)⁻¹ * g j ∈ Subgroup.closure {μ, lam}) :
    HasDerivAt (fun s => ChainVolume.chainVolume (moebius.comp (ρ s)) (idealPoint ∞) z)
      (-(N * 2 * RegulatorForm.regulatorForm (fun s => (ρ s μ).1 0 0) (fun s => (ρ s lam).1 0 0) t
        1)) t := by
  have hP (p : G) (hp : p ∈ Subgroup.closure {μ, lam}) : ∀ᶠ s in 𝓝 t, (ρ s p).1 1 0 = 0 :=
    h0.mono fun s h => by
      induction hp using Subgroup.closure_induction with
      | mem p hp =>
        obtain rfl | rfl := hp
        exacts [h.1, h.2]
      | one => simp
      | mul p q _ _ hp hq =>
        rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hp, hq,
          zero_mul, mul_zero, add_zero]
      | inv p _ hp =>
        rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simpa using hp
  have hμ : μ ∈ Subgroup.closure {μ, lam} := Subgroup.subset_closure (.inl rfl)
  have hl : lam ∈ Subgroup.closure {μ, lam} := Subgroup.subset_closure (.inr rfl)
  simp only [chainVolume_infty]
  refine (HasDerivAt.fun_sum fun g hg => (hasDerivAt_simplex hd hP (hs g hg)).const_mul
    (z g : ℝ)).congr_deriv ?_
  refine (hz.sum_eq (face_smul (ρ := ρ) (t := t) (P := Subgroup.closure {μ, lam}))).trans ?_
  rw [face_of_mem ⟨by simpa using hμ, by simpa using mul_mem hμ hl⟩,
    face_of_mem ⟨by simpa using hl, by simpa using mul_mem hl hμ⟩]
  simp only [inv_one, one_mul, scale_mul hd hP hμ hl, scale_mul hd hP hl hμ]
  rw [RegulatorForm.Sanity.regulatorForm_apply]
  simp only [wedge, Prod.fst_add, Prod.snd_add, scale, polar, logDeriv_apply,
    fderiv_apply_one_eq_deriv]
  ring

end ColoredJones

end
