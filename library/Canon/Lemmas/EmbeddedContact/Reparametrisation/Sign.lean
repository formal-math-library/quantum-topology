/-
The signs of zeros and of intersections under a holomorphic change of parameter.
-/
import Canon.Lemmas.EmbeddedContact.ChernNumber
import Canon.Lemmas.HeegaardFloer.Conjugation.Surface

/-!
# Signs and changes of parameter

The sign of a zero of a section along a map and the sign of an intersection of two maps are read off
at the vectors `1` and `i` of the coordinate of a surface.  A holomorphic change of the coordinate
turns and stretches this pair, so it multiplies the numbers by positive ones and keeps the signs.

## Main results

* `EmbeddedContact.zeroSign_comp`: the signs of zeros.
* `EmbeddedContact.intersectionSign_comp`: the signs of intersections.
-/

open scoped Manifold ContDiff Topology
open Set Filter GaugeAnalysis

noncomputable section

namespace EmbeddedContact

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The form `α ∧ dα` in the terms of the pairings at a point. -/
theorem wedge_eq (x : M) (p q r : EuclideanSpace ℝ (Fin 3)) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x
      ![p, q, r] = formAt α x p * curvatureAt α x q r - formAt α x q * curvatureAt α x p r +
        formAt α x r * curvatureAt α x p q := by
  have h1 : ∀ v : EuclideanSpace ℝ (Fin 3), formAt α x v = α x ![v] := fun v => by
    refine (covector_apply _ v).trans (congrArg (α x) ?_)
    funext i
    fin_cases i
    rfl
  have h2 : ∀ v w : EuclideanSpace ℝ (Fin 3), curvatureAt α x v w =
    Manifold.extDeriv (𝓡 3) α x ![v, w] := fun v w => bilinear_apply _ v w
  rw [h1, h1, h1, h2, h2, h2]
  exact Manifold.wedgeOne_apply_two _ _ _ _ _ _ _

/-- The volume form in the terms of the pairings at a point. -/
theorem volume_eq (x : M) (p q r t : ℝ × EuclideanSpace ℝ (Fin 3)) :
    volume α x ![p, q, r, t] =
      p.1 * (formAt α x q.2 * curvatureAt α x r.2 t.2 - formAt α x r.2 * curvatureAt α x q.2 t.2 +
        formAt α x t.2 * curvatureAt α x q.2 r.2) -
      q.1 * (formAt α x p.2 * curvatureAt α x r.2 t.2 - formAt α x r.2 * curvatureAt α x p.2 t.2 +
        formAt α x t.2 * curvatureAt α x p.2 r.2) +
      r.1 * (formAt α x p.2 * curvatureAt α x q.2 t.2 - formAt α x q.2 * curvatureAt α x p.2 t.2 +
        formAt α x t.2 * curvatureAt α x p.2 q.2) -
      t.1 * (formAt α x p.2 * curvatureAt α x q.2 r.2 - formAt α x q.2 * curvatureAt α x p.2 r.2 +
        formAt α x r.2 * curvatureAt α x p.2 q.2) := by
  let Ω : EuclideanSpace ℝ (Fin 3) [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x
  have e : volume α x ![p, q, r, t] = ∑ i : Fin 4, (-1) ^ (i : ℕ) * (![p, q, r, t] i).1 *
    Ω fun j => (![p, q, r, t] (i.succAbove j)).2 := rfl
  have h0 : (fun j : Fin 3 => (![p, q, r, t] (Fin.succAbove 0 j)).2) = ![q.2, r.2, t.2] := by
    funext j; fin_cases j <;> rfl
  have h1 : (fun j : Fin 3 => (![p, q, r, t] (Fin.succAbove 1 j)).2) = ![p.2, r.2, t.2] := by
    funext j; fin_cases j <;> rfl
  have h2 : (fun j : Fin 3 => (![p, q, r, t] (Fin.succAbove 2 j)).2) = ![p.2, q.2, t.2] := by
    funext j; fin_cases j <;> rfl
  have h3 : (fun j : Fin 3 => (![p, q, r, t] (Fin.succAbove 3 j)).2) = ![p.2, q.2, r.2] := by
    funext j; fin_cases j <;> rfl
  have hΩ : ∀ a b c, Ω ![a, b, c] = formAt α x a * curvatureAt α x b c -
    formAt α x b * curvatureAt α x a c + formAt α x c * curvatureAt α x a b := wedge_eq x
  rw [e, Fin.sum_univ_four, h0, h1, h2, h3, hΩ, hΩ, hΩ, hΩ]
  simp
  ring

/-- The curvature pairing is alternating. -/
theorem curvatureAt_self (x : M) (e : EuclideanSpace ℝ (Fin 3)) : curvatureAt α x e e = 0 :=
  (bilinear_apply _ e e).trans ((show EuclideanSpace ℝ (Fin 3) [⋀^Fin 2]→L[ℝ] ℝ from
    Manifold.extDeriv (𝓡 3) α x).map_eq_zero_of_eq ![e, e] (i := 0) (j := 1) rfl (by decide))

/-- The curvature pairing is skew-symmetric. -/
theorem curvatureAt_swap (x : M) (e e' : EuclideanSpace ℝ (Fin 3)) :
    curvatureAt α x e e' = -curvatureAt α x e' e := by
  have h := curvatureAt_self (α := α) x (e + e')
  simp only [map_add, add_apply, curvatureAt_self] at h
  linarith

/-- The values of a real linear map after the multiplication by a number. -/
theorem map_mul_one_and_I {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℂ →L[ℝ] V)
    (c : ℂ) : T (c * 1) = c.re • T 1 + c.im • T Complex.I ∧
      T (c * Complex.I) = c.re • T Complex.I - c.im • T 1 := by
  have h1 : c * 1 = c.re • (1 : ℂ) + c.im • Complex.I := by simp [Complex.re_add_im]
  have h2 : c * Complex.I = c.re • Complex.I - c.im • (1 : ℂ) := by apply Complex.ext <;> simp
  rw [h1, h2, map_add, map_sub, map_smul, map_smul, map_smul, map_smul]
  exact ⟨rfl, rfl⟩

/-- A multiplication before two vectors scales the curvature pairing. -/
theorem curvatureAt_comp_smul (x : M) (T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (c : ℂ) :
    curvatureAt α x (T (c * 1)) (T (c * Complex.I)) =
      Complex.normSq c * curvatureAt α x (T 1) (T Complex.I) := by
  rw [(map_mul_one_and_I T c).1, (map_mul_one_and_I T c).2]
  simp only [map_add, map_sub, map_smul, add_apply, smul_apply, smul_eq_mul, curvatureAt_self,
    curvatureAt_swap x (T Complex.I) (T 1), Complex.normSq_apply]
  ring

/-- Multiplications before two pairs of vectors scale the volume form. -/
theorem volume_comp_smul (x : M) (T T' : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)) (c c' : ℂ) :
    volume α x ![T (c * 1), T (c * Complex.I), T' (c' * 1), T' (c' * Complex.I)] =
      Complex.normSq c * Complex.normSq c' *
        volume α x ![T 1, T Complex.I, T' 1, T' Complex.I] := by
  rw [(map_mul_one_and_I T c).1, (map_mul_one_and_I T c).2, (map_mul_one_and_I T' c').1,
    (map_mul_one_and_I T' c').2, volume_eq, volume_eq]
  generalize T 1 = p, T Complex.I = q, T' 1 = r, T' Complex.I = t
  simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, Prod.snd_add, Prod.snd_sub, Prod.smul_snd,
    map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul, curvatureAt_self,
    curvatureAt_swap x q.2 p.2, curvatureAt_swap x t.2 r.2, Complex.normSq_apply]
  ring

section Change

variable {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D']
  [ChartedSpace ℂ D'] {Φ : D' → D} {Ψ : D → D'} {b : D'}

/-- The derivative of a holomorphic map with a differentiable left inverse is the multiplication by
a non-zero number. -/
theorem exists_hasMFDerivAt_smul_of_leftInverse (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Φ b)
    (h' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) Ψ (Φ b)) (e : ∀ᶠ z in 𝓝 b, Ψ (Φ z) = z) :
    ∃ c : ℂ, c ≠ 0 ∧ HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ b (c • ContinuousLinearMap.id ℝ ℂ) := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℂ] ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) Φ b = L := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : ℂ →L[ℂ] ℂ, mfderiv 𝓘(ℂ) 𝓘(ℂ) Ψ (Φ b) = L' := ⟨_, rfl⟩
  have h1 : L'.comp L = ContinuousLinearMap.id ℂ ℂ := by
    have h2 := h'.hasMFDerivAt.comp b h.hasMFDerivAt
    have h3 := (hasMFDerivAt_id (I := 𝓘(ℂ)) b).congr_of_eventuallyEq
      (f₁ := Ψ ∘ Φ) (e.mono fun z hz => hz)
    rw [← hL, ← hL']
    exact h2.mfderiv.symm.trans h3.mfderiv
  have hv : ∀ v, L v = L 1 * v := fun v => by
    have h9 := L.map_smul v 1
    rwa [smul_eq_mul, mul_one, smul_eq_mul, mul_comm] at h9
  refine ⟨L 1, fun h0 => ?_, ?_⟩
  · have h4 := congrArg (fun T : ℂ →L[ℂ] ℂ => T 1) h1
    rw [ContinuousLinearMap.comp_apply, h0, map_zero] at h4
    exact zero_ne_one h4
  · have h5 := HeegaardFloer.Conjugation.hasMFDerivAt_real h
    have h6 : (L 1 • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) = L.restrictScalars ℝ :=
      ContinuousLinearMap.ext fun v => (hv v).symm
    rw [h6, ← hL]
    exact h5

/-- The sign of a zero in the terms of the curvature pairing. -/
theorem zeroSign_eq_sign (f : D → M) (s : D → EuclideanSpace ℝ (Fin 3)) (z : D) :
    zeroSign α f s z = SignType.sign (GaugeAnalysis.curvatureAt α (f z) (sectionDeriv f s z 1)
      (sectionDeriv f s z Complex.I)) :=
  congrArg (fun r : ℝ => ((SignType.sign r : SignType) : ℤ)) (GaugeAnalysis.bilinear_apply _ _ _).symm

/-- **A holomorphic change of parameter keeps the signs of zeros.** -/
theorem zeroSign_comp {f : D → M} {s : D → EuclideanSpace ℝ (Fin 3)} {f' : D' → M}
    {s' : D' → EuclideanSpace ℝ (Fin 3)} {c : ℂ} (hc : c ≠ 0)
    (hΦ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ b (c • ContinuousLinearMap.id ℝ ℂ))
    (hs : IsSmoothSectionAt f s (Φ b)) (hf : ∀ᶠ z in 𝓝 b, f' z = f (Φ z))
    (hs' : ∀ᶠ z in 𝓝 b, s' z = s (Φ z)) : zeroSign α f' s' b = zeroSign α f s (Φ b) := by
  have h1 := ((isSmoothSectionAt_iff (mem_extChartAt_source (f (Φ b)))).1 hs).2
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun z => tangentCoordChange (𝓡 3) (f z) (f (Φ b)) (f z) (s z)) (Φ b)
      (sectionDeriv f s (Φ b)) := (h1.mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : sectionDeriv f' s' b =
      (sectionDeriv f s (Φ b)).comp (c • ContinuousLinearMap.id ℝ ℂ) := by
    refine ((h2.comp b hΦ).congr_of_eventuallyEq ?_).mfderiv
    filter_upwards [hf, hs'] with z hz hz'
    rw [hz, hz', hf.self_of_nhds]
    rfl
  rw [zeroSign_eq_sign, zeroSign_eq_sign, h3, hf.self_of_nhds]
  refine congrArg _ ?_
  refine (congrArg SignType.sign (curvatureAt_comp_smul (α := α) (f (Φ b))
    (sectionDeriv f s (Φ b)) c)).trans ?_
  rw [sign_mul, sign_pos (Complex.normSq_pos.2 hc), one_mul]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The differential of a map to the symplectisation after a change of parameter. -/
theorem pairDeriv_comp {g : D → ℝ × M} {g' : D' → ℝ × M} {c : ℂ}
    (hΦ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ b (c • ContinuousLinearMap.id ℝ ℂ))
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g (Φ b))
    (h : ∀ᶠ z in 𝓝 b, g' z = g (Φ z)) (w : ℂ) : pairDeriv g' b w = pairDeriv g (Φ b) (c * w) := by
  have h1 := (hg.fst.hasMFDerivAt.comp b hΦ).congr_of_eventuallyEq
    (f₁ := fun z => (g' z).1) (h.mono fun z hz => congrArg Prod.fst hz)
  have h2 := (hg.snd.hasMFDerivAt.comp b hΦ).congr_of_eventuallyEq
    (f₁ := fun z => (g' z).2) (h.mono fun z hz => congrArg Prod.snd hz)
  exact Prod.ext (congrArg (fun T : ℂ →L[ℝ] ℝ => T w) h1.mfderiv)
    (congrArg (fun T : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T w) h2.mfderiv)

/-- **Holomorphic changes of parameter keep the signs of intersections.** -/
theorem intersectionSign_comp {X X' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [TopologicalSpace X'] [ChartedSpace ℂ X'] {Φ' : X' → X} {a : X'} {f : X → ℝ × M}
    {f' : X' → ℝ × M} {g : D → ℝ × M} {g' : D' → ℝ × M} {c d : ℂ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hΦ' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ' a (c • ContinuousLinearMap.id ℝ ℂ))
    (hΦ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ b (d • ContinuousLinearMap.id ℝ ℂ))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) f (Φ' a))
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g (Φ b))
    (hf' : ∀ᶠ z in 𝓝 a, f' z = f (Φ' z)) (hg' : ∀ᶠ z in 𝓝 b, g' z = g (Φ z)) :
    intersectionSign α f' g' a b = intersectionSign α f g (Φ' a) (Φ b) := by
  have h1 := volume_comp_smul (α := α) (f (Φ' a)).2
    ((show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (f z).1) (Φ' a)).prod
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (f z).2) (Φ' a)))
    ((show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (g z).1) (Φ b)).prod
      (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (g z).2) (Φ b)))
    c d
  rw [intersectionSign, intersectionSign, pairDeriv_comp hΦ' hf hf', pairDeriv_comp hΦ' hf hf',
    pairDeriv_comp hΦ hg hg', pairDeriv_comp hΦ hg hg', hf'.self_of_nhds]
  refine congrArg (fun r : SignType => (r : ℤ)) ((congrArg SignType.sign h1).trans ?_)
  rw [sign_mul, sign_mul, sign_pos (Complex.normSq_pos.2 hc), sign_pos (Complex.normSq_pos.2 hd),
    one_mul, one_mul]
  rfl

end Change

end EmbeddedContact
