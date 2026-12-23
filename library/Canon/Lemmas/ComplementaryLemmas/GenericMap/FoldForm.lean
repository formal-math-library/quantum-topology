/-
The graphic of a family of folds.
-/
import Canon.Lemmas.Geometry.Manifold.CuspNormalForm

/-!
# The graphic of a family of folds

The derivative of the map `(c x₀² + g(x₁, x₂), x₁, x₂)`, its fold points with their index, and its
graphic, the surface `y₀ = g(y₁, y₂)`.

## Main results

* `ComplementaryLemmas.FoldForm.graphic_foldF`, `ComplementaryLemmas.FoldForm.foldGraphic_foldF`: the graphic and
  its part of a given index.
-/

open Set Filter GenericMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.FoldForm

/-- The fold `(c x₀² + g(x₁, x₂), x₁, x₂)` over the function `g`. -/
def foldF (c : ℝ) (g : ℝ × ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c * x 0 ^ 2 + g (x 1, x 2), x 1, x 2]

variable {c : ℝ} {g : ℝ × ℝ → ℝ}

/-- The derivative of the fold over `g`. -/
theorem fderiv_foldF (hg : Differentiable ℝ g) (a u : Fin 3 → ℝ) : fderiv ℝ (foldF c g) a u =
    ![2 * c * a 0 * u 0 + fderiv ℝ g (a 1, a 2) (u 1, u 2), u 1, u 2] := by
  have hd : Differentiable ℝ (foldF c g) := by
    rw [differentiable_pi]
    intro i
    fin_cases i
    · exact (((differentiable_apply 0).pow 2).const_mul c).add
        (hg.comp ((differentiable_apply 1).prodMk (differentiable_apply 2)))
    · exact differentiable_apply 1
    · exact differentiable_apply 2
  refine CuspForm.fderiv_apply_of_line (hd a) ?_
  have hl (i : Fin 3) : HasDerivAt (fun t : ℝ => a i + t * u i) (u i) 0 := by
    simpa using HasDerivAt.const_add (a i) (HasDerivAt.mul_const (hasDerivAt_id (0 : ℝ)) (u i))
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h := (hl 0).fun_pow 2 |>.const_mul c |>.add
      ((show HasFDerivAt g _ (a 1 + 0 * u 1, a 2 + 0 * u 2) by
        simpa using (hg (a 1, a 2)).hasFDerivAt).comp_hasDerivAt 0 ((hl 1).prodMk (hl 2)))
    refine h.congr_deriv ?_
    simp
    ring
  · exact hl 1
  · exact hl 2

/-- The derivative of the fold over `g` is onto off the plane `x₀ = 0`. -/
theorem surjective_fderiv_foldF_iff (hc : c ≠ 0) (hg : Differentiable ℝ g) (a : Fin 3 → ℝ) :
    Function.Surjective (fderiv ℝ (foldF c g) a) ↔ a 0 ≠ 0 := by
  constructor
  · intro h h0
    obtain ⟨u, hu⟩ := h (Pi.single 0 1)
    rw [fderiv_foldF hg, h0] at hu
    have h1 : u 1 = 0 := by simpa using congrFun hu 1
    have h2 : u 2 = 0 := by simpa using congrFun hu 2
    have h3 : fderiv ℝ g (a 1, a 2) (u 1, u 2) = 1 := by simpa using congrFun hu 0
    rw [h1, h2, Prod.mk_zero_zero, map_zero] at h3
    exact zero_ne_one h3
  · intro h0 w
    refine ⟨![(w 0 - fderiv ℝ g (a 1, a 2) (w 1, w 2)) / (2 * c * a 0), w 1, w 2], ?_⟩
    rw [fderiv_foldF hg]
    ext i
    fin_cases i
    · have h1 : 2 * c * a 0 ≠ 0 := by simp [hc, h0]
      show 2 * c * a 0 * ((w 0 - fderiv ℝ g (a 1, a 2) (w 1, w 2)) / (2 * c * a 0)) +
        fderiv ℝ g (a 1, a 2) (w 1, w 2) = w 0
      rw [mul_div_cancel₀ _ h1, sub_add_cancel]
    · rfl
    · rfl

/-- The values of the fold over `g` at the points of the plane `x₀ = 0`. -/
theorem foldF_eq {a : Fin 3 → ℝ} (h : a 0 = 0) : foldF c g a = ![g (a 1, a 2), a 1, a 2] := by
  simp [foldF, h]

/-- The graphic of the fold over `g` is the surface `y₀ = g(y₁, y₂)`. -/
theorem graphic_foldF (hc : c ≠ 0) (hg : Differentiable ℝ g) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) (foldF c g) = {z | z 0 = g (z 1, z 2)} := by
  ext z
  simp only [Manifold.graphic, Manifold.criticalSet, mfderiv_eq_fderiv, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    have h0 : a 0 = 0 := by
      by_contra h
      exact ha ((surjective_fderiv_foldF_iff hc hg a).2 h)
    simp [foldF_eq h0]
  · intro hz
    refine ⟨![0, z 1, z 2], fun h => (surjective_fderiv_foldF_iff hc hg _).1 h rfl, ?_⟩
    rw [foldF_eq rfl]
    ext i
    fin_cases i
    exacts [hz.symm, rfl, rfl]

/-- The fold points of the fold over `g`, with their index. -/
theorem isFoldOfIndexAt_foldF_iff (hc : c ≠ 0) (hg : Differentiable ℝ g) (a : Fin 3 → ℝ)
    (ε : ℤˣ) : IsFoldOfIndexAt (foldF c g) a ε ↔ a 0 = 0 ∧ 0 < ((ε : ℤ) : ℝ) * c := by
  have hline {v : Fin 3 → ℝ} (h1 : v 1 = 0) (h2 : v 2 = 0) :
      iteratedDeriv 2 (fun s : ℝ => foldF c g (a + s • v)) 0 = ![2 * c * v 0 ^ 2, 0, 0] := by
    have hl (s : ℝ) : HasDerivAt (fun t : ℝ => a 0 + t * v 0) (v 0) s := by
      simpa using HasDerivAt.const_add (a 0) (HasDerivAt.mul_const (hasDerivAt_id s) (v 0))
    have hF : (fun s : ℝ => foldF c g (a + s • v)) =
        fun s => ![c * (a 0 + s * v 0) ^ 2 + g (a 1, a 2), a 1, a 2] := by
      funext s
      simp [foldF, h1, h2]
    have h (s : ℝ) : HasDerivAt (fun s : ℝ => foldF c g (a + s • v))
        ![2 * c * v 0 * (a 0 + s * v 0), 0, 0] s := by
      rw [hF, hasDerivAt_pi]
      intro i
      fin_cases i
      · refine ((((hl s).fun_pow 2).const_mul c).add_const _).congr_deriv ?_
        simp
        ring
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun s => (h s).deriv]
    refine HasDerivAt.deriv (hasDerivAt_pi.2 fun i => ?_)
    fin_cases i
    · refine ((hl 0).const_mul (2 * c * v 0)).congr_deriv ?_
      show 2 * c * v 0 * v 0 = 2 * c * v 0 ^ 2
      ring
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
  constructor
  · rintro ⟨hns, -, v, hv, hker, c', hc', u, hu⟩
    have h0 : a 0 = 0 := by
      by_contra h
      exact hns ((surjective_fderiv_foldF_iff hc hg a).2 h)
    refine ⟨h0, ?_⟩
    rw [fderiv_foldF hg] at hker hu
    rw [hline (by simpa using congrFun hker 1) (by simpa using congrFun hker 2)] at hu
    have u1 : u 1 = 0 := by simpa using (congrFun hu 1).symm
    have u2 : u 2 = 0 := by simpa using (congrFun hu 2).symm
    have hu0 : 2 * c * v 0 ^ 2 = c' := by
      simpa [h0, u1, u2, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl] using congrFun hu 0
    rw [← hu0] at hc'
    by_contra h
    nlinarith [sq_nonneg (v 0)]
  · rintro ⟨h0, hε⟩
    refine ⟨fun h => (surjective_fderiv_foldF_iff hc hg a).1 h h0, fun w => ⟨![0, w 1, w 2], ?_, ?_⟩,
      Pi.single 0 1, ?_, ?_, 2 * c, by linarith, 0, ?_⟩
    · rw [fderiv_foldF hg]
      rfl
    · rw [fderiv_foldF hg]
      rfl
    · intro h
      simpa using congrFun h 0
    · rw [fderiv_foldF hg]
      ext i
      fin_cases i <;> simp [h0, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl]
    · rw [hline (by simp) (by simp)]
      ext i
      fin_cases i <;> simp

/-- The part of index `ε` of the graphic of the fold over `g` is the whole surface if `c` has the
sign `ε`, and empty otherwise. -/
theorem foldGraphic_foldF (hc : c ≠ 0) (hg : Differentiable ℝ g) (ε : ℤˣ) :
    foldGraphic (foldF c g) ε = {z | z 0 = g (z 1, z 2) ∧ 0 < ((ε : ℤ) : ℝ) * c} := by
  ext z
  simp only [foldGraphic, mem_image, mem_ofPred_eq, isFoldOfIndexAt_foldF_iff hc hg]
  constructor
  · rintro ⟨a, ⟨h0, hε⟩, rfl⟩
    exact ⟨by simp [foldF_eq h0], hε⟩
  · rintro ⟨hz, hε⟩
    refine ⟨![0, z 1, z 2], ⟨rfl, hε⟩, ?_⟩
    rw [foldF_eq rfl]
    ext i
    fin_cases i
    exacts [hz.symm, rfl, rfl]

end ComplementaryLemmas.FoldForm
