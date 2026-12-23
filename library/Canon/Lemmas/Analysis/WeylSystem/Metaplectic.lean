import Canon.Lemmas.Analysis.WeylSystem.Schrodinger

/-!
# Linear changes of variables and chirps in the Schrödinger system

A measure-preserving linear change of variables and the multiplication by a Gaussian phase move
the Schrödinger Weyl operators by linear symplectic maps, with no phase.

## Main results

* `WeylSystem.comp_linear_schrodinger`: changes of variables.
* `WeylSystem.chirp_schrodinger`: chirps.
* `WeylSystem.coeFn_schrodinger_mul`, `WeylSystem.coeFn_schrodinger_translate`: the two halves.
-/

open MeasureTheory

noncomputable section

namespace WeylSystem

variable {ι : Type*} [Fintype ι]

/-- An operator acting by `f ↦ f ∘ A` moves `W (a, s)` to `W (Aᵗ a, A⁻¹ s)`. -/
theorem comp_linear_schrodinger
    (T : Lp ℂ 2 (volume : Measure (ι → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ι → ℝ)))
    (A : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) (At : (ι → ℝ) → ι → ℝ) (hAt : ∀ a x, a ⬝ᵥ A x = At a ⬝ᵥ x)
    (hA : Measure.QuasiMeasurePreserving (fun x => A x) volume volume)
    (hT : ∀ f, (T f : (ι → ℝ) → ℂ) =ᵐ[volume] fun x => f (A x))
    (a s : ι → ℝ) (f : Lp ℂ 2 (volume : Measure (ι → ℝ))) :
    T (schrodinger (a, s) f) = schrodinger (At a, A.symm s) (T f) := by
  refine Lp.ext ?_
  filter_upwards [hT (schrodinger (a, s) f), hA.ae (coeFn_schrodinger (a, s) f),
    coeFn_schrodinger (At a, A.symm s) (T f),
    (measurePreserving_add_right (volume : Measure (ι → ℝ))
      (A.symm s)).quasiMeasurePreserving.ae (hT f)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, _root_.map_add, A.apply_symm_apply, ← hAt a x, ← hAt a (A.symm s),
    A.apply_symm_apply]

/-- An operator multiplying by `exp (i q)`, for a quadratic form `q` with symmetric map `S`,
moves `W (a, s)` to `W (a - S s, s)`. -/
theorem chirp_schrodinger
    (T : Lp ℂ 2 (volume : Measure (ι → ℝ)) →L[ℂ] Lp ℂ 2 (volume : Measure (ι → ℝ)))
    (q : (ι → ℝ) → ℝ) (S : (ι → ℝ) → ι → ℝ)
    (hq : ∀ x s, q (x + s) = q x + S s ⬝ᵥ x + q s) (hS : ∀ s, q s = S s ⬝ᵥ s / 2)
    (hT : ∀ f, (T f : (ι → ℝ) → ℂ) =ᵐ[volume] fun x => Complex.exp ((q x : ℝ) * Complex.I) * f x)
    (a s : ι → ℝ) (f : Lp ℂ 2 (volume : Measure (ι → ℝ))) :
    T (schrodinger (a, s) f) = schrodinger (a - S s, s) (T f) := by
  refine Lp.ext ?_
  filter_upwards [hT (schrodinger (a, s) f), coeFn_schrodinger (a, s) f,
    coeFn_schrodinger (a - S s, s) (T f),
    (measurePreserving_add_right (volume : Measure (ι → ℝ)) s).quasiMeasurePreserving.ae (hT f)]
    with x h1 h2 h3 h4
  rw [h1, h2, h3, h4, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [sub_dotProduct, hq, hS]
  push_cast
  ring

/-- The Weyl operator at `(a, 0)` multiplies by `exp (i a·x)`. -/
theorem coeFn_schrodinger_mul (a : ι → ℝ) (f : Lp ℂ 2 (volume : Measure (ι → ℝ))) :
    (schrodinger (a, 0) f : (ι → ℝ) → ℂ) =ᵐ[volume]
      fun x => Complex.exp ((a ⬝ᵥ x : ℝ) * Complex.I) * f x := by
  filter_upwards [coeFn_schrodinger (a, 0) f] with x hx
  simp [hx]

/-- The Weyl operator at `(0, s)` translates by `s`. -/
theorem coeFn_schrodinger_translate (s : ι → ℝ) (f : Lp ℂ 2 (volume : Measure (ι → ℝ))) :
    (schrodinger (0, s) f : (ι → ℝ) → ℂ) =ᵐ[volume] fun x => f (x + s) := by
  filter_upwards [coeFn_schrodinger (0, s) f] with x hx
  simp [hx]

end WeylSystem
