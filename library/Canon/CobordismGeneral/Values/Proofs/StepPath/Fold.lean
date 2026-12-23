import Canon.CobordismGeneral.Values.Proofs.StepPath.Corner

/-!
# Corners given by a profile in the second time of the plane

The function `ν b - a ^ 2` of the plane `(a, b)` is critical where `a` is zero and the profile `ν`
is critical, along the first direction at `a = 0` with the value of the profile, and a saddle
where moreover the profile is convex.  So conditions on the profile at the cuts give the corners
of saddles.

## Main definitions

* `CobordismGeneral.Values.foldPlane`: the function.

## Main results

* `CobordismGeneral.Values.fibreDeriv_foldPlane`, `fderiv_fderiv_foldPlane`: its derivatives.
* `CobordismGeneral.Values.isSaddleCorner_foldPlane`: the criterion.
-/

open Set Matrix Canon Canon.Bordism CobordismLow CobordismGeneral.Generation
open scoped ContDiff
open CobordismLow.Local (pairIndex)

noncomputable section

namespace CobordismGeneral.Values

variable {P : Type} [TopologicalSpace P]

/-- The profile of the second time less the square of the first. -/
def foldPlane (ν : ℝ × P → ℝ) (x : Coord 2 × P) : ℝ := ν (x.1 1, x.2) - x.1 0 ^ 2

variable {ν : ℝ × P → ℝ}

/-- It is smooth along fibres with the profile. -/
theorem isSmoothAlongFibres_foldPlane (hν : IsSmoothAlongFibres ν univ) :
    IsSmoothAlongFibres (foldPlane ν) univ :=
  (funext fun x ↦ by simp [foldPlane, sub_eq_add_neg] : (fun x : Coord 2 × P ↦
      ν (x.1 1, x.2) + -(x.1 0 ^ 2)) = foldPlane ν) ▸
    (hν.comp (IsSmoothAlongFibres.of_contDiff (contDiff_apply ℝ ℝ (1 : Fin 2))) isOpen_univ
      isOpen_univ (mapsTo_univ _ _)).add
      (IsSmoothAlongFibres.of_contDiff (g := fun z : Coord 2 ↦ -(z 0 ^ 2))
        ((contDiff_apply ℝ ℝ (0 : Fin 2)).pow 2).neg)

/-- The differential of the function at a point. -/
theorem hasFDerivAt_foldPlane (hν : IsSmoothAlongFibres ν univ) (p : P) (z : Coord 2) :
    HasFDerivAt (fun z ↦ foldPlane ν (z, p))
      (deriv (fun x ↦ ν (x, p)) (z 1) • ContinuousLinearMap.proj 1 -
        (2 * z 0) • (ContinuousLinearMap.proj 0 : Coord 2 →L[ℝ] ℝ)) z := by
  have hg : ContDiffAt ℝ 1 (fun x ↦ ν (x, p)) (z 1) :=
    (hν.1 (z 1, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  have h₁ := (hg.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  have h₀ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt (x := z)
    |>.pow 2
  exact (h₁.sub h₀).congr_fderiv (by simp)

/-- Its derivatives in the two directions. -/
theorem fibreDeriv_foldPlane (hν : IsSmoothAlongFibres ν univ) (z : Coord 2) (p : P) (v : Coord 2) :
    fibreDeriv (foldPlane ν) (z, p) v =
      deriv (fun x ↦ ν (x, p)) (z 1) * v 1 - 2 * z 0 * v 0 := by
  rw [show fibreDeriv (foldPlane ν) (z, p) = _ from (hasFDerivAt_foldPlane hν p z).fderiv]
  simp

/-- Its second derivative. -/
theorem fderiv_fderiv_foldPlane (hν : IsSmoothAlongFibres ν univ) (p : P) (z x y : Coord 2) :
    fderiv ℝ (fderiv ℝ fun z ↦ foldPlane ν (z, p)) z x y =
      deriv (deriv fun t ↦ ν (t, p)) (z 1) * (x 1 * y 1) - 2 * (x 0 * y 0) := by
  let π : Fin 2 → Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hg : ContDiff ℝ 2 fun t ↦ ν (t, p) :=
    contDiff_iff_contDiffAt.2 fun t ↦ (hν.1 (t, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  have h₂ : HasFDerivAt (fun z ↦ deriv (fun t ↦ ν (t, p)) (π 1 z) • π 1 - (2 * π 0 z) • π 0)
      ((deriv (deriv fun t ↦ ν (t, p)) (π 1 z) • π 1).smulRight (π 1) -
        ((2 : ℝ) • π 0).smulRight (π 0)) z :=
    (((hg.differentiable_deriv_two _).hasDerivAt.comp_hasFDerivAt z
      (π 1).hasFDerivAt).smul_const (π 1)).sub
        ((((π 0).hasFDerivAt).const_mul 2).smul_const (π 0))
  rw [show (fderiv ℝ fun z ↦ foldPlane ν (z, p)) =
    fun z ↦ deriv (fun t ↦ ν (t, p)) (π 1 z) • π 1 - (2 * π 0 z) • π 0 from
      funext fun z ↦ (hasFDerivAt_foldPlane hν p z).fderiv, h₂.fderiv]
  simp only [_root_.sub_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul,
    π, ContinuousLinearMap.proj_apply]
  ring

variable {D : MovingGrid P fun r ↦ (pairIndex r).len} {X A : MovingGrid P fun _ : Fin 1 ↦ 1}
  {w : C(P, Coord 2)}

/-- **The criterion.** A profile high at the outer cuts, low at the middle one, whose critical
values avoid the two levels and which is convex there, gives a corner of saddles when the first
time is far out over its intervals. -/
theorem isSaddleCorner_foldPlane (hν : IsSmoothAlongFibres ν univ)
    (houtside : ∀ x p, (0 : ℝ) ∉ Icc (X.lo 0 x p) (X.hi 0 x p))
    (hfar : ∀ x p, ∀ t ∈ Icc (X.lo 0 x p) (X.hi 0 x p),
      ∀ b ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p),
        ν (b, p) - t ^ 2 ≤ D.lo 1 (0 : Fin 3) p)
    (hside : ∀ x p, ∀ a ∈ Icc (A.lo 0 x p) (A.hi 0 x p),
      ∀ b ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p),
        ν (b, p) - a ^ 2 ≤ D.lo 1 (0 : Fin 3) p)
    (habove : ∀ v : Fin 4, v = 1 ∨ v = 3 → ∀ p, ∀ b ∈ Icc (D.lo 0 v p) (D.hi 0 v p),
      D.hi 1 (1 : Fin 3) p ≤ ν (b, p))
    (hbelow : ∀ p, ∀ b ∈ Icc (D.lo 0 (2 : Fin 4) p) (D.hi 0 (2 : Fin 4) p),
      ν (b, p) ≤ D.lo 1 (1 : Fin 3) p)
    (hcrit : ∀ p, ∀ b ∈ Ioo (D.lo 0 (1 : Fin 4) p) (D.hi 0 (3 : Fin 4) p),
      deriv (fun x ↦ ν (x, p)) b = 0 → (∀ y : Fin 3, y ≠ 2 →
        ν (b, p) ∉ Icc (D.lo 1 y p) (D.hi 1 y p)) ∧ 0 < deriv (deriv fun x ↦ ν (x, p)) b ∧
          ∃ v : Coord 2, 2 * v 0 ^ 2 < deriv (deriv fun x ↦ ν (x, p)) b * v 1 ^ 2 ∧
            w p ⬝ᵥ v = 0)
    (hw : ∀ p, w p ≠ 0) : IsSaddleCorner D X A (foldPlane ν) w := by
  have hd₀ : ∀ z p, fibreDeriv (foldPlane ν) (z, p) (Pi.single 0 1) = 0 → z 0 = 0 := fun z p h ↦ by
    simpa [fibreDeriv_foldPlane hν] using h
  have hd₁ : ∀ z p, fibreDeriv (foldPlane ν) (z, p) = 0 →
      z 0 = 0 ∧ deriv (fun x ↦ ν (x, p)) (z 1) = 0 := fun z p h ↦ by
    refine ⟨hd₀ z p (by rw [h]; rfl), ?_⟩
    simpa [fibreDeriv_foldPlane hν] using
      congrArg (fun f : Coord 2 →L[ℝ] ℝ ↦ f (Pi.single 1 1)) h
  refine ⟨isSmoothAlongFibres_foldPlane hν, houtside, fun x p t ht z hz ↦ ?_,
    fun x p z hz ha ↦ hside x p _ ha _ hz.2, fun v hv p z _ hb hd ↦ ?_, fun p z _ hb hd ↦ ?_,
    fun y hy p z hz hd ↦ ?_, hw, fun p z hz hd ↦ ?_⟩
  · have := hfar x p t ht _ hz.2
    simp only [foldPlane]
    linarith [sq_nonneg (z 0)]
  · simpa [foldPlane, hd₀ z p hd] using habove v hv p _ hb
  · simpa [foldPlane, hd₀ z p hd] using hbelow p _ hb
  · obtain ⟨h₀, h₁⟩ := hd₁ z p hd
    simpa [foldPlane, h₀] using (hcrit p _ hz.2 h₁).1 y hy
  · obtain ⟨-, h₁⟩ := hd₁ z p hd
    obtain ⟨-, hpos, v, hv, hwv⟩ := hcrit p _ hz.2 h₁
    refine ⟨?_, v, ?_, hwv⟩
    · simp [fderiv_fderiv_foldPlane hν]
      nlinarith
    · rw [fderiv_fderiv_foldPlane hν]
      nlinarith

end CobordismGeneral.Values
