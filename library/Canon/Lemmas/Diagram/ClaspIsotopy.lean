/-
Isotopies which bring a link with a clasp in a vertical plane into clasp position.
-/
import Canon.Lemmas.Diagram.ClaspStrands
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving a clasp into position

A link of `ℝ³` whose first `n` components lie over an embedded plane link, and whose last
component is a closed curve in a vertical plane `y = y₀`, is moved in two steps: first the
components over the plane link are pushed down to the plane `z = 0`, then the last component is
made a round circle tilted slightly out of its plane.

## Main results

* `Diagram.ClaspPosition.exists_isotopic_of_vertical_family`: components moving vertically over a
  plane link, together with a moving curve which never meets them, give an isotopy.
* `Diagram.ClaspPosition.exists_isotopic_tiltedCircle`: the two steps for a clasp of the form
  `θ ↦ (ξ (ρ cos θ), y₀, μ (ρ cos θ) ρ sin θ)`.
-/

open scoped Manifold ContDiff

open Set Real

noncomputable section

namespace Diagram

namespace ClaspPosition

variable {n : ℕ}

/-- **Vertical families.**  Let the first `n` components of a link `L` of `ℝ³` lie over an
embedded plane link.  Move each of them vertically, to the heights `H u i`, and let the last
component move through the curves `C u`; if for `u` in `[0, 1]` the curve `C u` is a simple
closed curve which does not meet the moved components, the link `L` is isotopic to the link at
`u = 1`. -/
theorem exists_isotopic_of_vertical_family
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
    (H : ℝ → Fin n → ℝ → ℝ) (C : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (hH : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => H p.1 i p.2)
    (hHper : ∀ u i, Function.Periodic (H u i) (2 * π))
    (hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => C p.1 p.2)
    (hCper : ∀ u ∈ Icc (0 : ℝ) 1, Function.Periodic (C u) (2 * π))
    (hCderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, deriv (C u) t ≠ 0)
    (hCinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, C u s = C u t → ∃ k : ℤ, s - t = k * (2 * π))
    (himm : ∀ i t, deriv (fun s => L (Fin.castSucc i) s 0) t ≠ 0 ∨
      deriv (fun s => L (Fin.castSucc i) s 1) t ≠ 0)
    (hinj : ∀ i j s t, L (Fin.castSucc i) s 0 = L (Fin.castSucc j) t 0 →
      L (Fin.castSucc i) s 1 = L (Fin.castSucc j) t 1 → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hdisj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, C u t 0 = L (Fin.castSucc i) s 0 →
      C u t 1 = L (Fin.castSucc i) s 1 → C u t 2 ≠ H u i s)
    (h0 : ∀ i t, H 0 i t = L (Fin.castSucc i) t 2) (h0' : ∀ t, C 0 t = L (Fin.last n) t) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1),
      L.IsotopicB L' ∧
      (∀ i t, L' (Fin.castSucc i) t =
        !₂[L (Fin.castSucc i) t 0, L (Fin.castSucc i) t 1, H 1 i t]) ∧
      ∀ t, L' (Fin.last n) t = C 1 t := by
  set Γ : ℝ → Fin (n + 1) → ℝ → EuclideanSpace ℝ (Fin 3) := fun u j t =>
    Fin.lastCases (motive := fun _ => EuclideanSpace ℝ (Fin 3)) (C u t)
      (fun i => !₂[L (Fin.castSucc i) t 0, L (Fin.castSucc i) t 1, H u i t]) j with hΓdef
  have hΓl : ∀ u t, Γ u (Fin.last n) t = C u t := fun u t => by simp [hΓdef]
  have hΓc : ∀ u i t, Γ u (Fin.castSucc i) t =
      !₂[L (Fin.castSucc i) t 0, L (Fin.castSucc i) t 1, H u i t] := fun u i t => by
    simp [hΓdef]
  have hLc : ∀ (i : Fin n) (l : Fin 3), ContDiff ℝ ∞ fun t => L (Fin.castSucc i) t l :=
    fun i l => contDiff_euclidean.1 (L.contDiff (Fin.castSucc i)) l
  have hHu : ∀ u i, ContDiff ℝ ∞ (H u i) := fun u i =>
    (hH i).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => (u, t))
  -- the velocity of a lifted component
  have hder : ∀ u i t, HasDerivAt (Γ u (Fin.castSucc i))
      !₂[deriv (fun s => L (Fin.castSucc i) s 0) t, deriv (fun s => L (Fin.castSucc i) s 1) t,
        deriv (H u i) t] t := by
    intro u i t
    rw [funext (hΓc u i), Knot.hasDerivAt_euclidean_iff]
    intro l
    fin_cases l
    · exact ((hLc i 0).differentiable (by simp) t).hasDerivAt
    · exact ((hLc i 1).differentiable (by simp) t).hasDerivAt
    · exact ((hHu u i).differentiable (by simp) t).hasDerivAt
  have hsmooth : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 j p.2 := by
    intro j
    induction j using Fin.lastCases with
    | last => simpa only [hΓl] using hC
    | cast i =>
      simp only [hΓc]
      rw [contDiff_euclidean]
      intro l
      fin_cases l
      · exact (hLc i 0).comp contDiff_snd
      · exact (hLc i 1).comp contDiff_snd
      · exact hH i
  have hper : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j, Function.Periodic (Γ u j) (2 * π) := by
    intro u hu j
    induction j using Fin.lastCases with
    | last =>
      intro t
      rw [hΓl, hΓl]
      exact hCper u hu t
    | cast i =>
      intro t
      rw [hΓc, hΓc, L.periodic (Fin.castSucc i) t, hHper u i t]
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ j t, deriv (Γ u j) t ≠ 0 := by
    intro u hu j t
    induction j using Fin.lastCases with
    | last =>
      rw [funext (hΓl u)]
      exact hCderiv u hu t
    | cast i =>
      rw [(hder u i t).deriv]
      intro h
      have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
      have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
      rcases himm i t with h' | h'
      · exact h' e0
      · exact h' e1
  have hΓinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, Γ u i s = Γ u j t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
    have hcl : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, Γ u (Fin.castSucc i) s ≠ Γ u (Fin.last n) t := by
      intro u hu i s t he
      rw [hΓl, hΓc] at he
      have e0 : C u t 0 = L (Fin.castSucc i) s 0 :=
        (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) he).symm
      have e1 : C u t 1 = L (Fin.castSucc i) s 1 :=
        (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) he).symm
      have e2 : C u t 2 = H u i s := (congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) he).symm
      exact hdisj u hu i s t e0 e1 e2
    intro u hu i j s t he
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        rw [hΓl, hΓl] at he
        exact ⟨rfl, hCinj u hu s t he⟩
      | cast j => exact absurd he.symm (hcl u hu j t s)
    | cast i =>
      induction j using Fin.lastCases with
      | last => exact absurd he (hcl u hu i s t)
      | cast j =>
        rw [hΓc, hΓc] at he
        have e0 : L (Fin.castSucc i) s 0 = L (Fin.castSucc j) t 0 := by
          have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) he
          exact this
        have e1 : L (Fin.castSucc i) s 1 = L (Fin.castSucc j) t 1 := by
          have := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) he
          exact this
        obtain ⟨rfl, hk⟩ := hinj i j s t e0 e1
        exact ⟨rfl, hk⟩
  have hcurve : ∀ j, ContDiff ℝ ∞ (Γ 1 j) := fun j =>
    (hsmooth j).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ((1 : ℝ), t))
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Knot.Link.ofContDiff (Γ 1) hcurve (hper 1 h1) (hderiv 1 h1) (hΓinj 1 h1),
    Knot.Link.isotopic_of_curveFamily L _ Γ hsmooth hper hderiv hΓinj ?_ (fun _ _ => rfl),
    fun i t => hΓc 1 i t, fun t => hΓl 1 t⟩
  intro j t
  induction j using Fin.lastCases with
  | last => rw [hΓl, h0']
  | cast i =>
    rw [hΓc, h0]
    ext l
    fin_cases l <;> rfl

/-! ### The clasp curves -/

/-- The closed curve `θ ↦ (ξ X, y₀ + κ z, z)` with `X = ρ cos θ` and `z = μ X * (ρ sin θ)`: the
image of the round circle of radius `ρ` under the map `(X, w) ↦ (ξ X, μ X * w)` of the plane
`y = y₀`, tilted out of this plane with the slope `κ`. -/
def claspCurve (ξ μ : ℝ → ℝ) (ρ y₀ κ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ξ (ρ * cos θ), y₀ + κ * (μ (ρ * cos θ) * (ρ * sin θ)), μ (ρ * cos θ) * (ρ * sin θ)]

/-- The point `ρ cos θ` lies between `-ρ` and `ρ`. -/
theorem mul_cos_mem {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) : ρ * cos θ ∈ Icc (-ρ) ρ := by
  have h1 := neg_one_le_cos θ
  have h2 := cos_le_one θ
  constructor <;> nlinarith

/-- The clasp curves have period `2π`. -/
theorem claspCurve_periodic (ξ μ : ℝ → ℝ) (ρ y₀ κ : ℝ) :
    Function.Periodic (claspCurve ξ μ ρ y₀ κ) (2 * π) := by
  intro θ
  simp only [claspCurve, cos_add_two_pi, sin_add_two_pi]

/-- The velocity of a clasp curve. -/
theorem hasDerivAt_claspCurve {ξ μ : ℝ → ℝ} {ρ θ ξ' μ' : ℝ} (y₀ κ : ℝ)
    (hξ : HasDerivAt ξ ξ' (ρ * cos θ)) (hμ : HasDerivAt μ μ' (ρ * cos θ)) :
    HasDerivAt (claspCurve ξ μ ρ y₀ κ)
      !₂[ξ' * (ρ * -sin θ),
        κ * (μ' * (ρ * -sin θ) * (ρ * sin θ) + μ (ρ * cos θ) * (ρ * cos θ)),
        μ' * (ρ * -sin θ) * (ρ * sin θ) + μ (ρ * cos θ) * (ρ * cos θ)] θ := by
  have hc : HasDerivAt (fun s => ρ * cos s) (ρ * -sin θ) θ := (hasDerivAt_cos θ).const_mul ρ
  have hs : HasDerivAt (fun s => ρ * sin s) (ρ * cos θ) θ := (hasDerivAt_sin θ).const_mul ρ
  have h0 : HasDerivAt (fun s => ξ (ρ * cos s)) (ξ' * (ρ * -sin θ)) θ := hξ.comp θ hc
  have hm : HasDerivAt (fun s => μ (ρ * cos s)) (μ' * (ρ * -sin θ)) θ := hμ.comp θ hc
  have h2 := hm.mul hs
  rw [Knot.hasDerivAt_euclidean_iff]
  intro l
  fin_cases l
  · exact h0
  · exact (h2.const_mul κ).const_add y₀
  · exact h2

/-- A clasp curve is immersed when `ξ' ≠ 0` and `μ ≠ 0` on `[-ρ, ρ]`. -/
theorem deriv_claspCurve_ne_zero {ξ μ : ℝ → ℝ} {ρ θ ξ' μ' : ℝ} (y₀ κ : ℝ) (hρ : 0 < ρ)
    (hξ : HasDerivAt ξ ξ' (ρ * cos θ)) (hξ' : ξ' ≠ 0) (hμ : HasDerivAt μ μ' (ρ * cos θ))
    (hμ0 : μ (ρ * cos θ) ≠ 0) : deriv (claspCurve ξ μ ρ y₀ κ) θ ≠ 0 := by
  rw [(hasDerivAt_claspCurve y₀ κ hξ hμ).deriv]
  intro h
  have e0 : ξ' * (ρ * -sin θ) = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e2 : μ' * (ρ * -sin θ) * (ρ * sin θ) + μ (ρ * cos θ) * (ρ * cos θ) = 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hs : sin θ = 0 := by
    rcases mul_eq_zero.1 e0 with h1 | h1
    · exact absurd h1 hξ'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hρ.ne'
      · exact neg_eq_zero.1 h2
  rw [hs] at e2
  have hc : cos θ = 0 := by
    have h3 : μ (ρ * cos θ) * (ρ * cos θ) = 0 := by simpa using e2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 hμ0
    · exact (mul_eq_zero.1 h4).resolve_left hρ.ne'
  have := sin_sq_add_cos_sq θ
  rw [hs, hc] at this
  norm_num at this

/-- A clasp curve is a simple closed curve when `ξ` is injective and `μ ≠ 0` on `[-ρ, ρ]`. -/
theorem exists_int_of_claspCurve_eq {ξ μ : ℝ → ℝ} {ρ y₀ κ s t : ℝ} (hρ : 0 < ρ)
    (hξ : InjOn ξ (Icc (-ρ) ρ)) (hμ0 : ∀ X ∈ Icc (-ρ) ρ, μ X ≠ 0)
    (h : claspCurve ξ μ ρ y₀ κ s = claspCurve ξ μ ρ y₀ κ t) :
    ∃ k : ℤ, s - t = k * (2 * π) := by
  have e0 : ξ (ρ * cos s) = ξ (ρ * cos t) := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
  have e2 : μ (ρ * cos s) * (ρ * sin s) = μ (ρ * cos t) * (ρ * sin t) :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h
  have hX : ρ * cos s = ρ * cos t := hξ (mul_cos_mem hρ.le s) (mul_cos_mem hρ.le t) e0
  rw [hX] at e2
  have hZ : ρ * sin s = ρ * sin t := mul_left_cancel₀ (hμ0 _ (mul_cos_mem hρ.le t)) e2
  exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq (mul_left_cancel₀ hρ.ne' hX)
    (mul_left_cancel₀ hρ.ne' hZ)

/-! ### Moving a clasp into position -/

/-- **Moving a clasp into position.**  Let the first `n` components of a link `L` of `ℝ³` lie
over an embedded plane link, and let the last component be the curve
`θ ↦ (ξ (ρ cos θ), y₀, μ (ρ cos θ) ρ sin θ)` of the plane `y = y₀`, where `ξ' > 0` and `μ > 0`
on `[-ρ, ρ]`: the image of a round circle under the map `(X, w) ↦ (ξ X, μ X * w)`.  Suppose
that the other components do not pass through the two points of this curve at height `0`, and
that they meet the plane `y = y₀` over the segment between these points only inside the curve.
Then `L` is isotopic to the link whose first `n` components are the plane curves under those of
`L`, and whose last component is a round circle over the same segment, tilted out of the plane
`y = y₀` with any given slope `κ`. -/
theorem exists_isotopic_tiltedCircle
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1)) {ξ μ : ℝ → ℝ}
    {I : Set ℝ} {ρ y₀ : ℝ} (κ : ℝ) (hρ : 0 < ρ) (hI : IsOpen I) (hIρ : Icc (-ρ) ρ ⊆ I)
    (hξ : ContDiffOn ℝ ∞ ξ I) (hμ : ContDiffOn ℝ ∞ μ I)
    (hξ' : ∀ X ∈ Icc (-ρ) ρ, 0 < deriv ξ X) (hμ0 : ∀ X ∈ Icc (-ρ) ρ, 0 < μ X)
    (himm : ∀ i t, deriv (fun s => L (Fin.castSucc i) s 0) t ≠ 0 ∨
      deriv (fun s => L (Fin.castSucc i) s 1) t ≠ 0)
    (hinj : ∀ i j s t, L (Fin.castSucc i) s 0 = L (Fin.castSucc j) t 0 →
      L (Fin.castSucc i) s 1 = L (Fin.castSucc j) t 1 → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π))
    (hclasp : ∀ θ, L (Fin.last n) θ = !₂[ξ (ρ * cos θ), y₀, μ (ρ * cos θ) * (ρ * sin θ)])
    (hend : ∀ i s, L (Fin.castSucc i) s 1 = y₀ →
      L (Fin.castSucc i) s 0 ≠ ξ (-ρ) ∧ L (Fin.castSucc i) s 0 ≠ ξ ρ)
    (hinside : ∀ i s, L (Fin.castSucc i) s 1 = y₀ → ∀ X ∈ Ioo (-ρ) ρ,
      L (Fin.castSucc i) s 0 = ξ X → |L (Fin.castSucc i) s 2| < μ X * √(ρ ^ 2 - X ^ 2)) :
    ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1),
      L.IsotopicB L' ∧
      (∀ i θ, L' (Fin.castSucc i) θ = !₂[L (Fin.castSucc i) θ 0, L (Fin.castSucc i) θ 1, 0]) ∧
      ∀ θ, L' (Fin.last n) θ = !₂[(ξ ρ + ξ (-ρ)) / 2 + (ξ ρ - ξ (-ρ)) / 2 * cos θ,
        y₀ + κ * ((ξ ρ - ξ (-ρ)) / 2 * sin θ), (ξ ρ - ξ (-ρ)) / 2 * sin θ] := by
  have hc0 : ∀ θ, L (Fin.last n) θ 0 = ξ (ρ * cos θ) := fun θ => by rw [hclasp]; rfl
  have hc1 : ∀ θ, L (Fin.last n) θ 1 = y₀ := fun θ => by rw [hclasp]; rfl
  have hc2 : ∀ θ, L (Fin.last n) θ 2 = μ (ρ * cos θ) * (ρ * sin θ) := fun θ => by
    rw [hclasp]; rfl
  -- first step: the components over the plane link are pushed down to the plane
  obtain ⟨L₁, hiso₁, hL₁c, hL₁l⟩ := exists_isotopic_of_vertical_family L
    (fun u i θ => (1 - u) * L (Fin.castSucc i) θ 2) (fun _ => L (Fin.last n))
    (fun i => (contDiff_const.sub contDiff_fst).mul
      ((contDiff_euclidean.1 (L.contDiff (Fin.castSucc i)) 2).comp contDiff_snd))
    (fun u i θ => by simp only [L.periodic (Fin.castSucc i) θ])
    ((L.contDiff (Fin.last n)).comp contDiff_snd)
    (fun _ _ => L.periodic (Fin.last n))
    (fun _ _ t => L.deriv_ne_zero (Fin.last n) t)
    (fun _ _ s t h => (L.injective h).2)
    himm hinj
    (by
      intro u hu i s t e0 e1 e2
      rw [hc0] at e0
      rw [hc1] at e1
      rw [hc2] at e2
      have hX := mul_cos_mem hρ.le t
      obtain ⟨hne1, hne2⟩ := hend i s e1.symm
      have hXo : ρ * cos t ∈ Ioo (-ρ) ρ :=
        ⟨lt_of_le_of_ne hX.1 fun h => hne1 (by rw [← e0, ← h]),
          lt_of_le_of_ne hX.2 fun h => hne2 (by rw [← e0, h])⟩
      have hin := hinside i s e1.symm _ hXo e0.symm
      have hsq : √(ρ ^ 2 - (ρ * cos t) ^ 2) = |ρ * sin t| := by
        have h1 : ρ ^ 2 - (ρ * cos t) ^ 2 = (ρ * sin t) ^ 2 := by
          linear_combination (-(ρ ^ 2)) * sin_sq_add_cos_sq t
        rw [h1, Real.sqrt_sq_eq_abs]
      rw [hsq] at hin
      have h3 : μ (ρ * cos t) * |ρ * sin t| = |1 - u| * |L (Fin.castSucc i) s 2| := by
        have h := congrArg abs e2
        rw [abs_mul, abs_mul (1 - u), abs_of_pos (hμ0 _ hX)] at h
        exact h
      have h4 : |1 - u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hu.1, hu.2]
      nlinarith [abs_nonneg (L (Fin.castSucc i) s 2)])
    (fun i t => by ring) (fun _ => rfl)
  have hL₁0 : ∀ i s, L₁ (Fin.castSucc i) s 0 = L (Fin.castSucc i) s 0 := fun i s => by
    rw [hL₁c]; rfl
  have hL₁1 : ∀ i s, L₁ (Fin.castSucc i) s 1 = L (Fin.castSucc i) s 1 := fun i s => by
    rw [hL₁c]; rfl
  have hL₁2 : ∀ i s, L₁ (Fin.castSucc i) s 2 = 0 := fun i s => by
    rw [hL₁c]
    show (1 - 1) * L (Fin.castSucc i) s 2 = 0
    ring
  -- the segment under the clasp
  have hmono : StrictMonoOn ξ (Icc (-ρ) ρ) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hξ.continuousOn.mono hIρ)
      fun X hX => hξ' X (interior_subset hX)
  set r : ℝ := (ξ ρ - ξ (-ρ)) / 2 with hr
  set xc : ℝ := (ξ ρ + ξ (-ρ)) / 2 with hxc
  have hr0 : 0 < r := by
    have := hmono (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
      (by linarith : -ρ < ρ)
    rw [hr]
    linarith
  have hrρ : 0 < r / ρ := div_pos hr0 hρ
  -- the interpolation between the chart of the clasp and an affine chart
  set ξu : ℝ → ℝ → ℝ := fun u X => (1 - u) * ξ X + u * (xc + r / ρ * X) with hξu
  set μu : ℝ → ℝ → ℝ := fun u X => (1 - u) * μ X + u * (r / ρ) with hμu
  have hdξ : ∀ X ∈ Icc (-ρ) ρ, HasDerivAt ξ (deriv ξ X) X := fun X hX =>
    ((hξ.differentiableOn (by simp)).differentiableAt (hI.mem_nhds (hIρ hX))).hasDerivAt
  have hdμ : ∀ X ∈ Icc (-ρ) ρ, HasDerivAt μ (deriv μ X) X := fun X hX =>
    ((hμ.differentiableOn (by simp)).differentiableAt (hI.mem_nhds (hIρ hX))).hasDerivAt
  have hdξu : ∀ u, ∀ X ∈ Icc (-ρ) ρ,
      HasDerivAt (ξu u) ((1 - u) * deriv ξ X + u * (r / ρ)) X := by
    intro u X hX
    have h1 := (hdξ X hX).const_mul (1 - u)
    have h2 : HasDerivAt (fun X => u * (xc + r / ρ * X)) (u * (r / ρ)) X := by
      have := ((((hasDerivAt_id X).const_mul (r / ρ)).const_add xc).const_mul u)
      simpa using this
    exact h1.add h2
  have hdμu : ∀ u, ∀ X ∈ Icc (-ρ) ρ, HasDerivAt (μu u) ((1 - u) * deriv μ X) X := by
    intro u X hX
    exact ((hdμ X hX).const_mul (1 - u)).add_const _
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ X ∈ Icc (-ρ) ρ,
      0 < (1 - u) * deriv ξ X + u * (r / ρ) := by
    intro u hu X hX
    have h1 := hξ' X hX
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]
      simpa using h1
    · have h2 : 0 ≤ (1 - u) * deriv ξ X := mul_nonneg (by linarith [hu.2]) h1.le
      have h3 : 0 < u * (r / ρ) := mul_pos h hrρ
      linarith
  have hμpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ X ∈ Icc (-ρ) ρ, 0 < μu u X := by
    intro u hu X hX
    have h1 := hμ0 X hX
    show 0 < (1 - u) * μ X + u * (r / ρ)
    rcases eq_or_lt_of_le hu.1 with h | h
    · rw [← h]
      simpa using h1
    · have h2 : 0 ≤ (1 - u) * μ X := mul_nonneg (by linarith [hu.2]) h1.le
      have h3 : 0 < u * (r / ρ) := mul_pos h hrρ
      linarith
  have hinjξu : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (ξu u) (Icc (-ρ) ρ) := by
    intro u hu
    refine (strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun X hX => (hdξu u X hX).continuousAt.continuousWithinAt) fun X hX => ?_).injOn
    rw [(hdξu u X (interior_subset hX)).deriv]
    exact hpos u hu X (interior_subset hX)
  have hends : ∀ u, ξu u ρ = ξ ρ ∧ ξu u (-ρ) = ξ (-ρ) := by
    intro u
    have e1 : r / ρ * ρ = r := div_mul_cancel₀ _ hρ.ne'
    have e2 : r / ρ * -ρ = -r := by rw [mul_neg, e1]
    constructor
    · show (1 - u) * ξ ρ + u * (xc + r / ρ * ρ) = ξ ρ
      rw [e1, hxc, hr]
      ring
    · show (1 - u) * ξ (-ρ) + u * (xc + r / ρ * -ρ) = ξ (-ρ)
      rw [e2, hxc, hr]
      ring
  -- the family of clasps is smooth
  have hΞ : ContDiff ℝ ∞ fun p : ℝ × ℝ => ξ (ρ * cos p.2) :=
    (hξ.comp_contDiff (contDiff_const.mul contDiff_cos)
      fun θ => hIρ (mul_cos_mem hρ.le θ)).comp contDiff_snd
  have hΜ : ContDiff ℝ ∞ fun p : ℝ × ℝ => μ (ρ * cos p.2) :=
    (hμ.comp_contDiff (contDiff_const.mul contDiff_cos)
      fun θ => hIρ (mul_cos_mem hρ.le θ)).comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hcos : ContDiff ℝ ∞ fun p : ℝ × ℝ => cos p.2 := contDiff_cos.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ fun p : ℝ × ℝ => sin p.2 := contDiff_sin.comp contDiff_snd
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((1 - p.1) * μ (ρ * cos p.2) + p.1 * (r / ρ)) * (ρ * sin p.2) :=
    (((contDiff_const.sub hu).mul hΜ).add (hu.mul contDiff_const)).mul (contDiff_const.mul hsin)
  have hC : ContDiff ℝ ∞ fun p : ℝ × ℝ => claspCurve (ξu p.1) (μu p.1) ρ y₀ (p.1 * κ) p.2 := by
    rw [contDiff_euclidean]
    intro l
    fin_cases l
    · exact ((contDiff_const.sub hu).mul hΞ).add
        (hu.mul (contDiff_const.add (contDiff_const.mul (contDiff_const.mul hcos))))
    · exact contDiff_const.add ((hu.mul contDiff_const).mul hz)
    · exact hz
  -- second step: the clasp is made round and tilted
  obtain ⟨L₂, hiso₂, hL₂c, hL₂l⟩ := exists_isotopic_of_vertical_family L₁
    (fun _ _ _ => 0) (fun u => claspCurve (ξu u) (μu u) ρ y₀ (u * κ))
    (fun _ => contDiff_const) (fun _ _ _ => rfl) hC
    (fun u _ => claspCurve_periodic _ _ _ _ _)
    (fun u hu t => deriv_claspCurve_ne_zero y₀ (u * κ) hρ (hdξu u _ (mul_cos_mem hρ.le t))
      (hpos u hu _ (mul_cos_mem hρ.le t)).ne' (hdμu u _ (mul_cos_mem hρ.le t))
      (hμpos u hu _ (mul_cos_mem hρ.le t)).ne')
    (fun u hu s t h => exists_int_of_claspCurve_eq hρ (hinjξu u hu)
      (fun X hX => (hμpos u hu X hX).ne') h)
    (fun i t => by
      rw [funext (hL₁0 i), funext (hL₁1 i)]
      exact himm i t)
    (fun i j s t h0 h1 => hinj i j s t (by rw [← hL₁0, ← hL₁0]; exact h0)
      (by rw [← hL₁1, ← hL₁1]; exact h1))
    (by
      intro u hu i s t e0 e1 e2
      have e2' : μu u (ρ * cos t) * (ρ * sin t) = 0 := e2
      have hs : sin t = 0 := by
        rcases mul_eq_zero.1 e2' with h | h
        · exact absurd h (hμpos u hu _ (mul_cos_mem hρ.le t)).ne'
        · exact (mul_eq_zero.1 h).resolve_left hρ.ne'
      have e1' : y₀ + u * κ * (μu u (ρ * cos t) * (ρ * sin t)) = L₁ (Fin.castSucc i) s 1 := e1
      rw [e2', mul_zero, add_zero, hL₁1] at e1'
      have e0' : ξu u (ρ * cos t) = L (Fin.castSucc i) s 0 := by
        rw [← hL₁0]
        exact e0
      obtain ⟨hne1, hne2⟩ := hend i s e1'.symm
      have hc : (cos t - 1) * (cos t + 1) = 0 := by
        have := sin_sq_add_cos_sq t
        rw [hs] at this
        linear_combination this
      rcases mul_eq_zero.1 hc with hc | hc
      · have hc' : cos t = 1 := by linarith
        rw [hc', mul_one] at e0'
        exact hne2 (e0'.symm.trans (hends u).1)
      · have hc' : cos t = -1 := by linarith
        rw [hc', mul_neg, mul_one] at e0'
        exact hne1 (e0'.symm.trans (hends u).2))
    (fun i t => (hL₁2 i t).symm)
    (by
      intro t
      rw [hL₁l, hclasp]
      ext l
      fin_cases l <;> simp [claspCurve, hξu, hμu])
  refine ⟨L₂, hiso₁.trans hiso₂, fun i θ => ?_, fun θ => ?_⟩
  · rw [hL₂c, hL₁0, hL₁1]
  · rw [hL₂l]
    have e1 : r / ρ * (ρ * cos θ) = r * cos θ := by
      field_simp
    have e2 : r / ρ * (ρ * sin θ) = r * sin θ := by
      field_simp
    ext l
    fin_cases l
    · show (1 - 1) * ξ (ρ * cos θ) + 1 * (xc + r / ρ * (ρ * cos θ)) = xc + r * cos θ
      rw [e1]
      ring
    · show y₀ + 1 * κ * (((1 - 1) * μ (ρ * cos θ) + 1 * (r / ρ)) * (ρ * sin θ)) =
        y₀ + κ * (r * sin θ)
      rw [sub_self, zero_mul, zero_add, one_mul, one_mul, e2]
    · show ((1 - 1) * μ (ρ * cos θ) + 1 * (r / ρ)) * (ρ * sin θ) = r * sin θ
      rw [sub_self, zero_mul, zero_add, one_mul, e2]

end ClaspPosition

end Diagram
