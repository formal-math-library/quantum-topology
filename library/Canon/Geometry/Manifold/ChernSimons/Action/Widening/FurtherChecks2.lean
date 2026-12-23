import Canon.Geometry.Manifold.ChernSimons.Action

open Complex
open scoped Manifold ContDiff

namespace ChernSimons.FurtherChecks2

variable {𝔤 ι : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [Fintype ι]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

omit [Fintype ι] in
/-- The invariant form `Tr` of a `ChernSimons.GaugeTrace` moves a bracket across:
`Tr(X [Y, Z]) = Tr([X, Y] Z)`, from `tr.isSymm` and `tr.lieInvariant`.
Plumbing for `re_csForm`; no printed source.
Catalogue: qt-def-chern-simons-invariant-4. -/
theorem form_lie (tr : GaugeTrace 𝔤 ι) (X Y Z : 𝔤) :
    tr.form X ⁅Y, Z⁆ = tr.form ⁅X, Y⁆ Z := by
  rw [tr.isSymm.eq X, tr.lieInvariant Y Z X, ← lie_skew Y X, map_neg, neg_neg]
  exact tr.isSymm.eq _ _

/-- `Tr(Σ_a p^a T_a, Σ_b q^b T_b) = Σ_{a,b} p^a q^b Tr(T_a T_b)` for the generators of a
`ChernSimons.GaugeTrace`.
Plumbing for `re_csForm`; no printed source.
Catalogue: qt-def-chern-simons-invariant-4. -/
theorem form_sum_sum (tr : GaugeTrace 𝔤 ι) (p q : ι → ℝ) :
    tr.form (∑ a, p a • tr.basis a) (∑ b, q b • tr.basis b) =
      ∑ a, ∑ b, p a * q b * tr.form (tr.basis a) (tr.basis b) := by
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)

/-- `Tr([Σ_a p^a T_a, Σ_b q^b T_b] Σ_c r^c T_c) = Σ_{a,b,c} p^a q^b r^c Tr([T_a, T_b] T_c)` for
the generators of a `ChernSimons.GaugeTrace`.
Used for `re_csForm`; no printed source.
Catalogue: qt-def-chern-simons-invariant-4. -/
theorem form_lie_sum (tr : GaugeTrace 𝔤 ι) (p q r : ι → ℝ) :
    tr.form ⁅∑ a, p a • tr.basis a, ∑ b, q b • tr.basis b⁆ (∑ c, r c • tr.basis c) =
      ∑ a, ∑ b, ∑ c, p a * q b * r c * tr.form ⁅tr.basis a, tr.basis b⁆ (tr.basis c) := by
  simp only [sum_lie, lie_sum, smul_lie, lie_smul, map_sum, LinearMap.sum_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  calc _ = ∑ c, ∑ a, ∑ b, p a * q b * r c * tr.form ⁅tr.basis a, tr.basis b⁆ (tr.basis c) :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm.trans
          (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring)
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm)

/-- The real part of the Chern–Simons 3-form `ChernSimons.csForm` of `A = w + i e` at
`(u, v, z)` is `Tr(w∧dw) − Tr(e∧de) + ⅔ Tr(w∧w∧w) − 2 Tr(w∧e∧e)` at `(u, v, z)`. Here
`W = Σ_a w^a T_a`, `E = Σ_a e^a T_a` are the `𝔤`-valued forms of `w`, `e`, `dW = Σ_b dw^b T_b`,
`dE = Σ_b de^b T_b` (`dw`, `de` are `dForm`, junk off smoothness);
`Tr(α∧β)(u, v, z) = Tr(α(u) β(v, z)) − Tr(α(v) β(u, z)) + Tr(α(z) β(u, v))`
for a 1-form `α` and a 2-form `β`, and `(α∧α)(s, t) = [α(s), α(t)]`, as in `csForm`. The
proof uses `tr.isSymm` and `tr.lieInvariant`.
See more: gukov-a-polynomial, §1.2, prose after eq. (1.5).
Pointwise only; nothing is said of the integral.
Catalogue: qt-def-chern-simons-invariant-4. -/
theorem re_csForm (tr : GaugeTrace 𝔤 ι) (w e : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] (ι → ℝ))
    (x : M) (u v z : TangentSpace (𝓡 3) x) :
    let W : TangentSpace (𝓡 3) x → 𝔤 := fun t ↦ ∑ a, w x t a • tr.basis a
    let E : TangentSpace (𝓡 3) x → 𝔤 := fun t ↦ ∑ a, e x t a • tr.basis a
    let dW : TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → 𝔤 :=
      fun s t ↦ ∑ b, dForm w x s t b • tr.basis b
    let dE : TangentSpace (𝓡 3) x → TangentSpace (𝓡 3) x → 𝔤 :=
      fun s t ↦ ∑ b, dForm e x s t b • tr.basis b
    (csForm tr ⟨w, e⟩ x u v z).re =
      (tr.form (W u) (dW v z) - tr.form (W v) (dW u z) + tr.form (W z) (dW u v)) -
        (tr.form (E u) (dE v z) - tr.form (E v) (dE u z) + tr.form (E z) (dE u v)) +
        2 / 3 * (tr.form (W u) ⁅W v, W z⁆ - tr.form (W v) ⁅W u, W z⁆ +
          tr.form (W z) ⁅W u, W v⁆) -
        2 * (tr.form (W u) ⁅E v, E z⁆ - tr.form (W v) ⁅E u, E z⁆ +
          tr.form (W z) ⁅E u, E v⁆) := by
  intro W E dW dE
  have h1 : tr.form (W u) ⁅W v, W z⁆ = tr.form ⁅W u, W v⁆ (W z) := form_lie tr _ _ _
  have h2 : tr.form (W v) ⁅W u, W z⁆ = -tr.form ⁅W u, W v⁆ (W z) := by
    rw [form_lie, ← lie_skew, map_neg, LinearMap.neg_apply]
  have h3 : tr.form (W z) ⁅W u, W v⁆ = tr.form ⁅W u, W v⁆ (W z) := tr.isSymm.eq _ _
  have h4 : tr.form (W u) ⁅E v, E z⁆ = tr.form ⁅W u, E v⁆ (E z) := form_lie tr _ _ _
  have h5 : tr.form (W v) ⁅E u, E z⁆ = -tr.form ⁅E u, W v⁆ (E z) := by
    rw [form_lie, ← lie_skew, map_neg, LinearMap.neg_apply]
  have h6 : tr.form (W z) ⁅E u, E v⁆ = tr.form ⁅E u, E v⁆ (W z) := tr.isSymm.eq _ _
  rw [h1, h2, h3, h4, h5, h6]
  simp only [W, E, dW, dE, form_sum_sum, form_lie_sum, csForm, GaugeField.coeff, re_sum, add_re,
    sub_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat, im_sum, add_im, sub_im,
    mul_im]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  conv_rhs => rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun c _ ↦ by ring

end ChernSimons.FurtherChecks2
