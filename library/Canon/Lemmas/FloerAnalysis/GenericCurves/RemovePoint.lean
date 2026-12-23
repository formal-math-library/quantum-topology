/-
Removing a point from the unordered tuples of a holomorphic family is holomorphic.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Removing a point from a tuple

If the point `p y` belongs to the tuple `f y` for all `y`, and `f` and `p` are holomorphic, the
tuples of the other points are a holomorphic function of `y`, also where `p y` is a multiple point.
In polynomial coordinates a point is removed by division by a linear factor, and the coefficients
of the quotient are polynomials in those of the dividend and the root.

## Main results

* `FloerAnalysis.GenericCurves.coefficients_eq_quotientCoefficients`: the coordinates of the tuple
  without the point.
* `FloerAnalysis.GenericCurves.contMDiffAt_of_points_eq_cons`: removing a point is holomorphic.
-/

open Filter Polynomial SymmetricProductSpace Topology

open scoped Manifold ContDiff

namespace FloerAnalysis.GenericCurves

variable {d : ℕ}

/-- The lower coefficients of the quotient of the monic polynomial with the lower coefficients
`a.1` by the linear factor `X - a.2`. -/
noncomputable def quotientCoefficients (d : ℕ) (a : (Fin (d + 1) → ℂ) × ℂ) : Fin d → ℂ :=
  fun i => (monicPolynomial a.1 /ₘ (X - C a.2)).coeff i

theorem contDiff_quotientCoefficients {n : ℕ∞ω} : ContDiff ℂ n (quotientCoefficients d) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [quotientCoefficients, coeff_divByMonic_X_sub_C, natDegree_monicPolynomial]
  refine ContDiff.sum fun j _ => ?_
  simp only [monicPolynomial, coeff_add, finsetSum_coeff, coeff_C_mul_X_pow, coeff_X_pow]
  refine (contDiff_snd.pow _).mul (contDiff_const.add (ContDiff.sum fun k _ => ?_))
  split_ifs
  · exact (contDiff_apply ℂ ℂ k).comp contDiff_fst
  · exact contDiff_const

variable {S : Type*} [TopologicalSpace S]

/-- In coordinates a point is removed by division by a linear factor. -/
theorem coefficients_eq_quotientCoefficients {s : SymmetricProductSpace S (d + 1)} {p : S}
    {t : SymmetricProductSpace S d} (h : points s = p ::ₘ points t) (f : S → ℂ) :
    coefficients f t = quotientCoefficients d (coefficients f s, f p) := by
  funext i
  rw [quotientCoefficients, monicPolynomial_coefficients, h, Multiset.map_cons, Multiset.prod_cons,
    mul_divByMonic_cancel_left _ (monic_X_sub_C _), coefficients]

theorem exists_points_eq_cons {s : SymmetricProductSpace S (d + 1)} {p : S} (hp : p ∈ points s) :
    ∃ t : SymmetricProductSpace S d, points s = p ::ₘ points t := by
  obtain ⟨T, hT⟩ := Multiset.exists_cons_of_mem hp
  have h := card_points s
  rw [hT, Multiset.card_cons, add_left_inj] at h
  exact ⟨(⟨T, h⟩ : Sym S d), hT⟩

/-- **Removing a point is holomorphic**, also from tuples that contain it several times. -/
theorem contMDiffAt_of_points_eq_cons [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℂ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → SymmetricProductSpace S (d + 1)} {p : M → S} {t : M → SymmetricProductSpace S d}
    {m : M} (hf : ContMDiffAt I 𝓘(ℂ, Fin (d + 1) → ℂ) ω f m) (hp : ContMDiffAt I 𝓘(ℂ) ω p m)
    (ht : ∀ᶠ y in 𝓝 m, points (f y) = p y ::ₘ points (t y)) :
    ContMDiffAt I 𝓘(ℂ, Fin d → ℂ) ω t m := by
  obtain ⟨φ, hφ, h⟩ := exists_mem_maximalAtlas_forall_mem_source (f m)
  have h₁ : p m ∈ φ.source := h _ (by
    rw [ht.self_of_nhds]
    exact Multiset.mem_cons_self _ _)
  have h₂ : t m ∈ (chart φ).source := fun x hx => h _ (by
    rw [ht.self_of_nhds]
    exact Multiset.mem_cons_of_mem hx)
  have hc : ContMDiffAt I 𝓘(ℂ, Fin d → ℂ) ω
      (fun y => quotientCoefficients d (chart φ (f y), φ (p y))) m :=
    (contDiff_quotientCoefficients (n := ω)).contMDiff.contMDiffAt.comp m
      ((((contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
        (chart_mem_atlas_symmetricProduct hφ))).contMDiffAt
          ((chart φ).open_source.mem_nhds h)).comp m hf).prodMk_space
            (((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
              (φ.open_source.mem_nhds h₁)).comp m hp))
  have h₃ : quotientCoefficients d (chart φ (f m), φ (p m)) = chart φ (t m) :=
    (coefficients_eq_quotientCoefficients ht.self_of_nhds φ).symm
  refine (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
    (chart_mem_atlas_symmetricProduct hφ))).contMDiffAt ((chart φ).open_target.mem_nhds
      (h₃ ▸ (chart φ).map_source h₂))).comp m hc).congr_of_eventuallyEq ?_
  filter_upwards [ht,
    hf.continuousAt.eventually_mem ((chart φ).open_source.mem_nhds h)] with y hy hy'
  have h₄ : t y ∈ (chart φ).source := fun x hx => hy' _ (by
    rw [hy]
    exact Multiset.mem_cons_of_mem hx)
  exact ((chart φ).left_inv h₄).symm.trans
    (congrArg _ (coefficients_eq_quotientCoefficients hy φ))

end FloerAnalysis.GenericCurves
