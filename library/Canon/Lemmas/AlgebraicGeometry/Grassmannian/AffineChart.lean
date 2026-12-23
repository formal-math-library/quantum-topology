import Canon.Lemmas.AlgebraicGeometry.Grassmannian.LineCharts

/-!
# The charts of the Grassmannian are affine spaces

For an injective list `J` of `d` letters the chart of the Plücker coordinate `J` has as ring the
polynomials in the entries `(a, i)`, `i ∉ range J`, of the `d × ι` matrix whose columns `J` form
the identity.

## Main definitions

* `Grassmannian.ChartVariables`: the entries off the columns of the chart.
* `Grassmannian.normalMatrix`: the matrix in those entries.
* `Grassmannian.chartEquiv`: the polynomials in them are the ring of the chart.
-/

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial

universe u v

noncomputable section

namespace Grassmannian

/-- The entries of a `d × ι` matrix off the columns `J`. -/
abbrev ChartVariables {ι : Type u} {d : ℕ} (J : Fin d → ι) : Type u :=
  Fin d × {i // i ∉ Set.range J}

variable (k : Type u) [CommRing k] {ι : Type u} {d : ℕ} (J : Fin d → ι)

open scoped Classical in
/-- The matrix with the identity in the columns `J` and variables elsewhere. -/
def normalMatrix : Matrix (Fin d) ι (MvPolynomial (ChartVariables J) k) :=
  Matrix.of fun a i => if h : i ∈ Set.range J then (if J a = i then 1 else 0) else X (a, ⟨i, h⟩)

variable {k J}

theorem normalMatrix_apply (a : Fin d) {i : ι} (h : i ∉ Set.range J) :
    normalMatrix k J a i = X (a, ⟨i, h⟩) := by
  simp only [normalMatrix, Matrix.of_apply, dif_neg h]

theorem normalMatrix_submatrix (hJ : Function.Injective J) :
    (normalMatrix k J).submatrix id J = 1 := by
  classical
  ext a b
  simp only [Matrix.submatrix_apply, id, normalMatrix, Matrix.of_apply,
    dif_pos (Set.mem_range_self b), Matrix.one_apply, hJ.eq_iff]

theorem isUnit_eval_normalMatrix (hJ : Function.Injective J) :
    IsUnit (eval (k := k) (normalMatrix k J) (coordinate J)) :=
  isUnit_eval_coordinate (by rw [normalMatrix_submatrix hJ, Matrix.det_one]; exact isUnit_one)

theorem map_normalMatrix_chartEntries (hJ : Function.Injective J) :
    (normalMatrix k J).map (MvPolynomial.aeval fun p : ChartVariables J =>
      chartMatrix (k := k) J p.1 p.2.1) = chartMatrix J := by
  classical
  ext a i
  by_cases h : i ∈ Set.range J
  · obtain ⟨b, rfl⟩ := h
    have e := congrFun (congrFun (chartMatrix_submatrix (k := k) (J := J)) a) b
    simp only [Matrix.submatrix_apply, id] at e
    rw [e]
    rcases eq_or_ne a b with rfl | hne
    · simp [normalMatrix]
    · simp [normalMatrix, hne, hJ.ne hne]
  · rw [Matrix.map_apply, normalMatrix_apply _ h, MvPolynomial.aeval_X]

variable (k) in
/-- The ring of the chart of an injective list of columns is the ring of polynomials in the entries
off these columns. -/
def chartEquiv (hJ : Function.Injective J) :
    MvPolynomial (ChartVariables J) k ≃ₐ[k] Away (grading k ι d) (coordinate (k := k) J) :=
  AlgEquiv.ofAlgHom (MvPolynomial.aeval fun p => chartMatrix J p.1 p.2.1)
    (liftPoint (normalMatrix k J) (isUnit_eval_normalMatrix hJ))
    (algHom_ext_chartMatrix (by
      rw [AlgHom.coe_comp, ← Matrix.map_map]
      rw [map_liftPoint_chartMatrix (k := k) (normalMatrix k J)
        (by rw [normalMatrix_submatrix hJ, Matrix.det_one]; exact isUnit_one),
        normalMatrix_submatrix hJ, inv_one, Matrix.one_mul, map_normalMatrix_chartEntries hJ]
      simp))
    (MvPolynomial.algHom_ext fun p => by
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, AlgHom.id_apply]
      have e := congrFun (congrFun (map_liftPoint_chartMatrix (k := k) (normalMatrix k J)
        (J := J) (by rw [normalMatrix_submatrix hJ, Matrix.det_one]; exact isUnit_one)) p.1) p.2.1
      simp only [normalMatrix_submatrix hJ, inv_one, Matrix.one_mul, Matrix.map_apply] at e
      rw [e, normalMatrix_apply _ p.2.2])

theorem chartEquiv_X (hJ : Function.Injective J) (p : ChartVariables J) :
    chartEquiv k hJ (X p) = chartMatrix J p.1 p.2.1 :=
  MvPolynomial.aeval_X _ p

/-- The equivalence carries the matrix in the variables to the matrix of the chart. -/
theorem map_chartEquiv_normalMatrix (hJ : Function.Injective J) :
    (normalMatrix k J).map (chartEquiv k hJ) = chartMatrix J :=
  map_normalMatrix_chartEntries hJ

end Grassmannian
