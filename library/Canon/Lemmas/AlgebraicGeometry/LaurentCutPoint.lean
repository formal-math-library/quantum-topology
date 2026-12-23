import Canon.Lemmas.AlgebraicGeometry.LaurentRealPoint
import Mathlib.AlgebraicGeometry.Birational.Birational

/-!
# A chart of the torus that is not defined at a positive point

The open subset `{x ≠ 1}` of the torus `Spec ℚ[x^±¹]` of rank one is dense, and the chart
`𝔾_m¹ ⇢ {x ≠ 1}` that is the identity where it is defined is a birational isomorphism. It is not
defined at the point `x = 1`: a morphism to `{x ≠ 1}` that is the identity on a dense open subset
is the identity on its whole domain. The real point `x = 1` has a positive coordinate, so this
chart is regular on the complement of the zeros of no Laurent polynomial with non-negative
coefficients.

* `openV`: the open subset `{x ≠ 1}`.
* `cutChart`: the chart `𝔾_m¹ ⇢ {x ≠ 1}`.
* `closedPoint_one_notMem_domain`: the chart is not defined at the point `x = 1`.
* `pointAt_apply`: the real point with coordinates `u` lies over the point `x = u`.
-/

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.LaurentRealPoint

/-- The Laurent polynomial `x - 1` in one variable. -/
def xSubOne : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ) - 1

/-- The value of `x - 1` at `x = u`. -/
theorem evalAt_xSubOne (u : Fin 1 → ℝˣ) : evalAt u xSubOne = u 0 - 1 := by
  rw [xSubOne, map_sub, map_one, evalAt_x]

/-- The open subset `{x ≠ 1}` of the torus of rank one. -/
def openV : (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).Opens :=
  (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).basicOpen ((Scheme.ΓSpecIso _).inv.hom xSubOne)

/-- The point `x = u` lies in `{x ≠ 1}` exactly when `u ≠ 1`. -/
theorem closedPoint_mem_openV_iff (u : Fin 1 → ℝˣ) : closedPoint u ∈ openV ↔ (u 0 : ℝ) ≠ 1 := by
  rw [openV, basicOpen_eq_of_affine]
  change ¬ evalAt u xSubOne = 0 ↔ _
  rw [evalAt_xSubOne, sub_eq_zero]

/-- The point `x = -1` lies in `{x ≠ 1}`. -/
theorem closedPoint_neg_one_mem_openV : closedPoint (fun _ => -1) ∈ openV :=
  (closedPoint_mem_openV_iff _).mpr (by norm_num)

instance : Nonempty openV := ⟨⟨_, closedPoint_neg_one_mem_openV⟩⟩

/-- The open subset `{x ≠ 1}` is dense in the torus of rank one. -/
theorem dense_openV : Dense (openV : Set (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ))))) :=
  openV.2.dense ⟨_, closedPoint_neg_one_mem_openV⟩

/-- The chart `𝔾_m¹ ⇢ {x ≠ 1}` that is the identity where it is defined. -/
def cutChart : (Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).PartialIso openV.toScheme :=
  (openV.partialIsoOfDense dense_openV).symm

/-- The chart `𝔾_m¹ ⇢ {x ≠ 1}` is not defined at the point `x = 1`: a morphism to `{x ≠ 1}`
that is the identity on a dense open subset is the identity on its whole domain, and so does not
take the value `x = 1`. -/
theorem closedPoint_one_notMem_domain :
    closedPoint (fun _ => 1) ∉ cutChart.toRationalMap.domain := by
  intro hmem
  obtain ⟨g, hg, hgeq⟩ := Scheme.RationalMap.mem_domain.mp hmem
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hgeq
  have : IsDominant ((Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).homOfLE hWl) :=
    Opens.isDominant_homOfLE hW hWl
  have key : g.hom ≫ openV.ι = g.domain.ι := by
    apply ext_of_isDominant ((Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).homOfLE hWl)
    have hc : cutChart.toPartialMap.hom = 𝟙 openV.toScheme :=
      (by simp : openV.toScheme.topIso.inv ≫ (⊤ : openV.toScheme.Opens).ι = 𝟙 _)
    have e' : ((Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).homOfLE hWl ≫ g.hom) ≫ openV.ι =
        ((Spec (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).homOfLE (show W ≤ openV from hWr) ≫
          𝟙 openV.toScheme) ≫ openV.ι := by
      have := congrArg (· ≫ openV.ι) e
      rwa [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom, hc] at this
    simpa using e'
  let p : g.domain.toScheme := ⟨closedPoint fun _ => 1, hg⟩
  have h1 : openV.ι (g.hom p) = closedPoint fun _ => 1 := by
    rw [← Scheme.Hom.comp_apply, key]
    rfl
  have hmemV : closedPoint (fun _ => 1) ∈ openV := by
    rw [← h1]
    exact (g.hom p).2
  exact (closedPoint_mem_openV_iff _).mp hmemV rfl

/-- The real point with coordinates `u` lies over the point `x = u` of the torus. -/
theorem pointAt_apply {n : ℕ} (u : Fin n → ℝˣ) (x : Spec (.of ℝ)) :
    pointAt u x = closedPoint u := by
  apply PrimeSpectrum.ext
  change Ideal.comap (evalAt u) x.asIdeal = RingHom.ker (evalAt u)
  have := x.isPrime
  rw [Ideal.eq_bot_of_prime x.asIdeal, RingHom.ker_eq_comap_bot]

end AlgebraicGeometry.LaurentRealPoint
