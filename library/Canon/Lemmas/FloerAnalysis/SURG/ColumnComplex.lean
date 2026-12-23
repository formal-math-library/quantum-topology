/-
The line i = 0 of a full knot complex as a filtered hat complex.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.FloerAnalysis.ALG.LevelPieces
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseCount

/-!
# The line `i = 0` of a full knot complex

The basis elements `[x, 0]` of a full knot complex span a finitely generated filtered complex, the
knot filtration on the hat complex, filtered by the Alexander grading.  Its part on one level is
the complex of the point `(0, a)` of the plane.

## Main definitions and results

* `FloerAnalysis.Surgery.columnComplex`: this filtered complex.
* `FloerAnalysis.Surgery.finrank_levelPiece_columnComplex`: its pieces are the points.
-/

namespace FloerAnalysis.Surgery

open HeegaardFloer KnotFloer Finsupp Module

variable {G : Type} [Finite G] (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2))
  (A M : G → ℤ)

/-- The differential of the line `i = 0`, on its generators. -/
noncomputable def columnDifferential : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2) :=
  lcomapDomain (fun x => (x, (0 : ℤ))) (fun _ _ h => (Prod.ext_iff.1 h).1) ∘ₗ D ∘ₗ
    lmapDomain (ZMod 2) (ZMod 2) fun x => (x, (0 : ℤ))

omit [Finite G] in
/-- The entries of the differential of the line `i = 0`. -/
theorem columnDifferential_single (x y : G) :
    columnDifferential D (single x 1) y = D (single (x, 0) 1) (y, 0) := by
  rw [columnDifferential, LinearMap.comp_apply, LinearMap.comp_apply, lmapDomain_apply,
    mapDomain_single]
  rfl

variable (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)

omit [Finite G] in
include hD hfil in
/-- The differential of the line `i = 0` squares to zero. -/
theorem columnDifferential_sq : columnDifferential D ∘ₗ columnDifferential D = 0 := by
  classical
  refine Counts.ext_entries fun x z => ?_
  rw [LinearMap.comp_apply, Counts.apply_eq_sum_support, LinearMap.zero_apply, Finsupp.zero_apply]
  simp only [columnDifferential_single]
  rw [← Finset.sum_image (f := fun p : G × ℤ => D (single (x, (0 : ℤ)) 1) p *
    D (single p 1) (z, 0)) (g := fun y : G => (y, (0 : ℤ)))
    (fun _ _ _ _ h => (Prod.ext_iff.1 h).1)]
  refine sum_coeff_mul_eq_zero hD (x, 0) (z, 0) _ fun p h1 h2 => ?_
  obtain ⟨y, b⟩ := p
  have := (hfil _ _ h1).1
  have := (hfil _ _ h2).1
  obtain rfl : b = 0 := by dsimp at *; omega
  exact Finset.mem_image.2 ⟨y, mem_support_iff.2 (by rw [columnDifferential_single]; exact h1), rfl⟩

/-- **The line `i = 0` of a full knot complex**, with the Maslov grading and the levels given by
the Alexander grading. -/
noncomputable def columnComplex : GridConcordance.FilteredComplex where
  Generator := G
  finite_generator := inferInstance
  maslov := M
  level := A
  d := columnDifferential D
  d_comp_d := columnDifferential_sq D A hD hfil
  maslov_of_mem_support x y hy := by
    rw [Finsupp.mem_support_iff, columnDifferential_single] at hy
    simpa using hdeg _ _ hy
  level_le_of_mem_support x y hy := by
    rw [Finsupp.mem_support_iff, columnDifferential_single] at hy
    simpa using (hfil _ _ hy).2

omit [Finite G] in
/-- The part of the line `i = 0` on the level `a` is the point `(0, a)`. -/
theorem finrank_levelPiece_columnComplex (a : ℤ) :
    finrank (ZMod 2) (differentialHomology
      (levelComponent A A {a} (columnDifferential D))) =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} := by
  let e : {x : G // A x ∈ ({a} : Set ℤ)} ≃
      (regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = a} : Set (G × ℤ)) :=
    { toFun := fun x => ⟨(x.1, 0), rfl, show (0 : ℤ) + A x.1 = a by rw [zero_add]; exact x.2⟩
      invFun := fun p => ⟨(p : G × ℤ).1, show A (p : G × ℤ).1 = a by
        have h1 : (p : G × ℤ).2 = 0 := p.2.1
        have h2 : (p : G × ℤ).2 + A (p : G × ℤ).1 = a := p.2.2
        omega⟩
      left_inv := fun x => rfl
      right_inv := fun p => Subtype.ext (Prod.ext rfl p.2.1.symm) }
  refine (homologyEquivOfEquiv (Finsupp.domLCongr (R := ZMod 2) e)
    (Counts.ext_entries fun x q => ?_)).finrank_eq
  obtain ⟨q, rfl⟩ := e.surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, domLCongr_apply,
    domCongr_apply, equivMapDomain_apply, equivMapDomain_single, Equiv.symm_apply_apply,
    projection_single_apply, levelComponent_single, columnDifferential_single]
  rfl

end FloerAnalysis.Surgery
