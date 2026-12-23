import Canon.Lemmas.ComplementaryLemmas.PolynomialForms.Coefficients
import Canon.Lemmas.DerivedGeometry.EtaleLift.IntervalIntegral

/-!
# Affine functions and primitives of polynomial one-forms

An affine function on a simplex is determined by its values at the vertices. Over a `ℚ`-algebra a
closed one-form of total degree at most `p` on a simplex is the differential of a function of total
degree at most `p`, and a function with differential zero is constant.
-/

universe u

open DerivedGeometry DerivedGeometry.PolynomialForm

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

variable {R S : Type u} [CommRing R] [CommRing S] {m n : ℕ}

/-! ### Values at vertices -/

/-- The value of a function at a vertex. -/
theorem vertexValue_algebraMap (j : Fin (m + 1)) (p : MvPolynomial (Fin m) R) :
    vertexValue j (algebraMap _ (PolynomialForm R m) p) =
      MvPolynomial.aeval (fun i : Fin m => if i.succ = j then (1 : R) else 0) p := by
  show MvPolynomial.aeval _ (ExteriorAlgebra.algebraMapInv (algebraMap _ _ p)) = _
  rw [ExteriorAlgebra.algebraMap_leftInverse _ p]

/-- A barycentric coordinate is one at its vertex and zero at the others. -/
theorem vertexValue_vertexCoordinate (j l : Fin (m + 1)) :
    vertexValue j (algebraMap _ (PolynomialForm R m) (vertexCoordinate (k := R) l)) =
      if l = j then 1 else 0 := by
  rw [vertexValue_algebraMap]
  cases l using Fin.cases with
  | zero =>
    have h : (vertexCoordinate 0 : MvPolynomial (Fin m) R) = 1 - ∑ i, MvPolynomial.X i := rfl
    rw [h, map_sub, map_one, map_sum]
    simp only [MvPolynomial.aeval_X]
    cases j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_inj, (Fin.succ_ne_zero j).symm]
  | succ l => rw [vertexCoordinate_succ, MvPolynomial.aeval_X]

/-- A differential has no value at a vertex. -/
theorem vertexValue_dt (j : Fin (m + 1)) (i : Fin m) :
    vertexValue j (dt i : PolynomialForm R m) = 0 := by
  rw [dt_eq_d, vertexValue_d]

/-- The value at a vertex of the pullback of a form. -/
theorem vertexValue_pullback (θ : Fin (n + 1) → Fin (m + 1)) (j : Fin (n + 1))
    (x : PolynomialForm R m) : vertexValue j (pullback θ x) = vertexValue (θ j) x := by
  induction x using induction' with
  | hmap p =>
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, AlgHom.commutes,
        AlgHom.commutes, AlgHom.commutes]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, ← vertexCoordinate_succ,
        vertexValue_vertexCoordinate, pullback_algebraMap, coordinateMap_vertexCoordinate, map_sum,
        map_sum]
      simp [vertexValue_vertexCoordinate, eq_comm]
  | hdt i => rw [pullback_dt, vertexValue_d, vertexValue_dt]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

/-- The value at a vertex after a change of coefficients. -/
theorem vertexValue_mapCoeff (φ : R →+* S) (j : Fin (m + 1)) (x : PolynomialForm R m) :
    vertexValue j (mapCoeff φ x) = φ (vertexValue j x) := by
  induction x using induction' with
  | hmap p =>
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply, mapCoeff_algebraMap',
        AlgHom.commutes, AlgHom.commutes]
      rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, hp, mapCoeff_algebraMap, MvPolynomial.map_X,
        ← vertexCoordinate_succ, vertexValue_vertexCoordinate, ← vertexCoordinate_succ,
        vertexValue_vertexCoordinate]
      split_ifs <;> simp
  | hdt i => rw [mapCoeff_dt, vertexValue_dt, vertexValue_dt, map_zero]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

/-! ### Affine functions -/

/-- The affine function on the simplex with given values at the vertices. -/
def affineFunction (c : Fin (m + 1) → R) : PolynomialForm R m :=
  ∑ j, c j • algebraMap (MvPolynomial (Fin m) R) _ (vertexCoordinate j)

/-- An affine function has the given values at the vertices. -/
theorem vertexValue_affineFunction (c : Fin (m + 1) → R) (j : Fin (m + 1)) :
    vertexValue j (affineFunction c) = c j := by
  simp [affineFunction, map_sum, vertexValue_vertexCoordinate]

/-- An affine function with equal values at the vertices is constant. -/
theorem affineFunction_const (r : R) :
    affineFunction (fun _ : Fin (m + 1) => r) = algebraMap R _ r := by
  rw [affineFunction, ← Finset.smul_sum, ← map_sum, sum_vertexCoordinate, map_one,
    Algebra.algebraMap_eq_smul_one]

/-- The difference of two affine functions. -/
theorem affineFunction_sub (c c' : Fin (m + 1) → R) :
    affineFunction (c - c') = affineFunction c - affineFunction c' := by
  simp only [affineFunction, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]

/-- The pullback of an affine function along a map of vertices is affine. -/
theorem pullback_affineFunction (θ : Fin (n + 1) → Fin (m + 1)) (c : Fin (m + 1) → R) :
    pullback θ (affineFunction c) = affineFunction (c ∘ θ) := by
  rw [affineFunction, affineFunction, map_sum]
  simp only [map_smul, pullback_algebraMap, coordinateMap_vertexCoordinate, map_sum,
    Finset.smul_sum]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := θ)
    (f := fun j => (c ∘ θ) j • algebraMap (MvPolynomial (Fin n) R) _ (vertexCoordinate j))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  rw [Function.comp_apply, (Finset.mem_filter.1 hj).2]

/-- An affine function after a change of coefficients. -/
theorem mapCoeff_affineFunction (φ : R →+* S) (c : Fin (m + 1) → R) :
    mapCoeff φ (affineFunction c) = affineFunction (φ ∘ c) := by
  rw [affineFunction, affineFunction, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mapCoeff_smul, mapCoeff_algebraMap, map_vertexCoordinate, Function.comp_apply]

/-- An affine function has total degree at most one. -/
theorem affineFunction_mem_affineForms (c : Fin (m + 1) → R) :
    affineFunction c ∈ affineForms R m :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (vertexCoordinate_mem_affineForms j)

/-- A function is a form of degree zero. -/
theorem algebraMap_mem_form (p : MvPolynomial (Fin m) R) :
    algebraMap _ (PolynomialForm R m) p ∈ form R m 0 := by
  show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 0
  rw [pow_zero]
  exact Submodule.algebraMap_mem p

/-- An affine function is a form of degree zero. -/
theorem affineFunction_mem_form (c : Fin (m + 1) → R) : affineFunction c ∈ form R m 0 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (algebraMap_mem_form _)

/-- A constant has differential zero. -/
theorem d_algebraMap' (r : R) : d (algebraMap R (PolynomialForm R m) r) = 0 := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), d_algebraMap,
    MvPolynomial.algebraMap_eq, gradient_C, map_zero]

/-- The differential of an affine function does not change when a constant is subtracted. -/
theorem d_affineFunction_sub_const (c : Fin (m + 1) → R) (r : R) :
    d (affineFunction fun j => c j - r) = d (affineFunction c) := by
  have h : (fun j => c j - r) = c - fun _ => r := rfl
  rw [h, affineFunction_sub, affineFunction_const, map_sub, d_algebraMap', sub_zero]

/-- The product of the differentials of two affine functions with proportional values. -/
theorem d_affineFunction_mul_eq_zero (c c' : Fin (m + 1) → R)
    (h : ∀ i j, c i * c' j = c j * c' i) :
    d (affineFunction c) * d (affineFunction c') = 0 := by
  have hι (p q : MvPolynomial (Fin m) R) :
      d (algebraMap _ (PolynomialForm R m) p) * d (algebraMap _ _ q) +
        d (algebraMap _ _ q) * d (algebraMap _ _ p) = 0 := by
    rw [d_algebraMap, d_algebraMap]
    exact ExteriorAlgebra.ι_add_mul_swap _ _
  simp only [affineFunction, map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm]
  refine sum_sum_eq_zero_of_alternating _ (fun i => ?_) fun i j => ?_
  · rw [d_algebraMap, ExteriorAlgebra.ι_sq_zero, smul_zero]
  · rw [h j i, ← smul_add, hι, smul_zero]

/-! ### Primitives -/

/-- The contraction to a vertex does not raise the total degree. -/
theorem contraction_mem_totalDegreeLE (v : Fin (m + 1)) {p : ℕ} {x : PolynomialForm R m}
    (hx : x ∈ totalDegreeLE R m p) : contraction v x ∈ totalDegreeLE R m p := by
  have key : ∀ x ∈ affineForms R m, contraction v x ∈ affineForms R m := fun x hx => by
    refine affineForms_induction (C := fun x => contraction v x ∈ affineForms R m)
      (fun c => ?_) (fun i => ?_) (fun i => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) hx
    · rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), contraction_algebraMap]
      exact zero_mem _
    · rw [contraction_algebraMap]
      exact zero_mem _
    · rw [contraction_dt, centred, map_sub]
      refine sub_mem (X_mem_affineForms i) ?_
      split_ifs
      · rw [map_one]
        exact one_le_affineForms (Submodule.one_le.1 le_rfl)
      · rw [map_zero]
        exact zero_mem _
    · rw [map_add]
      exact add_mem hx hy
    · rw [map_smul]
      exact Submodule.smul_mem _ _ hx
  refine totalDegreeLE_induction (C := fun p x => contraction v x ∈ totalDegreeLE R m p)
    (fun c => ?_) (fun p x y hx hy => ?_) (fun p x y hx hy ih => ?_) hx
  · rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), contraction_algebraMap]
    exact zero_mem _
  · rw [map_add]
    exact add_mem hx hy
  · rw [contraction_mul, totalDegreeLE, pow_succ']
    exact add_mem (Submodule.mul_mem_mul (key x hx) hy)
      (Submodule.mul_mem_mul (parity_mem_affineForms hx) ih)

/-- The contraction of a function vanishes. -/
theorem contraction_of_mem_form_zero (v : Fin (m + 1)) {x : PolynomialForm R m}
    (hx : x ∈ form R m 0) : contraction v x = 0 := by
  change x ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin m) R)) ^ 0 at hx
  rw [pow_zero] at hx
  obtain ⟨p, rfl⟩ := Submodule.mem_one.1 hx
  exact contraction_algebraMap v p

/-- The contraction of a one-form is a function. -/
theorem contraction_of_mem_form_one (v : Fin (m + 1)) {x : PolynomialForm R m}
    (hx : x ∈ form R m 1) : contraction v x ∈ form R m 0 := by
  change x ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin m) R)) ^ 1 at hx
  rw [pow_one] at hx
  obtain ⟨a, rfl⟩ := hx
  rw [contraction_ι]
  exact algebraMap_mem_form _

/-- A function with differential zero is constant. -/
theorem exists_eq_algebraMap_of_d_eq_zero [Algebra ℚ R] {x : PolynomialForm R m}
    (hx : x ∈ form R m 0) (hd : d x = 0) : ∃ c : R, x = algebraMap R _ c := by
  obtain ⟨c, y, -, hy, e⟩ := exists_constant_add_boundary 0 (form R m 0 ⊓ LinearMap.ker d)
    (fun y hy => by rw [LinearMap.mem_ker.1 hy.2]; exact zero_mem _)
    (fun y hy => by rw [contraction_of_mem_form_zero 0 hy.1]; exact zero_mem _)
    (x := x) ⟨hx, hd⟩ hd
  exact ⟨c, by rw [e, LinearMap.mem_ker.1 hy.2, add_zero]⟩

/-- A closed one-form of total degree at most `p` is the differential of a function of total degree
at most `p`. -/
theorem exists_d_eq [Algebra ℚ R] {p : ℕ} {x : PolynomialForm R m} (hx : x ∈ form R m 1)
    (hp : x ∈ totalDegreeLE R m p) (hd : d x = 0) :
    ∃ f ∈ form R m 0, f ∈ totalDegreeLE R m p ∧ d f = x := by
  have h₀ : form R m 0 ⊓ totalDegreeLE R m p ≤ (form R m 0 ⊓ totalDegreeLE R m p) ⊔
      (form R m 1 ⊓ totalDegreeLE R m p ⊓ LinearMap.ker d) := le_sup_left
  have h₁ : form R m 1 ⊓ totalDegreeLE R m p ⊓ LinearMap.ker d ≤
      (form R m 0 ⊓ totalDegreeLE R m p) ⊔
        (form R m 1 ⊓ totalDegreeLE R m p ⊓ LinearMap.ker d) := le_sup_right
  obtain ⟨c, y, -, hy, e⟩ := exists_constant_add_boundary 0 ((form R m 0 ⊓ totalDegreeLE R m p) ⊔
      (form R m 1 ⊓ totalDegreeLE R m p ⊓ LinearMap.ker d))
    (fun y hy => by
      obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add, LinearMap.mem_ker.1 hg.2, add_zero]
      exact h₁ ⟨⟨d_form hf.1, d_mem_totalDegreeLE hf.2⟩, d_d f⟩)
    (fun y hy => by
      obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add, contraction_of_mem_form_zero 0 hf.1, zero_add]
      exact h₀ ⟨contraction_of_mem_form_one 0 hg.1.1, contraction_mem_totalDegreeLE 0 hg.1.2⟩)
    (h₁ ⟨⟨hx, hp⟩, hd⟩) hd
  obtain ⟨f, hf, g, hg, rfl⟩ := Submodule.mem_sup.1 hy
  rw [map_add, LinearMap.mem_ker.1 hg.2, add_zero] at e
  refine ⟨f, hf.1, hf.2, ?_⟩
  have h : algebraMap R (PolynomialForm R m) c = 0 := by
    refine Submodule.disjoint_def.1 (iSupIndep_form.pairwiseDisjoint zero_ne_one) _ ?_ ?_
    · rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R)]
      exact algebraMap_mem_form _
    · rw [eq_sub_of_add_eq e.symm]
      exact sub_mem hx (d_form hf.1)
  rw [e, h, zero_add]

end ComplementaryLemmas.PolynomialForms
