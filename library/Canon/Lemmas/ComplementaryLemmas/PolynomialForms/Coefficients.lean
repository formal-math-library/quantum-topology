import Canon.DerivedGeometry.DG.PolynomialForms

/-!
# Change of coefficients of polynomial forms

A map of commutative rings acts on the polynomial forms on a simplex through the coefficients. It
commutes with the product, the differential and the pullback along maps of vertices. The forms of
total degree at most `p`, where the coordinates and their differentials have degree one, are stable
under all these operations.
-/

universe u

open DerivedGeometry DerivedGeometry.PolynomialForm

noncomputable section

namespace ComplementaryLemmas.PolynomialForms

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {m n : ℕ}

/-- The map of polynomial forms on a simplex induced by a map `φ` of the coefficients. -/
def mapCoeff (φ : R →+* S) : PolynomialForm R m →+* PolynomialForm S m :=
  letI : Algebra (MvPolynomial (Fin m) R) (PolynomialForm S m) :=
    ((algebraMap (MvPolynomial (Fin m) S) (PolynomialForm S m)).comp
      (MvPolynomial.map φ)).toAlgebra' fun p x => Algebra.commutes (MvPolynomial.map φ p) x
  (ExteriorAlgebra.lift (MvPolynomial (Fin m) R)
    ⟨{ toFun := fun v => ExteriorAlgebra.ι _ fun i => MvPolynomial.map φ (v i)
       map_add' := fun v w => by
        rw [← map_add]
        exact congrArg _ (funext fun i => map_add _ _ _)
       map_smul' := fun p v => by
        have h : (fun i => MvPolynomial.map φ ((p • v) i)) =
            MvPolynomial.map φ p • fun i => MvPolynomial.map φ (v i) :=
          funext fun i => map_mul _ _ _
        rw [h, map_smul, Algebra.smul_def]
        rfl },
      fun v => ExteriorAlgebra.ι_sq_zero _⟩).toRingHom

theorem mapCoeff_algebraMap (φ : R →+* S) (p : MvPolynomial (Fin m) R) :
    mapCoeff φ (algebraMap _ (PolynomialForm R m) p) =
      algebraMap _ (PolynomialForm S m) (MvPolynomial.map φ p) :=
  letI : Algebra (MvPolynomial (Fin m) R) (PolynomialForm S m) :=
    ((algebraMap (MvPolynomial (Fin m) S) (PolynomialForm S m)).comp
      (MvPolynomial.map φ)).toAlgebra' fun p x => Algebra.commutes (MvPolynomial.map φ p) x
  AlgHom.commutes _ p

theorem mapCoeff_ι (φ : R →+* S) (v : Fin m → MvPolynomial (Fin m) R) :
    mapCoeff φ (ExteriorAlgebra.ι _ v) =
      ExteriorAlgebra.ι _ fun i => MvPolynomial.map φ (v i) :=
  letI : Algebra (MvPolynomial (Fin m) R) (PolynomialForm S m) :=
    ((algebraMap (MvPolynomial (Fin m) S) (PolynomialForm S m)).comp
      (MvPolynomial.map φ)).toAlgebra' fun p x => Algebra.commutes (MvPolynomial.map φ p) x
  ExteriorAlgebra.lift_ι_apply _ _ _ v

theorem mapCoeff_dt (φ : R →+* S) (i : Fin m) :
    mapCoeff φ (dt i : PolynomialForm R m) = dt i := by
  rw [dt, dt, mapCoeff_ι]
  refine congrArg _ (funext fun j => ?_)
  by_cases h : j = i
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

theorem mapCoeff_algebraMap' (φ : R →+* S) (c : R) :
    mapCoeff φ (algebraMap R (PolynomialForm R m) c) = algebraMap S (PolynomialForm S m) (φ c) := by
  rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), mapCoeff_algebraMap,
    IsScalarTower.algebraMap_apply S (MvPolynomial (Fin m) S), MvPolynomial.algebraMap_eq,
    MvPolynomial.map_C, MvPolynomial.algebraMap_eq]

theorem mapCoeff_id : mapCoeff (m := m) (RingHom.id R) = RingHom.id _ := by
  ext x
  induction x using induction' with
  | hmap p => rw [mapCoeff_algebraMap, MvPolynomial.map_id]; rfl
  | hdt i => rw [mapCoeff_dt]; rfl
  | hmul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

theorem mapCoeff_comp (ψ : S →+* T) (φ : R →+* S) (x : PolynomialForm R m) :
    mapCoeff (ψ.comp φ) x = mapCoeff ψ (mapCoeff φ x) := by
  induction x using induction' with
  | hmap p =>
    rw [mapCoeff_algebraMap, mapCoeff_algebraMap, mapCoeff_algebraMap, MvPolynomial.map_map]
  | hdt i => rw [mapCoeff_dt, mapCoeff_dt, mapCoeff_dt]
  | hmul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem mapCoeff_parity (φ : R →+* S) (x : PolynomialForm R m) :
    mapCoeff φ (parity x) = parity (mapCoeff φ x) := by
  induction x using induction' with
  | hmap p => rw [AlgHom.commutes, mapCoeff_algebraMap, AlgHom.commutes]
  | hdt i =>
    rw [mapCoeff_dt, dt, dt, parity, parity, CliffordAlgebra.involute_ι,
      CliffordAlgebra.involute_ι, map_neg]
    exact congrArg _ (mapCoeff_dt φ i)
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

theorem gradient_map (φ : R →+* S) (p : MvPolynomial (Fin m) R) :
    gradient (MvPolynomial.map φ p) = fun i => MvPolynomial.map φ (gradient p i) := by
  funext i
  rw [gradient_apply, gradient_apply, MvPolynomial.pderiv_map]

theorem mapCoeff_d (φ : R →+* S) (x : PolynomialForm R m) :
    mapCoeff φ (d x) = d (mapCoeff φ x) := by
  induction x using induction' with
  | hmap p => rw [d_algebraMap, mapCoeff_ι, mapCoeff_algebraMap, d_algebraMap, gradient_map]
  | hdt i => rw [d_dt, map_zero, mapCoeff_dt, d_dt]
  | hmul a b ha hb =>
    rw [d_mul, map_add, map_mul, map_mul, map_mul, d_mul, ha, hb, mapCoeff_parity]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem map_vertexCoordinate (φ : R →+* S) (j : Fin (m + 1)) :
    MvPolynomial.map φ (vertexCoordinate (k := R) j) = vertexCoordinate j := by
  cases j using Fin.cases with
  | zero => simp [vertexCoordinate]
  | succ i => simp [vertexCoordinate]

theorem map_coordinateMap (φ : R →+* S) (θ : Fin (n + 1) → Fin (m + 1))
    (p : MvPolynomial (Fin m) R) :
    MvPolynomial.map φ (coordinateMap θ p) = coordinateMap θ (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [coordinateMap, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, ← vertexCoordinate_succ,
      coordinateMap_vertexCoordinate, ← vertexCoordinate_succ, coordinateMap_vertexCoordinate,
      map_sum]
    simp only [map_vertexCoordinate]

theorem mapCoeff_pullback (φ : R →+* S) (θ : Fin (n + 1) → Fin (m + 1)) (x : PolynomialForm R m) :
    mapCoeff φ (pullback θ x) = pullback θ (mapCoeff φ x) := by
  induction x using induction' with
  | hmap p =>
    rw [pullback_algebraMap, mapCoeff_algebraMap, mapCoeff_algebraMap, pullback_algebraMap,
      map_coordinateMap]
  | hdt i =>
    rw [pullback_dt, mapCoeff_d, mapCoeff_algebraMap, map_coordinateMap, MvPolynomial.map_X,
      mapCoeff_dt, pullback_dt]
  | hmul a b ha hb => simp only [map_mul, ha, hb]
  | hadd a b ha hb => simp only [map_add, ha, hb]

theorem mapCoeff_form (φ : R →+* S) {i : ℕ} {x : PolynomialForm R m} (hx : x ∈ form R m i) :
    mapCoeff φ x ∈ form S m i := by
  rw [form, Submodule.restrictScalars_mem] at hx ⊢
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [mapCoeff_algebraMap]
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ 0
    rw [pow_zero]
    exact Submodule.algebraMap_mem _
  | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mem_mul v hv i x hx ih =>
    obtain ⟨v, rfl⟩ := hv
    rw [map_mul, mapCoeff_ι]
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι _) ^ (i + 1)
    rw [pow_succ']
    exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) ih

theorem mapCoeff_deg (φ : R →+* S) {a : ℤ} {x : PolynomialForm R m} (hx : x ∈ deg R m a) :
    mapCoeff φ x ∈ deg S m a := by
  obtain rfl | ⟨i, rfl, hi⟩ := mem_deg_iff.1 hx
  · rw [map_zero]; exact zero_mem _
  · exact mem_deg_iff.2 (Or.inr ⟨i, rfl, mapCoeff_form φ hi⟩)

/-! ### The total degree -/

variable (R m)

/-- The forms `c + ∑ aᵢ tᵢ + ∑ bᵢ dtᵢ` with `c`, `aᵢ` and `bᵢ` in the ring of coefficients. -/
def affineForms : Submodule R (PolynomialForm R m) :=
  1 ⊔ Submodule.span R (Set.range fun i => algebraMap (MvPolynomial (Fin m) R) _ (.X i)) ⊔
    Submodule.span R (Set.range dt)

/-- The forms of total degree at most `p`, where every `tᵢ` and every `dtᵢ` has degree one: the
sums of products of `p` forms of total degree at most one. -/
def totalDegreeLE (p : ℕ) : Submodule R (PolynomialForm R m) :=
  affineForms R m ^ p

variable {R m}

theorem one_le_affineForms : 1 ≤ affineForms R m :=
  le_sup_left.trans le_sup_left

theorem X_mem_affineForms (i : Fin m) :
    algebraMap (MvPolynomial (Fin m) R) (PolynomialForm R m) (.X i) ∈ affineForms R m :=
  Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))

theorem dt_mem_affineForms (i : Fin m) : (dt i : PolynomialForm R m) ∈ affineForms R m :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)

/-- What holds for the constants, the coordinates and their differentials and is closed under sums
and multiples holds for all forms of total degree at most one. -/
theorem affineForms_induction {C : PolynomialForm R m → Prop}
    (hc : ∀ c : R, C (algebraMap R _ c))
    (hX : ∀ i, C (algebraMap (MvPolynomial (Fin m) R) _ (.X i))) (hdt : ∀ i, C (dt i))
    (hadd : ∀ x y, C x → C y → C (x + y)) (hsmul : ∀ (c : R) x, C x → C (c • x))
    {x : PolynomialForm R m} (hx : x ∈ affineForms R m) : C x := by
  have h0 : C 0 := by simpa using hc 0
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
  clear hx hy
  refine hadd _ _ (hadd _ _ ?_ ?_) ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ha
    exact hc c
  · induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hX i
    | zero => exact h0
    | add x y _ _ hx hy => exact hadd _ _ hx hy
    | smul c x _ hx => exact hsmul c _ hx
  · induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hdt i
    | zero => exact h0
    | add x y _ _ hx hy => exact hadd _ _ hx hy
    | smul c x _ hx => exact hsmul c _ hx

theorem mapCoeff_smul (φ : R →+* S) (c : R) (x : PolynomialForm R m) :
    mapCoeff φ (c • x) = φ c • mapCoeff φ x := by
  rw [Algebra.smul_def, map_mul, mapCoeff_algebraMap', Algebra.smul_def]

theorem d_mem_affineForms {x : PolynomialForm R m} (hx : x ∈ affineForms R m) :
    d x ∈ affineForms R m := by
  refine affineForms_induction (C := fun x => d x ∈ affineForms R m)
    (fun c => ?_) (fun i => ?_) (fun i => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) hx
  · rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), d_algebraMap,
      MvPolynomial.algebraMap_eq, gradient_C, map_zero]
    exact zero_mem _
  · rw [← dt_eq_d]; exact dt_mem_affineForms i
  · rw [d_dt]; exact zero_mem _
  · rw [map_add]; exact add_mem hx hy
  · rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem parity_mem_affineForms {x : PolynomialForm R m} (hx : x ∈ affineForms R m) :
    parity x ∈ affineForms R m := by
  refine affineForms_induction (C := fun x => parity x ∈ affineForms R m)
    (fun c => ?_) (fun i => ?_) (fun i => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) hx
  · rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), AlgHom.commutes,
      ← IsScalarTower.algebraMap_apply]
    exact one_le_affineForms (Submodule.mem_one.2 ⟨c, rfl⟩)
  · rw [AlgHom.commutes]; exact X_mem_affineForms i
  · rw [dt, parity, CliffordAlgebra.involute_ι]
    exact neg_mem (dt_mem_affineForms i)
  · rw [map_add]; exact add_mem hx hy
  · rw [← IsScalarTower.algebraMap_smul (MvPolynomial (Fin m) R) c x, map_smul,
      IsScalarTower.algebraMap_smul]
    exact Submodule.smul_mem _ _ hx

theorem vertexCoordinate_mem_affineForms (j : Fin (m + 1)) :
    algebraMap (MvPolynomial (Fin m) R) (PolynomialForm R m) (vertexCoordinate j) ∈
      affineForms R m := by
  cases j using Fin.cases with
  | zero =>
    have h : (vertexCoordinate 0 : MvPolynomial (Fin m) R) = 1 - ∑ i, MvPolynomial.X i := rfl
    rw [h, map_sub, map_one, map_sum]
    exact sub_mem (one_le_affineForms (Submodule.one_le.1 le_rfl))
      (Submodule.sum_mem _ fun i _ => X_mem_affineForms i)
  | succ i => exact X_mem_affineForms i

theorem mapCoeff_mem_affineForms (φ : R →+* S) {x : PolynomialForm R m}
    (hx : x ∈ affineForms R m) : mapCoeff φ x ∈ affineForms S m := by
  refine affineForms_induction (C := fun x => mapCoeff φ x ∈ affineForms S m)
    (fun c => ?_) (fun i => ?_) (fun i => ?_) (fun x y hx hy => ?_) (fun c x hx => ?_) hx
  · rw [mapCoeff_algebraMap']
    exact one_le_affineForms (Submodule.mem_one.2 ⟨φ c, rfl⟩)
  · rw [mapCoeff_algebraMap, MvPolynomial.map_X]; exact X_mem_affineForms i
  · rw [mapCoeff_dt]; exact dt_mem_affineForms i
  · rw [map_add]; exact add_mem hx hy
  · rw [mapCoeff_smul]; exact Submodule.smul_mem _ _ hx

/-- What holds for the constants and is closed under sums and under products with a form of total
degree one on the left holds for all forms of total degree at most `p`. -/
theorem totalDegreeLE_induction {C : ℕ → PolynomialForm R m → Prop}
    (hc : ∀ c : R, C 0 (algebraMap R _ c))
    (hadd : ∀ p x y, C p x → C p y → C p (x + y))
    (hmul : ∀ p x y, x ∈ affineForms R m → y ∈ totalDegreeLE R m p → C p y → C (p + 1) (x * y))
    {p : ℕ} {x : PolynomialForm R m} (hx : x ∈ totalDegreeLE R m p) : C p x := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => exact hc r
  | add x y i _ _ hx hy => exact hadd i x y hx hy
  | mem_mul v hv i x hx ih => exact hmul i v x hv hx ih

theorem mul_mem_totalDegreeLE {p q : ℕ} {x y : PolynomialForm R m} (hx : x ∈ totalDegreeLE R m p)
    (hy : y ∈ totalDegreeLE R m q) : x * y ∈ totalDegreeLE R m (p + q) := by
  rw [totalDegreeLE, pow_add]
  exact Submodule.mul_mem_mul hx hy

theorem one_mem_totalDegreeLE : (1 : PolynomialForm R m) ∈ totalDegreeLE R m 0 := by
  rw [totalDegreeLE, pow_zero]
  exact (Submodule.one_le.1 le_rfl)

theorem d_mem_totalDegreeLE {p : ℕ} {x : PolynomialForm R m} (hx : x ∈ totalDegreeLE R m p) :
    d x ∈ totalDegreeLE R m p := by
  refine totalDegreeLE_induction (C := fun p x => d x ∈ totalDegreeLE R m p) (fun c => ?_)
    (fun p x y hx hy => ?_) (fun p x y hx hy ih => ?_) hx
  · rw [IsScalarTower.algebraMap_apply R (MvPolynomial (Fin m) R), d_algebraMap,
      MvPolynomial.algebraMap_eq, gradient_C, map_zero]
    exact zero_mem _
  · rw [map_add]; exact add_mem hx hy
  · rw [d_mul, totalDegreeLE, pow_succ']
    exact add_mem (Submodule.mul_mem_mul (d_mem_affineForms hx) hy)
      (Submodule.mul_mem_mul (parity_mem_affineForms hx) ih)

theorem mapCoeff_mem_totalDegreeLE (φ : R →+* S) {p : ℕ} {x : PolynomialForm R m}
    (hx : x ∈ totalDegreeLE R m p) : mapCoeff φ x ∈ totalDegreeLE S m p := by
  refine totalDegreeLE_induction (C := fun p x => mapCoeff φ x ∈ totalDegreeLE S m p) (fun c => ?_)
    (fun p x y hx hy => ?_) (fun p x y hx hy ih => ?_) hx
  · rw [mapCoeff_algebraMap', totalDegreeLE, pow_zero]
    exact Submodule.mem_one.2 ⟨φ c, rfl⟩
  · rw [map_add]; exact add_mem hx hy
  · rw [map_mul, totalDegreeLE, pow_succ']
    exact Submodule.mul_mem_mul (mapCoeff_mem_affineForms φ hx) ih

end ComplementaryLemmas.PolynomialForms
