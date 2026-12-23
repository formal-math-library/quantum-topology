import Canon.AlgebraicTopology.Spectrum.EInfinityRing.PowerSeries
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.MvPowerSeries.Inverse

universe u

open EInfinityRingSpace
open unitInterval
open scoped Topology Topology.Homotopy

namespace PowerSeriesSanity

variable {P : Operad.EInfinityPair.{u}}

/-- The ring structure of `k` on the carrier of `k` as an `E∞` ring space. -/
instance ofCommRing_commRing (k : Type u) [CommRing k] : CommRing (ofCommRing P k).carrier :=
  inferInstanceAs (CommRing k)

/-- An ordinary ring is discrete as an `E∞` ring space. -/
instance ofCommRing_discrete (k : Type u) [CommRing k] :
    DiscreteTopology (ofCommRing P k).carrier := ⟨rfl⟩

theorem eq_of_joined {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  have hγ := PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)
  simpa only [Path.source, Path.target] using hγ

variable (P) in
/-- `π₀` of a discrete ring is the ring. -/
def pi0Equiv (k : Type u) [CommRing k] : ZerothHomotopy (ofCommRing P k).carrier ≃ k where
  toFun := ZerothHomotopy.lift (fun x => (show k from x)) fun _ _ h =>
    eq_of_joined (X := (ofCommRing P k).carrier) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (ofCommRing P k).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

variable (P) in
/-- The commutative ring `π₀k = k` of a discrete ring `k`. -/
def pi0 (k : Type u) [CommRing k] : (ofCommRing P k).Pi0Ring where
  ring := CommRingCat.of k
  equiv := (pi0Equiv P k).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P k).carrier))
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] :
      (x + y : k) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P k).carrier))
    (by simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] :
      (x * y : k) = ∏ i, ![x, y] i)

theorem genLoop_const {X : Type u} [TopologicalSpace X] [DiscreteTopology X] {x : X} {n : ℕ}
    (γ : Ω^ (Fin (n + 1)) X x) (t : I^(Fin (n + 1))) : γ t = x :=
  (PreconnectedSpace.constant inferInstance γ.1.continuous).trans
    (GenLoop.boundary γ (fun _ => 0) ⟨0, Or.inl rfl⟩)

instance {X : Type u} [TopologicalSpace X] [DiscreteTopology X] (x : X) (n : ℕ) :
    Subsingleton (π_ (n + 1) X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun γ δ => congrArg (Quotient.mk _)
    (GenLoop.ext γ δ fun t => (genLoop_const γ t).trans (genLoop_const δ t).symm)⟩

/-- The zero module as `πₙ₊₁` of an `E∞` ring space with trivial higher homotopy. -/
def trivialModule (A : EInfinityRingSpace P) (R : A.Pi0Ring) (n : ℕ)
    [Subsingleton (π_ (n + 1) A.carrier A.zero)] : A.HomotopyModule R n where
  mod := ModuleCat.of R.ring PUnit.{u + 1}
  equiv := { toFun := fun _ => default, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
             right_inv := fun _ => Subsingleton.elim _ _ }
  map_add _ _ := Subsingleton.elim _ _
  map_smul _ _ _ _ _ := Subsingleton.elim _ _

instance (A : EInfinityRingSpace P) (R : A.Pi0Ring) (n : ℕ)
    [Subsingleton (π_ (n + 1) A.carrier A.zero)] : Subsingleton (trivialModule A R n).mod :=
  inferInstanceAs (Subsingleton PUnit)

/-- A ring map of discrete rings as a map of `E∞` ring spaces. -/
def ofRingHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    Hom (ofCommRing P R) (ofCommRing P S) where
  toContinuousMap := ⟨fun x => φ x, continuous_of_discreteTopology⟩
  isHom_add := by
    intro _ _ y; show φ (∑ i, y i) = ∑ i, φ (y i); exact map_sum φ y _
  isHom_mul := by
    intro _ _ y; show φ (∏ i, y i) = ∏ i, φ (y i); exact map_prod φ y _

/-- Two choices of `π₀A` are isomorphic rings. -/
def pi0RingEquiv {A : EInfinityRingSpace P} (R S : A.Pi0Ring) : R.ring ≃+* S.ring where
  toEquiv := R.equiv.trans S.equiv.symm
  map_mul' x y := S.equiv.injective (by
    simp only [S.map_mul, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.apply_symm_apply, R.map_mul])
  map_add' x y := S.equiv.injective (by
    simp only [S.map_add, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.apply_symm_apply, R.map_add])

/-- Characterisation: the monomial `t⁰` is the unit `1` of `B`. -/
theorem monomialMap_mon_zero {B : EInfinityRingSpace P} {n : ℕ} (t : B.MonomialMap n) :
    t.mon 0 = B.one := by
  have h := t.map_sum (default : P.mul.ops 0) Fin.elim0
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  rw [h]
  exact congrArg (B.mulAct.act default) (funext fun i => i.elim0)

/-- Characterisation: `t^(m + m') = ξ(c; tᵐ, t^m')`. -/
theorem monomialMap_mon_add {B : EInfinityRingSpace P} {n : ℕ} (t : B.MonomialMap n)
    (c : P.mul.ops 2) (m m' : Fin n →₀ ℕ) :
    t.mon (m + m') = B.mulAct.act c ![t.mon m, t.mon m'] := by
  rw [show m + m' = ∑ i, ![m, m'] i by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one], t.map_sum c]
  exact congrArg (B.mulAct.act c) (funext fun i => by fin_cases i <;> rfl)

/-- For a discrete ring `k`, the polynomial ring `k[t₁, …, tₙ]` with its monomials is the
polynomial `E∞`-algebra over `k`. -/
theorem nonempty_polynomialAlgebra_ofCommRing (k : Type u) [CommRing k] (n : ℕ) :
    ∃ A : (ofCommRing P k).PolynomialAlgebra n, A.obj = ofCommRing P (MvPolynomial (Fin n) k) :=
  ⟨{ obj := ofCommRing P (MvPolynomial (Fin n) k)
     unit := ofRingHom MvPolynomial.C
     t := { mon := fun m => MvPolynomial.monomial m 1
            map_sum := fun _ m => MvPolynomial.monomial_sum_one Finset.univ m }
     isPolynomial := ⟨{
       R₀ := pi0 P k
       S₀ := pi0 P (MvPolynomial (Fin n) k)
       φ := RingHom.id _
       φ_C := fun _ => rfl
       φ_monomial := fun _ => rfl
       bijective := Function.bijective_id
       M := fun k => trivialModule _ _ k
       N := fun k => trivialModule _ _ k
       ψ := fun _ => 0
       ψ_single := fun _ _ _ _ _ _ => Subsingleton.elim _ _
       bijective_ψ := fun _ => ⟨fun _ _ _ => Subsingleton.elim _ _,
         fun _ => ⟨0, Subsingleton.elim _ _⟩⟩ }⟩ }, rfl⟩

/-- Degenerate case `n = 0`: `R[] = R`, i.e. `π₀R ≅ π₀R[]` through the unit. -/
theorem polynomialAlgebra_zero_pi0 {R : EInfinityRingSpace P} (A : R.PolynomialAlgebra 0)
    (S : A.unit.PolynomialStructure A.t) :
    ∃ e : S.R₀.ring ≃+* S.S₀.ring, ∀ a : R.carrier,
      S.S₀.equiv (e (S.R₀.equiv.symm (.mk a))) = .mk (A.unit.toContinuousMap a) :=
  ⟨(RingEquiv.ofBijective (MvPolynomial.C : S.R₀.ring →+* MvPolynomial (Fin 0) _)
    ⟨MvPolynomial.C_injective _ _, MvPolynomial.C_surjective _⟩).trans
      (RingEquiv.ofBijective S.φ S.bijective), S.φ_C⟩

/-- Non-instance: over a nonzero `π₀R`, `1 - [tᵢ]` is not a unit in `π₀R[t₁, …, tₙ]` (it is one in
`π₀R[[t₁, …, tₙ]]`, `isUnit_one_sub_t`). -/
theorem polynomialAlgebra_one_sub_t_not_isUnit {R : EInfinityRingSpace P} {n : ℕ}
    (A : R.PolynomialAlgebra n) (S : A.unit.PolynomialStructure A.t) [Nontrivial S.R₀.ring]
    (i : Fin n) : ¬ IsUnit (1 - S.S₀.equiv.symm (.mk (A.t.mon (.single i 1)))) := by
  rw [← S.φ_monomial, Equiv.symm_apply_apply, ← map_one S.φ, ← map_sub,
    show S.φ (1 - MvPolynomial.monomial (.single i 1) 1) =
      RingEquiv.ofBijective S.φ S.bijective (1 - MvPolynomial.monomial (.single i 1) 1) from rfl,
    MulEquiv.isUnit_map]
  intro hu
  have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  have h := (MvPolynomial.isUnit_iff.1 hu).2 _ hne
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_one, if_neg hne.symm,
    MvPolynomial.coeff_monomial, if_pos rfl, zero_sub, isNilpotent_neg_iff] at h
  exact not_isNilpotent_one h

/-- Non-instance: for a nonzero ring `k`, the power series ring `k[[t]]` is not the polynomial
`E∞`-algebra `k[t]` (`π₀k[t] ≅ (π₀k)[t]` would make `[t]` nilpotent); catches a carrier without
the polynomial law `isPolynomial`. -/
theorem not_exists_polynomialAlgebra_mvPowerSeries (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ ∃ A : (ofCommRing P k).PolynomialAlgebra 1,
      A.obj = ofCommRing P (MvPowerSeries (Fin 1) k) := by
  rintro ⟨⟨obj, unit, t, ⟨S⟩⟩, hA⟩
  subst hA
  have : Nontrivial S.R₀.ring := (S.R₀.equiv.trans (pi0Equiv P k)).nontrivial
  let φ : MvPolynomial (Fin 1) S.R₀.ring ≃+* MvPowerSeries (Fin 1) k :=
    (RingEquiv.ofBijective S.φ S.bijective).trans
      (pi0RingEquiv S.S₀ (pi0 P (MvPowerSeries (Fin 1) k)))
  have hu : IsUnit (1 - MvPowerSeries.X 0 * φ (MvPolynomial.X 0)) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      simp only [map_sub, map_one, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, sub_zero,
        isUnit_one])
  have hu' := hu.map φ.symm
  rw [map_sub, map_one, map_mul, RingEquiv.symm_apply_apply] at hu'
  have hp : IsNilpotent (φ.symm (MvPowerSeries.X 0)) := MvPolynomial.isNilpotent_iff.2 fun m => by
    have hne : m + .single 0 1 ≠ 0 := fun h => by
      have h0 := congrArg (· 0) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h0
      omega
    have h := (MvPolynomial.isUnit_iff.1 hu').2 (m + .single 0 1) hne
    rwa [MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X, MvPolynomial.coeff_one,
      if_neg hne.symm, zero_sub, isNilpotent_neg_iff] at h
  obtain ⟨j, hj⟩ := (IsNilpotent.map_iff φ.symm.injective).1 hp
  have h1 := congrArg (MvPowerSeries.coeff (.single 0 j)) hj
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same, map_zero] at h1
  exact one_ne_zero h1

theorem mvPowerSeries_monomial_sum {S k : Type*} [CommSemiring k] :
    ∀ {j : ℕ} (m : Fin j → S →₀ ℕ),
      MvPowerSeries.monomial (∑ i, m i) (1 : k) = ∏ i, MvPowerSeries.monomial (m i) 1
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
      MvPowerSeries.monomial_zero_one]
  | j + 1, m => by
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, ← mvPowerSeries_monomial_sum (fun i => m i.succ),
      MvPowerSeries.monomial_mul_monomial, mul_one]

/-- For a discrete ring `k`, the power series ring `k[[t₁, …, tₙ]]` with its monomials is
the power series `E∞`-algebra over `k`. -/
theorem nonempty_powerSeriesAlgebra_ofCommRing (k : Type u) [CommRing k] (n : ℕ) :
    ∃ A : (ofCommRing P k).PowerSeriesAlgebra n, A.obj = ofCommRing P (MvPowerSeries (Fin n) k) :=
  ⟨{ obj := ofCommRing P (MvPowerSeries (Fin n) k)
     unit := ofRingHom MvPowerSeries.C
     t := { mon := fun m => MvPowerSeries.monomial m 1
            map_sum := fun _ m => mvPowerSeries_monomial_sum m }
     R₀ := pi0 P k
     S₀ := pi0 P (MvPowerSeries (Fin n) k)
     e := RingEquiv.refl _
     e_C := fun _ => rfl
     e_monomial := fun _ => rfl
     M := fun k => trivialModule _ _ k
     N := fun k => trivialModule _ _ k
     ψ := fun _ =>
       { toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun _ => Subsingleton.elim _ _,
         right_inv := fun _ => Subsingleton.elim _ _, map_add' := fun _ _ => Subsingleton.elim _ _ }
     ψ_single := fun _ _ _ _ _ _ => Subsingleton.elim _ _
     ψ_X := fun _ _ _ _ _ _ => Subsingleton.elim _ _
     ψ_C := fun _ _ _ => Subsingleton.elim _ _ }, rfl⟩

/-- Degenerate case `n = 0`: `R[[]] = R`, i.e. `π₀R ≅ π₀R[[]]` through the unit. -/
theorem powerSeriesAlgebra_zero_pi0 {R : EInfinityRingSpace P} (A : R.PowerSeriesAlgebra 0) :
    ∃ e : A.R₀.ring ≃+* A.S₀.ring, ∀ a : R.carrier,
      A.S₀.equiv (e (A.R₀.equiv.symm (.mk a))) = .mk (A.unit.toContinuousMap a) := by
  have hs : Function.Surjective
      (MvPowerSeries.C : A.R₀.ring →+* MvPowerSeries (Fin 0) A.R₀.ring) := fun f =>
    ⟨MvPowerSeries.constantCoeff f, by
      ext m
      rw [Subsingleton.elim m 0, MvPowerSeries.coeff_zero_C,
        ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]⟩
  exact ⟨(RingEquiv.ofBijective _ ⟨MvPowerSeries.C_injective, hs⟩).trans A.e, A.e_C⟩

/-- Characterisation: in `π₀R[[t₁, …, tₙ]]` every `1 - [tᵢ]` is a unit (the `tᵢ` are
topologically nilpotent), which fails in a polynomial ring over a nonzero ring. -/
theorem isUnit_one_sub_t {R : EInfinityRingSpace P} {n : ℕ} (A : R.PowerSeriesAlgebra n)
    (i : Fin n) : IsUnit (1 - A.e (MvPowerSeries.monomial (Finsupp.single i 1) 1)) := by
  rw [← map_one A.e, ← map_sub]
  refine IsUnit.map A.e (MvPowerSeries.isUnit_iff_constantCoeff.2 ?_)
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, MvPowerSeries.coeff_monomial,
    if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero]
  simp only [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_one, isUnit_one]

/-- Non-instance: for a nonzero ring `k`, the polynomial ring `k[t]` is not the power series
`E∞`-algebra `k[[t]]` (`π₀k[[t]] ≅ (π₀k)[[t]]` would make `[t]` nilpotent). -/
theorem not_exists_powerSeriesAlgebra_mvPolynomial (k : Type u) [CommRing k] [Nontrivial k] :
    ¬ ∃ A : (ofCommRing P k).PowerSeriesAlgebra 1,
      A.obj = ofCommRing P (MvPolynomial (Fin 1) k) := by
  rintro ⟨⟨obj, unit, t, R₀, S₀, e, e_C, e_monomial, M, N, ψ, ψ_single, ψ_X, ψ_C⟩, hA⟩
  subst hA
  have : Nontrivial R₀.ring := (R₀.equiv.trans (pi0Equiv P k)).nontrivial
  let φ : MvPowerSeries (Fin 1) R₀.ring ≃+* MvPolynomial (Fin 1) k :=
    e.trans (pi0RingEquiv S₀ (pi0 P (MvPolynomial (Fin 1) k)))
  have hu : IsUnit (1 - MvPowerSeries.X 0 * φ.symm (MvPolynomial.X 0)) :=
    MvPowerSeries.isUnit_iff_constantCoeff.2 (by
      simp only [map_sub, map_one, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, sub_zero,
        isUnit_one])
  have hu' := hu.map φ
  rw [map_sub, map_one, map_mul, RingEquiv.apply_symm_apply] at hu'
  have hp : IsNilpotent (φ (MvPowerSeries.X 0)) := MvPolynomial.isNilpotent_iff.2 fun m => by
    have hne : m + .single 0 1 ≠ 0 := fun h => by
      have h0 := congrArg (· 0) h
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h0
      omega
    have h := (MvPolynomial.isUnit_iff.1 hu').2 (m + .single 0 1) hne
    rwa [MvPolynomial.coeff_sub, MvPolynomial.coeff_mul_X, MvPolynomial.coeff_one,
      if_neg hne.symm, zero_sub, isNilpotent_neg_iff] at h
  obtain ⟨j, hj⟩ := (IsNilpotent.map_iff φ.injective).1 hp
  have h1 := congrArg (MvPowerSeries.coeff (.single 0 j)) hj
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_same, map_zero] at h1
  exact one_ne_zero h1

/-- The shift `x ↦ x'` by `tᵢ` of a family `(Fin n →₀ ℕ) → V`. -/
noncomputable def shift {n : ℕ} {V : Type*} [Zero V] (i : Fin n) (x : (Fin n →₀ ℕ) → V) :
    (Fin n →₀ ℕ) → V :=
  fun m => if m i = 0 then 0 else x (m - .single i 1)

theorem shift_add_single {n : ℕ} {V : Type*} [Zero V] (i : Fin n) (x : (Fin n →₀ ℕ) → V)
    (m : Fin n →₀ ℕ) : shift i x (m + .single i 1) = x m := by
  simp only [shift, Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, if_false, add_tsub_cancel_right]

theorem shift_iterate_eq_zero {n : ℕ} {V : Type*} [Zero V] (i : Fin n) (x : (Fin n →₀ ℕ) → V)
    (j : ℕ) (m : Fin n →₀ ℕ) (hm : m i < j) : (shift i)^[j] x m = 0 := by
  induction j generalizing m with
  | zero => exact absurd hm (Nat.not_lt_zero _)
  | succ j ih =>
    rw [Function.iterate_succ_apply', shift]
    split_ifs with h
    · rfl
    · exact ih _ (by
        rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega)

theorem powerSeriesAlgebra_ψ_shift_iterate {R : EInfinityRingSpace P} {n : ℕ}
    (A : R.PowerSeriesAlgebra n) (k : ℕ) (i : Fin n) (x : (Fin n →₀ ℕ) → (A.M k).mod) (j : ℕ) :
    A.ψ k ((shift i)^[j] x) = A.e (MvPowerSeries.X i) ^ j • A.ψ k x := by
  induction j with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_smul]
  | succ j ih =>
    rw [Function.iterate_succ_apply', A.ψ_X k i _ _ (shift_add_single i _) fun m hm => by
      simp only [shift, hm, if_true], ih, pow_succ', mul_smul]

/-- Characterisation: `πₖ₊₁R[[t]]` is `(tᵢ)`-adically separated: an element divisible by every
power of `[tᵢ]` is `0` (fails for `(π_*R)((t))`, which is `t`-divisible). -/
theorem powerSeriesAlgebra_eq_zero_of_forall_dvd {R : EInfinityRingSpace P} {n : ℕ}
    (A : R.PowerSeriesAlgebra n) (k : ℕ) (i : Fin n) (y : (A.N k).mod)
    (hy : ∀ j : ℕ, ∃ z : (A.N k).mod, y = A.e (MvPowerSeries.X i) ^ j • z) : y = 0 := by
  obtain ⟨x, rfl⟩ := (A.ψ k).surjective y
  suffices hx : x = 0 by rw [hx, map_zero]
  funext m
  obtain ⟨z, hz⟩ := hy (m i + 1)
  obtain ⟨w, rfl⟩ := (A.ψ k).surjective z
  rw [← powerSeriesAlgebra_ψ_shift_iterate] at hz
  rw [(A.ψ k).injective hz]
  exact shift_iterate_eq_zero i w _ m (Nat.lt_succ_self _)

end PowerSeriesSanity
