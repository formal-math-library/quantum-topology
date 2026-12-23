import Canon.Algebra.Lie.TangentialDerivation.Completed
import Mathlib.Algebra.Lie.AdjointAction.Derivation
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FreeLieAlgebra.completion.Sanity

section Series

variable {A : Type*} [Ring A]

/-- `a t = C a * t`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem monomial_one_eq_C_mul_X (a : A) :
    PowerSeries.monomial 1 a = PowerSeries.C a * PowerSeries.X :=
  PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_monomial]
    split_ifs <;> simp

/-- `a t = t * C a`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem monomial_one_eq_X_mul_C (a : A) :
    PowerSeries.monomial 1 a = PowerSeries.X * PowerSeries.C a :=
  PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_X, PowerSeries.coeff_monomial]
    split_ifs <;> simp

/-- The coefficient `m + 1` of `a t * q` is `a * q_m`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_succ_monomial_one_mul (a : A) (q : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff (m + 1) (PowerSeries.monomial 1 a * q) = a * PowerSeries.coeff m q := by
  rw [monomial_one_eq_X_mul_C, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul]

/-- The coefficient `m + 1` of `q * a t` is `q_m * a`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_succ_mul_monomial_one (a : A) (q : PowerSeries A) (m : ℕ) :
    PowerSeries.coeff (m + 1) (q * PowerSeries.monomial 1 a) = PowerSeries.coeff m q * a := by
  rw [monomial_one_eq_C_mul_X, ← mul_assoc, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C]

/-- The constant coefficients of `a t * q` and `q * a t` vanish.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_zero_monomial_one_mul (a : A) (q : PowerSeries A) :
    PowerSeries.coeff 0 (PowerSeries.monomial 1 a * q) = 0 ∧
      PowerSeries.coeff 0 (q * PowerSeries.monomial 1 a) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [monomial_one_eq_X_mul_C, mul_assoc, PowerSeries.coeff_zero_X_mul]
  · rw [monomial_one_eq_C_mul_X, ← mul_assoc, PowerSeries.coeff_zero_mul_X]

/-- The degree operator on power series, coefficient `n` multiplied by `n`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def degMap (p : PowerSeries A) : PowerSeries A :=
  PowerSeries.mk fun n => n • PowerSeries.coeff n p

/-- The coefficient `n` of `degMap p` is `n • p_n`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_degMap (p : PowerSeries A) (n : ℕ) :
    PowerSeries.coeff n (degMap p) = n • PowerSeries.coeff n p :=
  PowerSeries.coeff_mk _ _

/-- `degMap` is additive on differences.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem degMap_sub (p q : PowerSeries A) : degMap (p - q) = degMap p - degMap q :=
  PowerSeries.ext fun n => by
    rw [map_sub, coeff_degMap, coeff_degMap, coeff_degMap, map_sub, smul_sub]

/-- `degMap` is an associative derivation (Leibniz rule).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem degMap_mul (p q : PowerSeries A) : degMap (p * q) = degMap p * q + p * degMap q :=
  PowerSeries.ext fun n => by
    rw [coeff_degMap, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_degMap, coeff_degMap, ← Finset.mem_antidiagonal.mp hx, add_smul, smul_mul_assoc,
      mul_smul_comm]

end Series

section Plumbing

variable {R : Type*} [CommRing R] {X : Type*}

/-- The algebra map `x ↦ [[x, v x], [0, x]]` from the free algebra to `2 × 2` matrices over it;
its corner entry is the derivation with `x ↦ v x`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def derivMatrix (v : X → FreeAlgebra R X) :
    FreeAlgebra R X →ₐ[R] Matrix (Fin 2) (Fin 2) (FreeAlgebra R X) :=
  FreeAlgebra.lift R fun x => !![FreeAlgebra.ι R x, v x; 0, FreeAlgebra.ι R x]

/-- The diagonal entries of `derivMatrix v a` are `a`, the lower corner `0`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem derivMatrix_apply (v : X → FreeAlgebra R X) (a : FreeAlgebra R X) :
    derivMatrix v a 0 0 = a ∧ derivMatrix v a 1 0 = 0 ∧ derivMatrix v a 1 1 = a := by
  induction a using FreeAlgebra.induction with
  | grade0 r => simp [Matrix.algebraMap_matrix_apply]
  | grade1 x => simp [derivMatrix]
  | mul a b ha hb =>
    obtain ⟨ha0, ha1, ha2⟩ := ha
    obtain ⟨hb0, hb1, hb2⟩ := hb
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha0, ha1, ha2, hb0, hb1, hb2]
  | add a b ha hb =>
    obtain ⟨ha0, ha1, ha2⟩ := ha
    obtain ⟨hb0, hb1, hb2⟩ := hb
    simp [ha0, ha1, ha2, hb0, hb1, hb2]

/-- The derivation of the free algebra with `ι x ↦ v x`: the corner entry of `derivMatrix v`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def freeDeriv (v : X → FreeAlgebra R X) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  Matrix.entryLinearMap R (FreeAlgebra R X) (0 : Fin 2) (1 : Fin 2) ∘ₗ
    (derivMatrix v).toLinearMap

/-- `freeDeriv v a` is the corner entry of `derivMatrix v a`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_apply (v : X → FreeAlgebra R X) (a : FreeAlgebra R X) :
    freeDeriv v a = derivMatrix v a 0 1 :=
  rfl

/-- The Leibniz rule of `freeDeriv v`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_mul (v : X → FreeAlgebra R X) (a b : FreeAlgebra R X) :
    freeDeriv v (a * b) = a * freeDeriv v b + freeDeriv v a * b := by
  simp only [freeDeriv_apply, map_mul, Matrix.mul_apply, Fin.sum_univ_two,
    (derivMatrix_apply v a).1, (derivMatrix_apply v b).2.2]

/-- `freeDeriv v` sends the letter `x` to `v x`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_ι (v : X → FreeAlgebra R X) (x : X) : freeDeriv v (FreeAlgebra.ι R x) = v x := by
  simp [freeDeriv_apply, derivMatrix]

/-- `freeDeriv v` kills the scalars.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_algebraMap (v : X → FreeAlgebra R X) (r : R) :
    freeDeriv v (algebraMap R (FreeAlgebra R X) r) = 0 := by
  simp [freeDeriv_apply, Matrix.algebraMap_matrix_apply]

/-- `freeDeriv v` applied to each coefficient of a series, the result moved up one degree.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def shiftSeries (v : X → FreeAlgebra R X) (p : PowerSeries (FreeAlgebra R X)) :
    PowerSeries (FreeAlgebra R X) :=
  PowerSeries.X * PowerSeries.mk fun n => freeDeriv v (PowerSeries.coeff n p)

/-- The coefficients of `shiftSeries v p`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_shiftSeries (v : X → FreeAlgebra R X) (p : PowerSeries (FreeAlgebra R X)) (n : ℕ) :
    PowerSeries.coeff n (shiftSeries v p) =
      if n = 0 then 0 else freeDeriv v (PowerSeries.coeff (n - 1) p) := by
  cases n with
  | zero => rw [shiftSeries, PowerSeries.coeff_zero_X_mul, if_pos rfl]
  | succ n => rw [shiftSeries, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
      if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]

/-- `shiftSeries v` is additive.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem shiftSeries_add (v : X → FreeAlgebra R X) (p q : PowerSeries (FreeAlgebra R X)) :
    shiftSeries v (p + q) = shiftSeries v p + shiftSeries v q :=
  PowerSeries.ext fun n => by
    rw [map_add, coeff_shiftSeries, coeff_shiftSeries, coeff_shiftSeries]
    split_ifs <;> simp

/-- `shiftSeries v` is `R`-linear.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem shiftSeries_smul (v : X → FreeAlgebra R X) (t : R) (p : PowerSeries (FreeAlgebra R X)) :
    shiftSeries v (t • p) = t • shiftSeries v p :=
  PowerSeries.ext fun n => by
    rw [PowerSeries.coeff_smul, coeff_shiftSeries, coeff_shiftSeries]
    split_ifs <;> simp

/-- `shiftSeries v` is additive on differences.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem shiftSeries_sub (v : X → FreeAlgebra R X) (p q : PowerSeries (FreeAlgebra R X)) :
    shiftSeries v (p - q) = shiftSeries v p - shiftSeries v q :=
  PowerSeries.ext fun n => by
    rw [map_sub, coeff_shiftSeries, coeff_shiftSeries, coeff_shiftSeries]
    split_ifs <;> simp

/-- The Leibniz rule of `shiftSeries v` (the shift `t` is central).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem shiftSeries_mul (v : X → FreeAlgebra R X) (p q : PowerSeries (FreeAlgebra R X)) :
    shiftSeries v (p * q) = shiftSeries v p * q + p * shiftSeries v q := by
  have hm : (PowerSeries.mk fun n => freeDeriv v (PowerSeries.coeff n (p * q))) =
      (PowerSeries.mk fun n => freeDeriv v (PowerSeries.coeff n p)) * q +
        p * PowerSeries.mk fun n => freeDeriv v (PowerSeries.coeff n q) :=
    PowerSeries.ext fun n => by
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_add, PowerSeries.coeff_mul,
        PowerSeries.coeff_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [freeDeriv_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, add_comm]
  rw [shiftSeries, shiftSeries, shiftSeries, hm, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    (PowerSeries.commute_X p).eq]

/-- If every `v x` lies in `V²`, `freeDeriv v` maps `V` into `V²`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_mem_span_sq (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2) {b : FreeAlgebra R X}
    (hb : b ∈ Submodule.span R (Set.range (FreeAlgebra.ι R))) :
    freeDeriv v b ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2 := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    rw [freeDeriv_ι]
    exact hV z
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul t y _ hy => rw [map_smul]; exact Submodule.smul_mem _ t hy

/-- If every `v x` lies in `V²`, `freeDeriv v` maps `Vⁿ` into `Vⁿ⁺¹`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_mem_pow (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2) {n : ℕ}
    {b : FreeAlgebra R X} (hb : b ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ n) :
    freeDeriv v b ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ (n + 1) := by
  induction hb using Submodule.pow_induction_on_right' with
  | algebraMap r => rw [freeDeriv_algebraMap]; exact zero_mem _
  | add x y i _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul_mem i x hx' hx m hm =>
    rw [freeDeriv_mul]
    refine add_mem ?_ ?_
    · have h := Submodule.mul_mem_mul hx' (freeDeriv_mem_span_sq v hV hm)
      rwa [← pow_add] at h
    · have h := Submodule.mul_mem_mul hx hm
      rwa [← pow_succ] at h

/-- If every `v x` is a Lie element, `freeDeriv v` maps Lie elements to Lie elements.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem freeDeriv_mem_range (v : X → FreeAlgebra R X)
    (hL : ∀ x, v x ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) {b : FreeAlgebra R X}
    (hb : b ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) :
    freeDeriv v b ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range := by
  let L := (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
    FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range
  let K : LieSubalgebra R (FreeAlgebra R X) :=
    { carrier := {a | a ∈ L ∧ freeDeriv v a ∈ L}
      add_mem' := fun {a b} ha hb => ⟨L.add_mem ha.1 hb.1, by
        rw [map_add]; exact L.add_mem ha.2 hb.2⟩
      zero_mem' := ⟨L.zero_mem, by rw [map_zero]; exact L.zero_mem⟩
      smul_mem' := fun t a ha => ⟨L.smul_mem t ha.1, by
        rw [map_smul]; exact L.smul_mem t ha.2⟩
      lie_mem' := fun {a b} ha hb => ⟨L.lie_mem ha.1 hb.1, by
        have e : freeDeriv v ⁅a, b⁆ = ⁅a, freeDeriv v b⁆ + ⁅freeDeriv v a, b⁆ := by
          simp only [LieRing.of_associative_ring_bracket, map_sub, freeDeriv_mul]
          abel
        rw [e]
        exact L.add_mem (L.lie_mem ha.1 hb.2) (L.lie_mem ha.2 hb.1)⟩ }
  have hι : ∀ x, FreeAlgebra.ι R x ∈ K := fun x =>
    ⟨⟨FreeLieAlgebra.of R x, FreeLieAlgebra.lift_of_apply _ _⟩, by rw [freeDeriv_ι]; exact hL x⟩
  have h : K.incl.comp (FreeLieAlgebra.lift R (fun x => (⟨FreeAlgebra.ι R x, hι x⟩ : K))) =
      FreeLieAlgebra.lift R (FreeAlgebra.ι R) :=
    FreeLieAlgebra.hom_ext fun x => by
      rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
      rfl
  obtain ⟨ℓ, rfl⟩ := (LieHom.mem_range _ _).mp hb
  rw [← LieHom.congr_fun h ℓ]
  exact (FreeLieAlgebra.lift R (fun x => (⟨FreeAlgebra.ι R x, hι x⟩ : K)) ℓ).2.2

end Plumbing

section Generic

variable {R : Type*} [CommRing R] {X : Type*}

/-- The series of `gen x` is `x t`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coe_gen (x : X) : (gen R X x).1.1 = PowerSeries.monomial 1 (FreeAlgebra.ι R x) :=
  FreeAlgebra.toCompletion_ι R X x

/-- The series of a bracket is the commutator of the series.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coe_lie (f g : FreeLieAlgebra.completion R X) :
    (⁅f, g⁆ : FreeLieAlgebra.completion R X).1.1 = f.1.1 * g.1.1 - g.1.1 * f.1.1 :=
  rfl

/-- Coefficients of a difference.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_sub (f g : FreeLieAlgebra.completion R X) (m : ℕ) :
    PowerSeries.coeff m (f - g).1.1 = PowerSeries.coeff m f.1.1 - PowerSeries.coeff m g.1.1 :=
  map_sub (PowerSeries.coeff m) f.1.1 g.1.1

/-- Coefficients of a sum.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_add (f g : FreeLieAlgebra.completion R X) (m : ℕ) :
    PowerSeries.coeff m (f + g).1.1 = PowerSeries.coeff m f.1.1 + PowerSeries.coeff m g.1.1 :=
  map_add (PowerSeries.coeff m) f.1.1 g.1.1

/-- Membership in `tangentialDerivations`, unfolded.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem mem_tangentialDerivations {D : LieDerivation R (FreeLieAlgebra.completion R X)
    (FreeLieAlgebra.completion R X)} :
    D ∈ tangentialDerivations R X ↔
      (∀ (k : ℕ) (f : FreeLieAlgebra.completion R X),
        (∀ m < k, PowerSeries.coeff m f.1.1 = 0) → ∀ m < k, PowerSeries.coeff m (D f).1.1 = 0) ∧
      ∀ x, ∃ a, D (gen R X x) = ⁅gen R X x, a⁆ :=
  Iff.rfl

/-- Generic (beside `mem_tangentialDerivations`): every inner derivation `ad a` of the
completion is tangential, with `a_i := -a` for every letter; the filtration clause because the
coefficient `m` of `⁅a, f⁆` is a sum of products each carrying a coefficient of `f` of degree at
most `m`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem ad_mem_tangentialDerivations (a : FreeLieAlgebra.completion R X) :
    LieDerivation.ad R (FreeLieAlgebra.completion R X) a ∈ tangentialDerivations R X := by
  refine mem_tangentialDerivations.mpr ⟨fun k f hf m hm => ?_, fun x => ⟨-a, ?_⟩⟩
  · rw [LieDerivation.ad_apply_apply, coe_lie, map_sub, PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, sub_eq_zero]
    refine (Finset.sum_eq_zero fun p hp => ?_).trans (Finset.sum_eq_zero fun p hp => ?_).symm
    · rw [hf p.2 (by have := Finset.mem_antidiagonal.mp hp; omega), mul_zero]
    · rw [hf p.1 (by have := Finset.mem_antidiagonal.mp hp; omega), zero_mul]
  · rw [LieDerivation.ad_apply_apply, lie_neg, ← lie_skew]

/-- The constant coefficient of a series of the completion is a scalar, hence central.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_zero_commute (f : FreeLieAlgebra.completion R X) (a : FreeAlgebra R X) :
    a * PowerSeries.coeff 0 f.1.1 = PowerSeries.coeff 0 f.1.1 * a := by
  have h := Submodule.mem_reesPowerSeries.mp f.1.2 0
  rw [pow_zero, Submodule.mem_one] at h
  obtain ⟨r, hr⟩ := h
  rw [← hr]
  exact (Algebra.commutes r a).symm

/-- The coefficient `m + 1` of `⁅gen x, f⁆` is `x f_m - f_m x`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_succ_gen_lie (x : X) (f : FreeLieAlgebra.completion R X) (m : ℕ) :
    PowerSeries.coeff (m + 1) (⁅gen R X x, f⁆ : FreeLieAlgebra.completion R X).1.1 =
      FreeAlgebra.ι R x * PowerSeries.coeff m f.1.1 -
        PowerSeries.coeff m f.1.1 * FreeAlgebra.ι R x := by
  rw [coe_lie, coe_gen, map_sub, coeff_succ_monomial_one_mul, coeff_succ_mul_monomial_one]

/-- The coefficients `0` and `1` of `⁅gen x, f⁆` vanish.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_zero_one_gen_lie (x : X) (f : FreeLieAlgebra.completion R X) :
    PowerSeries.coeff 0 (⁅gen R X x, f⁆ : FreeLieAlgebra.completion R X).1.1 = 0 ∧
      PowerSeries.coeff 1 (⁅gen R X x, f⁆ : FreeLieAlgebra.completion R X).1.1 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [coe_lie, coe_gen, map_sub, (coeff_zero_monomial_one_mul _ _).1,
      (coeff_zero_monomial_one_mul _ _).2, sub_zero]
  · have h := coeff_succ_gen_lie x f 0
    rw [zero_add] at h
    rw [h, coeff_zero_commute f (FreeAlgebra.ι R x), sub_self]

/-- For `D ∈ tder`, the coefficients `0` and `1` of `D (gen x)` vanish (so `D` raises the
degree of the generators; a derivation with `D (gen x) = gen x` is excluded).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coeff_zero_one_apply_gen {D : LieDerivation R (FreeLieAlgebra.completion R X)
    (FreeLieAlgebra.completion R X)} (hD : D ∈ tangentialDerivations R X) (x : X) :
    PowerSeries.coeff 0 (D (gen R X x)).1.1 = 0 ∧
      PowerSeries.coeff 1 (D (gen R X x)).1.1 = 0 := by
  obtain ⟨a, ha⟩ := (mem_tangentialDerivations.mp hD).2 x
  rw [ha]
  exact coeff_zero_one_gen_lie x a

/-- Bracket closure. For `D, E ∈ tder` with `D (gen x) = ⁅gen x, a⁆` and
`E (gen x) = ⁅gen x, b⁆`, `⁅D, E⁆ (gen x) = ⁅gen x, D b - E a + ⁅a, b⁆⁆`, and `⁅D, E⁆` maps every
`F^k` into `F^k`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem lie_mem_apply_gen {D E : LieDerivation R (FreeLieAlgebra.completion R X)
    (FreeLieAlgebra.completion R X)} (hD : D ∈ tangentialDerivations R X)
    (hE : E ∈ tangentialDerivations R X) {x : X} {a b : FreeLieAlgebra.completion R X}
    (ha : D (gen R X x) = ⁅gen R X x, a⁆) (hb : E (gen R X x) = ⁅gen R X x, b⁆) :
    ⁅D, E⁆ (gen R X x) = ⁅gen R X x, D b - E a + ⁅a, b⁆⁆ ∧
      ∀ (k : ℕ) (f : FreeLieAlgebra.completion R X), (∀ m < k, PowerSeries.coeff m f.1.1 = 0) →
        ∀ m < k, PowerSeries.coeff m (⁅D, E⁆ f).1.1 = 0 := by
  refine ⟨?_, fun k f hf m hm => ?_⟩
  · rw [LieDerivation.commutator_apply, hb, ha, LieDerivation.apply_lie_eq_add D _ b,
      LieDerivation.apply_lie_eq_add E _ a, ha, hb, lie_add, lie_sub,
      leibniz_lie (gen R X x) a b, ← lie_skew a ⁅gen R X x, b⁆]
    abel
  · rw [LieDerivation.commutator_apply, coeff_sub,
      (mem_tangentialDerivations.mp hD).1 k _ ((mem_tangentialDerivations.mp hE).1 k f hf) m hm,
      (mem_tangentialDerivations.mp hE).1 k _ ((mem_tangentialDerivations.mp hD).1 k f hf) m hm,
      sub_zero]

/-- An element of the span `V` of the letters goes to the series `b t`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem toCompletion_of_mem_span {b : FreeAlgebra R X}
    (hb : b ∈ Submodule.span R (Set.range (FreeAlgebra.ι R))) :
    (FreeAlgebra.toCompletion R X b : PowerSeries (FreeAlgebra R X)) =
      PowerSeries.monomial 1 b := by
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    exact FreeAlgebra.toCompletion_ι R X z
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, Subalgebra.coe_add, hy, hz, map_add]
  | smul t y _ hy =>
    rw [map_smul, Subalgebra.coe_smul, hy]
    refine PowerSeries.ext fun n => ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_monomial, PowerSeries.coeff_monomial]
    split_ifs <;> simp

/-- An element of `V^n` (`V` the span of the letters) goes to the series `b tⁿ`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem toCompletion_of_mem_pow {n : ℕ} {b : FreeAlgebra R X}
    (hb : b ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ n) :
    (FreeAlgebra.toCompletion R X b : PowerSeries (FreeAlgebra R X)) =
      PowerSeries.monomial n b := by
  induction hb using Submodule.pow_induction_on_right' with
  | algebraMap r =>
    rw [AlgHom.commutes, Subalgebra.coe_algebraMap, PowerSeries.monomial_zero_eq_C_apply,
      PowerSeries.algebraMap_apply]
  | add x y i _ _ hx hy =>
    rw [map_add, Subalgebra.coe_add, hx, hy, map_add]
  | mul_mem i x _ hx m hm =>
    rw [Nat.succ_eq_add_one, map_mul, Subalgebra.coe_mul, hx, toCompletion_of_mem_span hm,
      PowerSeries.monomial_mul_monomial]

/-- The image of the uncompleted free Lie algebra under `lift gen` is `toCompletion` of its
image in the free algebra.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coe_lift_gen (ℓ : FreeLieAlgebra R X) :
    ((FreeLieAlgebra.lift R (gen R X) ℓ : FreeLieAlgebra.completion R X) :
        FreeAlgebra.powerSeriesCompletion R X) =
      FreeAlgebra.toCompletion R X (FreeLieAlgebra.lift R (FreeAlgebra.ι R) ℓ) := by
  have h : (FreeLieAlgebra.completion R X).incl.comp (FreeLieAlgebra.lift R (gen R X)) =
      (FreeAlgebra.toCompletion R X).toLieHom.comp (FreeLieAlgebra.lift R (FreeAlgebra.ι R)) :=
    FreeLieAlgebra.hom_ext fun x => by
      rw [LieHom.comp_apply, LieHom.comp_apply, FreeLieAlgebra.lift_of_apply,
        FreeLieAlgebra.lift_of_apply]
      rfl
  exact LieHom.congr_fun h ℓ

/-- The image of `lift gen` lies in the Lie span of the generators.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem lift_gen_mem_lieSpan (ℓ : FreeLieAlgebra R X) :
    FreeLieAlgebra.lift R (gen R X) ℓ ∈
      LieSubalgebra.lieSpan R (FreeLieAlgebra.completion R X) (Set.range (gen R X)) := by
  let K := LieSubalgebra.lieSpan R (FreeLieAlgebra.completion R X) (Set.range (gen R X))
  have h : K.incl.comp (FreeLieAlgebra.lift R
      (fun x => (⟨gen R X x, LieSubalgebra.subset_lieSpan ⟨x, rfl⟩⟩ : K))) =
      FreeLieAlgebra.lift R (gen R X) :=
    FreeLieAlgebra.hom_ext fun x => by
      rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply, FreeLieAlgebra.lift_of_apply]
      rfl
  rw [← h]
  exact (FreeLieAlgebra.lift R
    (fun x => (⟨gen R X x, LieSubalgebra.subset_lieSpan ⟨x, rfl⟩⟩ : K)) ℓ).2

/-- Every series of the completion agrees below degree `k` with an element of the image of the
uncompleted free Lie algebra.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem exists_lift_gen_trunc (f : FreeLieAlgebra.completion R X) (k : ℕ) :
    ∃ ℓ : FreeLieAlgebra R X, ∀ j < k,
      PowerSeries.coeff j f.1.1 = PowerSeries.coeff j (FreeLieAlgebra.lift R (gen R X) ℓ).1.1 := by
  induction k with
  | zero => exact ⟨0, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
    obtain ⟨ℓ, hℓ⟩ := ih
    obtain ⟨ℓ', hℓ'⟩ := (LieHom.mem_range _ _).mp
      ((FreeLieAlgebra.mem_completion R X).mp (f - FreeLieAlgebra.lift R (gen R X) ℓ).2 k)
    have hV := Submodule.mem_reesPowerSeries.mp (f - FreeLieAlgebra.lift R (gen R X) ℓ).1.2 k
    have hq : (FreeLieAlgebra.lift R (gen R X) ℓ').1.1 = PowerSeries.monomial k
        (PowerSeries.coeff k (f - FreeLieAlgebra.lift R (gen R X) ℓ).1.1) := by
      rw [coe_lift_gen, hℓ', toCompletion_of_mem_pow hV]
    refine ⟨ℓ + ℓ', fun j hj => ?_⟩
    rw [map_add, coeff_add, hq, PowerSeries.coeff_monomial]
    rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with hj | rfl
    · rw [if_neg hj.ne, add_zero, hℓ j hj]
    · rw [if_pos rfl, coeff_sub]
      abel

/-- Determinacy. Two tangential derivations that agree on the generators are equal.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem eq_of_apply_gen_eq {D E : LieDerivation R (FreeLieAlgebra.completion R X)
    (FreeLieAlgebra.completion R X)} (hD : D ∈ tangentialDerivations R X)
    (hE : E ∈ tangentialDerivations R X) (h : ∀ x, D (gen R X x) = E (gen R X x)) : D = E := by
  have hL : ∀ ℓ, D (FreeLieAlgebra.lift R (gen R X) ℓ) = E (FreeLieAlgebra.lift R (gen R X) ℓ) := by
    intro ℓ
    refine LieDerivation.eqOn_lieSpan ?_ (lift_gen_mem_lieSpan ℓ)
    rintro _ ⟨x, rfl⟩
    exact h x
  refine LieDerivation.ext fun f => Subtype.ext (Subtype.ext (PowerSeries.ext fun m => ?_))
  obtain ⟨ℓ, hℓ⟩ := exists_lift_gen_trunc f (m + 1)
  have hg : ∀ j < m + 1,
      PowerSeries.coeff j (f - FreeLieAlgebra.lift R (gen R X) ℓ).1.1 = 0 := fun j hj => by
    rw [coeff_sub, hℓ j hj, sub_self]
  have h1 := (mem_tangentialDerivations.mp hD).1 (m + 1) _ hg m (Nat.lt_succ_self m)
  have h2 := (mem_tangentialDerivations.mp hE).1 (m + 1) _ hg m (Nat.lt_succ_self m)
  rw [map_sub, coeff_sub, hL] at h1
  rw [map_sub, coeff_sub] at h2
  exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm

/-- The degree operator on the completed free Lie algebra, as a linear map.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def degreeLinear : FreeLieAlgebra.completion R X →ₗ[R] FreeLieAlgebra.completion R X where
  toFun f := ⟨⟨degMap f.1.1, Submodule.mem_reesPowerSeries.mpr fun n => by
      rw [coeff_degMap]
      exact nsmul_mem (Submodule.mem_reesPowerSeries.mp f.1.2 n) n⟩,
    (FreeLieAlgebra.mem_completion R X).mpr fun n => by
      rw [coeff_degMap]
      exact nsmul_mem ((FreeLieAlgebra.mem_completion R X).mp f.2 n) n⟩
  map_add' f g := Subtype.ext (Subtype.ext (PowerSeries.ext fun n => by
    show PowerSeries.coeff n (degMap (f.1.1 + g.1.1)) =
      PowerSeries.coeff n (degMap f.1.1 + degMap g.1.1)
    rw [map_add, coeff_degMap, coeff_degMap, coeff_degMap, map_add, smul_add]))
  map_smul' t f := Subtype.ext (Subtype.ext (PowerSeries.ext fun n => by
    show PowerSeries.coeff n (degMap (t • f.1.1)) = PowerSeries.coeff n (t • degMap f.1.1)
    rw [coeff_degMap, PowerSeries.coeff_smul, PowerSeries.coeff_smul, coeff_degMap, smul_comm]))

/-- The series of `degreeLinear f` is `degMap` of the series of `f`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coe_degreeLinear (f : FreeLieAlgebra.completion R X) :
    (degreeLinear f).1.1 = degMap f.1.1 :=
  rfl

/-- The degree derivation `E` of the completed free Lie algebra: coefficient `n` of `E f` is
`n • f_n`. A Lie derivation by the Leibniz rule of `degMap`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def degreeDerivation :
    LieDerivation R (FreeLieAlgebra.completion R X) (FreeLieAlgebra.completion R X) where
  toLinearMap := degreeLinear
  leibniz' a b := Subtype.ext (Subtype.ext (by
    show degMap (⁅a, b⁆ : FreeLieAlgebra.completion R X).1.1 =
      (⁅a, degreeLinear b⁆ : FreeLieAlgebra.completion R X).1.1 -
        (⁅b, degreeLinear a⁆ : FreeLieAlgebra.completion R X).1.1
    rw [coe_lie, coe_lie, coe_lie, coe_degreeLinear, coe_degreeLinear, degMap_sub, degMap_mul,
      degMap_mul]
    abel))

/-- The degree derivation maps every `F^k` into `F^k`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem degreeDerivation_preserves_filtration (k : ℕ) (f : FreeLieAlgebra.completion R X)
    (hf : ∀ m < k, PowerSeries.coeff m f.1.1 = 0) (m : ℕ) (hm : m < k) :
    PowerSeries.coeff m (degreeDerivation (R := R) (X := X) f).1.1 = 0 := by
  show PowerSeries.coeff m (degMap f.1.1) = 0
  rw [coeff_degMap, hf m hm, smul_zero]

/-- The degree derivation fixes every generator.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem degreeDerivation_gen (x : X) :
    degreeDerivation (R := R) (X := X) (gen R X x) = gen R X x :=
  Subtype.ext (Subtype.ext (by
    show degMap (gen R X x).1.1 = (gen R X x).1.1
    rw [coe_gen]
    refine PowerSeries.ext fun n => ?_
    rw [coeff_degMap, PowerSeries.coeff_monomial]
    split_ifs with h
    · rw [h, one_smul]
    · rw [smul_zero]))

end Generic

section NonUniform

variable {R : Type*} [CommRing R] {X : Type*}

/-- `shiftSeries v` on the completed free Lie algebra, as a linear map.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def shiftLinear (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2)
    (hL : ∀ x, v x ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) :
    FreeLieAlgebra.completion R X →ₗ[R] FreeLieAlgebra.completion R X where
  toFun f := ⟨⟨shiftSeries v f.1.1, Submodule.mem_reesPowerSeries.mpr fun n => by
      rw [coeff_shiftSeries]
      split_ifs with h
      · exact zero_mem _
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
        rw [Nat.succ_sub_one]
        exact freeDeriv_mem_pow v hV (Submodule.mem_reesPowerSeries.mp f.1.2 j)⟩,
    (FreeLieAlgebra.mem_completion R X).mpr fun n => by
      rw [coeff_shiftSeries]
      split_ifs with h
      · exact zero_mem _
      · exact freeDeriv_mem_range v hL ((FreeLieAlgebra.mem_completion R X).mp f.2 (n - 1))⟩
  map_add' f g := Subtype.ext (Subtype.ext (shiftSeries_add v f.1.1 g.1.1))
  map_smul' t f := Subtype.ext (Subtype.ext (shiftSeries_smul v t f.1.1))

/-- The series of `shiftLinear v hV hL f` is `shiftSeries v` of that of `f`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem coe_shiftLinear (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2)
    (hL : ∀ x, v x ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) (f : FreeLieAlgebra.completion R X) :
    (shiftLinear v hV hL f).1.1 = shiftSeries v f.1.1 :=
  rfl

/-- The Lie derivation of the completed free Lie algebra with `gen x ↦ v x t²` (for `v x` a
Lie element of degree 2).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def shiftDerivation (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2)
    (hL : ∀ x, v x ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) :
    LieDerivation R (FreeLieAlgebra.completion R X) (FreeLieAlgebra.completion R X) where
  toLinearMap := shiftLinear v hV hL
  leibniz' a b := Subtype.ext (Subtype.ext (by
    show shiftSeries v (⁅a, b⁆ : FreeLieAlgebra.completion R X).1.1 =
      (⁅a, shiftLinear v hV hL b⁆ : FreeLieAlgebra.completion R X).1.1 -
        (⁅b, shiftLinear v hV hL a⁆ : FreeLieAlgebra.completion R X).1.1
    rw [coe_lie, coe_lie, coe_lie, coe_shiftLinear, coe_shiftLinear, shiftSeries_sub,
      shiftSeries_mul, shiftSeries_mul]
    abel))

/-- `shiftDerivation v hV hL` sends `gen x` to the series `v x t²`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem shiftDerivation_gen (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2)
    (hL : ∀ x, v x ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) (x : X) :
    (shiftDerivation v hV hL (gen R X x)).1.1 = PowerSeries.monomial 2 (v x) := by
  show shiftSeries v (gen R X x).1.1 = _
  refine PowerSeries.ext fun n => ?_
  rw [coeff_shiftSeries, coe_gen]
  rcases n with _ | _ | _ | n <;> simp [PowerSeries.coeff_monomial, freeDeriv_ι]

/-- `shiftDerivation v hV hL` maps every `F^k` into `F^k` (even into `F^(k+1)`).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem shiftDerivation_preserves_filtration (v : X → FreeAlgebra R X)
    (hV : ∀ x, v x ∈ Submodule.span R (Set.range (FreeAlgebra.ι R)) ^ 2)
    (hL : ∀ x, v x ∈ (FreeLieAlgebra.lift R (FreeAlgebra.ι R) :
      FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X).range) (k : ℕ)
    (f : FreeLieAlgebra.completion R X) (hf : ∀ m < k, PowerSeries.coeff m f.1.1 = 0) (m : ℕ)
    (hm : m < k) : PowerSeries.coeff m (shiftDerivation v hV hL f).1.1 = 0 := by
  show PowerSeries.coeff m (shiftSeries v f.1.1) = 0
  rw [coeff_shiftSeries]
  split_ifs
  · rfl
  · rw [hf (m - 1) (by omega), map_zero]

end NonUniform

/-- The values `x₁ ↦ x₁ x₂ - x₂ x₁`, `x₂, x₃ ↦ 0` on three letters.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def nonUniformValues : Fin 3 → FreeAlgebra ℚ (Fin 3) :=
  ![FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1 - FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0, 0, 0]

/-- The values `nonUniformValues` are of degree 2.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem nonUniformValues_mem_pow (x : Fin 3) :
    nonUniformValues x ∈ Submodule.span ℚ (Set.range (FreeAlgebra.ι ℚ)) ^ 2 := by
  have hx : ∀ y : Fin 3, FreeAlgebra.ι ℚ y ∈ Submodule.span ℚ (Set.range (FreeAlgebra.ι ℚ)) :=
    fun y => Submodule.subset_span ⟨y, rfl⟩
  fin_cases x
  · rw [pow_two]
    exact sub_mem (Submodule.mul_mem_mul (hx 0) (hx 1)) (Submodule.mul_mem_mul (hx 1) (hx 0))
  · exact zero_mem _
  · exact zero_mem _

/-- The values `nonUniformValues` are Lie elements.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem nonUniformValues_mem_range (x : Fin 3) :
    nonUniformValues x ∈ (FreeLieAlgebra.lift ℚ (FreeAlgebra.ι ℚ) :
      FreeLieAlgebra ℚ (Fin 3) →ₗ⁅ℚ⁆ FreeAlgebra ℚ (Fin 3)).range := by
  fin_cases x
  · exact ⟨⁅FreeLieAlgebra.of ℚ (0 : Fin 3), FreeLieAlgebra.of ℚ (1 : Fin 3)⁆, by
      simp [nonUniformValues, LieRing.of_associative_ring_bracket]⟩
  · exact zero_mem _
  · exact zero_mem _

/-- The derivation `D` of `L^_3` over `ℚ` with `D x₁ = ⁅x₁, x₂⁆`,
`D x₂ = D x₃ = 0`. Tangential with `a₁ = x₂`, `a₂ = a₃ = 0`, but no one `a` serves all three
letters (it would commute with `x₃` in degree 1, yet not with `x₁`).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
def nonUniformDerivation :
    LieDerivation ℚ (FreeLieAlgebra.completion ℚ (Fin 3)) (FreeLieAlgebra.completion ℚ (Fin 3)) :=
  shiftDerivation nonUniformValues nonUniformValues_mem_pow nonUniformValues_mem_range

/-- The values of `nonUniformDerivation` on the three letters.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem nonUniformDerivation_apply_gen :
    nonUniformDerivation (gen ℚ (Fin 3) 0) = ⁅gen ℚ (Fin 3) 0, gen ℚ (Fin 3) 1⁆ ∧
      nonUniformDerivation (gen ℚ (Fin 3) 1) = 0 ∧ nonUniformDerivation (gen ℚ (Fin 3) 2) = 0 := by
  refine ⟨Subtype.ext (Subtype.ext ?_), Subtype.ext (Subtype.ext ?_),
    Subtype.ext (Subtype.ext ?_)⟩
  · rw [nonUniformDerivation, shiftDerivation_gen, coe_lie, coe_gen, coe_gen,
      PowerSeries.monomial_mul_monomial, PowerSeries.monomial_mul_monomial, ← map_sub]
    rfl
  · rw [nonUniformDerivation, shiftDerivation_gen]
    simp [nonUniformValues]
  · rw [nonUniformDerivation, shiftDerivation_gen]
    simp [nonUniformValues]

/-- On three letters over `ℚ` the derivation `x₁ ↦ ⁅x₁, x₂⁆`, `x₂, x₃ ↦ 0` is
tangential (each letter has its own `a_i`, as printed: `∀ i ∃ a_i`). On two letters every degree-one tangential derivation is inner
(`x₁ ↦ ⁅x₁, x₂⁆`, `x₂ ↦ ⁅x₂, x₁⁆` is `ad (-(x₁ + x₂))`), so the test object has three letters.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem exists_mem_apply_gen_eq :
    ∃ D ∈ FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin 3),
      D (FreeLieAlgebra.completion.gen ℚ (Fin 3) 0) =
          ⁅FreeLieAlgebra.completion.gen ℚ (Fin 3) 0, FreeLieAlgebra.completion.gen ℚ (Fin 3) 1⁆ ∧
        D (FreeLieAlgebra.completion.gen ℚ (Fin 3) 1) = 0 ∧
        D (FreeLieAlgebra.completion.gen ℚ (Fin 3) 2) = 0 := by
  obtain ⟨h0, h1, h2⟩ := nonUniformDerivation_apply_gen
  refine ⟨nonUniformDerivation, mem_tangentialDerivations.mpr
    ⟨shiftDerivation_preserves_filtration _ _ _, fun x => ?_⟩, h0, h1, h2⟩
  fin_cases x
  · exact ⟨gen ℚ (Fin 3) 1, h0⟩
  · exact ⟨0, by
      show nonUniformDerivation (gen ℚ (Fin 3) 1) = ⁅gen ℚ (Fin 3) 1, 0⁆
      rw [h1, lie_zero]⟩
  · exact ⟨0, by
      show nonUniformDerivation (gen ℚ (Fin 3) 2) = ⁅gen ℚ (Fin 3) 2, 0⁆
      rw [h2, lie_zero]⟩

/-- Separation: no single `a` has `D (gen x) = ⁅gen x, a⁆` for all three letters (degree-2
coefficients under `x₁, x₃ ↦ E₂₁`, `x₂ ↦ E₁₂`).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem nonUniformDerivation_not_uniform :
    ¬ ∃ a, ∀ x, nonUniformDerivation (gen ℚ (Fin 3) x) = ⁅gen ℚ (Fin 3) x, a⁆ := by
  rintro ⟨a, ha⟩
  obtain ⟨h0, -, h2⟩ := nonUniformDerivation_apply_gen
  have hc : ∀ (x : Fin 3) (b : FreeLieAlgebra.completion ℚ (Fin 3)), PowerSeries.coeff 2
      (⁅gen ℚ (Fin 3) x, b⁆ : FreeLieAlgebra.completion ℚ (Fin 3)).1.1 =
        FreeAlgebra.ι ℚ x * PowerSeries.coeff 1 b.1.1 -
          PowerSeries.coeff 1 b.1.1 * FreeAlgebra.ι ℚ x :=
    fun x b => by
      rw [coe_lie, coe_gen, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      simp [Finset.Nat.sum_antidiagonal_succ, PowerSeries.coeff_monomial]
  have hb := hc 0 a
  rw [← ha 0, h0, hc 0, coe_gen, PowerSeries.coeff_monomial, if_pos rfl] at hb
  have e2 := hc 2 a
  rw [← ha 2, h2, show ((0 : FreeLieAlgebra.completion ℚ (Fin 3)) :
    FreeAlgebra.powerSeriesCompletion ℚ (Fin 3)).1 = 0 from rfl, map_zero] at e2
  let φ := FreeAlgebra.lift ℚ ![!![(0 : ℚ), 0; 1, 0], !![0, 1; 0, 0], !![0, 0; 1, 0]]
  have h02 : φ (FreeAlgebra.ι ℚ 0) = φ (FreeAlgebra.ι ℚ 2) := by simp [φ]
  have k : φ (FreeAlgebra.ι ℚ 0 * FreeAlgebra.ι ℚ 1 - FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0) =
      0 := by
    rw [hb, map_sub, map_mul, map_mul, h02, ← map_mul, ← map_mul, ← map_sub, ← e2, map_zero]
  have k00 := congrFun (congrFun k 0) 0
  simp [φ] at k00

/-- `x₁ x₂ ≠ x₂ x₁` in `FreeAlgebra ℚ (Fin 2)`, by the matrices `E₁₂`, `E₂₁`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem ι_mul_ι_ne :
    FreeAlgebra.ι ℚ (0 : Fin 2) * FreeAlgebra.ι ℚ 1 ≠ FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0 := by
  intro h
  have := congrArg (FreeAlgebra.lift ℚ ![!![(0 : ℚ), 1; 0, 0], !![0, 0; 1, 0]]) h
  have e := congrFun (congrFun this 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e

/-- `⁅x₁, x₂⁆ ≠ 0` in the completion (its coefficient 2 is `x₁ x₂ - x₂ x₁`), so the
inhabitant is non-zero.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem lie_gen_zero_gen_one_ne_zero :
    ⁅FreeLieAlgebra.completion.gen ℚ (Fin 2) 0, FreeLieAlgebra.completion.gen ℚ (Fin 2) 1⁆ ≠ 0 := by
  intro h
  have h2 := coeff_succ_gen_lie (R := ℚ) (0 : Fin 2) (gen ℚ (Fin 2) 1) 1
  rw [h, coe_gen, PowerSeries.coeff_monomial, if_pos rfl] at h2
  exact ι_mul_ι_ne (sub_eq_zero.mp (by simpa using h2.symm))

/-- No `a` has `⁅gen x, a⁆ = gen y` (coefficient 1 of the bracket is 0, that of `gen y` the
letter `y`).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem not_exists_gen_lie_eq_gen (x y : Fin 2) :
    ¬ ∃ a : FreeLieAlgebra.completion ℚ (Fin 2),
      ⁅FreeLieAlgebra.completion.gen ℚ (Fin 2) x, a⁆ = FreeLieAlgebra.completion.gen ℚ (Fin 2) y := by
  rintro ⟨a, ha⟩
  have h := (coeff_zero_one_gen_lie x a).2
  rw [ha, coe_gen, PowerSeries.coeff_monomial, if_pos rfl] at h
  exact FreeAlgebra.ι_ne_zero y h

/-- Consequence: no derivation with `D (gen 0) = gen y` (in particular `gen 1` or `gen 0`) is
tangential.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem not_mem_of_apply_gen_zero_eq_gen {D : LieDerivation ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
    (FreeLieAlgebra.completion ℚ (Fin 2))} (y : Fin 2) (hD : D (gen ℚ (Fin 2) 0) = gen ℚ (Fin 2) y) :
    D ∉ FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin 2) := by
  intro hmem
  obtain ⟨a, ha⟩ := (mem_tangentialDerivations.mp hmem).2 0
  exact not_exists_gen_lie_eq_gen 0 y ⟨a, ha.symm.trans hD⟩

/-- The inner derivation `ad (-x₂)` is tangential, with `a_i := x₂` for both `i`;
the filtration clause because bracketing with `x₂ ∈ F^1` maps `F^k` into `F^(k+1)`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem ad_neg_gen_one_mem :
    LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1) ∈
      FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin 2) := by
  refine mem_tangentialDerivations.mpr
    ⟨fun k f hf m hm => ?_, fun x => ⟨gen ℚ (Fin 2) 1, ?_⟩⟩
  · rw [LieDerivation.ad_apply_apply, neg_lie]
    show PowerSeries.coeff m (-(⁅gen ℚ (Fin 2) 1, f⁆ : FreeLieAlgebra.completion ℚ (Fin 2)).1.1) = 0
    rw [map_neg, neg_eq_zero]
    cases m with
    | zero => exact (coeff_zero_one_gen_lie 1 f).1
    | succ m => rw [coeff_succ_gen_lie, hf m (by omega), mul_zero, zero_mul, sub_zero]
  · rw [LieDerivation.ad_apply_apply, neg_lie, lie_skew]

/-- Values: `ad (-x₂)` sends `x₁` to `⁅x₁, x₂⁆`, whose coefficient 2 is
`x₁ x₂ - x₂ x₁`, written out in `FreeAlgebra ℚ (Fin 2)` and non-zero there (so the value is not
the fallback `0`).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem ad_neg_gen_one_apply_gen_zero :
    LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1) (FreeLieAlgebra.completion.gen ℚ (Fin 2) 0) =
      ⁅FreeLieAlgebra.completion.gen ℚ (Fin 2) 0, FreeLieAlgebra.completion.gen ℚ (Fin 2) 1⁆ ∧
    PowerSeries.coeff 2 (LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1)
        (FreeLieAlgebra.completion.gen ℚ (Fin 2) 0)).1.1 =
      FreeAlgebra.ι ℚ (0 : Fin 2) * FreeAlgebra.ι ℚ 1 - FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0 ∧
    PowerSeries.coeff 2 (LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1)
        (FreeLieAlgebra.completion.gen ℚ (Fin 2) 0)).1.1 ≠ 0 := by
  have e : LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1) (FreeLieAlgebra.completion.gen ℚ (Fin 2) 0) =
      ⁅FreeLieAlgebra.completion.gen ℚ (Fin 2) 0, FreeLieAlgebra.completion.gen ℚ (Fin 2) 1⁆ := by
    rw [LieDerivation.ad_apply_apply, neg_lie, lie_skew]
  have c : PowerSeries.coeff 2 (LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1)
        (FreeLieAlgebra.completion.gen ℚ (Fin 2) 0)).1.1 =
      FreeAlgebra.ι ℚ (0 : Fin 2) * FreeAlgebra.ι ℚ 1 - FreeAlgebra.ι ℚ 1 * FreeAlgebra.ι ℚ 0 := by
    rw [e, coeff_succ_gen_lie, coe_gen, PowerSeries.coeff_monomial, if_pos rfl]
  exact ⟨e, c, c ▸ sub_ne_zero.mpr ι_mul_ι_ne⟩

/-- `ad (-x₂)` sends `x₂` to `0`, and is not the zero derivation (it does not vanish
at `x₁`), so the kernel at the letters separates `x₂` from `x₁`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem ad_neg_gen_one_apply_gen_one :
    LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1) (FreeLieAlgebra.completion.gen ℚ (Fin 2) 1) =
      0 ∧
    LieDerivation.ad ℚ (FreeLieAlgebra.completion ℚ (Fin 2))
        (-FreeLieAlgebra.completion.gen ℚ (Fin 2) 1) ≠ 0 := by
  refine ⟨by rw [LieDerivation.ad_apply_apply, neg_lie, lie_self, neg_zero], fun h => ?_⟩
  have e := LieDerivation.congr_fun h (FreeLieAlgebra.completion.gen ℚ (Fin 2) 0)
  rw [LieDerivation.ad_apply_apply, neg_lie, lie_skew, LieDerivation.coe_zero, Pi.zero_apply] at e
  exact lie_gen_zero_gen_one_ne_zero e

/-- ambiguity of the `a_i`: `a_i` may be replaced by `a_i + α_i x_i`.
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem apply_gen_eq_lie_add_smul_gen (α : Fin 2 → ℚ)
    (a : Fin 2 → FreeLieAlgebra.completion ℚ (Fin 2))
    {D : LieDerivation ℚ (FreeLieAlgebra.completion ℚ (Fin 2)) (FreeLieAlgebra.completion ℚ (Fin 2))}
    (_hD : D ∈ FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin 2))
    (h : ∀ i, D (gen ℚ (Fin 2) i) = ⁅gen ℚ (Fin 2) i, a i⁆) (i : Fin 2) :
    D (gen ℚ (Fin 2) i) = ⁅gen ℚ (Fin 2) i, a i + α i • gen ℚ (Fin 2) i⁆ := by
  rw [h i, lie_add, lie_smul, lie_self, smul_zero, add_zero]

/-- T8: the degree derivation maps every `F^k` into `F^k` but is not tangential (it fixes `x₁`,
which is no `⁅x₁, a⁆` by T3).
Catalogue: qt-def-tangential-derivation-of-the-completed-free-lie-algebra. -/
theorem degreeDerivation_not_mem :
    degreeDerivation (R := ℚ) (X := Fin 2) ∉
      FreeLieAlgebra.completion.tangentialDerivations ℚ (Fin 2) :=
  not_mem_of_apply_gen_zero_eq_gen 0 (degreeDerivation_gen 0)

end FreeLieAlgebra.completion.Sanity
