import Canon.Lemmas.DrinfeldCategory.AssociatorTwistBetween
import Canon.Lemmas.DrinfeldCategory.AssociatorKZ
import Canon.Lemmas.Lie.TensorCoboundary
import Canon.Lemmas.DrinfeldCategory.AssociatorRetract

/-!
# A rational associator of a Lie algebra with a symmetric invariant tensor

For a Lie algebra `g` over a commutative `ℚ`-algebra `k` with a symmetric invariant tensor `t`,
an associator of `(g, t)` is obtained from the Knizhnik–Zamolodchikov series of the Lie algebra
`K ⊗ g` over `K = k ⊗ ℂ` by induction on the degree: the coefficients are brought back to `k` by a
`k`-linear retraction of `K`, after a twist that makes the terms of lower degree rational.

The first part of the file is the induction, for an arbitrary commutative `k`-algebra `K` with a
`k`-linear form `r` such that `r 1 = 1`, an associator `Ψ` over `K` of the extension of scalars of
`(g, t)` and an operator `P` over `K` solving the coboundary equation: the series of
`LieAlgebra.descentSeq` satisfy the axioms of an associator of `(g, t)` below higher and higher
degrees and agree with each other below these degrees, so that their limit `LieAlgebra.descent`
is an associator.  The construction commutes with homomorphisms of Lie algebras.

## Main definitions

* `LieAlgebra.descentSeq`, `LieAlgebra.descent`: the descent of a series over `K`, degree by
  degree and in the limit.
* `LieAlgebra.ratAssociator k g t`: the associator of `(g, t)`.
-/

open scoped TensorProduct

namespace LieAlgebra

universe u

open UniversalEnvelopingAlgebra

section Descent

variable (k : Type u) [CommRing k] (K : Type u) [CommRing K] [Algebra k K]
  (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The series over `k` of the descent of a series `Ψ` over `K` along a `k`-linear form `r` on
`K`, for an operator `P` over `K` from the third tensor power to the tensor square and a degree
`m`: the series of index `0` is the retraction of `Ψ`, and the series of index `j + 1` is the
retraction of the twist of `Ψ` by the twist of index `m + j` of `twistSeq` relating `Ψ` and the
base change of the series of index `j`. -/
noncomputable def descentSeq (r : K →ₗ[k] k)
    (P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g))
    (Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))) (m : ℕ) :
    ℕ → PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)
  | 0 => retractSeries k K g (Fin 3) r Ψ
  | j + 1 => retractSeries k K g (Fin 3) r
      (UniversalEnvelopingAlgebra.twistedAssociator K (K ⊗[k] g)
        (twistSeq K (K ⊗[k] g) P Ψ
          (PowerSeries.map (baseChange k K g (Fin 3)) (descentSeq r P Ψ m j)) (m + j))⁻¹ Ψ)

/-- The descent of a series `Ψ` over `K` along a `k`-linear form `r` on `K`, for an operator `P`
over `K` and a degree `m`: the series over `k` whose coefficient of `ℏ ^ d` is that of the series
of index `d - m` of `descentSeq`. -/
noncomputable def descent (r : K →ₗ[k] k)
    (P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g))
    (Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))) (m : ℕ) :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.mk fun d => PowerSeries.coeff d (descentSeq k K g r P Ψ m (d - m))

variable {k K g}

/-- The coefficients of degree at most `m` of the descent are the retractions of those of the
series. -/
theorem coeff_descent_of_le (r : K →ₗ[k] k)
    (P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g))
    (Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))) {m d : ℕ}
    (hd : d ≤ m) :
    PowerSeries.coeff d (descent k K g r P Ψ m) =
      retract k K g (Fin 3) r (PowerSeries.coeff d Ψ) := by
  rw [descent, PowerSeries.coeff_mk, Nat.sub_eq_zero_of_le hd, descentSeq, coeff_retractSeries]

variable [Algebra ℚ k] [Algebra ℚ K]

/-- One step of the descent: if `Φ` satisfies the axioms of an associator of `(g, t)` below
degree `n + 1`, then the retraction of the twist of an associator `Ψ` over `K` that agrees with
the base change of `Φ` below degree `n + 1` satisfies the axioms below degree `n + 2`, and it
agrees with `Φ` below degree `n + 1`. -/
theorem descent_step {r : K →ₗ[k] k} (hr : r 1 = 1) {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t)
    {P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g)}
    (hP : IsPrimitiveOperator K (K ⊗[k] g) P)
    {Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    (hΨ : IsAlgAssociator K (K ⊗[k] g) (extendScalarsTensor k K g t) Ψ) {n : ℕ}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : IsAlgAssociatorBelow k g (n + 1) t Φ) :
    IsAlgAssociatorBelow k g (n + 2) t (retractSeries k K g (Fin 3) r
      (UniversalEnvelopingAlgebra.twistedAssociator K (K ⊗[k] g)
        (twistSeq K (K ⊗[k] g) P Ψ (PowerSeries.map (baseChange k K g (Fin 3)) Φ) n)⁻¹ Ψ)) ∧
    PowerSeries.EqBelow (n + 1) (retractSeries k K g (Fin 3) r
      (UniversalEnvelopingAlgebra.twistedAssociator K (K ⊗[k] g)
        (twistSeq K (K ⊗[k] g) P Ψ (PowerSeries.map (baseChange k K g (Fin 3)) Φ) n)⁻¹ Ψ)) Φ := by
  obtain ⟨hinv, h0, hsym, hcounit, heq⟩ :=
    twistSeq_spec (ht.extendScalars K) hP hΨ n (hΦ.baseChange K)
  have hΨ' := IsAlgAssociator.twistedAssociator K (K ⊗[k] g) (ht.extendScalars K) hΨ _ hinv h0 hsym
      hcounit
  exact ⟨hΨ'.isAlgAssociatorBelow_retractSeries hr
    (isRationalBelow_of_eqBelow heq hΨ'.coeff_zero), eqBelow_retractSeries k K g _ hr heq⟩

section Spec

variable {r : K →ₗ[k] k} (hr : r 1 = 1) {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
  {P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
    ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g)}
  (hP : IsPrimitiveOperator K (K ⊗[k] g) P)
  {Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
  (hΨ : IsAlgAssociator K (K ⊗[k] g) (extendScalarsTensor k K g t) Ψ) {m : ℕ}
  (hm : IsRationalBelow k K g (Fin 3) m Ψ)

include hr ht hP hΨ hm

/-- The series of index `j` of the descent satisfies the axioms of an associator below degree
`m + j + 1`. -/
theorem isAlgAssociatorBelow_descentSeq (j : ℕ) :
    IsAlgAssociatorBelow k g (m + j + 1) t (descentSeq k K g r P Ψ m j) := by
  induction j with
  | zero => exact hΨ.isAlgAssociatorBelow_retractSeries hr hm
  | succ j ih => exact (descent_step hr ht hP hΨ ih).1

/-- The series of indices `j + 1` and `j` of the descent agree below degree `m + j + 1`. -/
theorem eqBelow_descentSeq_succ (j : ℕ) :
    PowerSeries.EqBelow (m + j + 1) (descentSeq k K g r P Ψ m (j + 1))
      (descentSeq k K g r P Ψ m j) :=
  (descent_step hr ht hP hΨ (isAlgAssociatorBelow_descentSeq hr ht hP hΨ hm j)).2

/-- The descent of an associator over `K` of the extension of scalars of `(g, t)` that is
rational below degree `m` is an associator of `(g, t)`. -/
theorem isAlgAssociator_descent : IsAlgAssociator k g t (descent k K g r P Ψ m) := by
  have h1 : ∀ n, PowerSeries.EqBelow (n + 1) (descentSeq k K g r P Ψ m (n + 1 - m))
      (descentSeq k K g r P Ψ m (n - m)) := by
    intro n
    by_cases hn : n < m
    · rw [Nat.sub_eq_zero_of_le hn, Nat.sub_eq_zero_of_le hn.le]
      exact PowerSeries.EqBelow.refl _ _
    · have e : n + 1 - m = (n - m) + 1 := by omega
      rw [e]
      exact (eqBelow_descentSeq_succ hr ht hP hΨ hm (n - m)).mono (by omega)
  have h2 := PowerSeries.eqBelow_mk_of_forall_eqBelow_succ
    (fun n => descentSeq k K g r P Ψ m (n - m)) h1
  refine isAlgAssociator_of_forall_isAlgAssociatorBelow fun n => ?_
  have h3 : IsAlgAssociatorBelow k g (n + 1) t (descentSeq k K g r P Ψ m (n - m)) :=
    (isAlgAssociatorBelow_descentSeq hr ht hP hΨ hm (n - m)).mono (by omega)
  exact (h3.congr (h2 n)).mono (Nat.le_succ n)

end Spec

end Descent

section Natural

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g'] [LieAlgebra k g']

/-- The series of the descent commute with a homomorphism of Lie algebras, for operators and
series over `K` that commute with its extension of scalars. -/
theorem map_descentSeq (φ : g →ₗ⁅k⁆ g') (r : K →ₗ[k] k)
    {P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g)}
    {P' : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g')) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g')}
    (hPP' : ∀ ψ, mapTensorPower K (extendScalarsHom k K φ) 2 (P ψ) =
      P' (mapTensorPower K (extendScalarsHom k K φ) 3 ψ))
    {Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    {Ψ' : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g'))}
    (hΨ : PowerSeries.map (mapTensorPower K (extendScalarsHom k K φ) 3).toRingHom Ψ = Ψ')
    (m j : ℕ) :
    PowerSeries.map (mapTensorPower k φ 3).toRingHom (descentSeq k K g r P Ψ m j) =
      descentSeq k K g' r P' Ψ' m j := by
  induction j with
  | zero =>
    rw [descentSeq, descentSeq, ← hΨ]
    exact ((baseChangeCompatible_mapOn k K (Fin 3) φ).retractSeries_map r Ψ).symm
  | succ j ih =>
    rw [descentSeq, descentSeq, ← ih, ← hΨ]
    refine ((baseChangeCompatible_mapOn k K (Fin 3) φ).retractSeries_map r _).symm.trans ?_
    congr 1
    refine (map_mapTensorPower_twistedAssociator (extendScalarsHom k K φ) ?_ Ψ)
    rw [map_twistSeq (extendScalarsHom k K φ) hPP']
    congr 2
    exact (baseChangeCompatible_mapOn k K (Fin 3) φ).map_map_baseChange _

/-- The descent commutes with a homomorphism of Lie algebras, for operators and series over `K`
that commute with its extension of scalars. -/
theorem map_descent (φ : g →ₗ⁅k⁆ g') (r : K →ₗ[k] k)
    {P : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g)) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g)}
    {P' : (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g')) →
      ⨂[K] (_ : Fin 2), UniversalEnvelopingAlgebra K (K ⊗[k] g')}
    (hPP' : ∀ ψ, mapTensorPower K (extendScalarsHom k K φ) 2 (P ψ) =
      P' (mapTensorPower K (extendScalarsHom k K φ) 3 ψ))
    {Ψ : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g))}
    {Ψ' : PowerSeries (⨂[K] (_ : Fin 3), UniversalEnvelopingAlgebra K (K ⊗[k] g'))}
    (hΨ : PowerSeries.map (mapTensorPower K (extendScalarsHom k K φ) 3).toRingHom Ψ = Ψ')
    (m : ℕ) :
    PowerSeries.map (mapTensorPower k φ 3).toRingHom (descent k K g r P Ψ m) =
      descent k K g' r P' Ψ' m := by
  ext d
  rw [PowerSeries.coeff_map, descent, descent, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← map_descentSeq φ r hPP' hΨ, PowerSeries.coeff_map]

end Natural

section Rational

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- For a commutative `ℚ`-algebra `k` there is a `k`-linear form on `k ⊗ ℂ` with the value `1`
at `1`. -/
theorem exists_linear_form_tensor_complex (k : Type u) [CommRing k] [Algebra ℚ k] :
    ∃ r : k ⊗[ℚ] ℂ →ₗ[k] k, r 1 = 1 := by
  obtain ⟨ρ, hρ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (algebraMap ℚ ℂ).injective)
  have h1 : ρ 1 = 1 := by simpa using LinearMap.congr_fun hρ 1
  refine ⟨(TensorProduct.AlgebraTensorModule.rid ℚ k k).toLinearMap ∘ₗ
    TensorProduct.AlgebraTensorModule.map (LinearMap.id : k →ₗ[k] k) ρ, ?_⟩
  rw [Algebra.TensorProduct.one_def, LinearMap.comp_apply,
    TensorProduct.AlgebraTensorModule.map_tmul, h1]
  simp

/-- A `k`-linear form on `k ⊗ ℂ` with the value `1` at `1`. -/
noncomputable def tensorComplexForm (k : Type u) [CommRing k] [Algebra ℚ k] :
    k ⊗[ℚ] ℂ →ₗ[k] k :=
  (exists_linear_form_tensor_complex k).choose

/-- The form `tensorComplexForm k` has the value `1` at `1`. -/
theorem tensorComplexForm_one (k : Type u) [CommRing k] [Algebra ℚ k] :
    tensorComplexForm k 1 = 1 :=
  (exists_linear_form_tensor_complex k).choose_spec

/-- The associator of a Lie algebra `g` over a commutative `ℚ`-algebra `k` with a tensor `t`,
obtained from the Knizhnik–Zamolodchikov series by descent: the descent along a `k`-linear form
on `K = k ⊗ ℂ` with the value `1` at `1`, from degree `3` on, of the Knizhnik–Zamolodchikov series
of the extension of scalars of `(g, t)` to `K`. -/
noncomputable def ratAssociator (k : Type u) [CommRing k] [Algebra ℚ k] (g : Type u) [LieRing g]
    [LieAlgebra k g] (t : g ⊗[k] g) :
    PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
  descent k (k ⊗[ℚ] ℂ) g (tensorComplexForm k) (symPrimitive (k ⊗[ℚ] ℂ) ((k ⊗[ℚ] ℂ) ⊗[k] g))
    (kzSeries (k ⊗[ℚ] ℂ) ((k ⊗[ℚ] ℂ) ⊗[k] g) (extendScalarsTensor k (k ⊗[ℚ] ℂ) g t)) 3

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The series `ratAssociator k g t` has no term of degree one. -/
theorem coeff_one_ratAssociator (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g) :
    PowerSeries.coeff 1 (ratAssociator k g t) = 0 := by
  rw [ratAssociator, coeff_descent_of_le _ _ _ (by norm_num), coeff_one_kzSeries, map_zero]

/-- The term of degree two of the Knizhnik–Zamolodchikov series of the extension of scalars is
the base change of `[t₁₂, t₂₃] / 24`. -/
theorem coeff_two_kzSeries_extendScalars (g : Type u) [LieRing g] [LieAlgebra k g]
    (t : g ⊗[k] g) :
    PowerSeries.coeff 2
        (kzSeries (k ⊗[ℚ] ℂ) ((k ⊗[ℚ] ℂ) ⊗[k] g) (extendScalarsTensor k (k ⊗[ℚ] ℂ) g t)) =
      baseChange k (k ⊗[ℚ] ℂ) g (Fin 3) (algebraMap ℚ k (1 / 24) •
        (legPair k g 3 0 1 t * legPair k g 3 1 2 t -
          legPair k g 3 1 2 t * legPair k g 3 0 1 t)) := by
  rw [coeff_two_kzSeries, baseChange_algebraMap_rat_smul, map_sub, map_mul, map_mul,
    baseChange_legPair, baseChange_legPair]

/-- The term of degree two of `ratAssociator k g t` is `[t₁₂, t₂₃] / 24`. -/
theorem coeff_two_ratAssociator (g : Type u) [LieRing g] [LieAlgebra k g] (t : g ⊗[k] g) :
    PowerSeries.coeff 2 (ratAssociator k g t) = algebraMap ℚ k (1 / 24) •
      (legPair k g 3 0 1 t * legPair k g 3 1 2 t - legPair k g 3 1 2 t * legPair k g 3 0 1 t) := by
  rw [ratAssociator, coeff_descent_of_le _ _ _ (by norm_num), coeff_two_kzSeries_extendScalars,
    retract_baseChange k _ g _ (tensorComplexForm_one k)]

/-- For a symmetric invariant tensor `t`, the series `ratAssociator k g t` satisfies the axioms of
an associator of `(g, t)`. -/
theorem isAlgAssociator_ratAssociator (g : Type u) [LieRing g] [LieAlgebra k g] {t : g ⊗[k] g}
    (ht : IsSymmInvariantTensor k t) : IsAlgAssociator k g t (ratAssociator k g t) := by
  have hΨ := isAlgAssociator_kzSeries (k ⊗[ℚ] ℂ) ((k ⊗[ℚ] ℂ) ⊗[k] g)
    (ht.extendScalars (k ⊗[ℚ] ℂ))
  refine isAlgAssociator_descent (tensorComplexForm_one k) ht
    (isPrimitiveOperator_symPrimitive (k ⊗[ℚ] ℂ) ((k ⊗[ℚ] ℂ) ⊗[k] g)) hΨ ?_
  rintro d (hd | rfl)
  · interval_cases d
    · exact ⟨1, by rw [hΨ.coeff_zero, map_one]⟩
    · exact ⟨0, by rw [coeff_one_kzSeries, map_zero]⟩
    · exact ⟨_, (coeff_two_kzSeries_extendScalars k g t).symm⟩
  · exact ⟨1, by rw [hΨ.coeff_zero, map_one]⟩

/-- The series `ratAssociator k g t` commutes with homomorphisms of Lie algebras. -/
theorem map_ratAssociator {g g' : Type u} [LieRing g] [LieAlgebra k g] [LieRing g']
    [LieAlgebra k g'] (φ : g →ₗ⁅k⁆ g') (t : g ⊗[k] g) :
    PowerSeries.map (mapTensorPower k φ 3).toRingHom (ratAssociator k g t) =
      ratAssociator k g' (TensorProduct.map (φ : g →ₗ[k] g') (φ : g →ₗ[k] g') t) := by
  rw [ratAssociator, ratAssociator, ← map_extendScalarsTensor, ← map_kzSeries]
  exact map_descent φ _ (mapTensorPower_symPrimitive (extendScalarsHom k (k ⊗[ℚ] ℂ) φ)) rfl 3

end Rational

end LieAlgebra
