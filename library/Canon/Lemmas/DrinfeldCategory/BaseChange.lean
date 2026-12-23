import Canon.DrinfeldCategory.Tensor
import Canon.Lemmas.Lie.Cabling.BaseChange
import Canon.Lemmas.Lie.CasimirTensorSum
import Canon.Lemmas.Lie.RationalForm.Basic
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChangeIso
import Canon.Lemmas.QuantumGroup.HadicPBW.BaseChangeTensor

/-!
# Base change for enveloping algebras, their series and the twist package

Let `k₀ → k` be a homomorphism of commutative rings, `g₀` a Lie algebra over `k₀`, `g` a Lie
algebra over `k` and `j : g₀ → g` a semilinear map that preserves brackets.  It induces ring
homomorphisms between the tensor powers of the enveloping algebras, compatible with all the
cabling maps; composed with the substitution `ℏ ↦ c ℏ` they act on the series in `ℏ`.  When a
basis of `g₀` goes to a basis of `g`, these maps carry an associator of `(g₀, t₀)` to an
associator of `(g, t)` for `t = c • (j ⊗ j) t₀`, the Casimir tensor of a form `B₀` to that of a
form `B` with `B₀ = c • B`, and an isomorphism of `U_h(𝔤)` over `ℚ` with `U(g₀)[[ℏ]]`,
together with its twist, to the same data over `k`.

## Main definitions

* `PowerSeries.mapScale β c`: the ring homomorphism `∑ aₙ ℏⁿ ↦ ∑ cⁿ β(aₙ) ℏⁿ`.
* `UniversalEnvelopingAlgebra.mapSemilinear`, `UniversalEnvelopingAlgebra.mapSemilinearPower`: the
  homomorphisms `U(g₀) → U(g)` and `U(g₀)^{⊗ n} → U(g)^{⊗ n}`.
* `QuantumGroup.UhB.IsTwistPackage`: an isomorphism `ψ : U_h(𝔤) → U(g)[[ℏ]]` and a twist `F`
  that carry the coproduct, the universal R-matrix and the counit of `U_h(𝔤)` to
  `F Δ₀ F⁻¹`, `F₂₁ exp(ℏ t / 2) F⁻¹` and the counit of `U(g)`, the series whose twist by `F⁻¹`
  is `1` being an associator of `(g, t)`.

## Main statements

* `LieAlgebra.IsAlgAssociator.mapSemilinearSeries`: base change of associators.
* `UniversalEnvelopingAlgebra.legPair_casimirTensor_eq_smul_mapSemilinearPower`: base change of
  the Casimir tensor.
* `QuantumGroup.UhB.exists_algEquiv_baseChange`: base change of an isomorphism of `U_h(𝔤)`
  with `U(g₀)[[ℏ]]`.
* `QuantumGroup.UhB.IsTwistPackage.baseChange`: base change of the twist package.
-/

open scoped TensorProduct

/-! ### Series: coefficientwise maps composed with `ℏ ↦ c ℏ` -/

namespace PowerSeries

section MapScale

variable {k : Type*} [CommRing k] {A₀ A A₀' A' : Type*} [Ring A₀] [Ring A] [Algebra k A]
  [Ring A₀'] [Ring A'] [Algebra k A']

/-- The ring homomorphism `∑ aₙ ℏⁿ ↦ ∑ cⁿ β(aₙ) ℏⁿ` between rings of power series, for a ring
homomorphism `β` into an algebra over `k` and a scalar `c`: `β` applied to the coefficients,
followed by the substitution `ℏ ↦ c ℏ`. -/
noncomputable def mapScale (β : A₀ →+* A) (c : k) : PowerSeries A₀ →+* PowerSeries A where
  toFun p := PowerSeries.mk fun n => c ^ n • β (coeff n p)
  map_one' := by
    ext n
    rw [coeff_mk, coeff_one, coeff_one]
    split_ifs with h
    · rw [h, pow_zero, one_smul, map_one]
    · rw [map_zero, smul_zero]
  map_mul' p q := by
    ext n
    rw [coeff_mk, coeff_mul, coeff_mul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [coeff_mk, coeff_mk, map_mul, smul_mul_smul_comm, ← pow_add,
      Finset.mem_antidiagonal.1 hx]
  map_zero' := by
    ext n
    rw [coeff_mk, map_zero, map_zero, smul_zero, map_zero]
  map_add' p q := by
    ext n
    rw [coeff_mk, map_add, map_add, smul_add, map_add, coeff_mk, coeff_mk]

theorem coeff_mapScale (β : A₀ →+* A) (c : k) (n : ℕ) (p : PowerSeries A₀) :
    coeff n (mapScale β c p) = c ^ n • β (coeff n p) := by
  change coeff n (PowerSeries.mk fun n => c ^ n • β (coeff n p)) = _
  rw [coeff_mk]

theorem mapScale_C (β : A₀ →+* A) (c : k) (a : A₀) : mapScale β c (C a) = C (β a) := by
  ext n
  rw [coeff_mapScale, coeff_C, coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_smul]
  · rw [map_zero, smul_zero]

/-- Naturality of `mapScale`: a square of ring homomorphisms whose side over `k` is linear
gives a square of maps of series. -/
theorem mapScale_map {β : A₀ →+* A} {β' : A₀' →+* A'} {φ₀ : A₀ →+* A₀'} {φ : A →ₐ[k] A'}
    (h : ∀ a, β' (φ₀ a) = φ (β a)) (c : k) (p : PowerSeries A₀) :
    mapScale β' c (PowerSeries.map φ₀ p) = PowerSeries.map φ.toRingHom (mapScale β c p) := by
  ext n
  rw [coeff_mapScale, coeff_map, coeff_map, coeff_mapScale, h]
  exact (map_smul φ _ _).symm

/-- `mapScale` is semilinear over the homomorphism of scalars `r ↦ r(c X)` with coefficients
mapped by `f`. -/
theorem mapScale_map_algebraMap_mul {k₀ : Type*} [CommRing k₀] [Algebra k₀ A₀] (f : k₀ →+* k)
    {β : A₀ →+* A} (hβ : ∀ r : k₀, β (algebraMap k₀ A₀ r) = algebraMap k A (f r)) (c : k)
    (r : PowerSeries k₀) (p : PowerSeries A₀) :
    mapScale β c (PowerSeries.map (algebraMap k₀ A₀) r * p) =
      PowerSeries.map (algebraMap k A) (QuantumGroup.UhB.scalarHom f c r) * mapScale β c p := by
  rw [map_mul]
  congr 1
  ext n
  rw [coeff_mapScale, coeff_map, coeff_map, QuantumGroup.UhB.coeff_scalarHom, hβ, map_mul,
    map_pow, Algebra.smul_def, map_pow]

end MapScale

end PowerSeries

namespace UniversalEnvelopingAlgebra

universe u₀ u v₀ v

/-! ### The homomorphisms `U(g₀)^{⊗ n} → U(g)^{⊗ n}` -/

section BaseChange

variable (k₀ : Type u₀) [CommRing k₀] (k : Type u) [CommRing k] [Algebra k₀ k]
  {g₀ : Type v₀} [LieRing g₀] [LieAlgebra k₀ g₀] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- The enveloping algebra of a Lie algebra over `k` as an algebra over a ring `k₀` over which
`k` is an algebra. -/
@[reducible] noncomputable def algebraOfTower (g : Type v) [LieRing g] [LieAlgebra k g] :
    Algebra k₀ (UniversalEnvelopingAlgebra k g) :=
  Algebra.compHom _ (algebraMap k₀ k)

attribute [local instance 50] algebraOfTower

theorem isScalarTower_ofTower (g : Type v) [LieRing g] [LieAlgebra k g] :
    IsScalarTower k₀ k (UniversalEnvelopingAlgebra k g) :=
  ⟨fun a b x => by
    rw [Algebra.smul_def (A := k) a b, mul_smul]
    rfl⟩

attribute [local instance] isScalarTower_ofTower

attribute [local instance] LieRing.ofAssociativeRing

variable {k₀ k}

variable (j : g₀ →ₛₗ[algebraMap k₀ k] g) (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)

/-- The homomorphism of Lie algebras over `k₀` from `g₀` to `U(g)` given by a semilinear map
`j : g₀ → g` that preserves brackets. -/
noncomputable def mapSemilinearLie : g₀ →ₗ⁅k₀⁆ UniversalEnvelopingAlgebra k g where
  toFun x := ι k (j x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' r x := by
    rw [map_smulₛₗ, map_smul]
    rfl
  map_lie' {x y} := by rw [hj, LieHom.map_lie]

/-- The homomorphism `U(g₀) → U(g)` induced by a semilinear map `j : g₀ → g` that preserves
brackets, as a homomorphism of algebras over `k₀`. -/
noncomputable def mapSemilinearAlgHom :
    UniversalEnvelopingAlgebra k₀ g₀ →ₐ[k₀] UniversalEnvelopingAlgebra k g :=
  lift k₀ (mapSemilinearLie j hj)

/-- The homomorphism of rings `U(g₀) → U(g)` induced by a semilinear map `j : g₀ → g` that
preserves brackets: it sends `x` in `g₀` to `j x` and a scalar of `k₀` to its image in `k`. -/
noncomputable def mapSemilinear :
    UniversalEnvelopingAlgebra k₀ g₀ →+* UniversalEnvelopingAlgebra k g :=
  (mapSemilinearAlgHom j hj).toRingHom

theorem mapSemilinear_ι (x : g₀) : mapSemilinear j hj (ι k₀ x) = ι k (j x) :=
  lift_ι_apply k₀ _ x

theorem mapSemilinear_algebraMap (r : k₀) :
    mapSemilinear j hj (algebraMap k₀ (UniversalEnvelopingAlgebra k₀ g₀) r) =
      algebraMap k (UniversalEnvelopingAlgebra k g) (algebraMap k₀ k r) :=
  (mapSemilinearAlgHom j hj).commutes r

/-- The homomorphism `U(g₀)^{⊗ n} → U(g)^{⊗ n}` induced by a semilinear map `j : g₀ → g` that
preserves brackets, as a homomorphism of algebras over `k₀`. -/
noncomputable def mapSemilinearPowerAlgHom (n : ℕ) :
    (⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀) →ₐ[k₀]
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  PiTensorProduct.liftCommute (ι := Fin n) (A := fun _ => UniversalEnvelopingAlgebra k₀ g₀)
    (fun i => ((PiTensorProduct.singleAlgHom (R := k)
      (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i).restrictScalars k₀).comp
        (mapSemilinearAlgHom j hj))
    (fun _ _ hii' _ _ => single_commute k g n hii' _ _)

/-- The homomorphism of rings `U(g₀)^{⊗ n} → U(g)^{⊗ n}` induced by a semilinear map
`j : g₀ → g` that preserves brackets: `mapSemilinear j hj` in every tensor factor. -/
noncomputable def mapSemilinearPower (n : ℕ) :
    (⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀) →+*
      ⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g :=
  (mapSemilinearPowerAlgHom j hj n).toRingHom

theorem mapSemilinearPower_single (n : ℕ) (i : Fin n) (a : UniversalEnvelopingAlgebra k₀ g₀) :
    mapSemilinearPower j hj n (PiTensorProduct.singleAlgHom (R := k₀)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k₀ g₀) i a) =
      PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin n => UniversalEnvelopingAlgebra k g) i (mapSemilinear j hj a) :=
  PiTensorProduct.liftCommute_single (ι := Fin n)
    (A := fun _ => UniversalEnvelopingAlgebra k₀ g₀) _ _ i a

theorem mapSemilinearPower_legι (n : ℕ) (i : Fin n) (x : g₀) :
    mapSemilinearPower j hj n (legι k₀ g₀ n i x) = legι k g n i (j x) := by
  rw [legι_apply, mapSemilinearPower_single, mapSemilinear_ι, legι_apply]

theorem mapSemilinearPower_algebraMap (n : ℕ) (r : k₀) :
    mapSemilinearPower j hj n (algebraMap k₀ _ r) =
      algebraMap k (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) (algebraMap k₀ k r) := by
  refine ((mapSemilinearPowerAlgHom j hj n).commutes r).trans ?_
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, algebraMap_smul]

theorem mapSemilinearPower_smul (n : ℕ) (r : k₀)
    (a : ⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀) :
    mapSemilinearPower j hj n (r • a) = algebraMap k₀ k r • mapSemilinearPower j hj n a := by
  rw [Algebra.smul_def, map_mul, mapSemilinearPower_algebraMap, ← Algebra.smul_def]

/-- The base change commutes with the cabling maps. -/
theorem mapSemilinearPower_tensorPowerMap {m n : ℕ} (f : Fin n → Option (Fin m))
    (a : ⨂[k₀] (_ : Fin m), UniversalEnvelopingAlgebra k₀ g₀) :
    mapSemilinearPower j hj n (tensorPowerMap k₀ g₀ f a) =
      tensorPowerMap k g f (mapSemilinearPower j hj m a) := by
  have key : (mapSemilinearPower j hj n).comp (tensorPowerMap k₀ g₀ f).toRingHom =
      (tensorPowerMap k g f).toRingHom.comp (mapSemilinearPower j hj m) := by
    refine ringHom_ext_legAt k₀ g₀ (fun r => ?_) fun i x => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        mapSemilinearPower_algebraMap]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, legAt_fin,
        tensorPowerMap_apply_legι, map_sum, mapSemilinearPower_legι]
  exact RingHom.congr_fun key a

/-- The base change commutes with the leg notation. -/
theorem mapSemilinearPower_legs {m n : ℕ} (e : Fin m ↪ Fin n)
    (a : ⨂[k₀] (_ : Fin m), UniversalEnvelopingAlgebra k₀ g₀) :
    mapSemilinearPower j hj n (legs k₀ g₀ e a) = legs k g e (mapSemilinearPower j hj m a) := by
  have key : (mapSemilinearPower j hj n).comp (legs k₀ g₀ e).toRingHom =
      (legs k g e).toRingHom.comp (mapSemilinearPower j hj m) := by
    refine ringHom_ext_legAt k₀ g₀ (fun r => ?_) fun i x => ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        mapSemilinearPower_algebraMap]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, legAt_fin,
        legs_apply_legι, mapSemilinearPower_legι]
  exact RingHom.congr_fun key a

/-- The base change commutes with the coproduct. -/
theorem mapSemilinearPower_comul (a : UniversalEnvelopingAlgebra k₀ g₀) :
    mapSemilinearPower j hj 2 (comul k₀ g₀ a) = comul k g (mapSemilinear j hj a) := by
  have key : (mapSemilinearPowerAlgHom j hj 2).comp (comul k₀ g₀) =
      ((comul k g).restrictScalars k₀).comp (mapSemilinearAlgHom j hj) := by
    refine hom_ext (R := k₀) (L := g₀) ?_
    ext x
    have h1 : mapSemilinearPower j hj 2 (comul k₀ g₀ (ι k₀ x)) =
        comul k g (mapSemilinear j hj (ι k₀ x)) := by
      rw [comul, comul, lift_ι_apply, mapSemilinear_ι, lift_ι_apply, legSum_apply, legSum_apply,
        map_sum]
      exact Finset.sum_congr rfl fun i _ => mapSemilinearPower_legι j hj 2 i x
    exact h1
  exact DFunLike.congr_fun key a

/-- The base change commutes with the counit. -/
theorem counit_mapSemilinear (a : UniversalEnvelopingAlgebra k₀ g₀) :
    counit k g (mapSemilinear j hj a) = algebraMap k₀ k (counit k₀ g₀ a) := by
  have key : ((counit k g).restrictScalars k₀).comp (mapSemilinearAlgHom j hj) =
      (Algebra.ofId k₀ k).comp (counit k₀ g₀) := by
    refine hom_ext (R := k₀) (L := g₀) ?_
    ext x
    have h1 : counit k g (mapSemilinear j hj (ι k₀ x)) =
        algebraMap k₀ k (counit k₀ g₀ (ι k₀ x)) := by
      rw [mapSemilinear_ι, counit, counit, lift_ι_apply, lift_ι_apply, LieHom.zero_apply,
        LieHom.zero_apply, map_zero]
    exact h1
  exact DFunLike.congr_fun key a

theorem mapSemilinearPower_diag (n : ℕ) (x : g₀) :
    mapSemilinearPower j hj n (diag k₀ g₀ n x) = diag k g n (j x) := by
  rw [diag, diag, legSum_apply, legSum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => mapSemilinearPower_legι j hj n i x

/-- The base change of an invariant is invariant, when the image of `j` spans `g`. -/
theorem mapSemilinearPower_mem_invariants (hspan : Submodule.span k (Set.range j) = ⊤) {n : ℕ}
    {a : ⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀} (ha : a ∈ invariants k₀ g₀ n) :
    mapSemilinearPower j hj n a ∈ invariants k g n := by
  rw [invariants, Subalgebra.mem_centralizer_iff] at ha ⊢
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ Submodule.span k (Set.range j) := hspan ▸ Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    rw [← mapSemilinearPower_diag, ← map_mul, ← map_mul, ha _ ⟨x, rfl⟩]
  | zero => rw [map_zero, zero_mul, mul_zero]
  | add y z _ _ hy hz => rw [map_add, add_mul, mul_add, hy, hz]
  | smul r y _ hy => rw [map_smul, smul_mul_assoc, mul_smul_comm, hy]

/-! ### Series -/

/-- The base change of series in `U(g₀)^{⊗ n}[[ℏ]]`: the base change of the coefficients
followed by the substitution `ℏ ↦ c ℏ`. -/
noncomputable def mapSemilinearSeries (c : k) (n : ℕ) :
    PowerSeries (⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀) →+*
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g) :=
  PowerSeries.mapScale (mapSemilinearPower j hj n) c

theorem coeff_mapSemilinearSeries (c : k) (n d : ℕ)
    (p : PowerSeries (⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀)) :
    PowerSeries.coeff d (mapSemilinearSeries j hj c n p) =
      c ^ d • mapSemilinearPower j hj n (PowerSeries.coeff d p) :=
  PowerSeries.coeff_mapScale _ _ _ _

theorem mapSemilinearSeries_map_tensorPowerMap (c : k) {m n : ℕ} (f : Fin n → Option (Fin m))
    (p : PowerSeries (⨂[k₀] (_ : Fin m), UniversalEnvelopingAlgebra k₀ g₀)) :
    mapSemilinearSeries j hj c n (PowerSeries.map (tensorPowerMap k₀ g₀ f).toRingHom p) =
      PowerSeries.map (tensorPowerMap k g f).toRingHom (mapSemilinearSeries j hj c m p) :=
  PowerSeries.mapScale_map (φ₀ := (tensorPowerMap k₀ g₀ f).toRingHom) (φ := tensorPowerMap k g f)
    (fun a => mapSemilinearPower_tensorPowerMap j hj f a) c p

theorem mapSemilinearSeries_map_legs (c : k) {m n : ℕ} (e : Fin m ↪ Fin n)
    (p : PowerSeries (⨂[k₀] (_ : Fin m), UniversalEnvelopingAlgebra k₀ g₀)) :
    mapSemilinearSeries j hj c n (PowerSeries.map (legs k₀ g₀ e).toRingHom p) =
      PowerSeries.map (legs k g e).toRingHom (mapSemilinearSeries j hj c m p) :=
  PowerSeries.mapScale_map (φ₀ := (legs k₀ g₀ e).toRingHom) (φ := legs k g e)
    (fun a => mapSemilinearPower_legs j hj e a) c p

theorem mapSemilinearSeries_map_comulAt (c : k) {n : ℕ} (i : Fin n)
    (p : PowerSeries (⨂[k₀] (_ : Fin n), UniversalEnvelopingAlgebra k₀ g₀)) :
    mapSemilinearSeries j hj c (n + 1) (PowerSeries.map (comulAt k₀ g₀ i).toRingHom p) =
      PowerSeries.map (comulAt k g i).toRingHom (mapSemilinearSeries j hj c n p) :=
  mapSemilinearSeries_map_tensorPowerMap j hj c _ p

theorem mapSemilinearSeries_map_counitAt (c : k) {n : ℕ} (i : Fin (n + 1))
    (p : PowerSeries (⨂[k₀] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k₀ g₀)) :
    mapSemilinearSeries j hj c n (PowerSeries.map (counitAt k₀ g₀ i).toRingHom p) =
      PowerSeries.map (counitAt k g i).toRingHom (mapSemilinearSeries j hj c (n + 1) p) :=
  mapSemilinearSeries_map_tensorPowerMap j hj c _ p

theorem mapSemilinearSeries_map_comul (c : k) (p : PowerSeries (UniversalEnvelopingAlgebra k₀ g₀)) :
    mapSemilinearSeries j hj c 2 (PowerSeries.map (comul k₀ g₀).toRingHom p) =
      PowerSeries.map (comul k g).toRingHom
        (PowerSeries.mapScale (mapSemilinear j hj) c p) :=
  PowerSeries.mapScale_map (φ₀ := (comul k₀ g₀).toRingHom) (φ := comul k g)
    (fun a => mapSemilinearPower_comul j hj a) c p

theorem map_counit_mapScale_mapSemilinear (c : k)
    (p : PowerSeries (UniversalEnvelopingAlgebra k₀ g₀)) :
    PowerSeries.map (counit k g).toRingHom (PowerSeries.mapScale (mapSemilinear j hj) c p) =
      QuantumGroup.UhB.scalarHom (algebraMap k₀ k) c
        (PowerSeries.map (counit k₀ g₀).toRingHom p) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mapScale, QuantumGroup.UhB.coeff_scalarHom,
    PowerSeries.coeff_map]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul,
    counit_mapSemilinear]

section Rat

variable [Algebra ℚ k₀] [Algebra ℚ k] [IsScalarTower ℚ k₀ k]

/-- The base change of `exp(ℏ t₀ / 2)` is `exp(ℏ t / 2)` when `t₁₂ = c • (t₀)₁₂`. -/
theorem mapSemilinearSeries_expHalf {c : k} {t₀ : g₀ ⊗[k₀] g₀} {t : g ⊗[k] g}
    (ht : legPair k g 2 0 1 t = c • mapSemilinearPower j hj 2 (legPair k₀ g₀ 2 0 1 t₀)) :
    mapSemilinearSeries j hj c 2 (expHalf k₀ g₀ t₀) = expHalf k g t := by
  ext n
  rw [coeff_mapSemilinearSeries, coeff_expHalf, coeff_expHalf, ht,
    mapSemilinearPower_smul, map_pow, smul_pow, ← IsScalarTower.algebraMap_apply ℚ k₀ k,
    smul_comm]

end Rat

end BaseChange

end UniversalEnvelopingAlgebra

namespace LieAlgebra

open UniversalEnvelopingAlgebra

universe u₀ u v₀ v

variable {k₀ : Type u₀} [CommRing k₀] {k : Type u} [CommRing k] [Algebra k₀ k]
  [Algebra ℚ k₀] [Algebra ℚ k] [IsScalarTower ℚ k₀ k]
  {g₀ : Type v₀} [LieRing g₀] [LieAlgebra k₀ g₀] {g : Type v} [LieRing g] [LieAlgebra k g]
  (j : g₀ →ₛₗ[algebraMap k₀ k] g) (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)

/-- **Base change of associators.**  If the image of `j : g₀ → g` spans `g` and
`t₁₂ = c • (t₀)₁₂`, the base change of an associator of `(g₀, t₀)`, composed with `ℏ ↦ c ℏ`, is
an associator of `(g, t)`. -/
theorem IsAlgAssociator.mapSemilinearSeries (hspan : Submodule.span k (Set.range j) = ⊤) {c : k}
    {t₀ : g₀ ⊗[k₀] g₀} {t : g ⊗[k] g}
    (ht : legPair k g 2 0 1 t = c • mapSemilinearPower j hj 2 (legPair k₀ g₀ 2 0 1 t₀))
    {Φ : PowerSeries (⨂[k₀] (_ : Fin 3), UniversalEnvelopingAlgebra k₀ g₀)}
    (h : IsAlgAssociator k₀ g₀ t₀ Φ) :
    IsAlgAssociator k g t (mapSemilinearSeries j hj c 3 Φ) where
  invariant d := by
    rw [coeff_mapSemilinearSeries]
    exact Subalgebra.smul_mem _ (mapSemilinearPower_mem_invariants j hj hspan (h.invariant d)) _
  coeff_zero := by
    rw [coeff_mapSemilinearSeries, h.coeff_zero, map_one, pow_zero, one_smul]
  counit i := by
    rw [← mapSemilinearSeries_map_counitAt, h.counit i, map_one]
  mul_swap := by
    rw [← mapSemilinearSeries_map_tensorPowerMap, ← map_mul, h.mul_swap, map_one]
  swap_mul := by
    rw [← mapSemilinearSeries_map_tensorPowerMap, ← map_mul, h.swap_mul, map_one]
  pentagon := by
    simp only [← mapSemilinearSeries_map_legs, ← mapSemilinearSeries_map_comulAt, ← map_mul]
    rw [h.pentagon]
  hexagon := by
    rw [← mapSemilinearSeries_expHalf j hj ht]
    simp only [← mapSemilinearSeries_map_legs, ← mapSemilinearSeries_map_comulAt,
      ← mapSemilinearSeries_map_tensorPowerMap, ← map_mul]
    rw [h.hexagon]

end LieAlgebra

namespace UniversalEnvelopingAlgebra

universe u₀ u v₀ v

section Basis

variable {k₀ : Type u₀} [CommRing k₀] {k : Type u} [CommRing k] [Algebra k₀ k]
  {g₀ : Type v₀} [LieRing g₀] [LieAlgebra k₀ g₀] {g : Type v} [LieRing g] [LieAlgebra k g]
  (j : g₀ →ₛₗ[algebraMap k₀ k] g) (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)
  {ι' : Type*} (v : Module.Basis ι' k₀ g₀) (v' : Module.Basis ι' k g) (hv : ∀ i, j (v i) = v' i)

include hv in
theorem span_range_eq_top_of_basis : Submodule.span k (Set.range j) = ⊤ := by
  rw [eq_top_iff, ← v'.span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨v i, hv i⟩

include hv in
/-- **Base change of the Casimir tensor.**  If a basis of `g₀` goes to a basis of `g` and the
forms satisfy `B₀ x y = c B (j x) (j y)`, the Casimir tensor of `B` placed in two factors is
`c` times the base change of the Casimir tensor of `B₀` placed in the same factors. -/
theorem legPair_casimirTensor_eq_smul_mapSemilinearPower [Fintype ι'] [Module.Finite k₀ g₀]
    [Module.Projective k₀ g₀] [Module.Finite k g] [Module.Projective k g]
    (B₀ : LinearMap.BilinForm k₀ g₀) (B : LinearMap.BilinForm k g)
    (hB₀ : Function.Bijective B₀) (hB : Function.Bijective B) {c : k}
    (hBB : ∀ x y, algebraMap k₀ k (B₀ x y) = c * B (j x) (j y)) (n : ℕ) (i i' : Fin n) :
    legPair k g n i i' (LieAlgebra.casimirTensor B) =
      c • mapSemilinearPower j hj n (legPair k₀ g₀ n i i' (LieAlgebra.casimirTensor B₀)) := by
  classical
  have hu : ∀ a l, B₀ ((LinearEquiv.ofBijective B₀ hB₀).symm (v.coord a)) (v l) =
      if a = l then 1 else 0 := by
    intro a l
    have h1 : B₀ ((LinearEquiv.ofBijective B₀ hB₀).symm (v.coord a)) = v.coord a :=
      (LinearEquiv.ofBijective B₀ hB₀).apply_symm_apply (v.coord a)
    rw [h1, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have h₀ := LieAlgebra.casimirTensor_eq_sum_tmul B₀ hB₀ v
    (fun a => (LinearEquiv.ofBijective B₀ hB₀).symm (v.coord a)) hu
  have h₁ := LieAlgebra.casimirTensor_eq_sum_tmul B hB v'
    (fun a => c • j ((LinearEquiv.ofBijective B₀ hB₀).symm (v.coord a))) (fun a l => by
      rw [← hv l, map_smul, LinearMap.smul_apply, smul_eq_mul, ← hBB, hu]
      split_ifs <;> simp)
  rw [h₀, h₁, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [legPair_tmul, legPair_tmul, map_mul, mapSemilinearPower_legι, mapSemilinearPower_legι, hv,
    map_smul, smul_mul_assoc]

end Basis

end UniversalEnvelopingAlgebra

/-! ### The completed tensor square of formal series -/

namespace Hadic

namespace FormalSeries

/-- The identification of `S[[h]] ⊗̂ S[[h]]` with `(S ⊗ S)[[h]]` on `a ⊗̂ b`: the product of
the series `a` with coefficients placed in the first factor and the series `b` with
coefficients placed in the second factor. -/
theorem toPowerSeries_tensorSquare_tmul {k : Type*} [CommRing k] {S : Type*} [Ring S]
    [Algebra k S] (a b : FormalSeries S) :
    toPowerSeries (tensorSquare k S (tmul k a b)) =
      PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => S) 0).toRingHom (toPowerSeries a) *
        PowerSeries.map (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => S) 1).toRingHom (toPowerSeries b) := by
  rw [tensorSquare, tensorLift_tmul, map_mul, toPowerSeries_map, toPowerSeries_map]

end FormalSeries

end Hadic

/-! ### The twist package and its base change -/

namespace QuantumGroup

namespace UhB

open UniversalEnvelopingAlgebra PowerSeries

universe u v₀ v

section Package

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type u) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧) (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The twist package of `U_h(𝔤)` at the parameter `t`, for a Lie algebra `g` with a
two-tensor `τ` and a word `w`: an isomorphism `ψ : U_h(𝔤) → U(g)[[ℏ]]` of algebras over `k⟦X⟧`
and an invertible series `F` in `(U(g) ⊗ U(g))[[ℏ]]` with constant term `1` and
`(ε ⊗ id) F = (id ⊗ ε) F = 1`, such that the series
`(id ⊗ Δ₀)(F)⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ₀ ⊗ id)(F)`, whose twist by `F⁻¹` is `1`, is an associator
of `(g, τ)`, and `ψ` carries the coproduct of `U_h(𝔤)` to `x ↦ F Δ₀(x) F⁻¹`, its universal
R-matrix along `w` to `F₂₁ exp(ℏ τ / 2) F⁻¹` and its counit to the counit of `U(g)`. -/
structure IsTwistPackage (τ : g ⊗[k] g) (w : List I)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The constant term of `F` is `1`. -/
  coeff_zero :
    PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- `(ε ⊗ id) F = 1`. -/
  counit_zero : PowerSeries.map (counitAt k g 0).toRingHom
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- `(id ⊗ ε) F = 1`. -/
  counit_one : PowerSeries.map (counitAt k g 1).toRingHom
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- The series whose twist by `F⁻¹` is `1` is an associator of `(g, τ)`. -/
  assoc : LieAlgebra.IsAlgAssociator k g τ
    (PowerSeries.map (comulAt k g 1).toRingHom (F⁻¹ : (PowerSeries _)ˣ) *
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom (F⁻¹ : (PowerSeries _)ˣ) *
      PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom F *
      PowerSeries.map (comulAt k g 0).toRingHom F)
  /-- `ψ` carries the coproduct of `U_h(𝔤)` to `x ↦ F Δ₀(x) F⁻¹`. -/
  comul : ∀ x : UhB k C t,
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhB.comul k C t x))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (ψ x)) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  /-- `ψ` carries the universal R-matrix of `U_h(𝔤)` to `F₂₁ exp(ℏ τ / 2) F⁻¹`. -/
  rMatrix : Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom
          (UhB.rMatrix.quasi k C t w * UhB.rMatrix.cartan k C t (-t)))) =
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      expHalf k g τ *
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  /-- `ψ` carries the counit of `U_h(𝔤)` to the counit of `U(g)`. -/
  counit : ∀ x : UhB k C t,
    PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ x)) = UhB.counit k C t x

end Package

section PackageBaseChange

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type u} [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) {g₀ : Type v₀} [LieRing g₀] [LieAlgebra ℚ g₀]
  {g : Type v} [LieRing g] [LieAlgebra k g]
  (j : g₀ →ₛₗ[algebraMap ℚ k] g) (hj : ∀ x y, j ⁅x, y⁆ = ⁅j x, j y⁆)
  {ι' : Type*} (v : Module.Basis ι' ℚ g₀) (v' : Module.Basis ι' k g) (hv : ∀ i, j (v i) = v' i)
  {c : k} (hc : IsUnit c) (t₀ : ℚ⟦X⟧) {t : k⟦X⟧}
  (ht : PowerSeries.C c * scalarHom (algebraMap ℚ k) c t₀ = t)

omit [Fintype I] [DecidableEq I] in
include hv hc ht in
/-- **Base change of the isomorphism.**  An isomorphism `ψ₀ : U_h(𝔤) → U(g₀)[[ℏ]]` over `ℚ` at
the parameter `t₀` gives an isomorphism `ψ : U_h(𝔤) → U(g)[[ℏ]]` over `k` at the parameter
`c σ(t₀)`, where a `ℚ`-basis of `g₀` goes to a `k`-basis of `g`: the two are intertwined by
every semilinear ring homomorphism `Θ` of the quantum groups that preserves the generators and
by the base change of series composed with `ℏ ↦ c ℏ`. -/
theorem exists_algEquiv_baseChange
    (ψ₀ : UhB ℚ C t₀ ≃ₐ[ℚ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ g₀)) :
    ∃ ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      ∀ Θ : UhB ℚ C t₀ →+* UhB k C t,
        (∀ (r : ℚ⟦X⟧) (u : UhB ℚ C t₀), Θ (r • u) = scalarHom (algebraMap ℚ k) c r • Θ u) →
        (∀ i, Θ (E ℚ C t₀ i) = E k C t i) → (∀ i, Θ (F ℚ C t₀ i) = F k C t i) →
        (∀ i, Θ (H ℚ C t₀ i) = H k C t i) →
        ∀ u, Hadic.FormalSeries.toPowerSeries (ψ (Θ u)) =
          PowerSeries.mapScale (mapSemilinear j hj) c
            (Hadic.FormalSeries.toPowerSeries (ψ₀ u)) := by
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_formalSeries_of_semilinear (algebraMap ℚ k) hc C t₀ ht j hj
    v v' hv ψ₀
    (((Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
      (PowerSeries.mapScale (mapSemilinear j hj) c)).comp
        (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra ℚ g₀)).toRingHom)
    (fun r x => Hadic.FormalSeries.toPowerSeries.injective
      (mapScale_map_algebraMap_mul (algebraMap ℚ k) (mapSemilinear_algebraMap j hj) c r _))
    (fun x => by
      apply Hadic.FormalSeries.toPowerSeries.injective
      change PowerSeries.mapScale (mapSemilinear j hj) c (PowerSeries.C (ι ℚ x)) = _
      rw [mapScale_C, mapSemilinear_ι]
      rfl)
  exact ⟨ψ, fun Θ h1 h2 h3 h4 u => by rw [hψ Θ h1 h2 h3 h4 u]; rfl⟩

include hv hc ht in
/-- **Base change of the twist package.**  Let a `ℚ`-basis of `g₀` go to a `k`-basis of `g`
under a semilinear map `j` that preserves brackets, and let `τ₁₂ = c • (τ₀)₁₂`.  A twist
package `(F₀, ψ₀)` of `U_h(𝔤)` over `ℚ` at the parameter `t₀` for `(g₀, τ₀)` gives a twist
package of `U_h(𝔤)` over `k` at the parameter `c σ(t₀)` for `(g, τ)`, whose twist is the base
change of `F₀` composed with `ℏ ↦ c ℏ`, and whose isomorphism has on the generators the
constant terms that are the images of those of `ψ₀`. -/
theorem IsTwistPackage.baseChange {τ₀ : g₀ ⊗[ℚ] g₀} {τ : g ⊗[k] g}
    (hτ : legPair k g 2 0 1 τ = c • mapSemilinearPower j hj 2 (legPair ℚ g₀ 2 0 1 τ₀))
    (w : List I)
    {F₀ : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ g₀))ˣ}
    {ψ₀ : UhB ℚ C t₀ ≃ₐ[ℚ⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ g₀)}
    (h₀ : IsTwistPackage ℚ C t₀ g₀ τ₀ w F₀ ψ₀) :
    ∃ ψ : UhB k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      IsTwistPackage k C t g τ w (Units.map (mapSemilinearSeries j hj c 2 : _ →* _) F₀) ψ ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (E k C t i))) =
        mapSemilinear j hj
          (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ₀ (E ℚ C t₀ i))))) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (UhB.F k C t i))) =
        mapSemilinear j hj
          (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ₀ (UhB.F ℚ C t₀ i))))) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (H k C t i))) =
        mapSemilinear j hj
          (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ₀ (H ℚ C t₀ i)))) := by
  obtain ⟨Θ, hΘ, hΘE, hΘF, hΘH⟩ :=
    exists_ringHom_semilinear_of_eq (algebraMap ℚ k) hc C t₀ ht
  obtain ⟨Θ₂, h₂, hT, hΔ, hR⟩ :=
    exists_ringHom_tensorSquare_of_semilinear (algebraMap ℚ k) hc C t₀ ht Θ hΘ hΘE hΘF hΘH
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_baseChange C j hj v v' hv hc t₀ ht ψ₀
  have hψΘ := hψ Θ hΘ hΘE hΘF hΘH
  have hspan := span_range_eq_top_of_basis j v v' hv
  -- the square of the identifications of the completed tensor squares
  have hsq : ∀ x : Hadic.completedTensor ℚ (UhB ℚ C t₀) (UhB ℚ C t₀),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Θ₂ x))) =
        mapSemilinearSeries j hj c 2 (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare ℚ (UniversalEnvelopingAlgebra ℚ g₀)
            (Hadic.completedTensorMap ℚ ψ₀.toAlgHom ψ₀.toAlgHom x))) := by
    let Ψ₁ : Hadic.completedTensor ℚ (UhB ℚ C t₀) (UhB ℚ C t₀) →+*
        Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
      ((Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).toRingHom.comp
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom).toRingHom).comp Θ₂
    let Ψ₂ : Hadic.completedTensor ℚ (UhB ℚ C t₀) (UhB ℚ C t₀) →+*
        Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
      ((Hadic.FormalSeries.toPowerSeries
          (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
        (mapSemilinearSeries j hj c 2)).comp
        ((Hadic.FormalSeries.toPowerSeries
            (S := ⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ g₀)).toRingHom.comp
          ((Hadic.FormalSeries.tensorSquare ℚ (UniversalEnvelopingAlgebra ℚ g₀)).toRingHom.comp
            (Hadic.completedTensorMap ℚ ψ₀.toAlgHom ψ₀.toAlgHom).toRingHom))
    have hΨ₁ : ∀ x, Ψ₁ x = Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (Θ₂ x)) := fun x => rfl
    have hΨ₂ : ∀ x, Hadic.FormalSeries.toPowerSeries (Ψ₂ x) =
        mapSemilinearSeries j hj c 2 (Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare ℚ (UniversalEnvelopingAlgebra ℚ g₀)
            (Hadic.completedTensorMap ℚ ψ₀.toAlgHom ψ₀.toAlgHom x))) := fun x => rfl
    have key : Ψ₁ = Ψ₂ := by
      refine Hadic.completedTensor_ringHom_ext_of_semilinear (scalarHom (algebraMap ℚ k) c)
        (scalarHom_X (algebraMap ℚ k) c) (fun r x => ?_) (fun r x => ?_) (fun a b => ?_)
      · rw [hΨ₁, hΨ₁, h₂, map_smul, map_smul]
      · apply Hadic.FormalSeries.toPowerSeries.injective
        rw [Hadic.FormalSeries.toPowerSeries_smul, hΨ₂, hΨ₂, map_smul, map_smul,
          Hadic.FormalSeries.toPowerSeries_smul]
        exact PowerSeries.mapScale_map_algebraMap_mul (algebraMap ℚ k)
          (mapSemilinearPower_algebraMap j hj 2) c r _
      · apply Hadic.FormalSeries.toPowerSeries.injective
        rw [hΨ₁, hΨ₂, hT, Hadic.completedTensorMap_tmul, Hadic.completedTensorMap_tmul,
          Hadic.FormalSeries.toPowerSeries_tensorSquare_tmul,
          Hadic.FormalSeries.toPowerSeries_tensorSquare_tmul, map_mul]
        change _ * _ = PowerSeries.mapScale (mapSemilinearPower j hj 2) c _ *
          PowerSeries.mapScale (mapSemilinearPower j hj 2) c _
        rw [PowerSeries.mapScale_map (β := mapSemilinear j hj)
            (φ := PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0)
            (fun a => mapSemilinearPower_single j hj 2 0 a),
          PowerSeries.mapScale_map (β := mapSemilinear j hj)
            (φ := PiTensorProduct.singleAlgHom (R := k)
              (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1)
            (fun a => mapSemilinearPower_single j hj 2 1 a)]
        change PowerSeries.map _ (Hadic.FormalSeries.toPowerSeries (ψ (Θ a))) *
          PowerSeries.map _ (Hadic.FormalSeries.toPowerSeries (ψ (Θ b))) =
          PowerSeries.map _ (PowerSeries.mapScale (mapSemilinear j hj) c
            (Hadic.FormalSeries.toPowerSeries (ψ₀ a))) *
          PowerSeries.map _ (PowerSeries.mapScale (mapSemilinear j hj) c
            (Hadic.FormalSeries.toPowerSeries (ψ₀ b)))
        rw [hψΘ, hψΘ]
    intro x
    rw [← hΨ₁, key, hΨ₂]
  have hinv : (((Units.map (mapSemilinearSeries j hj c 2 : _ →* _) F₀)⁻¹ :
      (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      mapSemilinearSeries j hj c 2 ((F₀⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) := by
    rw [← map_inv, Units.coe_map, MonoidHom.coe_coe]
  have hval : ((Units.map (mapSemilinearSeries j hj c 2 : _ →* _) F₀ :
      (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      mapSemilinearSeries j hj c 2 (F₀ : PowerSeries _) := by
    rw [Units.coe_map, MonoidHom.coe_coe]
  have hgen0 : ∀ u : UhB ℚ C t₀,
      constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ (Θ u))) =
        mapSemilinear j hj (constantCoeff (Hadic.FormalSeries.toPowerSeries (ψ₀ u))) := by
    intro u
    rw [hψΘ, ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mapScale, pow_zero, one_smul]
  refine ⟨ψ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i => by rw [← hΘE i]; exact hgen0 _,
    fun i => by rw [← hΘF i]; exact hgen0 _, fun i => by rw [← hΘH i]; exact hgen0 _⟩
  · rw [hval, coeff_mapSemilinearSeries, h₀.coeff_zero, map_one, pow_zero, one_smul]
  · rw [hval, ← mapSemilinearSeries_map_counitAt, h₀.counit_zero, map_one]
  · rw [hval, ← mapSemilinearSeries_map_counitAt, h₀.counit_one, map_one]
  · rw [hval, hinv]
    simp only [← mapSemilinearSeries_map_legs, ← mapSemilinearSeries_map_comulAt, ← map_mul]
    exact h₀.assoc.mapSemilinearSeries j hj hspan hτ
  · -- conjugation by the twist, as a ring homomorphism
    let conj : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
      { toFun := fun x => mapSemilinearSeries j hj c 2 (F₀ : PowerSeries _) * x *
          mapSemilinearSeries j hj c 2 ((F₀⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)
        map_one' := by rw [mul_one, ← map_mul, Units.mul_inv, map_one]
        map_mul' := fun x y => by
          have e : mapSemilinearSeries j hj c 2 ((F₀⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) *
              mapSemilinearSeries j hj c 2 (F₀ : PowerSeries _) = 1 := by
            rw [← map_mul, Units.inv_mul, map_one]
          have key : ∀ A B : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
              B * A = 1 → A * (x * y) * B = A * x * B * (A * y * B) := by
            intro A B h
            calc A * (x * y) * B = A * x * (1 * (y * B)) := by
                  rw [one_mul]
                  simp only [mul_assoc]
              _ = A * x * B * (A * y * B) := by
                  rw [← h]
                  simp only [mul_assoc]
          exact key _ _ e
        map_zero' := by rw [mul_zero, zero_mul]
        map_add' := fun x y => by rw [mul_add, add_mul] }
    let L : UhB k C t →ₐ[k⟦X⟧]
        Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).comp
        ((Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom).comp (UhB.comul k C t))
    let Rr : UhB k C t →ₐ[k⟦X⟧]
        Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
      { toRingHom := ((Hadic.FormalSeries.toPowerSeries
            (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
          conj).comp (((Hadic.FormalSeries.toPowerSeries
            (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).toRingHom.comp
          (Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.comul k g)).toRingHom).comp
            ψ.toAlgHom.toRingHom)
        commutes' := fun r => by
          apply Hadic.FormalSeries.toPowerSeries.injective
          change mapSemilinearSeries j hj c 2 (F₀ : PowerSeries _) *
            Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.map
              (UniversalEnvelopingAlgebra.comul k g) (ψ (algebraMap k⟦X⟧ (UhB k C t) r))) *
            mapSemilinearSeries j hj c 2 ((F₀⁻¹ : (PowerSeries _)ˣ) : PowerSeries _) =
            Hadic.FormalSeries.toPowerSeries (algebraMap k⟦X⟧ (Hadic.FormalSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) r)
          rw [AlgEquiv.commutes, AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply,
            ← Hadic.map_algebraMap_mul_comm, mul_assoc, ← map_mul, Units.mul_inv, map_one,
            mul_one] }
    have hLR : L = Rr := by
      have hgen : ∀ u : UhB ℚ C t₀, L (Θ u) = Rr (Θ u) := by
        intro u
        apply Hadic.FormalSeries.toPowerSeries.injective
        change Hadic.FormalSeries.toPowerSeries
            (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
              (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhB.comul k C t (Θ u)))) =
          mapSemilinearSeries j hj c 2 (F₀ : PowerSeries _) *
            PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
              (Hadic.FormalSeries.toPowerSeries (ψ (Θ u))) *
            mapSemilinearSeries j hj c 2 ((F₀⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)
        rw [← hΔ u, hsq, h₀.comul u, map_mul, map_mul, mapSemilinearSeries_map_comul, hψΘ]
      refine hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
      · rw [← hΘE]
        exact hgen _
      · rw [← hΘF]
        exact hgen _
      · rw [← hΘH]
        exact hgen _
    intro x
    rw [hval, hinv]
    exact congrArg Hadic.FormalSeries.toPowerSeries (DFunLike.congr_fun hLR x)
  · rw [← hR w, hsq, h₀.rMatrix, map_mul, map_mul, mapSemilinearSeries_map_legs,
      mapSemilinearSeries_expHalf j hj hτ, hval, hinv]
  · let L : UhB k C t →ₐ[k⟦X⟧] k⟦X⟧ :=
      { toRingHom := ((PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom).comp
          (Hadic.FormalSeries.toPowerSeries
            (S := UniversalEnvelopingAlgebra k g)).toRingHom).comp ψ.toAlgHom.toRingHom
        commutes' := fun r => by
          change PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
            (Hadic.FormalSeries.toPowerSeries (ψ (algebraMap k⟦X⟧ (UhB k C t) r))) = r
          rw [AlgEquiv.commutes, Hadic.FormalSeries.algebraMap_apply]
          ext n
          rw [coeff_map, coeff_map]
          exact (UniversalEnvelopingAlgebra.counit k g).commutes _ }
    have hL : L = UhB.counit k C t := by
      have hgen : ∀ u : UhB ℚ C t₀,
          L (Θ u) = scalarHom (algebraMap ℚ k) c (UhB.counit ℚ C t₀ u) := by
        intro u
        change PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (ψ (Θ u))) = _
        rw [hψΘ, map_counit_mapScale_mapSemilinear, h₀.counit u]
      refine hom_ext (fun i => ?_) (fun i => ?_) (fun i => ?_)
      · rw [← hΘE i, hgen, hΘE i, UhB.counit, UhB.counit, lift_E, lift_E, map_zero]
      · rw [← hΘF i, hgen, hΘF i, UhB.counit, UhB.counit, lift_F, lift_F, map_zero]
      · rw [← hΘH i, hgen, hΘH i, UhB.counit, UhB.counit, lift_H, lift_H, map_zero]
    intro x
    exact DFunLike.congr_fun hL x

include hv hc in
/-- **Base change of the twist package for Casimir tensors.**  Let a `ℚ`-basis of `g₀` go to
a `k`-basis of `g` under a semilinear map `j` that preserves brackets, and let `B₀` and `B` be
nondegenerate forms on `g₀` and on `g` with `B₀ x y = c B (j x) (j y)`.  A twist package of
`U_h(𝔤)` over `ℚ` at the parameter `-1` for `g₀` with the Casimir tensor of `B₀` gives a twist
package of `U_h(𝔤)` over `k` at the parameter `-c` for `g` with the Casimir tensor of `B`, whose
isomorphism has on the generators the constant terms that are the images of those of `ψ₀`. -/
theorem IsTwistPackage.baseChange_casimirTensor [Module.Finite ℚ g₀] [Module.Finite k g]
    [Module.Projective k g] (B₀ : LinearMap.BilinForm ℚ g₀) (B : LinearMap.BilinForm k g)
    (hB₀ : Function.Bijective B₀) (hB : Function.Bijective B)
    (hBB : ∀ x y, algebraMap ℚ k (B₀ x y) = c * B (j x) (j y)) (w : List I)
    {F₀ : (PowerSeries (⨂[ℚ] (_ : Fin 2), UniversalEnvelopingAlgebra ℚ g₀))ˣ}
    {ψ₀ : UhB ℚ C (PowerSeries.C (-1)) ≃ₐ[ℚ⟦X⟧]
      Hadic.FormalSeries (UniversalEnvelopingAlgebra ℚ g₀)}
    (h₀ : IsTwistPackage ℚ C (PowerSeries.C (-1)) g₀ (LieAlgebra.casimirTensor B₀) w F₀ ψ₀) :
    ∃ ψ : UhB k C (PowerSeries.C (-c)) ≃ₐ[k⟦X⟧]
        Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      IsTwistPackage k C (PowerSeries.C (-c)) g (LieAlgebra.casimirTensor B) w
        (Units.map (mapSemilinearSeries j hj c 2 : _ →* _) F₀) ψ ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (E k C (PowerSeries.C (-c)) i))) =
        mapSemilinear j hj (constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ₀ (E ℚ C (PowerSeries.C (-1)) i))))) ∧
      (∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (UhB.F k C (PowerSeries.C (-c)) i))) =
        mapSemilinear j hj (constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ₀ (UhB.F ℚ C (PowerSeries.C (-1)) i))))) ∧
      ∀ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ (H k C (PowerSeries.C (-c)) i))) =
        mapSemilinear j hj (constantCoeff (Hadic.FormalSeries.toPowerSeries
          (ψ₀ (H ℚ C (PowerSeries.C (-1)) i)))) := by
  have : Finite ι' := Module.Finite.finite_basis v
  have := Fintype.ofFinite ι'
  have ht : PowerSeries.C c * scalarHom (algebraMap ℚ k) c (PowerSeries.C (-1)) =
      PowerSeries.C (-c) := by
    rw [scalarHom_C, ← map_mul, map_neg, map_one, mul_neg, mul_one]
  exact h₀.baseChange C j hj v v' hv hc _ ht
    (legPair_casimirTensor_eq_smul_mapSemilinearPower j hj v v' hv B₀ B hB₀ hB hBB 2 0 1) w

end PackageBaseChange

end UhB

end QuantumGroup

/-! ### Descent to the rational form -/

namespace LieAlgebra.Basis

open UniversalEnvelopingAlgebra PowerSeries QuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Finite I]
  {g : Type*} [LieRing g] [LieAlgebra k g] [LieAlgebra ℚ g] [IsScalarTower ℚ k g]
  {H : LieSubalgebra k g}

/-- The inclusion of the rational form into `g`, as a map that is semilinear over `ℚ → k`. -/
noncomputable def ratFormIncl (b : Basis I H) : b.ratForm →ₛₗ[algebraMap ℚ k] g where
  toFun x := (x : g)
  map_add' _ _ := rfl
  map_smul' r x := (algebraMap_smul k r (x : g)).symm

theorem ratFormIncl_lie (b : Basis I H) (x y : b.ratForm) :
    b.ratFormIncl ⁅x, y⁆ = ⁅b.ratFormIncl x, b.ratFormIncl y⁆ := rfl

end LieAlgebra.Basis
