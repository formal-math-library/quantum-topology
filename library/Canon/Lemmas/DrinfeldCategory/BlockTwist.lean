import Canon.Lemmas.DrinfeldCategory.TwistPackage
import Canon.Lemmas.Lie.Cabling.BlockProd

/-!
# Twists that are products over the blocks of a Lie algebra

Let `π a` be a block family of endomorphisms of a Lie algebra `g` and `F a` a family of
invertible series of the tensor square of `U(g)`.  The block product `F` of the `F a`
(`UniversalEnvelopingAlgebra.blockProdUnits`) is a twist whose associator, twisted coproduct and
twisted R-matrix are computed block by block:

* `twistAssociator F` is the block product of the series `twistAssociator (F a)`, hence an
  associator of `(g, ∑ a, (π a ⊗ π a)(t a))` when each `twistAssociator (F a)` is one of
  `(g, t a)`;
* `F · Δ(y) · F⁻¹` is the image in the block `a` of `F a · Δ(y') · (F a)⁻¹` when `y` is the
  image of `y'` in that block;
* `F₂₁ · exp(ℏ t / 2) · F⁻¹` is the block product of the series
  `(F a)₂₁ · exp(ℏ t_a / 2) · (F a)⁻¹`.

The file also gives, for any twist `F₀` whose associator `twistAssociator F₀` is an associator of
`(g, τ)`, the invariant symmetric series `G` for which `F₀ G` twists a given associator of
`(g, τ)` to `1` and has the same twisted coproduct and twisted R-matrix as `F₀`.

## Main results

* `UniversalEnvelopingAlgebra.twistAssociator_blockProdUnits`,
  `UniversalEnvelopingAlgebra.isAlgAssociator_twistAssociator_blockProdUnits`
* `UniversalEnvelopingAlgebra.blockProdUnits_mul_map_comul_mul_inv`
* `UniversalEnvelopingAlgebra.map_swap_blockProdUnits_mul_expHalf_mul_inv`
* `UniversalEnvelopingAlgebra.exists_mul_twistedAssociator_eq_one`
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

attribute [local instance] LieRing.ofAssociativeRing

section Comul

/-- The coproduct of `U(g)` commutes with the homomorphisms induced by a homomorphism of Lie
algebras. -/
theorem mapOn_comul {g' : Type v} [LieRing g'] [LieAlgebra k g'] (φ : g →ₗ⁅k⁆ g')
    (y : UniversalEnvelopingAlgebra k g) :
    mapOn k (Fin 2) φ (comul k g y) = comul k g' (lift k ((ι k).comp φ) y) := by
  have h : (mapOn k (Fin 2) φ).comp (comul k g) = (comul k g').comp (lift k ((ι k).comp φ)) := by
    refine hom_ext (R := k) (L := g) ?_
    ext x
    simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
      lift_ι_apply]
    change mapOn k (Fin 2) φ (comul k g (ι k x)) = comul k g' (ι k (φ x))
    rw [comul, comul, lift_ι_apply, lift_ι_apply]
    exact mapOn_legSumOn_univ k (Fin 2) φ x
  exact DFunLike.congr_fun h y

end Comul

section Block

variable {A : Type*} [Fintype A] [DecidableEq A] {π : A → g →ₗ⁅k⁆ g}

/-- The series `twistAssociator` of a block product of invertible series is the block product of
the series `twistAssociator` of the members. -/
theorem twistAssociator_blockProdUnits (hπ : LieAlgebra.IsBlockFamily π)
    (F : A → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
    twistAssociator k g (blockProdUnits hπ 2 F) =
      blockProd hπ 3 (fun a => twistAssociator k g (F a)) := by
  unfold twistAssociator
  rw [val_inv_blockProdUnits, val_blockProdUnits]
  simp only [map_legs_blockProd, map_comulAt_blockProd, ← map_mul]
  rfl

/-- The block product of invertible series with constant term `1` has constant term `1`. -/
theorem coeff_zero_blockProdUnits (hπ : LieAlgebra.IsBlockFamily π) {n : ℕ}
    {F : A → (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ}
    (hF : ∀ a, PowerSeries.coeff 0
      (F a : PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) = 1) :
    PowerSeries.coeff 0 ((blockProdUnits hπ n F :
      (PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) = 1 := by
  rw [val_blockProdUnits]
  exact coeff_zero_blockProd hπ hF

/-- The counit applied in a factor sends a block product of invertible series to `1` when it
does so for every member. -/
theorem map_counitAt_blockProdUnits (hπ : LieAlgebra.IsBlockFamily π) {n : ℕ} (i : Fin (n + 1))
    {F : A → (PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g))ˣ}
    (hF : ∀ a, PowerSeries.map (counitAt k g i).toRingHom
      (F a : PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)) = 1) :
    PowerSeries.map (counitAt k g i).toRingHom ((blockProdUnits hπ (n + 1) F :
      (PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g))ˣ) :
      PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g)) = 1 := by
  rw [val_blockProdUnits, map_counitAt_blockProd]
  have h1 : (fun a => PowerSeries.map (counitAt k g i).toRingHom
      (F a : PowerSeries (⨂[k] (_ : Fin (n + 1)), UniversalEnvelopingAlgebra k g))) = 1 :=
    funext hF
  rw [h1, map_one]

/-- **The associator of a block product of twists.**  If the series `twistAssociator (F a)` is
an associator of `(g, t a)` for every member of a family of twists, then the series
`twistAssociator` of the block product of the family is an associator of `(g, t)` for the sum
`t` of the images `(π a ⊗ π a)(t a)`. -/
theorem isAlgAssociator_twistAssociator_blockProdUnits [Algebra ℚ k]
    (hπ : LieAlgebra.IsBlockFamily π) {t : A → g ⊗[k] g}
    {F : A → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (h : ∀ a, LieAlgebra.IsAlgAssociator k g (t a) (twistAssociator k g (F a))) :
    LieAlgebra.IsAlgAssociator k g
      (∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a))
      (twistAssociator k g (blockProdUnits hπ 2 F)) := by
  rw [twistAssociator_blockProdUnits]
  exact LieAlgebra.IsAlgAssociator.blockProd hπ h

/-- **The twisted coproduct of a block product of twists.**  For the block product `F` of a
family of twists and a series `y` of `U(g)`, the conjugate by `F` of the coproduct of the image
of `y` in the block `a` is the image in the block `a` of the conjugate by `F a` of the coproduct
of `y`. -/
theorem blockProdUnits_mul_map_comul_mul_inv (hπ : LieAlgebra.IsBlockFamily π)
    (F : A → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) (a : A)
    (y : PowerSeries (UniversalEnvelopingAlgebra k g)) :
    ((blockProdUnits hπ 2 F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      PowerSeries.map (comul k g).toRingHom
        (PowerSeries.map (lift k ((ι k).comp (π a))).toRingHom y) *
      (((blockProdUnits hπ 2 F)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
    PowerSeries.map (mapOn k (Fin 2) (π a)).toRingHom
      ((F a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom y *
        (((F a)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
  have hnat : PowerSeries.map (comul k g).toRingHom
      (PowerSeries.map (lift k ((ι k).comp (π a))).toRingHom y) =
      blockProd hπ 2 (Pi.mulSingle a (PowerSeries.map (comul k g).toRingHom y)) := by
    rw [blockProd_mulSingle]
    refine PowerSeries.ext fun d => ?_
    simp only [PowerSeries.coeff_map]
    exact (mapOn_comul (π a) (PowerSeries.coeff d y)).symm
  rw [val_blockProdUnits, val_inv_blockProdUnits, hnat, ← map_mul, ← map_mul,
    ← blockProd_mulSingle hπ 2 a]
  refine congrArg (blockProd hπ 2) (funext fun b => ?_)
  by_cases hb : b = a
  · subst hb
    simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
  · simp only [Pi.mul_apply, Pi.mulSingle_eq_of_ne hb, mul_one, Units.mul_inv]

/-- **The twisted R-matrix of a block product of twists.**  For the block product `F` of a
family of twists and the sum `t` of the images `(π a ⊗ π a)(t a)`, the series
`F₂₁ · exp(ℏ t / 2) · F⁻¹` is the block product of the series
`(F a)₂₁ · exp(ℏ t_a / 2) · (F a)⁻¹`. -/
theorem map_swap_blockProdUnits_mul_expHalf_mul_inv [Algebra ℚ k]
    (hπ : LieAlgebra.IsBlockFamily π)
    (F : A → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (t : A → g ⊗[k] g) :
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        ((blockProdUnits hπ 2 F :
          (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      expHalf k g (∑ a, TensorProduct.map (π a : g →ₗ[k] g) (π a : g →ₗ[k] g) (t a)) *
      (((blockProdUnits hπ 2 F)⁻¹ :
        (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
    blockProd hπ 2 (fun a =>
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F a : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g (t a) *
        (((F a)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
  rw [val_blockProdUnits, val_inv_blockProdUnits, expHalf_sum_map hπ t, map_legs_blockProd,
    ← map_mul, ← map_mul]
  rfl

end Block

section Normalise

variable [Algebra ℚ k]

/-- **The twist that trivialises a given associator.**  Let `τ` be a symmetric invariant tensor
and `F₀` an invertible series whose series `twistAssociator F₀` is an associator of `(g, τ)`.
For every associator `Φ` of `(g, τ)` there is an invertible series `G` with invariant
coefficients, constant term `1` and counits `1` such that `twistAssociator (F₀ G) = Φ`, so that
the twist by `(F₀ G)⁻¹` sends `Φ` to `1`, while `F₀ G` conjugates the coproduct of every series
as `F₀` does and `(F₀ G)₂₁ · exp(ℏ τ / 2) · (F₀ G)⁻¹ = F₀,₂₁ · exp(ℏ τ / 2) · F₀⁻¹`. -/
theorem exists_mul_twistedAssociator_eq_one {τ : g ⊗[k] g}
    (hτ : LieAlgebra.IsSymmInvariantTensor k τ)
    {F₀ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hassoc : LieAlgebra.IsAlgAssociator k g τ (twistAssociator k g F₀))
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : LieAlgebra.IsAlgAssociator k g τ Φ) :
    ∃ G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ n, PowerSeries.coeff n
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈
          invariants k g 2) ∧
      PowerSeries.coeff 0
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 ∧
      (∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
      twistAssociator k g (F₀ * G) = Φ ∧
      twistedAssociator k g (F₀ * G)⁻¹ Φ = 1 ∧
      (∀ y : PowerSeries (UniversalEnvelopingAlgebra k g),
        ((F₀ * G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom y *
          (((F₀ * G)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        (F₀ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom y *
          ((F₀⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) ∧
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          ((F₀ * G : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ *
        (((F₀ * G)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F₀ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g τ *
        ((F₀⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  obtain ⟨hGinv, hG0, hGsymm, hGε, hG⟩ :=
    LieAlgebra.twistBetween_spec hτ (isPrimitiveOperator_symPrimitive k g) hΦ hassoc
  generalize LieAlgebra.twistBetween k g (symPrimitive k g) Φ (twistAssociator k g F₀) = G
    at hGinv hG0 hGsymm hGε hG
  have hΦG : twistAssociator k g (F₀ * G) = Φ := by
    have h1 := twistedAssociator_inv_twistedAssociator_of_invariant k g G⁻¹
      (coeff_inv_mem_invariantsOn k g hGinv) Φ
    rw [inv_inv] at h1
    rw [twistAssociator_mul F₀ G hGinv, hG, h1]
  refine ⟨G, hGinv, hG0, hGε, hΦG, ?_, fun y => ?_, ?_⟩
  · rw [← hΦG]
    exact twistedAssociator_inv_twistAssociator (F₀ * G)
  · have hc := commute_map_comul_of_mem_invariants k g hGinv y
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      hc.eq, mul_assoc, Units.mul_inv_cancel_left]
  · have hc := commute_expHalf_of_forall_coeff_mem_invariants k g hτ hGinv
    rw [legs_swap_two, mul_inv_rev, Units.val_mul, Units.val_mul, map_mul, hGsymm]
    simp only [mul_assoc]
    rw [← mul_assoc (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
      ← hc.eq, mul_assoc, Units.mul_inv_cancel_left]

end Normalise

end UniversalEnvelopingAlgebra
