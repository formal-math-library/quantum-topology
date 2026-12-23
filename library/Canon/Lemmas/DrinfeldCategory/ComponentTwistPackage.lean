import Canon.Lemmas.DrinfeldCategory.BlockTransport
import Canon.Lemmas.QuantumGroup.UhComp.FormalIso
import Canon.Lemmas.QuantumGroup.UhComp.Hopf

/-!
# The twist package of the quantum group with a parameter for each component

A twist package of `QuantumGroup.UhComp.ofSeries k C t` for a Lie algebra `g` with a two-tensor `τ`
(`QuantumGroup.UhComp.ofSeries.IsTwistPackage`) consists of an isomorphism `ψ` of
`UhComp.ofSeries k C t` onto `U(g)[[ℏ]]` and a series `F` that twists the cocommutative coproduct
and `exp(ℏ τ / 2)` into the images of the coproduct and of a given element `R` of the completed
tensor square, such that the twist of the trivial associator back along `F` is an associator of
`(g, τ)`.

## Main results

* `QuantumGroup.UhComp.ofSeries.exists_isTwistPackage`: isomorphisms `ψ κ` of the algebras `U_h(𝔤)`
  at the parameters `t κ` onto `U(g)[[ℏ]]`, with twists `F κ` for tensors `τ κ` and elements `R κ`,
  glue along a block family `π κ` of `g` to a twist package of `UhComp.ofSeries k C t` for the sum
  of the tensors `(π κ ⊗ π κ)(τ κ)`: the twist is the block product of the `F κ`, and `R` is the
  product of the images of the `R κ` under the class maps.
* `QuantumGroup.UhComp.ofSeries.IsTwistPackage.exists_twistedAssociator_eq_one`: in a twist package
  the series `F` can be chosen so that it twists any given associator of `(g, τ)` to `1`.
-/

open scoped TensorProduct

open PowerSeries UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace UhComp.ofSeries

universe u v

section Package

variable {I : Type*} (k : Type u) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)
  (t : C.Component → k⟦X⟧) (g : Type v) [LieRing g] [LieAlgebra k g]

/-- The twist package of the algebra `UhComp.ofSeries k C t`, for a Lie algebra `g` with a
two-tensor `τ` and an element `R` of the completed tensor square of `UhComp.ofSeries k C t`: an
isomorphism `ψ : UhComp.ofSeries k C t → U(g)[[ℏ]]` of algebras over `k⟦X⟧` and an invertible series
`F` in `(U(g) ⊗ U(g))[[ℏ]]` with constant term `1` and `(ε ⊗ id) F = (id ⊗ ε) F = 1`, such that the
series `(id ⊗ Δ₀)(F)⁻¹ · F₂₃⁻¹ · F₁₂ · (Δ₀ ⊗ id)(F)`, whose twist by `F⁻¹` is `1`, is an associator
of `(g, τ)`, and `ψ` carries the coproduct of `UhComp.ofSeries k C t` to `x ↦ F Δ₀(x) F⁻¹`, the
element `R` to `F₂₁ exp(ℏ τ / 2) F⁻¹` and the counit to the counit of `U(g)`. -/
structure IsTwistPackage (τ : g ⊗[k] g)
    (R : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (ψ : ofSeries k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) : Prop where
  /-- The constant term of `F` is `1`. -/
  coeff_zero :
    PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- `(ε ⊗ id) F = 1` and `(id ⊗ ε) F = 1`. -/
  counit_twist : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1
  /-- The series whose twist by `F⁻¹` is `1` is an associator of `(g, τ)`. -/
  assoc : LieAlgebra.IsAlgAssociator k g τ (twistAssociator k g F)
  /-- `ψ` carries the coproduct of `UhComp.ofSeries k C t` to `x ↦ F Δ₀(x) F⁻¹`. -/
  comul : ∀ x : ofSeries k C t,
    Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom (UhComp.ofSeries.comul k C t x))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
          (Hadic.FormalSeries.toPowerSeries (ψ x)) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  /-- `ψ` carries `R` to `F₂₁ exp(ℏ τ / 2) F⁻¹`. -/
  rMatrix : Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Hadic.completedTensorMap k ψ.toAlgHom ψ.toAlgHom R)) =
    PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      expHalf k g τ *
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
  /-- `ψ` carries the counit of `UhComp.ofSeries k C t` to the counit of `U(g)`. -/
  counit : ∀ x : ofSeries k C t,
    PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
      (Hadic.FormalSeries.toPowerSeries (ψ x)) = UhComp.ofSeries.counit k C t x

end Package

section Glue

variable {I : Type*} {k : Type u} [CommRing k] [Algebra ℚ k] {C : CartanDatum I}
  {t : C.Component → k⟦X⟧} {g : Type v} [LieRing g] [LieAlgebra k g]
  [Fintype C.Component] [DecidableEq C.Component]

/-- **The twist package glued from the components.**  Let `g` be a Lie algebra generated by
elements `e i`, `f i` of `𝔰𝔩₂`-triples `(h i, e i, f i)`, and let `π κ` be a block family of
endomorphisms of `g` indexed by the components of the Dynkin diagram of `C` such that `π κ`
fixes `e i`, `f i` for `i` in `κ` and kills `e i`, `f i`, `h i` for the other `i`.  For every
component `κ` let `ψ κ` be an isomorphism of `U_h(𝔤)` at the parameter `t κ` onto `U(g)[[ℏ]]`
with `ψ κ (H i) ≡ h i` modulo `ℏ`, let `R κ` be an element of the completed tensor square of
that algebra, `τ κ` a two-tensor of `g` and `F κ` an invertible series with constant term `1`
and `(ε ⊗ id) F κ = (id ⊗ ε) F κ = 1` that twists the cocommutative coproduct and
`exp(ℏ τ κ / 2)` into the images under `ψ κ` of the coproduct and of `R κ`, such that the twist
of the trivial associator back along `F κ` is an associator of `(g, τ κ)`.  These data give a
twist package of `UhComp.ofSeries k C t` for the sum of the tensors `(π κ ⊗ π κ)(τ κ)`: the twist is
the block product of the `F κ`, the isomorphism restricts along the class map of `κ` to `ψ κ`
followed by the map induced by `π κ`, and the element `R` is the product, over any list without
duplicates of all the components, of the images of the `R κ` under the class maps. -/
theorem exists_isTwistPackage (e f h : I → g) (hsl : ∀ i, IsSl2Triple (h i) (e i) (f i))
    (hgen : LieSubalgebra.lieSpan k g (Set.range e ∪ Set.range f) = ⊤)
    (π : C.Component → g →ₗ⁅k⁆ g) (hπ : LieAlgebra.IsBlockFamily π)
    (hπe : ∀ κ i, π κ (e i) = if C.component i = κ then e i else 0)
    (hπf : ∀ κ i, π κ (f i) = if C.component i = κ then f i else 0)
    (hπh : ∀ κ i, C.component i ≠ κ → π κ (h i) = 0)
    (τ : C.Component → g ⊗[k] g)
    (F : C.Component → (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (ψκ : ∀ κ, UhB k C (t κ) ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (R : ∀ κ, Hadic.completedTensor k (UhB k C (t κ)) (UhB k C (t κ)))
    (hF₀ : ∀ κ, PowerSeries.coeff 0
      (F κ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hFε : ∀ κ (i : Fin 2), PowerSeries.map (counitAt k g i).toRingHom
      (F κ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (hassoc : ∀ κ, LieAlgebra.IsAlgAssociator k g (τ κ) (twistAssociator k g (F κ)))
    (hcomul : ∀ κ (x : UhB k C (t κ)),
      Hadic.FormalSeries.toPowerSeries
          (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
            (Hadic.completedTensorMap k (ψκ κ).toAlgHom (ψκ κ).toAlgHom
              (UhB.comul k C (t κ) x))) =
        (F κ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (UniversalEnvelopingAlgebra.comul k g).toRingHom
            (Hadic.FormalSeries.toPowerSeries (ψκ κ x)) *
          (((F κ)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hR : ∀ κ, Hadic.FormalSeries.toPowerSeries
        (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
          (Hadic.completedTensorMap k (ψκ κ).toAlgHom (ψκ κ).toAlgHom (R κ))) =
      PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
          (F κ : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        expHalf k g (τ κ) *
        (((F κ)⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
    (hψH : ∀ κ i, constantCoeff (Hadic.FormalSeries.toPowerSeries
      (ψκ κ (UhB.H k C (t κ) i))) = ι k (h i))
    (l : List C.Component) (hl : l.Nodup) (hl' : ∀ κ, κ ∈ l) :
    ∃ ψ : ofSeries k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g),
      (∀ κ x, ψ (classMap k C t κ x) =
        Hadic.FormalSeries.map (UniversalEnvelopingAlgebra.lift k ((ι k).comp (π κ)))
          (ψκ κ x)) ∧
      IsTwistPackage k C t g
        (∑ κ, TensorProduct.map (π κ : g →ₗ[k] g) (π κ : g →ₗ[k] g) (τ κ))
        (l.map fun κ =>
          Hadic.completedTensorMap k (classMap k C t κ) (classMap k C t κ) (R κ)).prod
        (blockProdUnits hπ 2 F) ψ := by
  obtain ⟨ψ, hψ⟩ := exists_algEquiv_formalSeries e f h hsl hgen π hπ hπe hπf hπh ψκ hψH
  refine ⟨ψ, hψ, ?_, fun i => ?_, ?_, fun x => ?_, ?_, fun x => ?_⟩
  · exact coeff_zero_blockProdUnits hπ hF₀
  · exact map_counitAt_blockProdUnits hπ i fun κ => hFε κ i
  · exact isAlgAssociator_twistAssociator_blockProdUnits hπ hassoc
  · exact tensorSquare_comul_eq_blockProdUnits_conj hπ (UhComp.ofSeries.comul k C t)
      (fun κ => UhB.comul k C (t κ)) (classMap k C t) (comul_classMap k C t)
      (fun f₁ f₂ hf => hom_ext_classMap fun κ => AlgHom.ext fun y => hf κ y) ψ.toAlgHom
      (fun κ => (ψκ κ).toAlgHom) hψ F hcomul x
  · exact tensorSquare_list_prod_eq_blockProdUnits_conj hπ (classMap k C t) ψ.toAlgHom
      (fun κ => (ψκ κ).toAlgHom) hψ F τ R hR l hl hl'
  · let εU : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧ :=
      { toRingHom := (PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom).comp
          (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom
        commutes' := fun r => by
          change PowerSeries.map (UniversalEnvelopingAlgebra.counit k g).toRingHom
            (PowerSeries.map (algebraMap k (UniversalEnvelopingAlgebra k g)) r) = r
          ext n
          simp [PowerSeries.coeff_map] }
    exact DFunLike.congr_fun (eq_counit k C t (εU.comp ψ.toAlgHom)) x

end Glue

section Normalise

variable {I : Type*} {k : Type u} [CommRing k] [Algebra ℚ k] {C : CartanDatum I}
  {t : C.Component → k⟦X⟧} {g : Type v} [LieRing g] [LieAlgebra k g]

/-- **A twist package that trivialises a given associator.**  In a twist package for `(g, τ)`,
with `τ` symmetric and invariant, the twist can be multiplied by an invertible symmetric series
with invariant coefficients so that the new twist sends a given associator `Φ` of `(g, τ)` to
`1`; the isomorphism `ψ` is kept. -/
theorem IsTwistPackage.exists_twistedAssociator_eq_one {τ : g ⊗[k] g}
    (hτ : LieAlgebra.IsSymmInvariantTensor k τ)
    {R : Hadic.completedTensor k (ofSeries k C t) (ofSeries k C t)}
    {F₀ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    {ψ : ofSeries k C t ≃ₐ[k⟦X⟧] Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)}
    (h : IsTwistPackage k C t g τ R F₀ ψ)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : LieAlgebra.IsAlgAssociator k g τ Φ) :
    ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      IsTwistPackage k C t g τ R F ψ ∧ twistedAssociator k g F⁻¹ Φ = 1 := by
  obtain ⟨G, -, hG0, hGε, hΦG, htw, hconj, hR⟩ :=
    exists_mul_twistedAssociator_eq_one hτ h.assoc hΦ
  refine ⟨F₀ * G, ⟨?_, fun i => ?_, ?_, fun x => ?_, ?_, h.counit⟩, htw⟩
  · rw [Units.val_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h.coeff_zero, hG0, one_mul]
  · rw [Units.val_mul, map_mul, h.counit_twist i, hGε i, one_mul]
  · rw [hΦG]
    exact hΦ
  · rw [hconj]
    exact h.comul x
  · rw [hR]
    exact h.rMatrix

end Normalise

end UhComp.ofSeries

end QuantumGroup
