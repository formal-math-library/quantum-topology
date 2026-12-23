/-
Topological bialgebras and Hopf algebras over `k⟦X⟧` are bialgebras and Hopf algebras modulo every
power of `h`.
-/
import Canon.Lemmas.Hadic.Truncation.Hopf
import Canon.Lemmas.Hadic.Truncation.Separation

/-!
# Topological Hopf algebras modulo the powers of `h`

A coproduct `Δ : A → A ⊗̂ A` and a counit `ε` on an algebra `A` over `k⟦X⟧` satisfy the bialgebra
axioms in the completed sense exactly when their reductions modulo `hⁿ` make every quotient
`A / hⁿ A` a bialgebra in the ordinary sense over `k⟦X⟧ / (Xⁿ)`.  A bijective linear map `S` is
then an antipode exactly when it reduces to the antipodes of these quotients.

## Main results

* `Checks.HadicReduction.isBialgebra_iff`
* `Checks.HadicReduction.isAntipode_iff`
-/

open PowerSeries TensorProduct Hadic

namespace Checks.HadicReduction

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

section Separation

variable (k A)

/-- The map of reductions modulo `hⁿ` induced by the canonical map from `A ⊗ A` to its
completion. -/
noncomputable def toTruncation (n : ℕ) :
    Truncation k (A ⊗[k⟦X⟧] A) n →ₐ[k⟦X⟧] Truncation k (completedTensor k A A) n :=
  Ideal.Quotient.liftₐ (powIdeal k (A ⊗[k⟦X⟧] A) n)
    ((Truncation.mk k (completedTensor k A A) n).comp (toCompletion k (A ⊗[k⟦X⟧] A)))
    fun a ha => by
      obtain ⟨y, rfl⟩ := (mem_powIdeal k (A ⊗[k⟦X⟧] A)).1 ha
      rw [map_smul]
      exact Truncation.pow_smul k _ n _

/-- The map from `A / hⁿ A ⊗ A / hⁿ A` to the reduction of `A ⊗̂ A` that sends the tensor of the
classes of `a` and `b` to the class of `a ⊗̂ b`. -/
noncomputable def tmulClass (n : ℕ) :
    Truncation k A n ⊗[TruncatedSeries k n] Truncation k A n →ₗ[TruncatedSeries k n]
      Truncation k (completedTensor k A A) n :=
  (AlgHom.extendScalarsOfSurjective (algebraMap_truncatedSeries_surjective k n)
    (toTruncation k A n)).toLinearMap ∘ₗ Truncation.tensorClassLift k n A A

variable {A}

/-- The class of an element of `A ⊗̂ A` modulo `hⁿ` is read off its image in the tensor square of
`A / hⁿ A`. -/
theorem tmulClass_tensorMk (n : ℕ) (z : completedTensor k A A) :
    tmulClass k A n (Truncation.tensorMk k n A A z) =
      Truncation.mk k (completedTensor k A A) n z :=
  (linearMap_comp_tensorHom_ext k n (Truncation.mk k A n) (Truncation.mk k A n)
    (Truncation.mk k (completedTensor k A A) n).toLinearMap
    ((tmulClass k A n).restrictScalars k⟦X⟧) (fun _ _ => rfl) z).symm

/-- The image of an element of `A ⊗̂ (A ⊗̂ A)` in the triple tensor product of `A / hⁿ A` determines
its image in the tensor product of `A / hⁿ A` and the reduction of `A ⊗̂ A`. -/
theorem map_tmulClass_tensorHom (n : ℕ) (z : completedTensor k A (completedTensor k A A)) :
    TensorProduct.map LinearMap.id (tmulClass k A n)
        (tensorHom k n (Truncation.mk k A n) (Truncation.tensorMk k n A A) z) =
      Truncation.tensorMk k n A (completedTensor k A A) z :=
  map_tensorHom k n LinearMap.id (tmulClass k A n) (Truncation.mk k A n)
    (Truncation.tensorMk k n A A) (Truncation.mk k A n)
    (Truncation.mk k (completedTensor k A A) n) (fun _ => rfl) (tmulClass_tensorMk k n) z

/-- An element of `A ⊗̂ (A ⊗̂ A)` is determined by its images in the triple tensor products of the
quotients `A / hⁿ A`. -/
theorem eq_of_forall_tensorHom_tensorMk_eq
    {x y : completedTensor k A (completedTensor k A A)}
    (h : ∀ n, tensorHom k n (Truncation.mk k A n) (Truncation.tensorMk k n A A) x =
      tensorHom k n (Truncation.mk k A n) (Truncation.tensorMk k n A A) y) : x = y :=
  Truncation.eq_of_forall_tensorMk_eq k fun n =>
    (map_tmulClass_tensorHom k n x).symm.trans
      ((congrArg (TensorProduct.map LinearMap.id (tmulClass k A n)) (h n)).trans
        (map_tmulClass_tensorHom k n y))

/-- The class of a power series modulo `Xⁿ` is sent to its class in the reduction modulo `hⁿ` of the
algebra of power series. -/
theorem algebraMap_ofId (n : ℕ) (r : k⟦X⟧) :
    Algebra.linearMap (TruncatedSeries k n) (Truncation k k⟦X⟧ n)
        (Algebra.ofId k⟦X⟧ (TruncatedSeries k n) r) = Truncation.mk k k⟦X⟧ n r :=
  ((IsScalarTower.algebraMap_apply k⟦X⟧ (TruncatedSeries k n) (Truncation k k⟦X⟧ n) r).symm).trans
    ((Truncation.mk k k⟦X⟧ n).commutes r).symm

/-- An element of `k⟦X⟧ ⊗̂ A` is determined by its images in the tensor products of
`k⟦X⟧ / (Xⁿ)` and `A / hⁿ A`. -/
theorem eq_of_forall_tensorHom_ofId_mk_eq {x y : completedTensor k k⟦X⟧ A}
    (h : ∀ n, tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (Truncation.mk k A n) x =
      tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) (Truncation.mk k A n) y) : x = y :=
  Truncation.eq_of_forall_tensorMk_eq k fun n =>
    have key : ∀ z : completedTensor k k⟦X⟧ A,
        TensorProduct.map (Algebra.linearMap (TruncatedSeries k n) (Truncation k k⟦X⟧ n))
            LinearMap.id (tensorHom k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n))
              (Truncation.mk k A n) z) = Truncation.tensorMk k n k⟦X⟧ A z :=
      map_tensorHom k n _ _ _ _ _ _ (algebraMap_ofId k n) fun _ => rfl
    (key x).symm.trans ((congrArg _ (h n)).trans (key y))

/-- An element of `A ⊗̂ k⟦X⟧` is determined by its images in the tensor products of `A / hⁿ A` and
`k⟦X⟧ / (Xⁿ)`. -/
theorem eq_of_forall_tensorHom_mk_ofId_eq {x y : completedTensor k A k⟦X⟧}
    (h : ∀ n, tensorHom k n (Truncation.mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) x =
      tensorHom k n (Truncation.mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) y) : x = y :=
  Truncation.eq_of_forall_tensorMk_eq k fun n =>
    have key : ∀ z : completedTensor k A k⟦X⟧,
        TensorProduct.map LinearMap.id
            (Algebra.linearMap (TruncatedSeries k n) (Truncation k k⟦X⟧ n))
            (tensorHom k n (Truncation.mk k A n) (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) z) =
          Truncation.tensorMk k n A k⟦X⟧ z :=
      map_tensorHom k n _ _ _ _ _ _ (fun _ => rfl) (algebraMap_ofId k n)
    (key x).symm.trans ((congrArg _ (h n)).trans (key y))

end Separation

variable {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- The bialgebra axioms hold when they hold modulo every power of `h`. -/
theorem isBialgebra_of_coalgebra
    (C : ∀ n, Coalgebra (TruncatedSeries k n) (Truncation k A n))
    (hΔ : ∀ n, (C n).comul = (Truncation.comul k n Δ).toLinearMap)
    (hε : ∀ n, (C n).counit = (Truncation.counit k n ε).toLinearMap) : IsBialgebra k Δ ε where
  coassoc := AlgHom.ext fun x => eq_of_forall_tensorHom_tensorMk_eq k fun n => by
    have h := (C n).coassoc
    rw [hΔ] at h
    exact (Truncation.assoc_tensorHom k n _).symm.trans
      ((congrArg (TensorProduct.assoc (TruncatedSeries k n) (Truncation k A n) (Truncation k A n)
        (Truncation k A n)) (Truncation.comul_rTensor_tensorMk k n Δ (Δ x)).symm).trans
        ((LinearMap.congr_fun h (Truncation.mk k A n x)).trans
          (Truncation.comul_lTensor_tensorMk k n Δ (Δ x))))
  counit_comul x := eq_of_forall_tensorHom_ofId_mk_eq k fun n => by
    have h := (C n).rTensor_counit_comp_comul
    rw [hΔ, hε] at h
    exact (tensorHom_completedTensorMap k n _ _ ε (AlgHom.id k⟦X⟧ A) (Δ x)).trans
      ((map_tensorHom k n _ _ _ _ _ _ (Truncation.counit_mk k n ε) (fun _ => rfl) (Δ x)).symm.trans
        ((LinearMap.congr_fun h (Truncation.mk k A n x)).trans
          ((tensorHom_tmul k n (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) _ 1 x).trans
            (congrArg (fun t => t ⊗ₜ[TruncatedSeries k n] Truncation.mk k A n x)
              (map_one (Algebra.ofId k⟦X⟧ (TruncatedSeries k n))))).symm))
  comul_counit x := eq_of_forall_tensorHom_mk_ofId_eq k fun n => by
    have h := (C n).lTensor_counit_comp_comul
    rw [hΔ, hε] at h
    exact (tensorHom_completedTensorMap k n _ _ (AlgHom.id k⟦X⟧ A) ε (Δ x)).trans
      ((map_tensorHom k n _ _ _ _ _ _ (fun _ => rfl) (Truncation.counit_mk k n ε) (Δ x)).symm.trans
        ((LinearMap.congr_fun h (Truncation.mk k A n x)).trans
          ((tensorHom_tmul k n _ (Algebra.ofId k⟦X⟧ (TruncatedSeries k n)) x 1).trans
            (congrArg (fun t => Truncation.mk k A n x ⊗ₜ[TruncatedSeries k n] t)
              (map_one (Algebra.ofId k⟦X⟧ (TruncatedSeries k n))))).symm))

/-- The axioms of a topological bialgebra say that every quotient `A / hⁿ A` is a coalgebra over
`k⟦X⟧ / (Xⁿ)`, hence a bialgebra, with the reductions of the algebra maps `Δ` and `ε` as coproduct
and counit. -/
theorem isBialgebra_iff :
    IsBialgebra k Δ ε ↔ ∀ n, ∃ C : Coalgebra (TruncatedSeries k n) (Truncation k A n),
      C.comul = (Truncation.comul k n Δ).toLinearMap ∧
        C.counit = (Truncation.counit k n ε).toLinearMap :=
  ⟨fun h n => ⟨Truncation.coalgebra k n h, rfl, rfl⟩, fun H => isBialgebra_of_coalgebra
    (fun n => (H n).choose) (fun n => (H n).choose_spec.1) fun n => (H n).choose_spec.2⟩

variable {S : A →ₗ[k⟦X⟧] A}

/-- The antipode axioms of a Hopf algebra `A / hⁿ A` whose operations are the reductions of `Δ`,
`ε` and `S`. -/
theorem mul_comul_of_hopfAlgebra (h : IsBialgebra k Δ ε) (n : ℕ)
    (H : HopfAlgebra (TruncatedSeries k n) (Truncation k A n))
    (hH : H.toHopfAlgebraStruct =
      { toBialgebra := Truncation.bialgebra k n h, antipode := Truncation.map k n S }) (x : A) :
    LinearMap.mul' (TruncatedSeries k n) (Truncation k A n) ((Truncation.map k n S).rTensor
        (Truncation k A n) (Truncation.tensorMk k n A A (Δ x))) =
      algebraMap (TruncatedSeries k n) (Truncation k A n)
        (Truncation.counit k n ε (Truncation.mk k A n x)) ∧
    LinearMap.mul' (TruncatedSeries k n) (Truncation k A n) ((Truncation.map k n S).lTensor
        (Truncation k A n) (Truncation.tensorMk k n A A (Δ x))) =
      algebraMap (TruncatedSeries k n) (Truncation k A n)
        (Truncation.counit k n ε (Truncation.mk k A n x)) := by
  obtain ⟨h₁, h₂⟩ := H
  subst hH
  exact ⟨LinearMap.congr_fun h₁ (Truncation.mk k A n x),
    LinearMap.congr_fun h₂ (Truncation.mk k A n x)⟩

variable [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]

/-- A bijective linear map is an antipode of a topological bialgebra `A` exactly when it reduces to
an antipode of every bialgebra `A / hⁿ A`. -/
theorem isAntipode_iff (h : IsBialgebra k Δ ε) (hS : Function.Bijective S) :
    IsAntipode k Δ ε S ↔ ∀ n, ∃ H : HopfAlgebra (TruncatedSeries k n) (Truncation k A n),
      H.toHopfAlgebraStruct =
        { toBialgebra := Truncation.bialgebra k n h, antipode := Truncation.map k n S } := by
  refine ⟨fun hA n => ⟨Truncation.hopfAlgebra k n hA, rfl⟩, fun H => ⟨h, fun x => ⟨?_, ?_⟩, hS⟩⟩
  · exact Truncation.eq_of_forall_mk_eq k fun n => (Truncation.mk_mulMap_id k n S (Δ x)).trans
      ((mul_comul_of_hopfAlgebra h n (H n).choose (H n).choose_spec x).1.trans
        (Truncation.mk_algebraMap_counit k n ε x).symm)
  · exact Truncation.eq_of_forall_mk_eq k fun n => (Truncation.mk_id_mulMap k n S (Δ x)).trans
      ((mul_comul_of_hopfAlgebra h n (H n).choose (H n).choose_spec x).2.trans
        (Truncation.mk_algebraMap_counit k n ε x).symm)

end Checks.HadicReduction
