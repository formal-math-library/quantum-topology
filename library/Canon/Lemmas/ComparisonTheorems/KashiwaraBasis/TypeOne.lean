/-
Kashiwara's quantum group of `sl₂` and the quantum group of type `A₁`.
-/
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.Integrable
import Canon.Lemmas.ComparisonTheorems.KashiwaraBasis.WeightProjector
import Canon.Lemmas.QuantumGroup.HighestWeight.RootLattice
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Semilinear
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.QuantumGroup.WeightModule

/-!
# Kashiwara's quantum group of `sl₂` as a quantum group of type `A₁`

The quantum group `QuantumGroup.Uq` of type `A₁` at the parameter `v⁻¹`, with the coproduct
`Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, is the quantum group of `sl₂` at the parameter `v`
with Kashiwara's coproduct, by the isomorphism with `e ↦ E`, `f ↦ F` and `t ↦ K⁻¹`. Under this
isomorphism the finite-dimensional integrable representations are the ones of type 1.
-/

noncomputable section

open QuantumGroup QuantumSlTwo

open scoped TensorProduct

namespace ComparisonTheorems.KashiwaraBasis

section Algebra

variable {k : Type*} [Field k] (q : kˣ)

/-- The algebra map from the quantum group of `sl₂` at `q` to the quantum group of type `A₁` at
`q⁻¹` with `E ↦ E`, `F ↦ F` and `K ↦ K⁻¹`. -/
def toUqInv :
    QuantumSlTwo q →ₐ[k] Uq k q⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1)) :=
  lift q (Uq.E _ _ _ 0) (Uq.F _ _ _ 0) (Uq.K _ _ _ (-Finsupp.single 0 1))
    (Uq.K _ _ _ (Finsupp.single 0 1)) (Uq.K_neg_mul_K _) (Uq.K_mul_K_neg _)
    (by
      rw [Uq.slTwo_K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_neg_mul_K, mul_one]
      simp)
    (by
      rw [Uq.slTwo_K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_neg_mul_K, mul_one]
      simp)
    (by
      rw [Uq.slTwo_E_mul_F_sub, ← neg_sub (((q⁻¹)⁻¹ : kˣ) : k), inv_inv, inv_neg, neg_smul,
        ← smul_neg, neg_sub, Units.val_inv_eq_inv_val])

/-- The algebra map from the quantum group of type `A₁` at `q⁻¹` to the quantum group of `sl₂` at
`q` with `E ↦ E`, `F ↦ F` and `K ↦ K⁻¹`. -/
def ofUqInv :
    Uq k q⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[k] QuantumSlTwo q :=
  Uq.liftRootLattice (fun _ => E q) (fun _ => F q)
    (fun _ => ⟨Kinv q, K q, Kinv_mul_K q, K_mul_Kinv q⟩) (fun _ _ => rfl)
    (fun i j => by
      rw [Uq.slTwo_cartan, Uq.slTwo_d, pow_one]
      refine (Kinv_mul_E_mul_K q).trans (congrArg (· • E q) ?_)
      simp)
    (fun i j => by
      rw [Uq.slTwo_cartan, Uq.slTwo_d, pow_one]
      refine (Kinv_mul_F_mul_K q).trans (congrArg (· • F q) ?_)
      simp)
    (fun i => by
      rw [Uq.slTwo_d, pow_one, ← neg_sub (((q⁻¹)⁻¹ : kˣ) : k), inv_inv, inv_neg, neg_smul,
        ← smul_neg, neg_sub, Units.val_inv_eq_inv_val]
      exact E_mul_F_sub_F_mul_E q)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)
    (fun i j h => absurd (Subsingleton.elim i j) h)

/-- The quantum group of `sl₂` at `q` is the quantum group of type `A₁` at `q⁻¹`, by the isomorphism
with `E ↦ E`, `F ↦ F` and `K ↦ K⁻¹`. -/
def equivUqInv :
    QuantumSlTwo q ≃ₐ[k] Uq k q⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1)) :=
  AlgEquiv.ofAlgHom (toUqInv q) (ofUqInv q)
    (by
      apply Uq.hom_ext_rootLattice <;> intro i <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
        simp [toUqInv, ofUqInv])
    (by
      apply QuantumSlTwo.algHom_ext
      · simp [toUqInv, ofUqInv]
      · simp [toUqInv, ofUqInv]
      · simp [toUqInv, ofUqInv, Uq.liftRootLattice_K, Uq.torusHom_single])

/-- The isomorphism `equivUqInv` respects the coproducts, Kashiwara's on the one side. -/
theorem comul_equivUqInv (x : QuantumSlTwo q) :
    Coalgebra.comul (R := k) (equivUqInv q x) =
      Algebra.TensorProduct.map (equivUqInv q).toAlgHom (equivUqInv q).toAlgHom
        (comulHom q x) := by
  have h : (Uq.comul k q⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1))).comp
      (equivUqInv q).toAlgHom =
      (Algebra.TensorProduct.map (equivUqInv q).toAlgHom (equivUqInv q).toAlgHom).comp
        (comulHom q) := by
    apply QuantumSlTwo.algHom_ext <;> simp [equivUqInv, toUqInv]
  exact AlgHom.congr_fun h x

/-- The isomorphism `equivUqInv` respects the counits. -/
theorem counit_equivUqInv (x : QuantumSlTwo q) :
    Coalgebra.counit (R := k) (equivUqInv q x) = counitAlgHom q x := by
  have h : (Uq.counit k q⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1))).comp
      (equivUqInv q).toAlgHom = counitAlgHom q := by
    apply QuantumSlTwo.algHom_ext <;> simp [equivUqInv, toUqInv]
  exact AlgHom.congr_fun h x

end Algebra

/-- The quantum group of type `A₁` at the parameter `v⁻¹`. -/
abbrev UqInv : Type :=
  Uq (RatFunc ℚ) (genericParameter ℚ)⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1))

/-- The algebra of the quantum group `U` of `sl₂` at `v` is the quantum group of type `A₁` at `v⁻¹`,
by the isomorphism with `e ↦ E`, `f ↦ F` and `t ↦ K⁻¹`. -/
def algEquivUq : kashiwaraSlTwo ≃ₐ[RatFunc ℚ] UqInv :=
  kashiwaraSlTwo.ofAlgebra.symm.trans (equivUqInv (genericParameter ℚ))

/-- The isomorphism `algEquivUq` is an isomorphism of bialgebras. -/
def bialgEquivUq : kashiwaraSlTwo ≃ₐc[RatFunc ℚ] UqInv :=
  BialgEquiv.ofAlgEquiv algEquivUq
    (AlgHom.ext fun x => counit_equivUqInv (genericParameter ℚ) (kashiwaraSlTwo.ofAlgebra.symm x))
    (AlgHom.ext fun x =>
      (comul_equivUqInv (genericParameter ℚ) (kashiwaraSlTwo.ofAlgebra.symm x)).symm)

section Representation

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  {ρ : UqInv →ₐ[RatFunc ℚ] Module.End (RatFunc ℚ) V}

/-- A vector `w` of a representation with `K⁻¹ w = v ^ m w` has weight `m`: every `K_μ` acts on it
as `(v⁻¹) ^ (m μ)`. -/
theorem K_apply_eq_smul {w : V} {m : ℤ}
    (h : ρ (Uq.K _ _ _ (-Finsupp.single 0 1)) w = (RatFunc.X : RatFunc ℚ) ^ m • w)
    (μ : Fin 1 →₀ ℤ) :
    ρ (Uq.K _ _ _ μ) w =
      (((genericParameter ℚ)⁻¹ ^ (m * μ 0) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w := by
  let S : AddSubgroup (Fin 1 →₀ ℤ) :=
    { carrier := {μ | ρ (Uq.K _ _ _ μ) w =
        (((genericParameter ℚ)⁻¹ ^ (m * μ 0) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • w}
      zero_mem' := by
        change ρ (Uq.K _ _ _ 0) w = _
        rw [Uq.K_zero, map_one]
        simp
      add_mem' := fun {μ ν} hμ hν => by
        change ρ (Uq.K _ _ _ (μ + ν)) w = _
        rw [← Uq.K_mul_K, map_mul, Module.End.mul_apply, hν, map_smul, hμ, smul_smul,
          ← Units.val_mul, ← zpow_add, Finsupp.add_apply, mul_add, add_comm]
      neg_mem' := fun {μ} hμ => by
        change ρ (Uq.K _ _ _ (-μ)) w = _
        have h1 := congrArg (ρ (Uq.K _ _ _ (-μ))) hμ
        rw [← Module.End.mul_apply, ← map_mul, Uq.K_neg_mul_K, map_one, Module.End.one_apply,
          map_smul, ← Units.smul_def, ← inv_smul_eq_iff, ← zpow_neg, ← mul_neg] at h1
        exact h1.symm }
  have hS : Finsupp.single 0 1 ∈ S := by
    rw [← neg_neg (Finsupp.single 0 1)]
    refine neg_mem (show ρ (Uq.K _ _ _ (-Finsupp.single 0 1)) w = _ from h.trans ?_)
    simp [genericParameter]
  have hμ : μ = μ 0 • Finsupp.single 0 1 := by
    ext
    simp
  rw [hμ]
  exact zsmul_mem hS (μ 0)

/-- A representation of the quantum group of type `A₁` at `v⁻¹` is of type 1 if and only if it is,
as a representation of `U`, the sum of its weight spaces. -/
theorem iSup_eigenspace_eq_top_iff :
    ⨆ m : ℤ, Module.End.eigenspace (ρ (algEquivUq kashiwaraSlTwo.t))
      ((RatFunc.X : RatFunc ℚ) ^ m) = ⊤ ↔
      IsTypeOne (genericParameter ℚ)⁻¹ (RootDatum.rootLattice (CartanDatum.typeA 1))
        (RepModule ρ) := by
  have ht : algEquivUq kashiwaraSlTwo.t = Uq.K _ _ _ (-Finsupp.single 0 1) := lift_K ..
  have h : {w : V | ∃ m : ℤ, ρ (algEquivUq kashiwaraSlTwo.t) w = (RatFunc.X : RatFunc ℚ) ^ m • w} =
      {w : V | ∃ wt : (Fin 1 →₀ ℤ) →+ ℤ,
        (∀ i, ((CartanDatum.typeA 1).d i : ℤ) ∣
          wt ((RootDatum.rootLattice (CartanDatum.typeA 1)).root i)) ∧
        (RepModule.of ρ w) ∈ weightSpace (genericParameter ℚ)⁻¹
          (RootDatum.rootLattice (CartanDatum.typeA 1)) (RepModule ρ) wt} := by
    ext w
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨(AddMonoidHom.mulLeft m).comp (Finsupp.applyAddHom 0), fun i => one_dvd _,
        fun μ => K_apply_eq_smul ((congrArg (fun x => ρ x w) ht).symm.trans hm) μ⟩
    · rintro ⟨wt, -, hw⟩
      refine ⟨wt (Finsupp.single 0 1), (congrArg (fun x => ρ x w) ht).trans
        ((hw (-Finsupp.single 0 1)).trans (congrArg (fun c : RatFunc ℚ => c • w) ?_))⟩
      rw [map_neg, inv_zpow', neg_neg, Units.val_zpow_eq_zpow_val]
      rfl
  exact (Iff.of_eq (congrArg (· = ⊤)
    (iSup_eigenspace_eq_span (ρ.comp algEquivUq.toAlgHom)))).trans
      (Iff.of_eq (congrArg (fun S : Set V => Submodule.span (RatFunc ℚ) S = ⊤) h))

end Representation

end ComparisonTheorems.KashiwaraBasis
