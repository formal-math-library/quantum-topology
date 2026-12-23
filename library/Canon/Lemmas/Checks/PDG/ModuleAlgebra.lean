/-
p-DG algebras are the graded module algebras over the Hopf algebra of p-complexes.
-/
import Canon.Algebra.PDG.Basic
import Canon.Lemmas.Checks.PDG.HopfAlgebra

/-!
# p-DG algebras as module algebras over a Hopf algebra

Let `H = k[∂]/(∂ᵖ)` be the graded Hopf algebra with `∂ ↦ 1 ⊗ ∂ + ∂ ⊗ 1`.  A graded algebra with a
linear map `D` is a p-DG algebra in the sense of `PDG.IsPDGAlgebra` exactly when it is a graded
module algebra over `H` on which `∂` acts as `D`.
-/

noncomputable section

open TensorProduct

namespace Checks.PComplexHopf

universe u

variable {k : Type u} [CommRing k] {p : ℕ} [Fact p.Prime] [CharP k p] {B : Type*} [Ring B]
  [Algebra k B]

/-- The action of `H` on `B ⊗ B` through the comultiplication. -/
def squareAction (ρ : H k p →ₐ[k] Module.End k B) : H k p →ₐ[k] Module.End k (B ⊗[k] B) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    ((Algebra.TensorProduct.map ρ ρ).comp (comul k p))

/-- The differential acts on `B ⊗ B` by `∂ (a ⊗ b) = a ⊗ ∂ b + ∂ a ⊗ b`. -/
theorem squareAction_del (ρ : H k p →ₐ[k] Module.End k B) (a b : B) :
    squareAction ρ (del k p) (a ⊗ₜ b) = a ⊗ₜ ρ (del k p) b + ρ (del k p) a ⊗ₜ b := by
  have h : comul k p (del k p) = 1 ⊗ₜ del k p + del k p ⊗ₜ 1 := lift_del _ _
  rw [squareAction, AlgHom.comp_apply, AlgHom.comp_apply, h, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one]
  rfl

/-- The algebra `B` is a module algebra over the Hopf algebra `H` with the action `ρ`: the product
`B ⊗ B → B` and the unit `k → B` are maps of `H`-modules. -/
structure IsModuleAlgebra (ρ : H k p →ₐ[k] Module.End k B) : Prop where
  /-- The product is a map of `H`-modules. -/
  mul : ∀ x t, ρ x (LinearMap.mul' k B t) = LinearMap.mul' k B (squareAction ρ x t)
  /-- The unit is a map of `H`-modules. -/
  one : ∀ x, ρ x 1 = counit k p x • (1 : B)

/-- An action of `H` by a derivation makes `B` a module algebra. -/
theorem isModuleAlgebra_of_isLeibniz {ρ : H k p →ₐ[k] Module.End k B}
    (h : PDG.IsLeibniz (ρ (del k p))) : IsModuleAlgebra ρ where
  mul x := by
    have h₁ : ∀ t, ρ (del k p) (LinearMap.mul' k B t) =
        LinearMap.mul' k B (squareAction ρ (del k p) t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul a b =>
        rw [squareAction_del, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply,
          LinearMap.mul'_apply, h, add_comm]
    induction x using induction_on with
    | hpow i =>
      induction i with
      | zero => simp
      | succ i ih =>
        intro t
        rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ih, h₁]
    | hadd x y hx hy =>
      intro t
      simp only [map_add, LinearMap.add_apply, hx, hy]
    | hsmul c x hx =>
      intro t
      simp only [map_smul, LinearMap.smul_apply, hx]
  one x := by
    have h₁ : ρ (del k p) 1 = 0 := by simpa using h 1 1
    induction x using induction_on with
    | hpow i =>
      rcases i with _ | i
      · simp
      · rw [pow_succ, map_mul, map_mul, Module.End.mul_apply, h₁, map_zero,
          show counit k p (del k p) = 0 from lift_del _ _, mul_zero, zero_smul]
    | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_smul]
    | hsmul c x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_eq_mul, mul_smul]

/-- **A p-DG algebra is a graded module algebra over the graded Hopf algebra `H = k[∂]/(∂ᵖ)`**, the
differential being the action of `∂`. -/
theorem isPDGAlgebra_iff_exists_isModuleAlgebra {δ : ℤ} {𝒜 : ℤ → Submodule k B} {D : B →ₗ[k] B} :
    PDG.IsPDGAlgebra p δ 𝒜 D ↔
      SetLike.GradedMonoid 𝒜 ∧ DirectSum.IsInternal 𝒜 ∧
        ∃ ρ : H k p →ₐ[k] Module.End k B, IsModuleAlgebra ρ ∧
          (∀ m n, ∀ x ∈ piece k p δ m, ∀ a ∈ 𝒜 n, ρ x a ∈ 𝒜 (m + n)) ∧ ρ (del k p) = D := by
  constructor
  · intro h
    have hD : lift D h.pow_eq_zero (del k p) = D := lift_del _ _
    refine ⟨h.graded, h.isInternal, lift D h.pow_eq_zero,
      isModuleAlgebra_of_isLeibniz (hD.symm ▸ h.leibniz), fun m n x hx a ha => ?_, hD⟩
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl, rfl⟩ := hx
      rw [map_pow, hD]
      clear * - h ha
      induction i with
      | zero => simpa using ha
      | succ i ih =>
        rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_one_mul, add_right_comm]
        exact h.map_mem _ _ ih
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · rintro ⟨hg, hi, ρ, hρ, hdeg, rfl⟩
    refine ⟨hg, hi, fun a b => ?_, fun i a ha => ?_, ?_⟩
    · have := hρ.mul (del k p) (a ⊗ₜ b)
      rwa [squareAction_del, map_add, LinearMap.mul'_apply, LinearMap.mul'_apply,
        LinearMap.mul'_apply, add_comm] at this
    · have := hdeg _ _ _ (del_pow_mem (k := k) (p := p) δ 1) a ha
      rwa [pow_one, Nat.cast_one, one_mul, add_comm] at this
    · rw [← map_pow, del_pow_self, map_zero]

end Checks.PComplexHopf
