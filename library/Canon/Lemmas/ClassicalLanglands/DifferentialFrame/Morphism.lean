import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Holonomic
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Transpose

/-!
# Isomorphisms of frames and the transposition of operators

An isomorphism of rings which respects functions and operators of two frames respects orders and
characteristic dimensions. The transposition `f ↦ f`, `∂ᵢ ↦ -∂ᵢ` is such an isomorphism of `D`
with the opposite ring for the transposed frame; it turns right modules into left modules.

## Main results

* `DifferentialFrame.HasCharDimLE.of_ringEquiv`: characteristic dimensions along an isomorphism.
* `DifferentialFrame.transposeEquiv`: the transposition.
* `DifferentialFrame.HasCharDimLE.transposeEquiv`: right modules with small characteristic variety
  are left modules with small characteristic variety.
-/

noncomputable section

open MvPolynomial

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D E : Type v} [CommRing R] [Ring D] [Ring E] {n : ℕ}
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame R E n}

/-- A ring map respecting functions and operators respects normal forms. -/
theorem map_nf (e : D →+* E) (hc : ∀ f, e (Φ.coeff f) = Ψ.coeff f)
    (ho : ∀ i, e (Φ.op i) = Ψ.op i) (s : MvPolynomial (Fin n) R) : e (Φ.nf s) = Ψ.nf s := by
  induction s using MvPolynomial.induction_on with
  | C a => rw [nf_C, nf_C, hc]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => rw [nf_mul_X, nf_mul_X, map_mul, hp, ho]

section

variable {M : Type w} [AddCommGroup M] [Module D M] [Module E M] (e : D ≃+* E)
  (hc : ∀ f, e (Φ.coeff f) = Ψ.coeff f) (ho : ∀ i, e (Φ.op i) = Ψ.op i)
  (h : ∀ (P : D) (m : M), e P • m = P • m)

include hc ho in
theorem map_mem_orderLT_iff {d : ℕ} {P : D} : e P ∈ Ψ.orderLT d ↔ P ∈ Φ.orderLT d := by
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  rw [show e (Φ.nf s) = Ψ.nf s from map_nf e.toRingHom hc ho s, mem_orderLT, mem_orderLT,
    AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

/-- A filtration seen through an isomorphism of frames. -/
def Filtration.ofRingEquiv (G : Ψ.Filtration M) : Φ.Filtration M where
  level := G.level
  level_zero := G.level_zero
  mono' := G.mono'
  exhaustive := G.exhaustive
  smul_mem' {a j P m} hP hm := by
    rw [← h P m]
    exact G.smul_mem' ((map_mem_orderLT_iff e hc ho).2 hP) hm

/-- The graded module of a filtration seen through an isomorphism of frames is the same group. -/
def Filtration.grOfRingEquiv (G : Ψ.Filtration M) : G.Gr ≃+ (G.ofRingEquiv e hc ho h).Gr :=
  AddEquiv.refl (DirectSum ℕ fun j => G.Piece j)

theorem Filtration.grOfRingEquiv_cls (G : Ψ.Filtration M) (j : ℕ) (x : G.level (j + 1)) :
    G.grOfRingEquiv e hc ho h (G.cls j x) = (G.ofRingEquiv e hc ho h).cls j x := rfl

theorem Filtration.grOfRingEquiv_smul (G : Ψ.Filtration M) (s : MvPolynomial (Fin n) R)
    (y : G.Gr) :
    G.grOfRingEquiv e hc ho h (s • y) = s • G.grOfRingEquiv e hc ho h y := by
  induction y using G.gr_induction with
  | zero => simp
  | add p q hp hq => simp [hp, hq]
  | cls j x =>
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [G.monomial_smul_cls, grOfRingEquiv_cls, grOfRingEquiv_cls]
      refine Eq.trans ?_ ((G.ofRingEquiv e hc ho h).monomial_smul_cls α c j x).symm
      refine (G.ofRingEquiv e hc ho h).cls_congr rfl ?_
      have h1 : e (Φ.nf (monomial α c)) = Ψ.nf (monomial α c) := map_nf e.toRingHom hc ho _
      exact (congrArg (· • (x : M)) h1).symm.trans (h _ _)
    | add p q hp hq => simp [add_smul, hp, hq]

include e hc ho h in
/-- Characteristic dimensions pass along an isomorphism of frames. -/
theorem HasCharDimLE.of_ringEquiv {d : ℕ} (hM : Ψ.HasCharDimLE M d) : Φ.HasCharDimLE M d := by
  obtain ⟨G, hG, hd⟩ := hM.exists_isGood
  let ε : G.Gr ≃ₗ[MvPolynomial (Fin n) R] (G.ofRingEquiv e hc ho h).Gr :=
    (G.grOfRingEquiv e hc ho h).toLinearEquiv (G.grOfRingEquiv_smul e hc ho h)
  have : Module.Finite (MvPolynomial (Fin n) R) G.Gr := hG
  exact hasCharDimLE_of_isGood (Module.Finite.equiv ε)
    fun P hP hle => hd P hP (le_of_eq_of_le (LinearEquiv.annihilator_eq ε) hle)

end

variable (Φ)

/-- The transposition, a ring map to the opposite ring. -/
def transposeHom : D →+* Dᵐᵒᵖ :=
  Φ.lift Φ.transpose.coeff Φ.transpose.op Φ.transpose.op_commute Φ.transpose.op_coeff

theorem transposeHom_coeff (f : R) : Φ.transposeHom (Φ.coeff f) = Φ.transpose.coeff f :=
  Φ.lift_coeff _ _ _ _ f

theorem transposeHom_op (i : Fin n) : Φ.transposeHom (Φ.op i) = Φ.transpose.op i :=
  Φ.lift_op _ _ _ _ i

theorem transposeHom_nf (s : MvPolynomial (Fin n) R) :
    Φ.transposeHom (Φ.nf s) = Φ.transpose.nf s :=
  map_nf (Φ := Φ) (Ψ := Φ.transpose) Φ.transposeHom Φ.transposeHom_coeff Φ.transposeHom_op s

theorem transposeHom_bijective : Function.Bijective Φ.transposeHom := by
  refine ⟨fun P Q h => ?_, fun P => ⟨Φ.nf (Φ.transpose.nf.symm P), ?_⟩⟩
  · obtain ⟨s, rfl⟩ := Φ.nf.surjective P
    obtain ⟨t, rfl⟩ := Φ.nf.surjective Q
    rw [transposeHom_nf, transposeHom_nf] at h
    rw [Φ.transpose.nf.injective h]
  · rw [transposeHom_nf, AddEquiv.apply_symm_apply]

/-- The transposition of operators: the isomorphism with the opposite ring taking functions to
themselves and the operators to their negatives. -/
def transposeEquiv : D ≃+* Dᵐᵒᵖ :=
  RingEquiv.ofBijective Φ.transposeHom Φ.transposeHom_bijective

theorem transposeEquiv_coeff (f : R) : Φ.transposeEquiv (Φ.coeff f) = MulOpposite.op (Φ.coeff f) :=
  Φ.transposeHom_coeff f

theorem transposeEquiv_op (i : Fin n) : Φ.transposeEquiv (Φ.op i) = MulOpposite.op (-Φ.op i) :=
  Φ.transposeHom_op i

/-- The transposition is an involution. -/
theorem transposeEquiv_unop_transposeEquiv (P : D) :
    (Φ.transposeEquiv (Φ.transposeEquiv P).unop).unop = P := by
  let τ : D →+* D :=
    { toFun := fun P => (Φ.transposeEquiv (Φ.transposeEquiv P).unop).unop
      map_one' := by simp
      map_mul' := fun P Q => by simp
      map_zero' := by simp
      map_add' := fun P Q => by simp }
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  exact map_nf (Φ := Φ) (Ψ := Φ) τ (fun f => by simp [τ, transposeEquiv_coeff])
    (fun i => by simp [τ, transposeEquiv_op]) s

/-- A module over the opposite ring with characteristic dimension at most `d` for the transposed
frame has it as a left module through the transposition. -/
theorem HasCharDimLE.transposeEquiv {M : Type w} [AddCommGroup M] [Module Dᵐᵒᵖ M] [Module D M]
    (h : ∀ (P : D) (m : M), Φ.transposeEquiv P • m = P • m) {d : ℕ}
    (hM : Φ.transpose.HasCharDimLE M d) : Φ.HasCharDimLE M d :=
  hM.of_ringEquiv Φ.transposeEquiv Φ.transposeEquiv_coeff Φ.transposeEquiv_op h

end DifferentialFrame
