/-
The quantised character variety of a closed surface by quantum Hamiltonian reduction.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.InvariantMultiplication
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentInvariance
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The quantised character variety of a closed surface

The quantum Hamiltonian reduction of the moduli algebra `A` of `S°` along the quantum moment map
`μ` at the counit: the invariants of the module `A / I`, with `I = A μ (ker ε)`, the product of
the classes of `a` and `b` being that of `a b`.  The product is well defined as `I` times an
element with invariant class lies in `I` (Proposition 3.12 of Ganev–Jordan–Safronov).

## Main definitions

* `ChainFactorization.momentIdeal D g`: the left ideal `I`.
* `ChainFactorization.invariantsModulo D g`: the invariants of `A / I`.
* `ChainFactorization.quantumCharacterVariety D g`: the reduced algebra `A_S`.

## Main results

* `ChainFactorization.act_mem_momentIdeal`: `I` is stable under the quantum group.
* `ChainFactorization.mul_mem_momentIdeal`: `I a ⊆ I` when the class of `a` is invariant.
-/

open CategoryTheory Coalgebra TensorProduct QuantumGroup

noncomputable section

namespace ChainFactorization

section Invariants

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]
  {act : Bialgebra.ModuleAlgebra k H A} {J : Ideal A}

/-- If the classes of `a` and `b` are invariant and `J b ⊆ J`, the class of `a b` is invariant. -/
theorem act_mul_sub_mem {a b : A} (ha : ∀ h, act.act h a - Coalgebra.counit (R := k) h • a ∈ J)
    (hb : ∀ h, act.act h b - Coalgebra.counit (R := k) h • b ∈ J) (hJb : ∀ i ∈ J, i * b ∈ J)
    (h : H) : act.act h (a * b) - Coalgebra.counit (R := k) h • (a * b) ∈ J := by
  let ε := Coalgebra.counit (R := k) (A := H)
  let r := ℛ k h
  have hmul : act.act h (a * b) =
      ∑ i ∈ r.index, act.act (r.left i) a * act.act (r.right i) b := by
    rw [act.act_mul, ← r.eq]
    simp [TensorProduct.sum_tmul]
  have hε : ∑ i ∈ r.index, ε (r.left i) * ε (r.right i) = ε h := by
    simpa [ε] using congrArg ε (Coalgebra.sum_counit_smul r)
  have key : act.act h (a * b) - ε h • (a * b) = ∑ i ∈ r.index,
      ((act.act (r.left i) a - ε (r.left i) • a) * act.act (r.right i) b +
        ε (r.left i) • (a * (act.act (r.right i) b - ε (r.right i) • b))) := by
    rw [hmul, ← hε, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_mul, smul_mul_assoc, mul_sub, smul_sub, mul_smul_comm, mul_smul]
    abel
  change act.act h (a * b) - ε h • (a * b) ∈ _
  rw [key]
  refine sum_mem fun i _ => add_mem ?_ ?_
  · have hy : act.act (r.right i) b =
        ε (r.right i) • b + (act.act (r.right i) b - ε (r.right i) • b) := by abel
    rw [hy, mul_add, mul_smul_comm]
    exact add_mem (Submodule.smul_of_tower_mem _ _ (hJb _ (ha _)))
      (Ideal.mul_mem_left _ _ (hb _))
  · exact Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_left _ _ (hb _))

end Invariants

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)

/-- **The left ideal** `I_q = A μ_q (ker ε)` of the reduction at the counit: `ker ε` is spanned by
the elements `ξ (X_V) - ξ 1`, which `μ_q` sends to the entries of `momentMatrix D g V - 1`.

See more: ganev-jordan-safronov p.25
See more: ganev-jordan-safronov p.39
Convention: `μ_q` is given by its values on the coefficients `ξ (X_V)`, which span `O_q(G)`; of the characters of `O_q(G)` the counit is taken, as for a closed surface. -/
def momentIdeal : Ideal (moduliAlgebra D g) :=
  Ideal.span {a | ∃ (V : FreeLusztigRep G ℂ q) (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)),
    a = entriesOf (momentMatrix D g V - 1) ξ}

variable {D g}

/-- The ideal of the moment map is stable under the quantum group. -/
theorem act_mem_momentIdeal (h : RestrictedUq G.latticeDatum ℂ q) {i : moduliAlgebra D g}
    (hi : i ∈ momentIdeal D g) : (moduliAlgebra.action D g).act h i ∈ momentIdeal D g := by
  induction hi using Submodule.span_induction generalizing h with
  | mem x hx =>
    obtain ⟨V, ξ, rfl⟩ := hx
    rw [act_entriesOf_momentMatrix_sub_one]
    exact Ideal.subset_span ⟨V, _, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem (hx h) (hy h)
  | smul c x _ hx =>
    rw [smul_eq_mul, (moduliAlgebra.action D g).act_mul, ← (ℛ ℂ h).eq]
    simp only [TensorProduct.sum_tmul, map_sum, TensorProduct.tensorTensorTensorComm_tmul,
      TensorProduct.map_tmul, TensorProduct.lift.tmul, AlgHom.toLinearMap_apply,
      LinearMap.mul'_apply]
    exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (hx _)

/-- The quantum group acts on the classes modulo the ideal of the moment map. -/
theorem mk_act_congr (h : RestrictedUq G.latticeDatum ℂ q) {a b : moduliAlgebra D g}
    (hab : (Submodule.Quotient.mk a : moduliAlgebra D g ⧸ momentIdeal D g) =
      Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk ((moduliAlgebra.action D g).act h a) :
      moduliAlgebra D g ⧸ momentIdeal D g) =
        Submodule.Quotient.mk ((moduliAlgebra.action D g).act h b) := by
  rw [Submodule.Quotient.eq] at hab ⊢
  rw [← map_sub]
  exact act_mem_momentIdeal h hab

/-- **Proposition 3.12**: the ideal of the moment map is carried into itself by right
multiplication with an element whose class is invariant. -/
theorem mul_mem_momentIdeal {a : moduliAlgebra D g}
    (ha : ∀ h, (moduliAlgebra.action D g).act h a - Coalgebra.counit (R := ℂ) h • a ∈
      momentIdeal D g) {i : moduliAlgebra D g} (hi : i ∈ momentIdeal D g) :
    i * a ∈ momentIdeal D g := by
  induction hi using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨V, ξ, rfl⟩ := hx
    exact entriesOf_momentMatrix_sub_one_mul_mem D V (J := momentIdeal D g)
      (fun η => Ideal.subset_span ⟨V, η, rfl⟩) ha ξ
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ c hx

variable (D g)

/-- **The quantum Hamiltonian reduction** `(A / I)^(U_q)`, with `I = A μ_q (ker ε)`: the classes `x`
with `h x = ε(h) x` for all `h` in the quantum group, which acts on `A / I` by `h [a] = [h a]`.

See more: ganev-jordan-safronov p.25
See more: ganev-jordan-safronov p.39
Convention: the reduction is that of the moduli algebra `A` of `S°` along its moment map `μ_q` at the counit; `I` is stable under `U_q`, so that it acts on `A / I`. -/
def invariantsModulo : Submodule ℂ (moduliAlgebra D g ⧸ momentIdeal D g) where
  carrier := {x | ∀ h a, Submodule.Quotient.mk a = x →
    Submodule.Quotient.mk ((moduliAlgebra.action D g).act h a) = Coalgebra.counit (R := ℂ) h • x}
  zero_mem' h a ha := by
    rw [mk_act_congr h (b := 0) ha, map_zero, smul_zero]
    rfl
  add_mem' {x y} hx hy h c hc := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [mk_act_congr h (b := a + b) hc, map_add, smul_add, ← hx h a rfl, ← hy h b rfl]
    rfl
  smul_mem' r x hx h b hb := by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [mk_act_congr h (b := r • a) hb, map_smul, smul_comm, ← hx h a rfl]
    rfl

variable {D g}

/-- The class of `a` is invariant exactly when `h a ≡ ε(h) a` modulo `I` for all `h`. -/
theorem mk_mem_invariantsModulo_iff {a : moduliAlgebra D g} :
    Submodule.Quotient.mk a ∈ invariantsModulo D g ↔
      ∀ h, (moduliAlgebra.action D g).act h a - Coalgebra.counit (R := ℂ) h • a ∈
        momentIdeal D g :=
  ⟨fun ha h => (Submodule.Quotient.eq _).1 (ha h a rfl), fun ha h _ hb =>
    (mk_act_congr h hb).trans ((Submodule.Quotient.eq _).2 (ha h))⟩

variable (D g)

/-- **The quantised character variety** `A_S` of the closed surface `S` of genus `g`: the quantum
Hamiltonian reduction `(A / I)^(U_q)` of the moduli algebra `A` of `S°` along `μ_q` at the counit,
`I = A μ_q (ker ε)`.

See more: ganev-jordan-safronov p.25
See more: ganev-jordan-safronov p.39
Convention: `I` is stable under `U_q`, so that it acts on `A / I`; the invariants are for the counit. -/
@[implicit_reducible]
def quantumCharacterVariety : Type _ :=
  invariantsModulo D g

variable {D g}

/-- The elements of `I` kill the invariant classes, as `I b ⊆ I` for an invariant class `[b]`. -/
theorem quantumCharacterVariety.momentIdeal_le_ker (y : quantumCharacterVariety D g) :
    momentIdeal D g ≤ LinearMap.ker (LinearMap.toSpanSingleton (moduliAlgebra D g) _ y.1) := by
  obtain ⟨⟨b⟩, hb⟩ := y
  exact fun i hi => (Submodule.Quotient.mk_eq_zero _).2
    (mul_mem_momentIdeal (mk_mem_invariantsModulo_iff.1 hb) hi)

/-- Right multiplication by an invariant class `[b]`: the map `[a] ↦ [a b]` of `A / I`, well
defined as `I b ⊆ I`. -/
def quantumCharacterVariety.mulRight (y : quantumCharacterVariety D g) :
    (moduliAlgebra D g ⧸ momentIdeal D g) →ₗ[moduliAlgebra D g]
      moduliAlgebra D g ⧸ momentIdeal D g :=
  Submodule.liftQ (momentIdeal D g) _ (momentIdeal_le_ker y)

theorem quantumCharacterVariety.mulRight_mem (x y : quantumCharacterVariety D g) :
    mulRight y x.1 ∈ invariantsModulo D g := by
  obtain ⟨⟨a⟩, ha⟩ := x
  obtain ⟨⟨b⟩, hb⟩ := y
  replace hb := mk_mem_invariantsModulo_iff.1 hb
  exact mk_mem_invariantsModulo_iff.2 <|
    act_mul_sub_mem (mk_mem_invariantsModulo_iff.1 ha) hb fun i hi => mul_mem_momentIdeal hb hi

variable (D g)

theorem quantumCharacterVariety.one_mem : Submodule.Quotient.mk 1 ∈ invariantsModulo D g :=
  mk_mem_invariantsModulo_iff.2 fun h => by
    rw [(moduliAlgebra.action D g).act_one, sub_self]
    exact zero_mem _

/-- The ring structure of the quantised character variety, `[a] [b] = [a b]`.

See more: ganev-jordan-safronov p.25
Convention: `[a] [b]` is the value at `[a]` of the map `x ↦ x b` of `A / I`, which exists by Proposition 3.12. -/
@[implicit_reducible]
def quantumCharacterVariety.ring : Ring (quantumCharacterVariety D g) :=
  { (inferInstance : AddCommGroup (invariantsModulo D g)) with
    mul := fun x y => ⟨mulRight y x.1, mulRight_mem x y⟩
    one := ⟨Submodule.Quotient.mk 1, one_mem D g⟩
    mul_assoc := fun x y z => Subtype.ext <| by
      change mulRight z (mulRight y x.1) = mulRight ⟨mulRight z y.1, mulRight_mem y z⟩ x.1
      obtain ⟨⟨a⟩, -⟩ := x
      exact map_smul (mulRight z) a y.1
    one_mul := fun y => Subtype.ext (one_smul (moduliAlgebra D g) y.1)
    mul_one := fun x => Subtype.ext <| by
      obtain ⟨⟨a⟩, -⟩ := x
      exact (Submodule.Quotient.mk_smul _ a 1).symm.trans
        (congrArg Submodule.Quotient.mk (mul_one a))
    left_distrib := fun x y z => Subtype.ext <| by
      obtain ⟨⟨a⟩, -⟩ := x
      exact smul_add a y.1 z.1
    right_distrib := fun x y z => Subtype.ext (map_add (mulRight z) x.1 y.1)
    zero_mul := fun y => Subtype.ext (map_zero (mulRight y))
    mul_zero := fun x => Subtype.ext <| by
      obtain ⟨⟨a⟩, -⟩ := x
      exact smul_zero a }

instance : Ring (quantumCharacterVariety D g) := quantumCharacterVariety.ring D g

instance : Module ℂ (quantumCharacterVariety D g) :=
  inferInstanceAs (Module ℂ (invariantsModulo D g))

/-- The `ℂ`-algebra structure of the quantised character variety.

See more: ganev-jordan-safronov p.25
Convention: a scalar `c` is the class of `c`, and it multiplies as in the vector space `A / I`. -/
@[implicit_reducible]
def quantumCharacterVariety.algebra : Algebra ℂ (quantumCharacterVariety D g) :=
  Algebra.ofModule
    (fun c x y => Subtype.ext (LinearMap.map_smul_of_tower (mulRight y) c x.1))
    (fun c x y => Subtype.ext <| by
      obtain ⟨⟨a⟩, -⟩ := x
      exact smul_comm a c y.1)

instance : Algebra ℂ (quantumCharacterVariety D g) := quantumCharacterVariety.algebra D g

end ChainFactorization

end
