/-
Tests for the associative operad.
-/
import Canon.AlgebraicTopology.Operad.Assoc
import Canon.AlgebraicTopology.Operad.Monad
import Mathlib.Data.Finite.Perm
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Tests for `Operad.assoc`

* `M(j) = Σ_j` is discrete with `j!` elements, and the unit is the identity of `Σ_1`.
* The right action of `Σ_j` on `M(j)` is right multiplication.
* `γ` takes identity permutations to the identity permutation, and it is the only family of maps
  doing so which satisfies the two equivariance axioms.  Value: `γ((0 1); e₁, e₂)` is the block
  transposition `0 ↦ 2`, `1 ↦ 0`, `2 ↦ 1`.
* A topological monoid is an algebra over `M`, with `θ(c; y) = y_{c⁻¹ 0} ⋯ y_{c⁻¹ (j - 1)}`: the
  identity of `M(j)` acts as the product, the transposition of `M(2)` as `(a, b) ↦ b a`, and on
  the real `2 × 2` matrices these two operations of `M(2)` differ.
* Inversion of permutations is an isomorphism of `Operad.assoc` with `Operad.associative`, whose
  operations are words.
-/

namespace OperadAssocSanity

open scoped BigOperators

open Operad

/-- `M(j) = Σ_j` has `j!` elements. -/
theorem card_ops (n : ℕ) : Nat.card (assoc.ops n) = n.factorial := by
  change Nat.card (Equiv.Perm (Fin n)) = _
  rw [Nat.card_perm, Nat.card_fin]

/-- `M(j)` is a discrete space. -/
theorem discreteTopology_ops (n : ℕ) : DiscreteTopology (assoc.ops n) :=
  ⟨rfl⟩

/-- The unit of `M` is the identity of `Σ_1`. -/
theorem one_eq : assoc.one = (1 : Equiv.Perm (Fin 1)) :=
  rfl

/-- Relabelling along the inverse of `σ` is right multiplication by `σ`. -/
theorem relabel_symm_eq_mul {n : ℕ} (σ c : Equiv.Perm (Fin n)) :
    assoc.relabel σ.symm c = c * σ :=
  Equiv.ext fun _ => rfl

/-- The right action of `Σ_j` (or of a subgroup `π` of it) on `M(j)` is right multiplication. -/
theorem op_smul_eq_mul {n : ℕ} (π : Subgroup (Equiv.Perm (Fin n))) (σ : π)
    (c : assoc.ops n) :
    MulOpposite.op σ • c = (show Equiv.Perm (Fin n) from c) * (σ : Equiv.Perm (Fin n)) :=
  Equiv.ext fun _ => rfl

/-- The action is free: `M` is a `Σ`-free operad. -/
theorem isSigmaFree : assoc.IsSigmaFree := fun n g c h => by
  have h' : (show Equiv.Perm (Fin n) from c) * g⁻¹ = c := h
  exact inv_eq_one.1 (mul_eq_left.1 h')

/-- `γ(e_k; e_{j₁}, …, e_{j_k}) = e_j`, where `j = j₁ + ⋯ + j_k`. -/
theorem comp_one_one {k : ℕ} (js : Fin k → ℕ) :
    assoc.comp js (1 : Equiv.Perm (Fin k)) (fun i => (1 : Equiv.Perm (Fin (js i)))) =
      (1 : Equiv.Perm (Fin (∑ i, js i))) :=
  Equiv.Perm.ext_ofFn_symm (by
    change List.ofFn (assocComp js 1 fun i => 1).symm = List.ofFn id
    rw [ofFn_symm_assocComp, List.ofFn_eq_flatten_ofFn_finSigmaFinEquiv js id]
    simp only [List.wordComp, List.map_ofFn, List.flatMap_def]
    rfl)

/-- `γ` is determined by its value on identity permutations and the two equivariance axioms: a
family of maps `γ'` which takes identity permutations to the identity permutation and satisfies
the two axioms, for the right action of `M`, is the composition of `M`. -/
theorem comp_unique
    (γ' : ∀ {k : ℕ} (js : Fin k → ℕ), Equiv.Perm (Fin k) → (∀ i, Equiv.Perm (Fin (js i))) →
      Equiv.Perm (Fin (∑ i, js i)))
    (h₁ : ∀ {k : ℕ} (js : Fin k → ℕ), γ' js 1 (fun _ => 1) = 1)
    (hl : ∀ {k : ℕ} (e : Equiv.Perm (Fin k)) (js : Fin k → ℕ) (c : Equiv.Perm (Fin k))
        (d : ∀ i, Equiv.Perm (Fin (js i))),
      γ' js (assoc.relabel e c) d = assoc.relabel (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrLeft (β := fun i => Fin (js i)) e).trans finSigmaFinEquiv))
        (γ' (fun i => js (e i)) c fun i => d (e i)))
    (hr : ∀ {k : ℕ} (js : Fin k → ℕ) (τ : ∀ i, Equiv.Perm (Fin (js i)))
        (c : Equiv.Perm (Fin k)) (d : ∀ i, Equiv.Perm (Fin (js i))),
      γ' js c (fun i => assoc.relabel (τ i) (d i)) = assoc.relabel (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrRight τ).trans finSigmaFinEquiv)) (γ' js c d))
    {k : ℕ} (js : Fin k → ℕ) (c : Equiv.Perm (Fin k)) (d : ∀ i, Equiv.Perm (Fin (js i))) :
    γ' js c d = assoc.comp js c d := by
  have key : ∀ (γ : ∀ {k : ℕ} (js : Fin k → ℕ), Equiv.Perm (Fin k) →
      (∀ i, Equiv.Perm (Fin (js i))) → Equiv.Perm (Fin (∑ i, js i))),
      (∀ {k : ℕ} (js : Fin k → ℕ), γ js 1 (fun _ => 1) = 1) →
      (∀ {k : ℕ} (e : Equiv.Perm (Fin k)) (js : Fin k → ℕ) (c : Equiv.Perm (Fin k))
        (d : ∀ i, Equiv.Perm (Fin (js i))),
        γ js (assoc.relabel e c) d = assoc.relabel (finSigmaFinEquiv.symm.trans
            ((Equiv.sigmaCongrLeft (β := fun i => Fin (js i)) e).trans finSigmaFinEquiv))
          (γ (fun i => js (e i)) c fun i => d (e i))) →
      (∀ {k : ℕ} (js : Fin k → ℕ) (τ : ∀ i, Equiv.Perm (Fin (js i)))
        (c : Equiv.Perm (Fin k)) (d : ∀ i, Equiv.Perm (Fin (js i))),
        γ js c (fun i => assoc.relabel (τ i) (d i)) = assoc.relabel (finSigmaFinEquiv.symm.trans
            ((Equiv.sigmaCongrRight τ).trans finSigmaFinEquiv)) (γ js c d)) →
      γ js c d = assoc.relabel (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrRight fun i => (d i).symm).trans finSigmaFinEquiv))
        (assoc.relabel (finSigmaFinEquiv.symm.trans
          ((Equiv.sigmaCongrLeft (β := fun i => Fin (js i)) c.symm).trans finSigmaFinEquiv))
          (1 : Equiv.Perm (Fin (∑ i, js (c.symm i))))) := by
    intro γ g₁ gl gr
    have hc : assoc.relabel c.symm (1 : Equiv.Perm (Fin k)) = c :=
      (relabel_symm_eq_mul c 1).trans (one_mul c)
    have hd : (fun i => assoc.relabel (d i).symm (1 : Equiv.Perm (Fin (js i)))) = d :=
      funext fun i => (relabel_symm_eq_mul (d i) 1).trans (one_mul (d i))
    have h₂ : γ js c d = γ js (assoc.relabel c.symm (1 : Equiv.Perm (Fin k))) fun i =>
        assoc.relabel (d i).symm (1 : Equiv.Perm (Fin (js i))) := by rw [hc, hd]
    have h₃ : γ (fun i => js (c.symm i)) 1 (fun i => (1 : Equiv.Perm (Fin (js (c.symm i))))) = 1 :=
      g₁ _
    exact h₂.trans ((gr js (fun i => (d i).symm) _ fun i => 1).trans
      (congrArg _ ((gl c.symm js 1 fun i => 1).trans (congrArg _ h₃))))
  rw [key γ' h₁ hl hr, key assoc.comp comp_one_one (fun e js c d => assoc.comp_relabel_left e js c d)
    fun js τ c d => assoc.comp_relabel_right js js τ c d]

/-- `γ((0 1); e₁, e₂)`, for blocks of sizes `1` and `2`, moves the first block behind the second:
it sends the letters `0`, `1`, `2` to `2`, `0`, `1`. -/
theorem comp_swap :
    (List.ofFn fun x => ((show Equiv.Perm (Fin (∑ i, ![1, 2] i)) from
      assoc.comp ![1, 2] (Equiv.swap 0 1 : Equiv.Perm (Fin 2))
        fun i => (1 : Equiv.Perm (Fin (![1, 2] i)))) x : ℕ)) = [2, 0, 1] := by
  decide

/-- The product of a family indexed by the letters of `γ(c; d₁, …, d_k)`, taken in the order of
the inverse permutation, is a product of `k` products, one for each block. -/
theorem prod_ofFn_symm_assocComp {X : Type*} [Monoid X] {k : ℕ} (js : Fin k → ℕ)
    (c : Equiv.Perm (Fin k)) (d : ∀ i, Equiv.Perm (Fin (js i))) (y : Fin (∑ i, js i) → X) :
    (List.ofFn fun p => y ((assocComp js c d).symm p)).prod =
      (List.ofFn fun p => (List.ofFn fun s =>
        y (finSigmaFinEquiv ⟨c.symm p, (d (c.symm p)).symm s⟩)).prod).prod := by
  have h : (List.ofFn fun p => y ((assocComp js c d).symm p)) =
      (List.ofFn (assocComp js c d).symm).map y := by
    rw [List.map_ofFn]
    rfl
  rw [h, ofFn_symm_assocComp, List.wordComp, List.flatMap_def, List.map_flatten,
    List.prod_flatten, List.map_map, List.map_map, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
  simp only [Function.comp_apply, List.map_ofFn]
  rfl

/-- A topological monoid `X` as an algebra over `M`, with unit `1` as basepoint: `θ(c; y)` is the
product `y_{c⁻¹ 0} ⋯ y_{c⁻¹ (j - 1)}`, in which the factor `yᵢ` stands in the place `c i`. -/
def monoidAlgebra (X : Type*) [TopologicalSpace X] [Monoid X] [ContinuousMul X] :
    assoc.Algebra X 1 where
  act {n} c y := (List.ofFn fun p => y ((show Equiv.Perm (Fin n) from c).symm p)).prod
  continuous_act n := by
    have : DiscreteTopology (assoc.ops n) := ⟨rfl⟩
    refine continuous_prod_of_discrete_left.2 fun c => ?_
    simp only [List.ofFn_eq_map]
    exact continuous_list_prod _ fun p _ => continuous_apply _
  act_zero := by
    simp only [List.ofFn_zero, List.prod_nil]
  act_one y := by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rfl
  act_comp js c d y := prod_ofFn_symm_assocComp js c d y
  act_relabel {m n} e c y := by
    obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
    rfl

/-- A topological monoid is an algebra over `M` in which the identity permutation `e_j` acts as
the product `(y₁, …, y_j) ↦ y₁ ⋯ y_j`. -/
theorem monoidAlgebra_act_one (X : Type*) [TopologicalSpace X] [Monoid X] [ContinuousMul X]
    {n : ℕ} (y : Fin n → X) :
    (monoidAlgebra X).act (1 : Equiv.Perm (Fin n)) y = (List.ofFn y).prod :=
  rfl

/-- In the algebra of a topological monoid, the transposition of `M(2)` acts as
`(a, b) ↦ b a`. -/
theorem monoidAlgebra_act_swap (X : Type*) [TopologicalSpace X] [Monoid X] [ContinuousMul X]
    (a b : X) :
    (monoidAlgebra X).act (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ![a, b] = b * a := by
  change (List.ofFn fun p => ![a, b] ((Equiv.swap (0 : Fin 2) 1).symm p)).prod = b * a
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Equiv.symm_swap]
  rfl

/-- On the real `2 × 2` matrices the two operations of `M(2)` differ: for the matrix units
`a = E₁₂` and `b = E₂₁`, the transposition gives `b a = E₂₂` and the identity gives `a b = E₁₁`. -/
theorem monoidAlgebra_act_swap_ne :
    (monoidAlgebra (Matrix (Fin 2) (Fin 2) ℝ)).act (Equiv.swap 0 1 : Equiv.Perm (Fin 2))
        ![!![0, 1; 0, 0], !![0, 0; 1, 0]] ≠
      (monoidAlgebra (Matrix (Fin 2) (Fin 2) ℝ)).act (1 : Equiv.Perm (Fin 2))
        ![!![0, 1; 0, 0], !![0, 0; 1, 0]] := by
  rw [monoidAlgebra_act_swap, monoidAlgebra_act_one]
  intro h
  have h' := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply] at h'

/-- Inversion of permutations is an isomorphism of `Operad.assoc` with `Operad.associative`, the
operad of words: it is a bijection in each arity which preserves units, relabellings and
compositions. -/
theorem exists_hom_associative :
    ∃ F : assoc.Hom Operad.associative,
      ∀ n, Function.Bijective (F.app n) ∧ ∀ c : Equiv.Perm (Fin n), F.app n c = c⁻¹ := by
  have : ∀ n, DiscreteTopology (assoc.ops n) := fun n => ⟨rfl⟩
  refine ⟨{ app := fun n => ⟨fun c => (show Equiv.Perm (Fin n) from c)⁻¹,
                continuous_of_discreteTopology⟩
            map_one := rfl
            map_relabel := fun {m n} e c => Equiv.Perm.ext_ofFn ?_
            map_comp := fun {k} js c d => Equiv.Perm.ext_ofFn ?_ }, fun n => ⟨?_, fun c => rfl⟩⟩
  · exact (ofFn_symm_assocRelabel e c).trans
      (Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn _).map e)).symm
  · exact (ofFn_symm_assocComp js c d).trans
      (Equiv.Perm.ofFn_ofWord _ ((List.isWord_ofFn _).wordComp js fun i =>
        List.isWord_ofFn _)).symm
  · exact (inv_involutive (G := Equiv.Perm (Fin n))).bijective

end OperadAssocSanity
