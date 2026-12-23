/-
Two commuting copies of the graded enveloping algebra.
-/
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.LocallyFinite
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.Rees

/-!
# Two commuting copies of the graded enveloping algebra

Let the algebra `A` over a field `k` contain a commutative algebra `H` and a Lie algebra `L` that
acts on `H` by derivations, as in `ComplementaryLemmas.HbarOperators.Rees`.  Let `ψ` be a second map from
`L` to `A` whose values are combinations of elements of `L` with coefficients in `H`, commute with
`L`, and act on `H` by derivations.  So the algebra of combinations in `A[ℏ]` contains two commuting
copies of the graded enveloping algebra, and the second copy of `L` acts on it by the commutator
divided by `ℏ`.

## Main results

All names are in `ComplementaryLemmas.HbarOperators`.

* `functions`, `residual`, `reduced`: the subalgebras.
* `adjointAction`: the action of the second copy of `L`.
-/

noncomputable section

open Polynomial TensorProduct UniversalEnvelopingAlgebra UniversalEnvelopingAlgebra.reesAlgebra

namespace ComplementaryLemmas.HbarOperators

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H L A : Type*} [Field k] [CommRing H] [Algebra k H] [LieRing L] [LieAlgebra k L]
  [Ring A] [Algebra k A] {μ : H →ₐ[k] A} {φ ψ : L →ₗ⁅k⁆ A} {δ δ' : L → Derivation k H H}
  (h : ∀ x f, φ x * μ f = μ f * φ x + μ (δ x f))

/-- The functions in the algebra of combinations. -/
def functions : H →ₐ[k] combinationAlgebra h :=
  (CAlgHom.comp μ).codRestrict _ fun f => ⟨f ⊗ₜ 1, by rw [combination_tmul, map_one, mul_one]; rfl⟩

/-- The graded enveloping algebra in the algebra of combinations. -/
def residual : reesAlgebra k L →ₐ[k] combinationAlgebra h :=
  (reesOp φ).codRestrict _ fun u =>
    ⟨1 ⊗ₜ u, by rw [combination_tmul, map_one, map_one, one_mul]⟩

/-- The element `ℏ` is central. -/
theorem residual_hbar_mul_comm (d : combinationAlgebra h) :
    residual h (hbar k L) * d = d * residual h (hbar k L) := by
  refine Subtype.ext ?_
  change reesOp φ (hbar k L) * (d : A[X]) = (d : A[X]) * reesOp φ (hbar k L)
  rw [reesOp_hbar, X_mul]

/-- The commutator of a generator and a function. -/
theorem residual_gen_mul_functions (x : L) (f : H) :
    residual h (gen k x) * functions h f - functions h f * residual h (gen k x) =
      residual h (hbar k L) * functions h (δ x f) := by
  rw [residual_hbar_mul_comm, sub_eq_iff_eq_add']
  exact Subtype.ext (reesOp_gen_mul_C h x f)

/-- **The algebra of combinations is `H ⊗ Uℏ`** as a module. -/
theorem functions_mul_residual_bijective (hinj : Function.Injective (symbolMap μ φ)) :
    Function.Bijective (TensorProduct.lift ((LinearMap.mul k (combinationAlgebra h)).compl₁₂
      (functions h).toLinearMap (residual h).toLinearMap)) := by
  have e : ∀ t, ((TensorProduct.lift ((LinearMap.mul k (combinationAlgebra h)).compl₁₂
      (functions h).toLinearMap (residual h).toLinearMap) t : combinationAlgebra h) : A[X]) =
      combination μ φ t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, ← hs, ← ht]; rfl
    | tmul f u => rfl
  refine ⟨fun s t hst => combination_injective μ φ hinj ?_, fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ?_⟩⟩
  · rw [← e, ← e, hst]
  · rw [e, ht]

/-- A subalgebra that contains the functions and the enveloping algebra is everything. -/
theorem mem_of_functions_of_residual (S : Subalgebra k (combinationAlgebra h))
    (hf : ∀ f, functions h f ∈ S) (hu : ∀ u, residual h u ∈ S) (d : combinationAlgebra h) :
    d ∈ S := by
  have key : ∀ t, combination μ φ t ∈ S.map (combinationAlgebra h).val := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add s t hs ht => rw [map_add]; exact add_mem hs ht
    | tmul f u =>
      exact mul_mem ⟨functions h f, hf f, rfl⟩ ⟨residual h u, hu u, rfl⟩
  obtain ⟨t, ht⟩ := d.2
  obtain ⟨d', hd', e⟩ := key t
  exact (Subtype.ext (e.trans ht) : d' = d) ▸ hd'

section Reduced

variable (hψ : ∀ x, ψ x ∈ Submodule.span k (Set.range fun p : H × L => μ p.1 * φ p.2))

include hψ in
/-- The generators of the second copy are combinations of generators of the first one. -/
theorem reesOp_gen_mem_span (x : L) : reesOp ψ (gen k x) ∈ Submodule.span k
    (Set.range fun p : H × L => C (μ p.1) * reesOp φ (gen k p.2)) := by
  rw [reesOp_gen]
  refine Submodule.span_induction (p := fun a _ => C a * X ∈ Submodule.span k
    (Set.range fun p : H × L => C (μ p.1) * reesOp φ (gen k p.2))) ?_ ?_ (fun a b _ _ ha hb => ?_)
    (fun c a _ ha => ?_) (hψ x)
  · rintro _ ⟨p, rfl⟩
    refine Submodule.subset_span ⟨p, ?_⟩
    change C (μ p.1) * reesOp φ (gen k p.2) = C (μ p.1 * φ p.2) * X
    rw [reesOp_gen, C_mul, mul_assoc]
  · rw [C_0, zero_mul]
    exact zero_mem _
  · rw [C_add, add_mul]
    exact add_mem ha hb
  · rw [← smul_C, smul_mul_assoc]
    exact Submodule.smul_mem _ c ha

include h hψ in
/-- The second copy of the graded enveloping algebra consists of combinations. -/
theorem reesOp_mem_combinationAlgebra (u : reesAlgebra k L) :
    reesOp ψ u ∈ combinationAlgebra h := by
  induction u using rees_induction with
  | one => rw [map_one]; exact one_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a ha => rw [map_smul]; exact Subalgebra.smul_mem _ ha c
  | hbar_mul a ha => rw [map_mul, reesOp_hbar, ← reesOp_hbar φ]; exact reesOp_mul_mem h _ ha
  | gen_mul x a ha =>
    rw [map_mul]
    refine mul_mem ?_ ha
    refine Submodule.span_le.2 ?_ (reesOp_gen_mem_span hψ x)
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1 ⊗ₜ gen k p.2, combination_tmul μ φ _ _⟩

/-- The second copy of the graded enveloping algebra. -/
def reduced : reesAlgebra k L →ₐ[k] combinationAlgebra h :=
  (reesOp ψ).codRestrict _ (reesOp_mem_combinationAlgebra h hψ)

/-- The generators of the second copy are combinations of generators of the first one. -/
theorem reduced_gen_mem_span (x : L) : reduced h hψ (gen k x) ∈
    Submodule.span k {d | ∃ f y, d = functions h f * residual h (gen k y)} := by
  have hx : reesOp ψ (gen k x) ∈ (Submodule.span k
      {d | ∃ f y, d = functions h f * residual h (gen k y)}).map
        (combinationAlgebra h).val.toLinearMap := by
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_ (reesOp_gen_mem_span hψ x)
    rintro _ ⟨p, rfl⟩
    exact ⟨_, ⟨p.1, p.2, rfl⟩, rfl⟩
  obtain ⟨d, hd, hdx⟩ := hx
  exact (Subtype.ext hdx : d = reduced h hψ (gen k x)) ▸ hd

/-- Both copies have the same element `ℏ`. -/
theorem reduced_hbar : reduced h hψ (hbar k L) = residual h (hbar k L) :=
  Subtype.ext ((reesOp_hbar ψ).trans (reesOp_hbar φ).symm)

/-- **The two copies commute.** -/
theorem commute_reduced_residual (hc : ∀ x y, Commute (ψ x) (φ y)) (a b : reesAlgebra k L) :
    Commute (reduced h hψ a) (residual h b) := by
  have hC : ∀ x y, Commute (C (ψ x)) (C (φ y)) := fun x y => (hc x y).map C
  refine Subtype.ext ?_
  exact (commute_reesOp ψ (fun x => (commute_reesOp φ (hC x) b).symm) a).symm

end Reduced

section Adjoint

variable (hc : ∀ x y, Commute (ψ x) (φ y)) (h' : ∀ x f, ψ x * μ f = μ f * ψ x + μ (δ' x f))

include hc h' in
/-- The commutator of the second copy of the Lie algebra and a combination. -/
theorem lie_combination (x : L) (f : H) (u : reesAlgebra k L) :
    C (ψ x) * combination μ φ (f ⊗ₜ u) - combination μ φ (f ⊗ₜ u) * C (ψ x) =
      combination μ φ (δ' x f ⊗ₜ u) := by
  have hu : C (ψ x) * reesOp φ u = reesOp φ u * C (ψ x) :=
    commute_reesOp φ (fun y => (hc x y).map C) u
  rw [combination_tmul, combination_tmul, mul_assoc, ← hu, ← mul_assoc, ← mul_assoc, ← C_mul, h',
    C_add, C_mul, add_mul, add_sub_cancel_left]

/-- The action of the second copy of the Lie algebra on the algebra of combinations. -/
def adjointAction : L →ₗ⁅k⁆ Module.End k (combinationAlgebra h) :=
  commutatorAction _ ψ fun x d hd => by
    obtain ⟨t, rfl⟩ := hd
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero, zero_mul, sub_zero]; exact zero_mem _
    | add s t hs ht => rw [map_add, mul_add, add_mul, add_sub_add_comm]; exact add_mem hs ht
    | tmul f u => exact ⟨δ' x f ⊗ₜ u, (lie_combination hc h' x f u).symm⟩

/-- The Lie algebra acts by derivations. -/
theorem adjointAction_mul (x : L) (c d : combinationAlgebra h) :
    adjointAction h hc h' x (c * d) =
      adjointAction h hc h' x c * d + c * adjointAction h hc h' x d :=
  commutatorAction_mul ..

/-- The Lie algebra acts on functions by the derivations of the second copy. -/
theorem adjointAction_functions (x : L) (f : H) :
    adjointAction h hc h' x (functions h f) = functions h (δ' x f) := by
  refine Subtype.ext ?_
  have e := lie_combination hc h' x f 1
  rwa [combination_tmul, combination_tmul, map_one, mul_one, mul_one] at e

/-- The Lie algebra kills the first copy of the enveloping algebra. -/
theorem adjointAction_residual (x : L) (u : reesAlgebra k L) :
    adjointAction h hc h' x (residual h u) = 0 :=
  Subtype.ext (sub_eq_zero.2 (commute_reesOp φ (fun y => (hc x y).map C) u))

variable (hψ : ∀ x, ψ x ∈ Submodule.span k (Set.range fun p : H × L => μ p.1 * φ p.2))

/-- The action of the Lie algebra on the second copy of the enveloping algebra. -/
theorem adjointAction_reduced_gen (x y : L) :
    adjointAction h hc h' x (reduced h hψ (gen k y)) = reduced h hψ (gen k ⁅x, y⁆) :=
  Subtype.ext (lie_reesOp_gen ψ x y)

/-- The commutator with the second copy of a generator is `ℏ` times the action. -/
theorem hbar_mul_adjointAction (x : L) (d : combinationAlgebra h) :
    reduced h hψ (hbar k L) * adjointAction h hc h' x d =
      reduced h hψ (gen k x) * d - d * reduced h hψ (gen k x) :=
  Subtype.ext (reesOp_hbar_mul_lie ψ x d)

/-- **Local finiteness** of the action, if the second copy of the Lie algebra acts locally finitely
on the functions. -/
theorem adjointAction_locallyFinite (hfin : ∀ f : H, ∃ W : Submodule k H, f ∈ W ∧
    Module.Finite k W ∧ ∀ x, ∀ g ∈ W, δ' x g ∈ W) (d : combinationAlgebra h) :
    ∃ V : Submodule k (combinationAlgebra h), d ∈ V ∧ Module.Finite k V ∧
      ∀ x, ∀ v ∈ V, adjointAction h hc h' x v ∈ V := by
  refine mem_of_functions_of_residual h
    (finiteVectors (fun x => adjointAction h hc h' x) (adjointAction_mul h hc h'))
    (fun f => ?_) (fun u => ?_) d
  · obtain ⟨W, hf, hW, hs⟩ := hfin f
    refine ⟨W.map (functions h).toLinearMap, ⟨f, hf, rfl⟩, inferInstance, ?_⟩
    rintro x _ ⟨g, hg, rfl⟩
    exact ⟨δ' x g, hs x g hg, (adjointAction_functions h hc h' x g).symm⟩
  · refine ⟨Submodule.span k {residual h u}, Submodule.subset_span rfl, inferInstance, ?_⟩
    intro x v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, adjointAction_residual, smul_zero]
    exact zero_mem _

end Adjoint

section ResidualAdjoint

include h in
/-- The commutators of combinations with the first copy of the Lie algebra are combinations. -/
theorem lie_mem_combinationAlgebra (x : L) {d : A[X]} (hd : d ∈ combinationAlgebra h) :
    C (φ x) * d - d * C (φ x) ∈ combinationAlgebra h := by
  let S : Subalgebra k (combinationAlgebra h) :=
    { carrier := {d | C (φ x) * (d : A[X]) - d * C (φ x) ∈ combinationAlgebra h}
      mul_mem' := fun {a b} ha hb => by
        change C (φ x) * ((a : A[X]) * b) - a * b * C (φ x) ∈ combinationAlgebra h
        rw [show C (φ x) * ((a : A[X]) * b) - a * b * C (φ x) =
          (C (φ x) * (a : A[X]) - a * C (φ x)) * b + a * (C (φ x) * (b : A[X]) - b * C (φ x)) by
            noncomm_ring]
        exact add_mem (mul_mem ha b.2) (mul_mem a.2 hb)
      add_mem' := fun {a b} ha hb => by
        change C (φ x) * ((a : A[X]) + b) - (a + b) * C (φ x) ∈ combinationAlgebra h
        rw [mul_add, add_mul, add_sub_add_comm]
        exact add_mem ha hb
      algebraMap_mem' := fun c => by
        change C (φ x) * algebraMap k A[X] c - algebraMap k A[X] c * C (φ x) ∈ combinationAlgebra h
        rw [Algebra.commutes, sub_self]
        exact zero_mem _ }
  refine mem_of_functions_of_residual h S (fun f => ?_)
    (map_rees_mem _ S ?_ fun y => ?_) ⟨d, hd⟩
  · change C (φ x) * C (μ f) - C (μ f) * C (φ x) ∈ combinationAlgebra h
    rw [← C_mul, ← C_mul, h, C_add, add_sub_cancel_left]
    exact (functions h (δ x f)).2
  · change C (φ x) * reesOp φ (hbar k L) - reesOp φ (hbar k L) * C (φ x) ∈ combinationAlgebra h
    rw [reesOp_hbar, X_mul, sub_self]
    exact zero_mem _
  · change C (φ x) * reesOp φ (gen k y) - reesOp φ (gen k y) * C (φ x) ∈ combinationAlgebra h
    rw [lie_reesOp_gen]
    exact (residual h (gen k ⁅x, y⁆)).2

/-- The action of the first copy of the Lie algebra on the algebra of combinations. -/
def residualAction : L →ₗ⁅k⁆ Module.End k (combinationAlgebra h) :=
  commutatorAction _ φ fun x _ hd => lie_mem_combinationAlgebra h x hd

/-- The first copy of the Lie algebra acts by derivations. -/
theorem residualAction_mul (x : L) (c d : combinationAlgebra h) :
    residualAction h x (c * d) = residualAction h x c * d + c * residualAction h x d :=
  commutatorAction_mul ..

/-- The first copy of the Lie algebra acts on functions by its derivations. -/
theorem residualAction_functions (x : L) (f : H) :
    residualAction h x (functions h f) = functions h (δ x f) := by
  refine Subtype.ext ?_
  change C (φ x) * C (μ f) - C (μ f) * C (φ x) = C (μ (δ x f))
  rw [← C_mul, ← C_mul, h, C_add, add_sub_cancel_left]

/-- The action of the Lie algebra on the first copy of the enveloping algebra. -/
theorem residualAction_residual_gen (x y : L) :
    residualAction h x (residual h (gen k y)) = residual h (gen k ⁅x, y⁆) :=
  Subtype.ext (lie_reesOp_gen φ x y)

/-- The first copy of the Lie algebra kills the element `ℏ`. -/
theorem residualAction_residual_hbar (x : L) : residualAction h x (residual h (hbar k L)) = 0 := by
  refine Subtype.ext ?_
  change C (φ x) * reesOp φ (hbar k L) - reesOp φ (hbar k L) * C (φ x) = 0
  rw [reesOp_hbar, X_mul, sub_self]

/-- The commutator with a generator is `ℏ` times the action. -/
theorem hbar_mul_residualAction (x : L) (d : combinationAlgebra h) :
    residual h (hbar k L) * residualAction h x d =
      residual h (gen k x) * d - d * residual h (gen k x) :=
  Subtype.ext (reesOp_hbar_mul_lie φ x d)

/-- The first copy of the Lie algebra kills the second copy of the enveloping algebra. -/
theorem residualAction_reduced
    (hψ : ∀ x, ψ x ∈ Submodule.span k (Set.range fun p : H × L => μ p.1 * φ p.2))
    (hc : ∀ x y, Commute (ψ x) (φ y)) (x : L) (u : reesAlgebra k L) :
    residualAction h x (reduced h hψ u) = 0 :=
  Subtype.ext (sub_eq_zero.2 (commute_reesOp ψ (fun y => ((hc y x).map C).symm) u))

/-- The actions of the two copies of the Lie algebra commute. -/
theorem residualAction_adjointAction (hc : ∀ x y, Commute (ψ x) (φ y))
    (h' : ∀ x f, ψ x * μ f = μ f * ψ x + μ (δ' x f)) (x y : L) (d : combinationAlgebra h) :
    residualAction h x (adjointAction h hc h' y d) =
      adjointAction h hc h' y (residualAction h x d) :=
  commutatorAction_comm _ φ _ ψ _ x y (hc y x).symm d

/-- **Local finiteness** of the action, if the first copy of the Lie algebra is finite-dimensional
and acts locally finitely on the functions. -/
theorem residualAction_locallyFinite [Module.Finite k L] (hfin : ∀ f : H, ∃ W : Submodule k H,
    f ∈ W ∧ Module.Finite k W ∧ ∀ x, ∀ g ∈ W, δ x g ∈ W) (d : combinationAlgebra h) :
    ∃ V : Submodule k (combinationAlgebra h), d ∈ V ∧ Module.Finite k V ∧
      ∀ x, ∀ v ∈ V, residualAction h x v ∈ V := by
  refine mem_of_functions_of_residual h
    (finiteVectors (fun x => residualAction h x) (residualAction_mul h))
    (fun f => ?_) (map_rees_mem _ _ ?_ fun y => ?_) d
  · obtain ⟨W, hf, hW, hs⟩ := hfin f
    refine ⟨W.map (functions h).toLinearMap, ⟨f, hf, rfl⟩, inferInstance, ?_⟩
    rintro x _ ⟨g, hg, rfl⟩
    exact ⟨δ x g, hs x g hg, (residualAction_functions h x g).symm⟩
  · refine ⟨Submodule.span k {residual h (hbar k L)}, Submodule.subset_span rfl, inferInstance, ?_⟩
    intro x v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [map_smul, residualAction_residual_hbar, smul_zero]
    exact zero_mem _
  · let T : L →ₗ[k] combinationAlgebra h := (residual h).toLinearMap ∘ₗ genLinear k L
    refine ⟨LinearMap.range T, ⟨y, rfl⟩, inferInstance, ?_⟩
    rintro x _ ⟨z, rfl⟩
    exact ⟨⁅x, z⁆, (residualAction_residual_gen h x z).symm⟩

end ResidualAdjoint

end ComplementaryLemmas.HbarOperators
