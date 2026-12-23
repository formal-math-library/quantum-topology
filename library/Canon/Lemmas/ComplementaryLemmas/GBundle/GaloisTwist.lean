import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Ring.Action.Basic

/-!
# Bundles twisted by a finite Galois cover

Let a finite group `Γ` act on a commutative ring `S` with ring of invariants `R`, and let `S` be
Galois over `R`: there are `aᵢ, bᵢ ∈ S` with `∑ᵢ aᵢ γ(bᵢ) = 1` for `γ = 1` and `0` otherwise. Over a
field `F ⊆ R` in which the order of `Γ` is invertible, a representation `V` of `Γ` has the twisted
bundle `E(V) = (S ⊗ V)^Γ`, a finite projective `R`-module. This is an exact tensor functor.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.GaloisTwist

variable {F : Type*} [Field F] {Γ : Type*} [Group Γ] {R S : Type*} [CommRing R] [CommRing S]
  [Algebra F R] [Algebra F S] [Algebra R S] [IsScalarTower F R S] [MulSemiringAction Γ S]
  [SMulCommClass Γ R S]
  {V : Type*} [AddCommGroup V] [Module F V]

variable (R S) in
/-- The action of `γ ∈ Γ` on `S ⊗ V`, on both factors. -/
def act (ρ : Representation F Γ V) (γ : Γ) : S ⊗[F] V →ₗ[R] S ⊗[F] V :=
  AlgebraTensorModule.map (DistribSMul.toLinearMap R S γ) (ρ γ)

@[simp]
theorem act_tmul (ρ : Representation F Γ V) (γ : Γ) (s : S) (v : V) :
    act R S ρ γ (s ⊗ₜ v) = (γ • s) ⊗ₜ ρ γ v := rfl

theorem act_mul_apply (ρ : Representation F Γ V) (γ δ : Γ) (x : S ⊗[F] V) :
    act R S ρ (γ * δ) x = act R S ρ γ (act R S ρ δ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v => simp only [act_tmul, mul_smul, map_mul, Module.End.mul_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The action is semilinear over `S`. -/
theorem act_smul (ρ : Representation F Γ V) (γ : Γ) (s : S) (x : S ⊗[F] V) :
    act R S ρ γ (s • x) = (γ • s) • act R S ρ γ x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul t v => simp only [smul_tmul', smul_eq_mul, act_tmul, smul_mul']
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

variable (R S) in
/-- The twisted bundle `E(V) = (S ⊗ V)^Γ`. -/
def twist (ρ : Representation F Γ V) : Submodule R (S ⊗[F] V) where
  carrier := {x | ∀ γ, act R S ρ γ x = x}
  add_mem' hx hy γ := by rw [map_add, hx γ, hy γ]
  zero_mem' γ := map_zero _
  smul_mem' r x hx γ := by rw [map_smul, hx γ]

@[simp]
theorem mem_twist (ρ : Representation F Γ V) (x : S ⊗[F] V) :
    x ∈ twist R S ρ ↔ ∀ γ, act R S ρ γ x = x := Iff.rfl

section Average

variable [Fintype Γ]

variable (R) in
/-- The sum over `Γ` of the translates of an element of `S ⊗ V`, an element of `E(V)`. -/
def total (ρ : Representation F Γ V) : S ⊗[F] V →ₗ[R] twist R S ρ :=
  (∑ γ, act R S ρ γ).codRestrict _ fun x γ => by
    simp only [LinearMap.sum_apply, map_sum, ← act_mul_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun δ => rfl

theorem coe_total (ρ : Representation F Γ V) (x : S ⊗[F] V) :
    (total R ρ x : S ⊗[F] V) = ∑ γ, act R S ρ γ x :=
  LinearMap.sum_apply _ _ _

variable (R) in
/-- The mean over `Γ` of the translates of an element of `S ⊗ V`: the projection onto `E(V)`. -/
def mean (ρ : Representation F Γ V) : S ⊗[F] V →ₗ[R] twist R S ρ :=
  algebraMap F R (Fintype.card Γ : F)⁻¹ • total R ρ

theorem coe_mean (ρ : Representation F Γ V) (x : S ⊗[F] V) :
    (mean R ρ x : S ⊗[F] V) = (Fintype.card Γ : F)⁻¹ • ∑ γ, act R S ρ γ x := by
  rw [mean, LinearMap.smul_apply, Submodule.coe_smul, coe_total, algebraMap_smul]

variable [NeZero (Fintype.card Γ : F)]

theorem mean_of_mem (ρ : Representation F Γ V) (x : twist R S ρ) : mean R ρ x.1 = x := by
  refine Subtype.ext ?_
  rw [coe_mean, Finset.sum_congr rfl fun γ _ => x.2 γ, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul F, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

end Average

variable (Γ) in
/-- Two families `aᵢ, bᵢ` in a ring with an action of `Γ` are dual if `∑ᵢ aᵢ γ(bᵢ)` is `1` for
`γ = 1` and `0` for every other `γ`. -/
structure IsDual {n : ℕ} (a b : Fin n → S) : Prop where
  one : ∑ i, a i * b i = 1
  ne_one (γ : Γ) : γ ≠ 1 → ∑ i, a i * γ • b i = 0

omit [SMulCommClass Γ R S] in
theorem IsDual.symm {n : ℕ} {a b : Fin n → S} (h : IsDual Γ a b) : IsDual Γ b a where
  one := by simpa only [mul_comm] using h.one
  ne_one γ hγ := by
    have h0 := congrArg (γ • ·) (h.ne_one γ⁻¹ (inv_ne_one.2 hγ))
    simpa only [Finset.smul_sum, smul_mul', smul_inv_smul, smul_zero, mul_comm] using h0

omit [SMulCommClass Γ R S] in
theorem IsDual.sum_smul_mul_smul [DecidableEq Γ] {n : ℕ} {a b : Fin n → S} (h : IsDual Γ a b)
    (γ δ : Γ) : ∑ i, γ • a i * δ • b i = if γ = δ then 1 else 0 := by
  have h' : ∑ i, γ • a i * δ • b i = γ • ∑ i, a i * (γ⁻¹ * δ) • b i := by
    simp only [Finset.smul_sum, smul_mul', mul_smul, smul_inv_smul]
  rw [h']
  split_ifs with hγ
  · subst hγ
    simp only [inv_mul_cancel, one_smul, h.one, smul_one]
  · rw [h.ne_one _ fun h0 => hγ (inv_mul_eq_one.1 h0), smul_zero]

variable (Γ R S) in
/-- `S` is a Galois cover of `R` with group `Γ`: `R` is the ring of invariants, and there are
dual families in `S`. -/
structure IsGaloisCover : Prop where
  injective : Function.Injective (algebraMap R S)
  exists_eq (s : S) : (∀ γ : Γ, γ • s = s) → ∃ r, algebraMap R S r = s
  exists_dual : ∃ (n : ℕ) (a b : Fin n → S), IsDual Γ a b

namespace IsGaloisCover

variable [Fintype Γ] (hS : IsGaloisCover Γ R S)

include hS in
omit [SMulCommClass Γ R S] in
theorem exists_orbitSum (s : S) : ∃ r, algebraMap R S r = ∑ γ : Γ, γ • s :=
  hS.exists_eq _ fun γ => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft γ) _ _ fun δ => (mul_smul _ _ _).symm

/-- The trace `S → R` of a Galois cover. -/
def orbitSum : S →ₗ[R] R where
  toFun s := (hS.exists_orbitSum s).choose
  map_add' s t := hS.injective <| by
    rw [map_add, (hS.exists_orbitSum _).choose_spec, (hS.exists_orbitSum _).choose_spec,
      (hS.exists_orbitSum _).choose_spec, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun γ _ => smul_add _ _ _
  map_smul' r s := hS.injective <| by
    rw [smul_eq_mul, map_mul, (hS.exists_orbitSum _).choose_spec,
      (hS.exists_orbitSum _).choose_spec, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun γ _ => by rw [smul_comm, Algebra.smul_def]

theorem algebraMap_orbitSum (s : S) : algebraMap R S (hS.orbitSum s) = ∑ γ : Γ, γ • s :=
  (hS.exists_orbitSum s).choose_spec

/-- An element is the sum of the `aᵢ` with the traces of its products with the `bᵢ`. -/
theorem sum_orbitSum_smul {n : ℕ} {a b : Fin n → S} (h : IsDual Γ a b) (s : S) :
    ∑ i, hS.orbitSum (b i * s) • a i = s := by
  classical
  have key : ∀ γ : Γ, ∑ i, (γ • (b i * s)) * a i = if γ = 1 then s else 0 := fun γ => by
    have h' : ∑ i, (γ • (b i * s)) * a i = γ • s * ∑ i, a i * γ • b i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_mul']; ring
    split_ifs with hγ
    · subst hγ
      simpa only [one_smul, h.one, mul_one] using h'
    · rw [h', h.ne_one γ hγ, mul_zero]
  simp only [Algebra.smul_def, algebraMap_orbitSum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun γ _ => key γ,
    Finset.sum_ite_eq' Finset.univ (1 : Γ) fun _ => s, if_pos (Finset.mem_univ _)]

include hS in
/-- A Galois cover is given by a finite projective module. -/
theorem finite_projective : Module.Finite R S ∧ Module.Projective R S := by
  obtain ⟨n, a, b, hab⟩ := hS.exists_dual
  let i : S →ₗ[R] (Fin n → R) := LinearMap.pi fun j => hS.orbitSum ∘ₗ LinearMap.mulLeft R (b j)
  let q : (Fin n → R) →ₗ[R] S := Fintype.linearCombination R a
  have h : q ∘ₗ i = LinearMap.id := LinearMap.ext fun s => hS.sum_orbitSum_smul hab s
  exact ⟨Module.Finite.of_surjective q fun s => ⟨i s, LinearMap.congr_fun h s⟩,
    Module.Projective.of_split i q h⟩

include hS in
/-- The twisted bundle of a finite-dimensional representation is finite projective. -/
theorem finite_projective_twist [NeZero (Fintype.card Γ : F)] [FiniteDimensional F V]
    (ρ : Representation F Γ V) :
    Module.Finite R (twist R S ρ) ∧ Module.Projective R (twist R S ρ) := by
  obtain ⟨_, _⟩ := hS.finite_projective
  have : Module.Finite R (S ⊗[F] V) := Module.Finite.trans S _
  exact ⟨Module.Finite.of_surjective (mean R ρ) fun x => ⟨x.1, mean_of_mem ρ x⟩,
    Module.Projective.of_split (twist R S ρ).subtype (mean R ρ)
      (LinearMap.ext fun x => mean_of_mem ρ x)⟩

end IsGaloisCover

section Map

variable {U W : Type*} [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]

theorem act_lTensor {ρ : Representation F Γ V} {ρ' : Representation F Γ W} (f : V →ₗ[F] W)
    (hf : ∀ γ v, f (ρ γ v) = ρ' γ (f v)) (γ : Γ) (x : S ⊗[F] V) :
    act R S ρ' γ (f.lTensor S x) = f.lTensor S (act R S ρ γ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v => simp only [LinearMap.lTensor_tmul, act_tmul, hf]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (R S) in
/-- The map `E(V) → E(W)` of an equivariant map `V → W`. -/
def twistMap {ρ : Representation F Γ V} {ρ' : Representation F Γ W} (f : V →ₗ[F] W)
    (hf : ∀ γ v, f (ρ γ v) = ρ' γ (f v)) : twist R S ρ →ₗ[R] twist R S ρ' :=
  (AlgebraTensorModule.lTensor R S f).restrict fun x hx γ => by
    rw [AlgebraTensorModule.coe_lTensor, act_lTensor f hf, hx γ]

@[simp]
theorem coe_twistMap {ρ : Representation F Γ V} {ρ' : Representation F Γ W} (f : V →ₗ[F] W)
    (hf : ∀ γ v, f (ρ γ v) = ρ' γ (f v)) (x : twist R S ρ) :
    (twistMap R S f hf x : S ⊗[F] W) = f.lTensor S x.1 := rfl

theorem mean_lTensor [Fintype Γ] {ρ : Representation F Γ V} {ρ' : Representation F Γ W}
    (f : V →ₗ[F] W) (hf : ∀ γ v, f (ρ γ v) = ρ' γ (f v)) (x : S ⊗[F] V) :
    mean R ρ' (f.lTensor S x) = twistMap R S f hf (mean R ρ x) := by
  refine Subtype.ext ?_
  rw [coe_mean, coe_twistMap, coe_mean, map_smul, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun γ _ => act_lTensor f hf γ x)

/-- The functor `V ↦ E(V)` is exact. -/
theorem twistMap_exact [Fintype Γ] [NeZero (Fintype.card Γ : F)] {ρ₁ : Representation F Γ U}
    {ρ₂ : Representation F Γ V} {ρ₃ : Representation F Γ W} (f : U →ₗ[F] V) (g : V →ₗ[F] W)
    (hf : ∀ γ v, f (ρ₁ γ v) = ρ₂ γ (f v)) (hg : ∀ γ v, g (ρ₂ γ v) = ρ₃ γ (g v))
    (hi : Function.Injective f) (he : Function.Exact f g) (hs : Function.Surjective g) :
    Function.Injective (twistMap R S f hf) ∧
      Function.Exact (twistMap R S f hf) (twistMap R S g hg) ∧
        Function.Surjective (twistMap R S g hg) := by
  refine ⟨fun x y h => Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap f hi
    (congrArg Subtype.val h)), fun x => ⟨fun h => ?_, ?_⟩, fun y => ?_⟩
  · obtain ⟨z, hz⟩ := (lTensor_exact S he hs x.1).1 (congrArg Subtype.val h)
    exact ⟨mean R ρ₁ z, by rw [← mean_lTensor, hz, mean_of_mem]⟩
  · rintro ⟨z, rfl⟩
    exact Subtype.ext ((lTensor_exact S he hs _).2 ⟨z.1, rfl⟩)
  · obtain ⟨x, hx⟩ := LinearMap.lTensor_surjective S hs y.1
    exact ⟨mean R ρ₂ x, by rw [← mean_lTensor, hx, mean_of_mem]⟩

end Map

section Tensor

variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The product of `x ∈ S ⊗ V` and `y ∈ S ⊗ W` in `S ⊗ (V ⊗ W)`. -/
def prod : S ⊗[F] V →ₗ[S] S ⊗[F] W →ₗ[S] S ⊗[F] (V ⊗[F] W) :=
  (TensorProduct.mk S (S ⊗[F] V) (S ⊗[F] W)).compr₂
    (AlgebraTensorModule.distribBaseChange F S V W).symm.toLinearMap

@[simp]
theorem prod_tmul (s t : S) (v : V) (w : W) :
    prod (s ⊗ₜ[F] v) (t ⊗ₜ[F] w) = (s * t) ⊗ₜ[F] (v ⊗ₜ[F] w) :=
  AlgebraTensorModule.distribBaseChange_symm_tmul _ _ _ _ _ _

theorem act_prod {ρ : Representation F Γ V} {ρ' : Representation F Γ W}
    {τ : Representation F Γ (V ⊗[F] W)} (hτ : ∀ γ v w, τ γ (v ⊗ₜ w) = ρ γ v ⊗ₜ ρ' γ w) (γ : Γ)
    (x : S ⊗[F] V) (y : S ⊗[F] W) :
    act R S τ γ (prod x y) = prod (act R S ρ γ x) (act R S ρ' γ y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t w => simp only [prod_tmul, act_tmul, smul_mul', hτ]

variable (R S) in
/-- The map `E(V) ⊗ E(W) → E(V ⊗ W)`. -/
def twistTensorHom {ρ : Representation F Γ V} {ρ' : Representation F Γ W}
    {τ : Representation F Γ (V ⊗[F] W)} (hτ : ∀ γ v w, τ γ (v ⊗ₜ w) = ρ γ v ⊗ₜ ρ' γ w) :
    twist R S ρ ⊗[R] twist R S ρ' →ₗ[R] twist R S τ :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y => ⟨prod x.1 y.1, fun γ => by rw [act_prod hτ, x.2 γ, y.2 γ]⟩)
    (fun x x' y => Subtype.ext <| by simp only [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun r x y => Subtype.ext <| by
      simp only [Submodule.coe_smul, LinearMap.map_smul_of_tower, LinearMap.smul_apply])
    (fun x y y' => Subtype.ext <| by simp only [Submodule.coe_add, map_add])
    (fun r x y => Subtype.ext <| by
      simp only [Submodule.coe_smul, LinearMap.map_smul_of_tower])

@[simp]
theorem coe_twistTensorHom_tmul {ρ : Representation F Γ V} {ρ' : Representation F Γ W}
    {τ : Representation F Γ (V ⊗[F] W)} (hτ : ∀ γ v w, τ γ (v ⊗ₜ w) = ρ γ v ⊗ₜ ρ' γ w)
    (x : twist R S ρ) (y : twist R S ρ') :
    (twistTensorHom R S hτ (x ⊗ₜ y) : S ⊗[F] (V ⊗[F] W)) = prod x.1 y.1 := rfl

section Laws

variable {V' W' : Type*} [AddCommGroup V'] [Module F V'] [AddCommGroup W'] [Module F W']

theorem lTensor_map_prod (f : V →ₗ[F] V') (g : W →ₗ[F] W') (x : S ⊗[F] V) (y : S ⊗[F] W) :
    (TensorProduct.map f g).lTensor S (prod x y) = prod (f.lTensor S x) (g.lTensor S y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t w => simp only [prod_tmul, LinearMap.lTensor_tmul, map_tmul]

theorem lTensor_comm_prod (x : S ⊗[F] V) (y : S ⊗[F] W) :
    (TensorProduct.comm F V W).toLinearMap.lTensor S (prod x y) = prod y x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul t w =>
      simp only [prod_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, comm_tmul, mul_comm]

theorem lTensor_lid_prod (s : S) (x : S ⊗[F] V) :
    (TensorProduct.lid F V).toLinearMap.lTensor S (prod (s ⊗ₜ[F] (1 : F)) x) = s • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | add x x' hx hx' => simp only [map_add, smul_add, hx, hx']
  | tmul t v =>
    simp only [prod_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, lid_tmul, one_smul,
      smul_tmul', smul_eq_mul]

theorem lTensor_assoc_prod (x : S ⊗[F] V) (y : S ⊗[F] W) (z : S ⊗[F] V') :
    (TensorProduct.assoc F V W V').toLinearMap.lTensor S (prod (prod x y) z) =
      prod x (prod y z) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul t w =>
      induction z using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul u v' =>
        simp only [prod_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe, assoc_tmul, mul_assoc]

end Laws

variable [Fintype Γ]

variable (R) in
/-- The map `S ⊗ (V ⊗ W) → E(V) ⊗ E(W)` with value `∑ᵢ mean (aᵢ s ⊗ v) ⊗ total (bᵢ ⊗ w)` at
`s ⊗ v ⊗ w`. -/
def tensorInv (ρ : Representation F Γ V) (ρ' : Representation F Γ W) {n : ℕ} (a b : Fin n → S) :
    S ⊗[F] (V ⊗[F] W) →ₗ[R] twist R S ρ ⊗[R] twist R S ρ' :=
  ∑ i, mapOfCompatibleSMul R F R (twist R S ρ) (twist R S ρ') ∘ₗ
    AlgebraTensorModule.map
      (mean R ρ ∘ₗ (LinearMap.lsmul S (S ⊗[F] V) (a i)).restrictScalars R)
      ((total R ρ').restrictScalars F ∘ₗ TensorProduct.mk F S W (b i)) ∘ₗ
    (AlgebraTensorModule.assoc F F R S V W).symm.toLinearMap

theorem tensorInv_tmul (ρ : Representation F Γ V) (ρ' : Representation F Γ W) {n : ℕ}
    (a b : Fin n → S) (s : S) (v : V) (w : W) :
    tensorInv R ρ ρ' a b (s ⊗ₜ (v ⊗ₜ w)) =
      ∑ i, mean R ρ ((a i * s) ⊗ₜ v) ⊗ₜ[R] total R ρ' (b i ⊗ₜ w) :=
  LinearMap.sum_apply _ _ _

theorem tensorInv_prod_tmul (ρ : Representation F Γ V) (ρ' : Representation F Γ W) {n : ℕ}
    (a b : Fin n → S) (x : S ⊗[F] V) (t : S) (w : W) :
    tensorInv R ρ ρ' a b (prod x (t ⊗ₜ w)) =
      ∑ i, mean R ρ ((a i * t) • x) ⊗ₜ[R] total R ρ' (b i ⊗ₜ w) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, smul_zero, zero_tmul, Finset.sum_const_zero]
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, smul_add, add_tmul, Finset.sum_add_distrib, hx, hx']
  | tmul s v =>
    simp only [prod_tmul, tensorInv_tmul, smul_tmul', smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, mul_comm s t]

theorem mean_smul (hS : IsGaloisCover Γ R S) {ρ : Representation F Γ V} (x : twist R S ρ) (s : S) :
    mean R ρ (s • x.1) = algebraMap F R (Fintype.card Γ : F)⁻¹ • hS.orbitSum s • x := by
  refine Subtype.ext ?_
  rw [coe_mean, Submodule.coe_smul, Submodule.coe_smul, algebraMap_smul,
    ← algebraMap_smul S (hS.orbitSum s) x.1, hS.algebraMap_orbitSum, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl fun γ _ => by rw [act_smul, x.2 γ])

theorem tensorInv_prod (hS : IsGaloisCover Γ R S) {ρ : Representation F Γ V}
    {ρ' : Representation F Γ W} {n : ℕ} {a b : Fin n → S} (hab : IsDual Γ a b) (x : twist R S ρ)
    (y : S ⊗[F] W) : tensorInv R ρ ρ' a b (prod x.1 y) = x ⊗ₜ mean R ρ' y := by
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero, tmul_zero]
  | add y y' hy hy' => simp only [map_add, tmul_add, hy, hy']
  | tmul t w =>
    rw [tensorInv_prod_tmul]
    simp only [mean_smul hS, smul_tmul, ← tmul_sum]
    refine congrArg (x ⊗ₜ[R] ·) ?_
    have h : t ⊗ₜ[F] w = ∑ i, hS.orbitSum (a i * t) • (b i ⊗ₜ[F] w) := by
      simp only [smul_tmul', ← sum_tmul]
      rw [hS.sum_orbitSum_smul hab.symm]
    rw [h, map_sum, mean]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, LinearMap.smul_apply, smul_comm]

theorem twistTensorHom_tensorInv {ρ : Representation F Γ V} {ρ' : Representation F Γ W}
    {τ : Representation F Γ (V ⊗[F] W)} (hτ : ∀ γ v w, τ γ (v ⊗ₜ w) = ρ γ v ⊗ₜ ρ' γ w) {n : ℕ}
    {a b : Fin n → S} (hab : IsDual Γ a b) (z : S ⊗[F] (V ⊗[F] W)) :
    twistTensorHom R S hτ (tensorInv R ρ ρ' a b z) = mean R τ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul s m =>
    induction m using TensorProduct.induction_on with
    | zero => simp only [tmul_zero, map_zero]
    | add m m' hm hm' => simp only [tmul_add, map_add, hm, hm']
    | tmul v w =>
      classical
      refine Subtype.ext ?_
      rw [tensorInv_tmul, map_sum, AddSubmonoidClass.coe_finsetSum, coe_mean]
      simp only [coe_twistTensorHom_tmul, coe_mean, coe_total, LinearMap.map_smul_of_tower,
        LinearMap.smul_apply, ← Finset.smul_sum, map_sum, LinearMap.sum_apply, act_tmul, prod_tmul,
        smul_mul', hτ]
      refine congrArg _ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [Finset.sum_comm]
      have key (δ : Γ) : ∑ i, δ • a i * δ • s * γ • b i = if δ = γ then γ • s else 0 := by
        rw [Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _, ← Finset.sum_mul,
          hab.sum_smul_mul_smul]
        split_ifs with h
        · rw [one_mul, h]
        · rw [zero_mul]
      simp only [← sum_tmul, key, ite_tmul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

variable [NeZero (Fintype.card Γ : F)]

/-- The twisted bundle of a tensor product is the tensor product of the twisted bundles. -/
def twistTensor (hS : IsGaloisCover Γ R S) {ρ : Representation F Γ V}
    {ρ' : Representation F Γ W} {τ : Representation F Γ (V ⊗[F] W)}
    (hτ : ∀ γ v w, τ γ (v ⊗ₜ w) = ρ γ v ⊗ₜ ρ' γ w) :
    twist R S ρ ⊗[R] twist R S ρ' ≃ₗ[R] twist R S τ :=
  LinearEquiv.ofBijective (twistTensorHom R S hτ) <| by
    obtain ⟨n, a, b, hab⟩ := hS.exists_dual
    refine ⟨Function.LeftInverse.injective (g := fun z => tensorInv R ρ ρ' a b z.1) fun x => ?_,
      fun z => ⟨tensorInv R ρ ρ' a b z.1, by rw [twistTensorHom_tensorInv hτ hab, mean_of_mem]⟩⟩
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.coe_zero]
    | add x y hx hy => simp only [map_add, Submodule.coe_add, hx, hy]
    | tmul x y => exact (tensorInv_prod hS hab x y.1).trans (congrArg _ (mean_of_mem ρ' y))

@[simp]
theorem coe_twistTensor_tmul (hS : IsGaloisCover Γ R S) {ρ : Representation F Γ V}
    {ρ' : Representation F Γ W} {τ : Representation F Γ (V ⊗[F] W)}
    (hτ : ∀ γ v w, τ γ (v ⊗ₜ w) = ρ γ v ⊗ₜ ρ' γ w) (x : twist R S ρ) (y : twist R S ρ') :
    (twistTensor hS hτ (x ⊗ₜ y) : S ⊗[F] (V ⊗[F] W)) = prod x.1 y.1 := rfl

end Tensor

/-- The twisted bundle of a trivial line is the structure sheaf. -/
def twistUnit (hS : IsGaloisCover Γ R S) {ρ : Representation F Γ F} (hρ : ∀ γ, ρ γ = 1) :
    R ≃ₗ[R] twist R S ρ :=
  LinearEquiv.ofBijective
    (((AlgebraTensorModule.rid F R S).symm.toLinearMap ∘ₗ Algebra.linearMap R S).codRestrict
      (twist R S ρ) fun r γ => by
        change act R S ρ γ (algebraMap R S r ⊗ₜ (1 : F)) = algebraMap R S r ⊗ₜ (1 : F)
        rw [act_tmul, hρ, smul_algebraMap, Module.End.one_apply])
    ⟨fun r r' h => hS.injective ((AlgebraTensorModule.rid F R S).symm.injective
      (congrArg Subtype.val h)), fun x => by
      obtain ⟨s, hs⟩ := (AlgebraTensorModule.rid F R S).symm.surjective x.1
      obtain ⟨r, rfl⟩ := hS.exists_eq s fun γ =>
          (AlgebraTensorModule.rid F R S).symm.injective <| by
        have h := x.2 γ
        rw [← hs] at h
        change act R S ρ γ (s ⊗ₜ (1 : F)) = s ⊗ₜ (1 : F) at h
        rwa [act_tmul, hρ] at h
      exact ⟨r, Subtype.ext hs⟩⟩

@[simp]
theorem coe_twistUnit (hS : IsGaloisCover Γ R S) {ρ : Representation F Γ F}
    (hρ : ∀ γ, ρ γ = 1) (r : R) :
    (twistUnit hS hρ r : S ⊗[F] F) = algebraMap R S r ⊗ₜ (1 : F) := rfl

section Frobenius

variable {σR : R ≃+* R} (σS : S ≃ₐ[F] S)

/-- `σ ⊗ 1` on `S ⊗ V`. -/
def frob (V : Type*) [AddCommGroup V] [Module F V] : S ⊗[F] V ≃ₗ[F] S ⊗[F] V :=
  TensorProduct.congr σS.toLinearEquiv (.refl F V)

@[simp]
theorem frob_tmul (s : S) (v : V) : frob σS V (s ⊗ₜ v) = σS s ⊗ₜ v := rfl

theorem act_frob (hσ : ∀ (γ : Γ) s, σS (γ • s) = γ • σS s) (ρ : Representation F Γ V) (γ : Γ)
    (x : S ⊗[F] V) : act R S ρ γ (frob σS V x) = frob σS V (act R S ρ γ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v => simp only [frob_tmul, act_tmul, hσ]
  | add x y hx hy => simp only [map_add, hx, hy]

variable (R) in
/-- The Frobenius of the twisted bundle. -/
def twistFrob (hσ : ∀ (γ : Γ) s, σS (γ • s) = γ • σS s) (ρ : Representation F Γ V) :
    twist R S ρ ≃+ twist R S ρ where
  toFun x := ⟨frob σS V x.1, fun γ => by rw [act_frob σS hσ, x.2 γ]⟩
  invFun x := ⟨(frob σS V).symm x.1, fun γ => (frob σS V).injective <| by
    rw [← act_frob σS hσ, LinearEquiv.apply_symm_apply, x.2 γ]⟩
  left_inv x := Subtype.ext ((frob σS V).symm_apply_apply x.1)
  right_inv x := Subtype.ext ((frob σS V).apply_symm_apply x.1)
  map_add' x y := Subtype.ext (map_add (frob σS V) x.1 y.1)

@[simp]
theorem coe_twistFrob (hσ : ∀ (γ : Γ) s, σS (γ • s) = γ • σS s) (ρ : Representation F Γ V)
    (x : twist R S ρ) : (twistFrob R σS hσ ρ x : S ⊗[F] V) = frob σS V x.1 := rfl

theorem frob_smul (s : S) (x : S ⊗[F] V) : frob σS V (s • x) = σS s • frob σS V x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul t v => simp only [smul_tmul', smul_eq_mul, frob_tmul, map_mul]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

theorem twistFrob_smul (hσ : ∀ (γ : Γ) s, σS (γ • s) = γ • σS s)
    (hR : ∀ r, σS (algebraMap R S r) = algebraMap R S (σR r)) (ρ : Representation F Γ V) (r : R)
    (x : twist R S ρ) : twistFrob R σS hσ ρ (r • x) = σR r • twistFrob R σS hσ ρ x := by
  refine Subtype.ext ?_
  rw [coe_twistFrob, Submodule.coe_smul, Submodule.coe_smul, ← algebraMap_smul S r x.1, frob_smul,
    hR, algebraMap_smul, coe_twistFrob]

theorem frob_prod {W : Type*} [AddCommGroup W] [Module F W] (x : S ⊗[F] V) (y : S ⊗[F] W) :
    frob σS (V ⊗[F] W) (prod x y) = prod (frob σS V x) (frob σS W y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul s v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul t w => simp only [prod_tmul, frob_tmul, map_mul]

theorem frob_lTensor {W : Type*} [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (x : S ⊗[F] V) :
    frob σS W (f.lTensor S x) = f.lTensor S (frob σS V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul s v => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end Frobenius

end ComplementaryLemmas.GaloisTwist
