import Canon.GradedModule.Restriction
import Canon.GradedModule.Shift
import Canon.Lemmas.GradedModule.Examples
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Tests for restriction and induction of graded modules

Let `φ : A → B` be a homomorphism of graded rings that preserves degrees, and `e = φ 1`.

* Restriction: the restriction of `N` is the set of the elements `e • x` of `N`, with `a`
  acting as `φ a` and the degrees of `N`; when `φ 1 = 1` it is all of `N`, the restriction of
  scalars of Mathlib; restriction commutes with the grading shifts, and along the identity it
  is the identity functor.
* Induction: in the induced module `b φ(a) ⊗ m = b ⊗ a m`, the ring `B` acts on the left
  factor, the class of `b ⊗ m` has degree `deg b + deg m`, and the classes generate;
  induction is left adjoint to restriction, the morphisms `B e ⊗_A M → N` being the maps
  `b ⊗ m ↦ b • g m` for the morphisms `g : M → e N`; induction commutes with the grading
  shifts, along the identity it is the identity functor, and for commutative rings and the
  structure map of an algebra it is the base change `B ⊗_A M` of Mathlib.
* Finite dimension: the regular module is finite-dimensional exactly when the algebra is, a
  vector space placed in one degree exactly when it has finite dimension, a finite-dimensional
  module is finitely generated over the ring and has finitely many non-zero components when
  the scalars have degree `0`, and restriction preserves finite dimension.
* Examples for `K → K × K`, `x ↦ (x, 0)`, which does not preserve `1`: the restriction of the
  regular module of `K × K` is the regular module of `K`, and contains `(1, 0)` but not
  `(0, 1)`; on the module induced from the regular module of `K`, `(0, 1)` acts as zero and
  the class of `(1, 0) ⊗ 1` is not zero.
* Properties of restriction: it contains every `e • y`, is exact and transitive, and takes
  finitely generated projective modules to such modules as soon as it does so for the regular
  module; along `ℤ → ℤ/2` it does not.
* An example with an idempotent that is not central, `K → M₂(K)`, `x ↦ x E₀₀`: the restriction
  of the regular module is the first row, which is not stable under the matrices.
* Examples with a non-trivial grading, for the polynomial ring `K[x]` with `x` in degree `2`:
  in the module induced from `K` along `K → K[x]` the class of `x ^ n ⊗ 1` has degree `2 n`
  and is not zero, and constants move across the tensor sign; restricted along the constant
  term `K[x] → K`, the module `K` is the module on which `x` acts as zero; restricted along the
  identity of `K[x]`, with `x` in degree `1`, the regular module has `x · 1 = x`.
-/

namespace GradedModuleCatB.Restriction.Sanity

universe u v w w'

open CategoryTheory GradedModule TensorProduct

section General

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)

/-- The inclusion of the restriction of `N` into `N`. -/
def incl (N : GradedModuleCatB ℬ) : (restrict φ hφ).obj N →+ N :=
  (restrictCarrier φ N).subtype

/-- The restriction of `N` is a subgroup of `N`. -/
theorem incl_injective (N : GradedModuleCatB ℬ) : Function.Injective (incl φ hφ N) :=
  Subtype.val_injective

/-- The restriction of `N` consists of the elements of `N` fixed by `e = φ 1`. -/
theorem range_incl (N : GradedModuleCatB ℬ) :
    Set.range (incl φ hφ N) = {x : N | φ 1 • x = x} :=
  Set.ext fun x => ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

/-- The restriction of `N` is the set of the elements `φ 1 • x`. -/
theorem range_incl_eq_range_smul (N : GradedModuleCatB ℬ) :
    Set.range (incl φ hφ N) = Set.range fun x : N => φ 1 • x := by
  rw [range_incl]
  refine Set.ext fun x => ⟨fun hx => ⟨x, hx⟩, ?_⟩
  rintro ⟨y, rfl⟩
  show φ 1 • φ 1 • y = φ 1 • y
  rw [← mul_smul, ← map_mul, one_mul]

/-- In the restriction of `N`, the element `a` acts as `φ a` acts in `N`. -/
theorem incl_smul (N : GradedModuleCatB ℬ) (a : A) (x : (restrict φ hφ).obj N) :
    incl φ hφ N (a • x) = φ a • incl φ hφ N x :=
  rfl

/-- An element of the restriction of `N` has degree `n` exactly when it has degree `n` in
`N`. -/
theorem mem_deg_restrict_iff (N : GradedModuleCatB ℬ) (n : ℤ) (x : (restrict φ hφ).obj N) :
    x ∈ ((restrict φ hφ).obj N).deg n ↔ (restrictCarrier φ N).subtype x ∈ N.deg n :=
  Iff.rfl

/-- The restriction of a morphism is the morphism on the elements fixed by `φ 1`. -/
theorem incl_map {N N' : GradedModuleCatB ℬ} (f : N ⟶ N') (x : (restrict φ hφ).obj N) :
    incl φ hφ N' (((restrict φ hφ).map f).1 x) = f.1 (incl φ hφ N x) :=
  rfl

/-- When `φ` preserves `1`, the restriction of `N` is all of `N`. -/
theorem incl_surjective_of_map_one (h1 : φ 1 = 1) (N : GradedModuleCatB ℬ) :
    Function.Surjective (incl φ hφ N) :=
  fun x => ⟨⟨x, by show φ 1 • x = x; rw [h1, one_smul]⟩, rfl⟩

/-- The restriction of `N` contains `φ 1 • y` for every element `y` of `N`. -/
theorem exists_restrict_coe_eq_smul (N : GradedModuleCatB ℬ) (y : N) :
    ∃ x : (restrict φ hφ).obj N, (restrictCarrier φ N).subtype x = φ 1 • y :=
  ⟨⟨φ 1 • y, by
    show φ 1 • φ 1 • y = φ 1 • y
    rw [← mul_smul, ← map_mul, one_mul]⟩, rfl⟩

/-- Restriction is exact: it takes an exact pair of morphisms to an exact pair. -/
theorem exact_restrict_map {N N' N'' : GradedModuleCatB ℬ} (f : N ⟶ N') (g : N' ⟶ N'')
    (h : Function.Exact f.1 g.1) :
    Function.Exact ((restrict φ hφ).map f).1 ((restrict φ hφ).map g).1 := by
  intro y
  refine ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := (h (incl φ hφ N' y)).1 (congrArg Subtype.val hy)
    obtain ⟨x', hx'⟩ := exists_restrict_coe_eq_smul φ hφ N x
    refine ⟨x', incl_injective φ hφ N' ?_⟩
    rw [incl_map]
    show f.1 ((restrictCarrier φ N).subtype x') = incl φ hφ N' y
    rw [hx', map_smul, hx]
    exact Subtype.property (p := fun z : N' => φ 1 • z = z) y
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.apply_apply_eq_zero (incl φ hφ N x))

/-- Restriction takes finitely generated projective modules to finitely generated projective
modules as soon as the restriction `e B` of the regular module is one, as it is for the
inclusions between KLR algebras by Proposition 2.16. -/
theorem isFGProjective_restrict_of_regular
    (h : isFGProjective 𝒜 ((restrict φ hφ).obj (regular ℬ))) {N : GradedModuleCatB ℬ}
    (hN : isFGProjective ℬ N) : isFGProjective 𝒜 ((restrict φ hφ).obj N) := by
  have : Module.Finite B N := hN.1
  have : Module.Projective B N := hN.2
  have : Module.Finite A ((restrict φ hφ).obj (regular ℬ)) := h.1
  have : Module.Projective A ((restrict φ hφ).obj (regular ℬ)) := h.2
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective B N
  let G : (restrict φ hφ).obj N →ₗ[A] (Fin n → (restrict φ hφ).obj (regular ℬ)) :=
    { toFun := fun x j => (⟨g x.1 j, by
        show φ 1 • g x.1 j = g x.1 j
        rw [← Pi.smul_apply, ← map_smul, x.2]⟩ : restrictCarrier φ (regular ℬ))
      map_add' := fun x y => funext fun j => Subtype.ext (congrFun (map_add g x.1 y.1) j)
      map_smul' := fun a x => funext fun j => Subtype.ext (congrFun (map_smul g (φ a) x.1) j) }
  let F : (Fin n → (restrict φ hφ).obj (regular ℬ)) →ₗ[A] (restrict φ hφ).obj N :=
    { toFun := fun v => (⟨f fun j => (v j).1,
        (map_smul f (φ 1) fun j => (v j).1).symm.trans
          (congrArg f (funext fun j => (v j).2))⟩ : restrictCarrier φ N)
      map_add' := fun v w => Subtype.ext (map_add f (fun j => (v j).1) fun j => (w j).1)
      map_smul' := fun a v => Subtype.ext (map_smul f (φ a) fun j => (v j).1) }
  have hFG : F ∘ₗ G = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hfg x.1)
  have : Module.Projective A (Fin n → (restrict φ hφ).obj (regular ℬ)) :=
    Module.Projective.of_equiv (DFinsupp.linearEquivFunOnFintype (R := A)
      (M := fun _ : Fin n => (restrict φ hφ).obj (regular ℬ)))
  exact ⟨Module.Finite.of_surjective F fun y => ⟨G y, LinearMap.congr_fun hFG y⟩,
    Module.Projective.of_split G F hFG⟩

/-- Restriction is transitive: restriction along `ψ ∘ φ` is restriction along `ψ` followed by
restriction along `φ`. -/
theorem nonempty_restrict_comp_iso {C : Type u} [Ring C] {ρ : Type w'} [SetLike ρ C]
    [AddSubgroupClass ρ C] {𝒞 : ℤ → ρ} [GradedRing 𝒞] (ψ : B →ₙ+* C)
    (hψ : ∀ n, ∀ b ∈ ℬ n, ψ b ∈ 𝒞 n) :
    Nonempty (restrict ψ hψ ⋙ restrict φ hφ ≅
      restrict (ψ.comp φ) (fun n a ha => hψ n _ (hφ n a ha))) :=
  ⟨NatIso.ofComponents (fun N => isoOfLinearEquiv
      (M := (restrict φ hφ).obj ((restrict ψ hψ).obj N))
      (N := (restrict (ψ.comp φ) (fun n a ha => hψ n _ (hφ n a ha))).obj N)
      { toFun := fun x => (⟨incl ψ hψ N (incl φ hφ ((restrict ψ hψ).obj N) x),
          congrArg (incl ψ hψ N)
            (Subtype.property (p := fun y : (restrict ψ hψ).obj N => φ 1 • y = y) x)⟩ :
          restrictCarrier (ψ.comp φ) N)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z : restrictCarrier (ψ.comp φ) N =>
          (⟨(⟨(z : N), by
              show ψ 1 • (z : N) = (z : N)
              have hz : ψ (φ 1) • (z : N) = (z : N) := z.2
              conv_lhs => rw [← hz, ← mul_smul, ← map_mul, one_mul]
              exact hz⟩ : restrictCarrier ψ N),
            Subtype.ext z.2⟩ : restrictCarrier φ ((restrict ψ hψ).obj N))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (fun _ _ => Iff.rfl))
    (fun _ => hom_ext_apply fun _ => rfl)⟩

/-- Restriction commutes with the grading shifts. -/
theorem restrict_obj_shift (N : GradedModuleCatB ℬ) (a : ℤ) :
    (restrict φ hφ).obj (N⟦a⟧) = ((restrict φ hφ).obj N)⟦a⟧ :=
  rfl

/-- Restriction along the identity homomorphism is the identity functor. -/
theorem nonempty_restrict_id_iso :
    Nonempty (restrict (NonUnitalRingHom.id A) (fun _ _ h => h) ≅ 𝟭 (GradedModuleCatB 𝒜)) :=
  ⟨NatIso.ofComponents (fun N => isoOfLinearEquiv
      (M := (restrict (NonUnitalRingHom.id A) (fun _ _ h => h)).obj N) (N := N)
      { toFun := fun x : restrictCarrier (NonUnitalRingHom.id A) N => (x : N)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨x, one_smul A x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      (fun _ _ => Iff.rfl))
    (fun _ => hom_ext_apply fun _ => rfl)⟩

/-- The class of `b ⊗ m` in the induced module. -/
def mk (M : GradedModuleCatB 𝒜) (b : B) (m : M) : (induce φ hφ).obj M :=
  induceMk φ M b m

/-- In the induced module, `b φ(a) ⊗ m = b ⊗ a m`. -/
theorem mk_mul_map (M : GradedModuleCatB 𝒜) (b : B) (a : A) (m : M) :
    mk φ hφ M (b * φ a) m = mk φ hφ M b (a • m) := by
  have h : (b * φ a) ⊗ₜ[ℤ] m - b ⊗ₜ[ℤ] (a • m) ∈ induceRel φ M :=
    Submodule.subset_span ⟨b, a, m, rfl⟩
  have h' := (Submodule.Quotient.mk_eq_zero (induceRel φ M)).2 h
  rw [Submodule.Quotient.mk_sub, sub_eq_zero] at h'
  exact h'

/-- In the induced module, `b φ(1) ⊗ m = b ⊗ m`. -/
theorem mk_mul_map_one (M : GradedModuleCatB 𝒜) (b : B) (m : M) :
    mk φ hφ M (b * φ 1) m = mk φ hφ M b m := by
  rw [mk_mul_map, one_smul]

/-- The ring `B` acts on the left factor. -/
theorem smul_mk (M : GradedModuleCatB 𝒜) (b' b : B) (m : M) :
    b' • mk φ hφ M b m = mk φ hφ M (b' * b) m :=
  rfl

/-- The class of `b ⊗ m` is additive in `b`. -/
theorem mk_add_left (M : GradedModuleCatB 𝒜) (b b' : B) (m : M) :
    mk φ hφ M (b + b') m = mk φ hφ M b m + mk φ hφ M b' m := by
  show (Submodule.Quotient.mk ((b + b') ⊗ₜ[ℤ] m) : (B ⊗[ℤ] M) ⧸ induceRel φ M) = _
  rw [add_tmul]
  rfl

/-- The class of `b ⊗ m` is additive in `m`. -/
theorem mk_add_right (M : GradedModuleCatB 𝒜) (b : B) (m m' : M) :
    mk φ hφ M b (m + m') = mk φ hφ M b m + mk φ hφ M b m' := by
  show (Submodule.Quotient.mk (b ⊗ₜ[ℤ] (m + m')) : (B ⊗[ℤ] M) ⧸ induceRel φ M) = _
  rw [tmul_add]
  rfl

/-- The class of `0 ⊗ m` is zero. -/
theorem mk_zero_left (M : GradedModuleCatB 𝒜) (m : M) : mk φ hφ M 0 m = 0 := by
  have h := mk_add_left φ hφ M 0 0 m
  rwa [add_zero, left_eq_add] at h

/-- The class of `b ⊗ m` has degree `i + j` when `b` has degree `i` and `m` has degree
`j`. -/
theorem mk_mem_deg (M : GradedModuleCatB 𝒜) {i j : ℤ} {b : B} (hb : b ∈ ℬ i) {m : M}
    (hm : m ∈ M.deg j) : mk φ hφ M b m ∈ ((induce φ hφ).obj M).deg (i + j) :=
  mk_tmul_mem_quotientTensorDeg ℬ (induceRel φ M) hb hm

/-- The induced module is generated, as an additive group, by the classes of the tensors
`b ⊗ m`. -/
theorem closure_range_mk (M : GradedModuleCatB 𝒜) :
    AddSubgroup.closure (Set.range fun p : B × M => mk φ hφ M p.1 p.2) = ⊤ := by
  have key : ∀ y : (induce φ hφ).obj M,
      y ∈ AddSubgroup.closure (Set.range fun p : B × M => mk φ hφ M p.1 p.2) := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | add t t' ht ht' => exact add_mem ht ht'
      | tmul b m => exact AddSubgroup.subset_closure ⟨(b, m), rfl⟩
  exact eq_top_iff.2 fun y _ => key y

/-- The component of degree `n` of the induced module is generated by the classes of the
tensors of homogeneous elements whose degrees add up to `n`. -/
theorem deg_induce_eq_closure (M : GradedModuleCatB 𝒜) (n : ℤ) :
    ((induce φ hφ).obj M).deg n = AddSubgroup.closure {y | ∃ (i j : ℤ) (b : B) (m : M),
      b ∈ ℬ i ∧ m ∈ M.deg j ∧ i + j = n ∧ y = mk φ hφ M b m} :=
  rfl

/-- Induction sends a morphism `f` to the map `b ⊗ m ↦ b ⊗ f m`. -/
theorem induce_map_mk {M M' : GradedModuleCatB 𝒜} (f : M ⟶ M') (b : B) (m : M) :
    ((induce φ hφ).map f).1 (mk φ hφ M b m) = mk φ hφ M' b (f.1 m) :=
  rfl

/-- Two morphisms out of an induced module that agree on the classes of the tensors `b ⊗ m`
are equal. -/
theorem induce_hom_ext {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    {F G : (induce φ hφ).obj M ⟶ N} (h : ∀ b m, F.1 (mk φ hφ M b m) = G.1 (mk φ hφ M b m)) :
    F = G :=
  hom_ext (quotient_tensor_hom_ext (induceRel φ M) h)

/-- The `B`-linear map `B e ⊗_A M → N`, `b ⊗ m ↦ b • g m`, attached to a morphism `g` from
`M` to the restriction of `N`. -/
noncomputable def liftLinear {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) : (B ⊗[ℤ] M) ⧸ induceRel φ M →ₗ[B] N :=
  Submodule.liftQ (induceRel φ M)
    (TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton B (M →ₗ[ℤ] N)
        ((incl φ hφ N).comp g.1.toAddMonoidHom).toIntLinearMap))
    (Submodule.span_le.2 (by
      rintro _ ⟨b, a, m, rfl⟩
      show TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton B (M →ₗ[ℤ] N)
          ((incl φ hφ N).comp g.1.toAddMonoidHom).toIntLinearMap)
            ((b * φ a) ⊗ₜ[ℤ] m - b ⊗ₜ[ℤ] (a • m)) = 0
      have h : ∀ x : (restrict φ hφ).obj N, incl φ hφ N (a • x) = φ a • incl φ hφ N x :=
        fun _ => rfl
      simp [h, mul_smul]))

/-- The map attached to `g` preserves degrees. -/
theorem liftLinear_mem_deg {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) (n : ℤ) (y : (B ⊗[ℤ] M) ⧸ induceRel φ M)
    (hy : y ∈ quotientTensorDeg ℬ (induceRel φ M) M.deg n) :
    liftLinear φ hφ g y ∈ N.deg n := by
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨i, j, b, m, hb, hm, h, rfl⟩ := hy
    exact h ▸ N.smul_mem hb (g.2 j m hm)
  | zero => rw [map_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | neg y _ hy => rw [map_neg]; exact neg_mem hy

/-- The morphism `B e ⊗_A M → N`, `b ⊗ m ↦ b • g m`, attached to a morphism `g` from `M` to
the restriction of `N`. -/
noncomputable def lift {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) : (induce φ hφ).obj M ⟶ N :=
  ⟨liftLinear φ hφ g, liftLinear_mem_deg φ hφ g⟩

/-- The morphism attached to `g` sends the class of `b ⊗ m` to `b • g m`. -/
theorem lift_mk {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (g : M ⟶ (restrict φ hφ).obj N) (b : B) (m : M) :
    (lift φ hφ g).1 (mk φ hφ M b m) = b • incl φ hφ N (g.1 m) :=
  rfl

/-- The morphism from `M` to the restriction of `N`, `m ↦ F (φ(1) ⊗ m)`, attached to a
morphism `F` from the induced module to `N`. -/
noncomputable def colift {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (F : (induce φ hφ).obj M ⟶ N) : M ⟶ (restrict φ hφ).obj N :=
  ⟨{ toFun := fun m => (⟨F.1 (mk φ hφ M (φ 1) m), by
        show φ 1 • F.1 (mk φ hφ M (φ 1) m) = F.1 (mk φ hφ M (φ 1) m)
        rw [← map_smul, smul_mk, ← map_mul, one_mul]⟩ : restrictCarrier φ N)
     map_add' := fun m m' => Subtype.ext (by
        show F.1 (mk φ hφ M (φ 1) (m + m')) =
          F.1 (mk φ hφ M (φ 1) m) + F.1 (mk φ hφ M (φ 1) m')
        rw [mk_add_right, map_add])
     map_smul' := fun a m => Subtype.ext (by
        show F.1 (mk φ hφ M (φ 1) (a • m)) = φ a • F.1 (mk φ hφ M (φ 1) m)
        rw [← mk_mul_map, ← map_smul, smul_mk, ← map_mul, ← map_mul, one_mul, mul_one]) },
    fun n m hm => by
      have h := F.2 (0 + n) _
        (mk_mem_deg φ hφ M (hφ 0 1 SetLike.GradedOne.one_mem) hm)
      rwa [zero_add] at h⟩

/-- The morphism attached to `F` sends `m` to `F (φ(1) ⊗ m)`. -/
theorem incl_colift {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}
    (F : (induce φ hφ).obj M ⟶ N) (m : M) :
    incl φ hφ N ((colift φ hφ F).1 m) = F.1 (mk φ hφ M (φ 1) m) :=
  rfl

/-- Induction is left adjoint to restriction: the morphisms `B e ⊗_A M → N` correspond to
the morphisms `M → e N`, a morphism `F` going to `m ↦ F (φ(1) ⊗ m)` and a morphism `g`
coming from `b ⊗ m ↦ b • g m`. -/
noncomputable def adjunction : induce φ hφ ⊣ restrict φ hφ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun M N =>
        { toFun := colift φ hφ
          invFun := lift φ hφ
          left_inv := fun F => induce_hom_ext φ hφ fun b m => by
            rw [lift_mk, incl_colift, ← map_smul, smul_mk, mk_mul_map_one]
          right_inv := fun g => hom_ext_apply fun m => Subtype.ext (g.1 m).2 }
      homEquiv_naturality_left_symm := fun f g => induce_hom_ext φ hφ fun b m => rfl
      homEquiv_naturality_right := fun F h => hom_ext_apply fun m => rfl }

/-- Frobenius reciprocity: induction is left adjoint to restriction, and under the
adjunction a morphism `g` from `M` to the restriction of `N` corresponds to the morphism
`b ⊗ m ↦ b • g m` from the induced module to `N`. -/
theorem exists_adjunction_homEquiv_symm_mk :
    ∃ adj : induce φ hφ ⊣ restrict φ hφ, ∀ (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ)
      (g : M ⟶ (restrict φ hφ).obj N) (b : B) (m : M),
      ((adj.homEquiv M N).symm g).1 (mk φ hφ M b m) = b • incl φ hφ N (g.1 m) :=
  ⟨adjunction φ hφ, fun _ _ _ _ _ => rfl⟩

/-- The unit of the adjunction between induction and restriction sends `m` to the class of
`φ(1) ⊗ m`. -/
theorem exists_adjunction_unit_app :
    ∃ adj : induce φ hφ ⊣ restrict φ hφ, ∀ (M : GradedModuleCatB 𝒜) (m : M),
      incl φ hφ _ ((adj.unit.app M).1 m) = mk φ hφ M (φ 1) m :=
  ⟨adjunction φ hφ, fun _ _ => rfl⟩

/-- Induction commutes with the grading shifts: the induced module of `M⟦a⟧` is the induced
module of `M` with every degree raised by `a`. -/
theorem deg_induce_obj_shift (M : GradedModuleCatB 𝒜) (a n : ℤ) :
    ((induce φ hφ).obj (M⟦a⟧)).deg n = (((induce φ hφ).obj M)⟦a⟧).deg n := by
  refine congrArg AddSubgroup.closure (Set.ext fun y => ⟨?_, ?_⟩)
  · rintro ⟨i, j, b, m, hb, hm, h, rfl⟩
    exact ⟨i, j - a, b, m, hb, hm, show i + (j - a) = n - a by omega, rfl⟩
  · rintro ⟨i, j, b, m, hb, hm, h, rfl⟩
    exact ⟨i, j + a, b, m, hb, by
      show m ∈ M.deg (j + a - a)
      rwa [add_sub_cancel_right], by
      have h' : i + j = n - a := h
      omega, rfl⟩

/-- Induction along the identity homomorphism is the identity functor. -/
theorem nonempty_induce_id_iso :
    Nonempty (induce (NonUnitalRingHom.id A) (fun _ _ h => h) ≅ 𝟭 (GradedModuleCatB 𝒜)) := by
  obtain ⟨e⟩ := nonempty_restrict_id_iso (𝒜 := 𝒜)
  exact ⟨((adjunction (NonUnitalRingHom.id A) (fun _ _ h => h)).ofNatIsoRight e).leftAdjointUniq
    Adjunction.id⟩

end General

section Unital

variable {A B : Type u} [Ring A] [Ring B] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜]
  {ℬ : ℤ → τ} [GradedRing ℬ] (f : A →+* B) (hf : ∀ n, ∀ a ∈ 𝒜 n, (f : A →ₙ+* B) a ∈ ℬ n)

/-- Along a ring homomorphism that preserves `1`, the restriction of `N` is the restriction
of scalars of the module `N`: the inclusion is an isomorphism of `A`-modules onto `N` with
`a` acting as `f a`. -/
theorem exists_linearEquiv_restrictScalars (N : GradedModuleCatB ℬ) :
    ∃ e : (restrict (f : A →ₙ+* B) hf).obj N ≃ₗ[A]
        (ModuleCat.restrictScalars f).obj (ModuleCat.of B N),
      ∀ x, e x = incl (f : A →ₙ+* B) hf N x :=
  ⟨{ toFun := fun x => incl (f : A →ₙ+* B) hf N x
     map_add' := fun x y => map_add (incl (f : A →ₙ+* B) hf N) x y
     map_smul' := fun _ _ => rfl
     invFun := fun x => (⟨x, by
        show f 1 • x = x
        rw [map_one, one_smul]⟩ : restrictCarrier (f : A →ₙ+* B) N)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl⟩

end Unital

section Commutative

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {σ : Type w} [SetLike σ A]
  [AddSubgroupClass σ A] {τ : Type w'} [SetLike τ B] [AddSubgroupClass τ B] {𝒜 : ℤ → σ}
  [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]
  (hφ : ∀ n, ∀ a ∈ 𝒜 n, (algebraMap A B : A →ₙ+* B) a ∈ ℬ n)

/-- The map `b ⊗ m ↦ b ⊗ m` from the induced module to the base change of `M`. -/
noncomputable def toTensor (M : GradedModuleCatB 𝒜) :
    (B ⊗[ℤ] M) ⧸ induceRel (algebraMap A B : A →ₙ+* B) M →ₗ[B] B ⊗[A] M :=
  Submodule.liftQ _
    (TensorProduct.AlgebraTensorModule.lift
      (LinearMap.toSpanSingleton B (M →ₗ[ℤ] B ⊗[A] M)
        (TensorProduct.mk A B M 1).toAddMonoidHom.toIntLinearMap))
    (Submodule.span_le.2 (by
      rintro _ ⟨b, a, m, rfl⟩
      show TensorProduct.AlgebraTensorModule.lift
        (LinearMap.toSpanSingleton B (M →ₗ[ℤ] B ⊗[A] M)
          (TensorProduct.mk A B M 1).toAddMonoidHom.toIntLinearMap)
            ((b * algebraMap A B a) ⊗ₜ[ℤ] m - b ⊗ₜ[ℤ] (a • m)) = 0
      rw [map_sub, sub_eq_zero]
      show (b * algebraMap A B a) • ((1 : B) ⊗ₜ[A] m) = b • ((1 : B) ⊗ₜ[A] (a • m))
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
        mul_one, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]))

/-- The map to the base change sends the class of `b ⊗ m` to `b ⊗ m`. -/
theorem toTensor_mk (M : GradedModuleCatB 𝒜) (b : B) (m : M) :
    toTensor M (Submodule.Quotient.mk (b ⊗ₜ[ℤ] m)) = b ⊗ₜ[A] m := by
  show b • ((1 : B) ⊗ₜ[A] m) = b ⊗ₜ[A] m
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The map `b ⊗ m ↦ b ⊗ m` from the base change of `M` to the induced module. -/
noncomputable def ofTensor (M : GradedModuleCatB 𝒜) :
    B ⊗[A] M →+ (B ⊗[ℤ] M) ⧸ induceRel (algebraMap A B : A →ₙ+* B) M :=
  TensorProduct.liftAddHom
    { toFun := fun b =>
        { toFun := fun m => Submodule.Quotient.mk (b ⊗ₜ[ℤ] m)
          map_zero' := by rw [tmul_zero, Submodule.Quotient.mk_zero]
          map_add' := fun m m' => by rw [tmul_add, Submodule.Quotient.mk_add] }
      map_zero' := by
        ext m
        show (Submodule.Quotient.mk ((0 : B) ⊗ₜ[ℤ] m) :
          (B ⊗[ℤ] M) ⧸ induceRel (algebraMap A B : A →ₙ+* B) M) = 0
        rw [zero_tmul, Submodule.Quotient.mk_zero]
      map_add' := fun b b' => by
        ext m
        show (Submodule.Quotient.mk ((b + b') ⊗ₜ[ℤ] m) :
          (B ⊗[ℤ] M) ⧸ induceRel (algebraMap A B : A →ₙ+* B) M) =
            Submodule.Quotient.mk (b ⊗ₜ[ℤ] m) + Submodule.Quotient.mk (b' ⊗ₜ[ℤ] m)
        rw [add_tmul, Submodule.Quotient.mk_add] }
    (fun a b m => by
      show (Submodule.Quotient.mk ((a • b) ⊗ₜ[ℤ] m) :
        (B ⊗[ℤ] M) ⧸ induceRel (algebraMap A B : A →ₙ+* B) M) =
          Submodule.Quotient.mk (b ⊗ₜ[ℤ] (a • m))
      rw [Algebra.smul_def, mul_comm]
      exact mk_mul_map (algebraMap A B : A →ₙ+* B) hφ M b a m)

/-- For commutative rings and the structure map of an algebra, the induced module is the
base change: the module `B ⊗_A M` with `B` acting on the left factor, the class of `b ⊗ m`
corresponding to `b ⊗ m`. -/
theorem exists_linearEquiv_tensorProduct (M : GradedModuleCatB 𝒜) :
    ∃ e : (induce (algebraMap A B : A →ₙ+* B) hφ).obj M ≃ₗ[B] B ⊗[A] M,
      ∀ (b : B) (m : M), e (mk (algebraMap A B : A →ₙ+* B) hφ M b m) = b ⊗ₜ[A] m := by
  have h1 : ∀ y, ofTensor hφ M (toTensor M y) = y := by
    intro y
    induction y using Submodule.Quotient.induction_on with
    | H t =>
      induction t using TensorProduct.induction_on with
      | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero]
      | add t t' ht ht' => rw [Submodule.Quotient.mk_add, map_add, map_add, ht, ht']
      | tmul b m =>
        rw [toTensor_mk]
        rfl
  have h2 : ∀ t, toTensor M (ofTensor hφ M t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | add t t' ht ht' => rw [map_add, map_add, ht, ht']
    | tmul b m => exact toTensor_mk M b m
  exact ⟨LinearEquiv.ofBijective (toTensor M)
    (Function.bijective_iff_has_inverse.2 ⟨ofTensor hφ M, h1, h2⟩), toTensor_mk M⟩

end Commutative

section FiniteDimensional

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A] {τ : Type w'} [SetLike τ B]
  [AddSubgroupClass τ B] {𝒜 : ℤ → σ} [GradedRing 𝒜] {ℬ : ℤ → τ} [GradedRing ℬ]

/-- A graded module is finite-dimensional exactly when its underlying vector space, on which a
scalar `c` acts as its image in the algebra, is finitely generated. -/
theorem isFiniteDimensional_iff (M : GradedModuleCatB 𝒜) :
    isFiniteDimensional k 𝒜 M ↔ Module.Finite k (RestrictScalars k A M) :=
  Iff.rfl

/-- The regular module is finite-dimensional exactly when the algebra is. -/
theorem isFiniteDimensional_regular_iff :
    isFiniteDimensional k 𝒜 (regular 𝒜) ↔ Module.Finite k A :=
  (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A A with
      map_smul' := fun c x => (@Algebra.smul_def k A _ _ _ c x).symm } :
      RestrictScalars k A A ≃ₗ[k] A))

/-- A finite-dimensional module stays finite-dimensional when the grading is shifted. -/
theorem isFiniteDimensional_shift_iff (M : GradedModuleCatB 𝒜) (a : ℤ) :
    isFiniteDimensional k 𝒜 (M⟦a⟧) ↔ isFiniteDimensional k 𝒜 M :=
  Iff.rfl

/-- A module isomorphic to a finite-dimensional module is finite-dimensional. -/
theorem isFiniteDimensional_of_iso {M N : GradedModuleCatB 𝒜} (e : M ≅ N)
    (hM : isFiniteDimensional k 𝒜 M) : isFiniteDimensional k 𝒜 N :=
  (Module.Finite.equiv_iff
    ({ (linearEquivOfIso e).toAddEquiv with
      map_smul' := fun c x => (linearEquivOfIso e).map_smul (algebraMap k A c) x } :
      RestrictScalars k A M ≃ₗ[k] RestrictScalars k A N)).1 hM

/-- A finite-dimensional graded module is finitely generated over the ring: the
finite-dimensional modules are among the finitely generated ones. -/
theorem finite_of_isFiniteDimensional {M : GradedModuleCatB 𝒜}
    (hM : isFiniteDimensional k 𝒜 M) : Module.Finite A M := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  have : IsScalarTower k A M := ⟨fun c a m => by
    show (c • a) • m = algebraMap k A c • a • m
    rw [Algebra.smul_def, mul_smul]⟩
  have : Module.Finite k M := (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A M with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A M ≃ₗ[k] M)).1 hM
  exact Module.Finite.of_restrictScalars_finite k A M

/-- When the scalars have degree `0`, a finite-dimensional graded module has only finitely
many non-zero homogeneous components. -/
theorem finite_setOf_deg_ne_bot (h0 : ∀ c : k, algebraMap k A c ∈ 𝒜 0) {M : GradedModuleCatB 𝒜}
    (hM : isFiniteDimensional k 𝒜 M) : {n : ℤ | M.deg n ≠ ⊥}.Finite := by
  let _ : Module k M := Module.compHom M (algebraMap k A)
  have hfin : Module.Finite k M := (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv k A M with map_smul' := fun _ _ => rfl } :
      RestrictScalars k A M ≃ₗ[k] M)).1 hM
  have : IsNoetherian k M := IsNoetherian.iff_fg.2 hfin
  let D : ℤ → Submodule k M := fun n =>
    { (M.deg n).toAddSubmonoid with
      smul_mem' := fun c x hx => by
        have h := M.smul_mem (h0 c) hx
        rwa [zero_add] at h }
  have hD : iSupIndep D := by
    rw [iSupIndep_def]
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hx
    have h1 : component M.isInternal i x = x := component_of_mem M.isInternal hxi
    have h2 : component M.isInternal i x = 0 := by
      refine Submodule.iSup_induction (fun j => ⨆ (_ : j ≠ i), D j)
        (motive := fun y => component M.isInternal i y = 0) hx (fun j y hy => ?_)
        (map_zero _) (fun y z hy hz => by rw [map_add, hy, hz, add_zero])
      by_cases hj : j = i
      · rw [iSup_neg (fun h => h hj), Submodule.mem_bot] at hy
        rw [hy, map_zero]
      · rw [iSup_pos hj] at hy
        exact component_of_mem_ne M.isInternal hy hj
    exact h1.symm.trans h2
  refine (Submodule.finite_ne_bot_of_iSupIndep hD).subset fun n hn h => ?_
  refine hn ((AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_)
  have hx' : x ∈ D n := hx
  rwa [h, Submodule.mem_bot] at hx'

/-- The restriction of a finite-dimensional module along a linear homomorphism of algebras
is finite-dimensional. -/
theorem isFiniteDimensional_restrict (φ : A →ₙ+* B) (hφ : ∀ n, ∀ a ∈ 𝒜 n, φ a ∈ ℬ n)
    (hk : ∀ (c : k) (a : A), φ (c • a) = c • φ a) {N : GradedModuleCatB ℬ}
    (hN : isFiniteDimensional k ℬ N) : isFiniteDimensional k 𝒜 ((restrict φ hφ).obj N) := by
  have : Module.Finite k (RestrictScalars k B N) := hN
  have h1 : ∀ c : k, φ (algebraMap k A c) = algebraMap k B c * φ 1 := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, hk, Algebra.smul_def]
  let ι : RestrictScalars k B N →+ N := (RestrictScalars.addEquiv k B N).toAddMonoidHom
  let f : RestrictScalars k B N →ₗ[k] RestrictScalars k A ((restrict φ hφ).obj N) :=
    { toFun := fun x => (⟨φ 1 • ι x, by
        show φ 1 • φ 1 • ι x = φ 1 • ι x
        rw [← mul_smul, ← map_mul, one_mul]⟩ : restrictCarrier φ N)
      map_add' := fun x y => Subtype.ext (smul_add (φ 1) (ι x) (ι y))
      map_smul' := fun c x => Subtype.ext (by
        show φ 1 • algebraMap k B c • ι x = φ (algebraMap k A c) • φ 1 • ι x
        rw [h1, ← mul_smul, ← mul_smul, mul_assoc, ← map_mul, one_mul, Algebra.commutes]) }
  refine Module.Finite.of_surjective f fun y => ⟨incl φ hφ N y, Subtype.ext ?_⟩
  exact Subtype.property (p := fun x : N => φ 1 • x = x) y

/-- A vector space placed in one degree is a finite-dimensional graded module over the field
exactly when it has finite dimension. -/
theorem isFiniteDimensional_concentrated_iff {K : Type u} [Field K] (V : Type u)
    [AddCommGroup V] [Module K V] (d : ℤ) :
    isFiniteDimensional K (trivialGrading K) (concentrated (K := K) V d) ↔ Module.Finite K V :=
  (Module.Finite.equiv_iff
    ({ RestrictScalars.addEquiv K K V with
      map_smul' := fun _ _ => rfl } : RestrictScalars K K V ≃ₗ[K] V))

/-- The polynomials in one variable over a field, placed in degree `0`, are a graded module
that is not finite-dimensional. -/
theorem not_isFiniteDimensional_concentrated_finsupp (K : Type u) [Field K] :
    ¬ isFiniteDimensional K (trivialGrading K) (concentrated (K := K) (ℕ →₀ K) 0) := by
  rw [isFiniteDimensional_concentrated_iff]
  intro h
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := K) (ι := ℕ))
  exact not_finite ℕ

end FiniteDimensional

section Example

variable (K : Type u) [Ring K]

/-- The homomorphism `K → K × K`, `x ↦ (x, 0)`, which does not preserve `1`. -/
def inl : K →ₙ+* K × K where
  toFun x := (x, 0)
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

/-- The homomorphism `x ↦ (x, 0)` preserves the trivial gradings. -/
theorem inl_mem (n : ℤ) (a : K) (ha : a ∈ trivialGrading K n) :
    inl K a ∈ trivialGrading (K × K) n := by
  by_cases hn : n = 0
  · subst hn
    exact mem_trivialGrading_zero _
  · rw [(mem_trivialGrading_of_ne hn).1 ha, map_zero]
    exact zero_mem _

/-- The restriction along `x ↦ (x, 0)` of the regular module of `K × K` contains `(1, 0)` but
not `(0, 1)`: it is not the whole module. -/
theorem range_incl_inl_regular [Nontrivial K] :
    ((1, 0) : K × K) ∈
        Set.range (incl (inl K) (inl_mem K) (regular (trivialGrading (K × K)))) ∧
      ((0, 1) : K × K) ∉
        Set.range (incl (inl K) (inl_mem K) (regular (trivialGrading (K × K)))) := by
  refine ⟨⟨⟨((1, 0) : K × K), ?_⟩, rfl⟩, ?_⟩
  · show ((1, 0) : K × K) * (1, 0) = (1, 0)
    simp
  · rintro ⟨x, hx⟩
    have h : inl K 1 • incl (inl K) (inl_mem K) (regular (trivialGrading (K × K))) x =
        incl (inl K) (inl_mem K) (regular (trivialGrading (K × K))) x := x.2
    rw [hx] at h
    have h' : ((1, 0) : K × K) * (0, 1) = (0, 1) := h
    simp at h'

/-- The morphism `x ↦ (x, 0)` from the regular module of `K` to the restriction of the
regular module of `K × K`. -/
def inlHom : regular (trivialGrading K) ⟶
    (restrict (inl K) (inl_mem K)).obj (regular (trivialGrading (K × K))) :=
  ⟨{ toFun := fun m : K => (⟨inl K m, by
        show inl K 1 * inl K m = inl K m
        rw [← map_mul, one_mul]⟩ : restrictCarrier (inl K) (regular (trivialGrading (K × K))))
     map_add' := fun m m' => Subtype.ext (map_add (inl K) m m')
     map_smul' := fun a m => Subtype.ext (map_mul (inl K) a m) },
    fun n m hm => inl_mem K n m hm⟩

/-- An element of `K × K` fixed by `(1, 0)` has second entry zero. -/
theorem eq_fst_zero_of_mul_eq (y : K × K) (h : ((1, 0) : K × K) * y = y) : y = (y.1, 0) := by
  have h2 : (0 : K) = y.2 := by simpa using congrArg Prod.snd h
  exact Prod.ext rfl h2.symm

/-- The restriction along `x ↦ (x, 0)` of the regular module of `K × K` is the regular module
of `K`. -/
theorem nonempty_restrict_inl_regular_iso :
    Nonempty ((restrict (inl K) (inl_mem K)).obj (regular (trivialGrading (K × K))) ≅
      regular (trivialGrading K)) :=
  ⟨(isoOfLinearEquiv
    (M := regular (trivialGrading K))
    (N := (restrict (inl K) (inl_mem K)).obj (regular (trivialGrading (K × K))))
    { (inlHom K).1 with
      invFun := fun x => AddMonoidHom.fst K K
        (incl (inl K) (inl_mem K) (regular (trivialGrading (K × K))) x)
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (eq_fst_zero_of_mul_eq K _ x.2).symm }
    (fun n (m : K) => by
      show m ∈ trivialGrading K n ↔ inl K m ∈ trivialGrading (K × K) n
      refine ⟨inl_mem K n m, fun hm => ?_⟩
      by_cases hn : n = 0
      · subst hn
        exact mem_trivialGrading_zero m
      · have h : inl K m = 0 := (mem_trivialGrading_of_ne hn).1 hm
        have h' : m = 0 := congrArg Prod.fst h
        exact (mem_trivialGrading_of_ne hn).2 h')).symm⟩

/-- On the module induced along `x ↦ (x, 0)` from the regular module of `K`, the element
`(0, 1)` acts as zero. -/
theorem smul_induce_inl_regular
    (x : (induce (inl K) (inl_mem K)).obj (regular (trivialGrading K))) :
    ((0, 1) : K × K) • x = 0 := by
  have hgen : ∀ (b : K × K) (m : K),
      ((0, 1) : K × K) • mk (inl K) (inl_mem K) (regular (trivialGrading K)) b m = 0 :=
    fun b m =>
      calc ((0, 1) : K × K) • mk (inl K) (inl_mem K) (regular (trivialGrading K)) b m
          = mk (inl K) (inl_mem K) (regular (trivialGrading K)) ((0, 1) * b * inl K 1) m :=
            (mk_mul_map_one (inl K) (inl_mem K) (regular (trivialGrading K)) ((0, 1) * b) m).symm
        _ = mk (inl K) (inl_mem K) (regular (trivialGrading K)) 0 m :=
            congrArg (fun c => mk (inl K) (inl_mem K) (regular (trivialGrading K)) c m)
              (show ((0, 1) : K × K) * b * ((1 : K), (0 : K)) = 0 from
                Prod.ext (by simp) (by simp))
        _ = 0 := mk_zero_left (inl K) (inl_mem K) (regular (trivialGrading K)) m
  have key : ∀ x ∈ AddSubgroup.closure (Set.range fun p : (K × K) × K =>
      mk (inl K) (inl_mem K) (regular (trivialGrading K)) p.1 p.2),
      ((0, 1) : K × K) • x = 0 := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨⟨b, m⟩, rfl⟩ := hx
      exact hgen b m
    | zero => exact smul_zero _
    | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
    | neg x _ hx => rw [smul_neg, hx, neg_zero]
  exact key x ((closure_range_mk (inl K) (inl_mem K) (regular (trivialGrading K))).symm ▸
    AddSubgroup.mem_top x)

/-- In the module induced along `x ↦ (x, 0)` from the regular module of `K`, the class of
`(1, 0) ⊗ 1` is not zero. -/
theorem mk_inl_regular_ne_zero [Nontrivial K] :
    mk (inl K) (inl_mem K) (regular (trivialGrading K)) (1, 0) (1 : K) ≠ 0 := by
  intro h
  have h1 := lift_mk (inl K) (inl_mem K) (inlHom K) (1, 0) (1 : K)
  rw [h, map_zero] at h1
  have h2 : (0 : K × K) = (1, 0) * (1, 0) := h1
  have h3 : (0 : K) = 1 := by simpa using congrArg Prod.fst h2
  exact zero_ne_one h3

end Example

section Corner

variable (K : Type u) [Ring K]

/-- The homomorphism `K → M₂(K)`, `x ↦ x E₀₀`, which does not preserve `1`. -/
def corner : K →ₙ+* Matrix (Fin 2) (Fin 2) K where
  toFun x := !![x, 0; 0, 0]
  map_mul' x y := by simp
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The image of `x` under `x ↦ x E₀₀`. -/
theorem corner_apply (x : K) : corner K x = !![x, 0; 0, 0] :=
  rfl

/-- The homomorphism `x ↦ x E₀₀` preserves the trivial gradings. -/
theorem corner_mem (n : ℤ) (a : K) (ha : a ∈ trivialGrading K n) :
    corner K a ∈ trivialGrading (Matrix (Fin 2) (Fin 2) K) n := by
  by_cases hn : n = 0
  · subst hn
    exact mem_trivialGrading_zero _
  · rw [(mem_trivialGrading_of_ne hn).1 ha, map_zero]
    exact zero_mem _

/-- The restriction along `x ↦ x E₀₀` of the regular module of `M₂(K)` consists of the matrices
whose second row is zero. -/
theorem range_incl_corner_regular :
    Set.range (incl (corner K) (corner_mem K)
        (regular (trivialGrading (Matrix (Fin 2) (Fin 2) K)))) =
      {X : Matrix (Fin 2) (Fin 2) K | ∀ j, X 1 j = 0} := by
  refine Set.ext fun X => ⟨?_, fun hX => ⟨⟨X, ?_⟩, rfl⟩⟩
  · rintro ⟨x, rfl⟩ j
    have key : ∀ Y : Matrix (Fin 2) (Fin 2) K, corner K 1 * Y = Y → Y 1 j = 0 := fun Y hY => by
      rw [← hY, corner_apply]
      simp [Matrix.mul_apply]
    exact key _ x.2
  · have key : ∀ Y : Matrix (Fin 2) (Fin 2) K, (∀ j, Y 1 j = 0) → corner K 1 * Y = Y := by
      intro Y hY
      ext i j
      fin_cases i <;> simp [corner_apply, Matrix.mul_apply, hY j]
    exact key X hX

/-- The restriction along `x ↦ x E₀₀` of the regular module of `M₂(K)` is not a submodule over
the matrices: `E₁₀` takes `E₀₁`, which lies in it, out of it. -/
theorem not_smul_mem_corner_regular [Nontrivial K] :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) K) ∈ Set.range (incl (corner K) (corner_mem K)
        (regular (trivialGrading (Matrix (Fin 2) (Fin 2) K)))) ∧
      (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; 0, 0] ∉ Set.range (incl (corner K)
        (corner_mem K) (regular (trivialGrading (Matrix (Fin 2) (Fin 2) K)))) := by
  rw [range_incl_corner_regular]
  refine ⟨fun j => by fin_cases j <;> simp, fun h => ?_⟩
  have h1 : ((!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) K) * !![0, 1; 0, 0] :
      Matrix (Fin 2) (Fin 2) K) 1 1 = 0 := h 1
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h1
  simp at h1

end Corner

section Reduction

/-- The reduction `ℤ → ℤ/2` preserves the trivial gradings. -/
theorem castRingHom_mem (n : ℤ) (a : ℤ) (ha : a ∈ trivialGrading ℤ n) :
    (Int.castRingHom (ZMod 2) : ℤ →ₙ+* ZMod 2) a ∈ trivialGrading (ZMod 2) n := by
  by_cases hn : n = 0
  · subst hn
    exact mem_trivialGrading_zero _
  · rw [(mem_trivialGrading_of_ne hn).1 ha, map_zero]
    exact zero_mem _

/-- Restriction does not always preserve projective modules: along `ℤ → ℤ/2` the regular
module of `ℤ/2` goes to a module that is not projective over the integers. -/
theorem not_projective_restrict_castRingHom :
    ¬ Module.Projective ℤ ((restrict (Int.castRingHom (ZMod 2) : ℤ →ₙ+* ZMod 2)
      castRingHom_mem).obj (regular (trivialGrading (ZMod 2)))) := by
  intro hp
  let one : (restrict (Int.castRingHom (ZMod 2) : ℤ →ₙ+* ZMod 2) castRingHom_mem).obj
      (regular (trivialGrading (ZMod 2))) :=
    ⟨(1 : ZMod 2), show ((1 : ℤ) : ZMod 2) * 1 = 1 by decide⟩
  obtain ⟨s, hs⟩ := (Module.projective_def).1 hp
  have h2 : (2 : ℤ) • s one = 0 := by
    rw [← map_smul]
    convert map_zero s
    exact Subtype.ext (show ((2 : ℤ) : ZMod 2) * 1 = 0 by decide)
  have h3 : s one = 0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have h4 := hs one
  rw [h3, map_zero] at h4
  have h5 : (0 : ZMod 2) = 1 := congrArg Subtype.val h4
  exact zero_ne_one h5

end Reduction

section Polynomial

open AddMonoidAlgebra

variable (K : Type u) [CommRing K]

/-- The inclusion of the constants `K → K[x]`, the polynomial ring being written as the monoid
algebra of `ℕ`. -/
noncomputable def constants : K →ₙ+* AddMonoidAlgebra K ℕ :=
  (AddMonoidAlgebra.singleZeroRingHom : K →+* AddMonoidAlgebra K ℕ)

/-- The inclusion of the constants preserves degrees, when all of `K` has degree `0` and the
variable `x` of `K[x]` has degree `2`. -/
theorem constants_mem (n : ℤ) (a : K) (ha : a ∈ trivialGrading K n) :
    constants K a ∈ gradeBy K (multiplesHom ℤ (2 : ℤ)) n := by
  by_cases hn : n = 0
  · subst hn
    have h := single_mem_gradeBy (R := K) (multiplesHom ℤ (2 : ℤ)) 0 a
    rwa [map_zero] at h
  · rw [(mem_trivialGrading_of_ne hn).1 ha, map_zero]
    exact zero_mem _

/-- The morphism `c ↦ c` from the regular module of `K` to the restriction of the regular
module of `K[x]`. -/
noncomputable def constantsHom : regular (trivialGrading K) ⟶
    (restrict (constants K) (constants_mem K)).obj
      (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))) :=
  ⟨{ toFun := fun c : K => (⟨constants K c, by
        show constants K 1 * constants K c = constants K c
        rw [← map_mul, one_mul]⟩ :
          restrictCarrier (constants K) (regular (gradeBy K (multiplesHom ℤ (2 : ℤ)))))
     map_add' := fun c c' => Subtype.ext (map_add (constants K) c c')
     map_smul' := fun a c => Subtype.ext (map_mul (constants K) a c) },
    fun n c hc => constants_mem K n c hc⟩

/-- In the module induced from `K` along `K → K[x]`, where `x` has degree `2`, the class of
`x ^ n ⊗ 1` has degree `2 n`. -/
theorem mk_single_mem_deg (n : ℕ) :
    mk (constants K) (constants_mem K) (regular (trivialGrading K)) (single n 1) (1 : K) ∈
      ((induce (constants K) (constants_mem K)).obj (regular (trivialGrading K))).deg (2 * n) := by
  have h1 : (single n 1 : AddMonoidAlgebra K ℕ) ∈ gradeBy K (multiplesHom ℤ (2 : ℤ)) (2 * n) := by
    have h := single_mem_gradeBy (R := K) (multiplesHom ℤ (2 : ℤ)) n 1
    rwa [multiplesHom_apply, nsmul_eq_mul, mul_comm] at h
  have h0 : (1 : K) ∈ (regular (trivialGrading K)).deg 0 := mem_trivialGrading_zero (1 : K)
  have h2 := mk_mem_deg (constants K) (constants_mem K) (regular (trivialGrading K)) h1 h0
  rwa [add_zero] at h2

/-- In the module induced from `K` along `K → K[x]`, the classes of the `x ^ n ⊗ 1` are not
zero: the induced module is not concentrated in one degree. -/
theorem mk_single_ne_zero [Nontrivial K] (n : ℕ) :
    mk (constants K) (constants_mem K) (regular (trivialGrading K)) (single n 1) (1 : K) ≠ 0 := by
  intro h
  have h1 := lift_mk (constants K) (constants_mem K) (constantsHom K) (single n 1) (1 : K)
  rw [h, map_zero] at h1
  have h2 : (0 : AddMonoidAlgebra K ℕ) = single n 1 * single 0 1 := h1
  rw [single_mul_single, add_zero, mul_one] at h2
  have h3 : (0 : K) = 1 := by
    simpa using congrArg (fun q : AddMonoidAlgebra K ℕ => q.coeff n) h2
  exact zero_ne_one h3

/-- In the module induced from `K` along `K → K[x]`, a constant moves across the tensor
sign. -/
theorem mk_single_mul (n : ℕ) (c c' : K) :
    mk (constants K) (constants_mem K) (regular (trivialGrading K)) (single n c) c' =
      mk (constants K) (constants_mem K) (regular (trivialGrading K)) (single n 1) (c * c') := by
  have h := mk_mul_map (constants K) (constants_mem K) (regular (trivialGrading K))
    (single n 1) c c'
  have h' : (single n 1 : AddMonoidAlgebra K ℕ) * constants K c = single n c := by
    show (single n 1 : AddMonoidAlgebra K ℕ) * single 0 c = single n c
    rw [single_mul_single, add_zero, one_mul]
  rw [h'] at h
  exact h

/-- The constant term `K[x] → K`, for `K[x]` written as the monoid algebra of `ℕ`. -/
noncomputable def constantTerm : AddMonoidAlgebra K ℕ →ₙ+* K :=
  ((AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K))).toRingHom : AddMonoidAlgebra K ℕ →+* K)

/-- The constant term preserves degrees, when the variable `x` of `K[x]` has degree `2` and
all of `K` has degree `0`: it vanishes on the elements of nonzero degree. -/
theorem constantTerm_mem (m : ℤ) (a : AddMonoidAlgebra K ℕ)
    (ha : a ∈ gradeBy K (multiplesHom ℤ (2 : ℤ)) m) : constantTerm K a ∈ trivialGrading K m := by
  by_cases hm : m = 0
  · subst hm
    exact mem_trivialGrading_zero _
  · refine (mem_trivialGrading_of_ne hm).2 ?_
    change AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K)) a = 0
    rw [AddMonoidAlgebra.lift_apply]
    refine Finset.sum_eq_zero fun n hn => ?_
    have h1 : multiplesHom ℤ (2 : ℤ) n = m := ha n hn
    have h2 : n ≠ 0 := by
      rintro rfl
      exact hm (by rw [← h1, map_zero])
    simp [h2]

/-- Restricted along the constant term `K[x] → K`, the regular module of `K` is the module
over `K[x]` on which the variable `x`, of degree `2`, acts as zero. -/
theorem single_one_smul_restrict_constantTerm
    (y : (restrict (constantTerm K) (constantTerm_mem K)).obj (regular (trivialGrading K))) :
    (single 1 1 : AddMonoidAlgebra K ℕ) • y = 0 := by
  refine incl_injective (constantTerm K) (constantTerm_mem K) (regular (trivialGrading K)) ?_
  rw [incl_smul, map_zero]
  have h : constantTerm K (single 1 1) = 0 := by
    change AddMonoidAlgebra.lift K K ℕ (powersHom K (0 : K)) (single 1 1) = 0
    simp
  rw [h, zero_smul]

/-- Restricted along the identity of `K[x]`, where `x` has degree `1`, the regular module is
`K[x]` on which `x` sends `1` to `x`. -/
theorem coe_single_one_smul_restrict_id
    (y : (restrict (NonUnitalRingHom.id (AddMonoidAlgebra K ℕ)) (fun _ _ h => h)).obj
      (regular (gradeBy K (multiplesHom ℤ (1 : ℤ))))) :
    (restrictCarrier (NonUnitalRingHom.id (AddMonoidAlgebra K ℕ))
        (regular (gradeBy K (multiplesHom ℤ (1 : ℤ))))).subtype
      ((single 1 1 : AddMonoidAlgebra K ℕ) • y) =
    (single 1 1 : AddMonoidAlgebra K ℕ) •
      (restrictCarrier (NonUnitalRingHom.id (AddMonoidAlgebra K ℕ))
        (regular (gradeBy K (multiplesHom ℤ (1 : ℤ))))).subtype y :=
  rfl

end Polynomial

end GradedModuleCatB.Restriction.Sanity
