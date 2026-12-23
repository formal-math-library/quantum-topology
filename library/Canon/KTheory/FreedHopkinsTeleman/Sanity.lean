/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.FreedHopkinsTeleman
import Canon.Lemmas.KTheory.FHT.CartanField
import Canon.Lemmas.KTheory.FHT.FactorDecomposition
import Canon.Lemmas.KTheory.FHT.LevelClasses
import Canon.Lemmas.KTheory.FHT.Multiplication.Level
import Canon.Lemmas.KTheory.FHT.Normalization
import Canon.Lemmas.KTheory.SU2Torus
import Canon.Lemmas.Lie.CompactStrata.UnitaryForm
import Canon.Lemmas.FurtherNotions.TensorLevel
import Canon.Lemmas.FurtherNotions.SimpleFactors
import Canon.Lemmas.FurtherNotions.TorusMonodromy
import Canon.Lemmas.FurtherProofs.PushForward.ConjugateTori
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.Verlinde.Numbers
import Canon.Lemmas.Verlinde.TypeA1
import Canon.Lemmas.Verlinde.TypeB2
import Canon.Lie.CompactForm.Sanity
import Canon.Verlinde.Basic.Sanity
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# Tests for `Canon.KTheory.FreedHopkinsTeleman`

* Simple factors: `SU(2)` has the one factor `A₁`, `Sp(2)` the one factor `B₂`, and every simply
  connected compact form has a decomposition; there is none that leaves the Lie algebra of the group
  or has an empty factor; the Cartan integers are the values of simple roots at simple coroots, the
  symmetrizers are proportional to the square lengths of the roots, the partition into factors is
  unique, and the factors are the simple ideals of the Lie algebra.
* Levels: a twisting has the level `k` exactly when its monodromies are `k` times the basic form,
  the invariant symmetric form for which the coroot of the highest root has square length `2`; so a
  level is unique, every level occurs, levels add under tensor products, the trivial twisting has
  level `0`, and the torus and the scale of the symmetrizers do not matter.  On `SU(2)` the level `k`
  is the monodromy `2 k` along the coroot loop, and on `Sp(2)` it is `k` times the form with the
  squares `4` and `2` on the simple coroots; on the torus of `SU(2)`, which is not simply connected,
  no twisting has a level.
* Classes of level: the vacuum is the unit; the classes are a basis of the ring; for products of
  `SU(2)` the classes are quotients of sines, with the fusion rules at every level; the fusion rules
  of `Spin(5)` and of `SU(3)` at level `1`, and the values of the vector representation of `SU(3)`.
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace Verlinde.LevelClassSanity

open QuantumGroup.CartanDatum AlcoveComplex

variable {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
  (C : ∀ j, CartanDatum (I j)) (k : J → ℕ)

/-- The class of a tuple is the product of the characters of its members. -/
theorem levelClass_apply (x : ∀ j, {x // x ∈ levelWeights (C j) (k j)})
    (σ : ∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) :
    (levelClass C k x : (∀ j, {σ // σ ∈ levelWeights (C j) (k j)}) → ℂ) σ =
      ∏ j, simpleClass (C j) (k j) (x j).1 (σ j) :=
  rfl

/-- For data of finite type the class of the zero weights, the vacuum, is the unit. -/
theorem levelClass_zero (hC : ∀ j, (C j).IsFiniteType)
    (h0 : ∀ j, (0 : I j → ℤ) ∈ levelWeights (C j) (k j)) :
    levelClass C k (fun j => ⟨0, h0 j⟩) = 1 :=
  Subtype.ext <| funext fun σ => Finset.prod_eq_one fun j _ =>
    congrFun (simpleClass_zero (C j) (k j) (hC j)) (σ j)

/-- At the level zero the class of the vacuum is the only one. -/
theorem levelClass_level_zero (x : ∀ j, {x // x ∈ levelWeights (C j) 0}) :
    levelClass C (fun _ => 0) x = 1 := by
  have hx : ∀ j, (C j).IsFiniteType ∧ (x j).1 = 0 := fun j => by
    have h := (x j).2
    rw [← Finset.mem_coe, LevelWeights.coe_eq, CartanDatum.mem_levelWeights_iff,
      (C j).corootPairing_highestRoot_eq_sum_comark] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hn : ∀ i ∈ Finset.univ, 0 ≤ ((C j).comark i : ℤ) * (x j).1 i := fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (h3 i)
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (le_antisymm h4 (Finset.sum_nonneg hn))
    exact ⟨h1, funext fun i => (mul_eq_zero.1 (h5 i (Finset.mem_univ i))).resolve_left
      (Nat.cast_ne_zero.2 ((C j).comark_pos (h1.exists_isGreatest_roots h2) i).ne')⟩
  have h0 : ∀ j, (0 : I j → ℤ) ∈ levelWeights (C j) 0 := fun j => (hx j).2 ▸ (x j).2
  rw [show x = fun j => ⟨0, h0 j⟩ from funext fun j => Subtype.ext (hx j).2]
  exact levelClass_zero C _ (fun j => (hx j).1) h0

/-- **The irreducible representations are a basis.**  For simple factors the classes of the weights
of level `k` are a basis of the Verlinde ring as an abelian group. -/
theorem exists_basis_levelClass (hC : ∀ j, (C j).IsSimple) :
    ∃ b : Module.Basis (∀ j, {x // x ∈ levelWeights (C j) (k j)}) ℤ (productRing C k),
      ∀ x, b x = levelClass C k x := by
  classical
  have hli : LinearIndependent ℤ (levelClass C k) := by
    rw [linearIndependent_iff]
    intro c hc
    let s : (∀ j, {x // x ∈ levelWeights (C j) (k j)}) → ∀ j, I j → ℤ :=
      fun x => (fun j => (x j).1) + productRho C
    have hs : Function.Injective s := fun x y h => funext fun j => Subtype.ext
      (congrFun (add_right_cancel h) j)
    have h0 : valueMap C k (c.mapDomain s) = 0 := by
      refine Eq.trans ?_ (congrArg Subtype.val hc)
      rw [valueMap, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
        AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun x _ => congrArg (c x • ·) ?_
      refine Eq.trans ?_ (valueMap_single_add_rho hC fun j => (x j).1)
      rw [valueMap, Finsupp.linearCombination_single, one_smul]
      rfl
    refine Finsupp.mapDomain_injective hs ?_
    rw [Finsupp.mapDomain_zero]
    refine eq_zero_of_valueMap_eq_zero hC (fun y hy j => ?_) h0
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hy)
    have h := (mem_levelWeights_iff_forall_wallValue_pos hC j _).1 (x j).2
    exact ⟨fun i => h (some i), sub_pos.1 (h none)⟩
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range (levelClass C k)) := fun g _ => by
    have h : g ∈ AddSubgroup.closure (Set.range (levelClass C k)) :=
      closure_range_levelClass hC ▸ AddSubgroup.mem_top g
    rwa [← Submodule.span_int_eq_addSubgroupClosure] at h
  exact ⟨Module.Basis.mk hli hsp, fun x => Module.Basis.mk_apply hli hsp x⟩

/-- For simple factors different weights have different classes. -/
theorem levelClass_injective (hC : ∀ j, (C j).IsSimple) : Function.Injective (levelClass C k) :=
  let ⟨b, hb⟩ := exists_basis_levelClass C k hC
  fun x y h => b.injective ((hb x).trans (h.trans (hb y).symm))

/-- A weight of `A₁` of level `k` is the number of its one coordinate. -/
theorem simpleClass_typeA1_eq {k : ℕ} (x : {x // x ∈ levelWeights (typeA 1) k}) :
    simpleClass (typeA 1) k x.1 = classTypeA1 k (x.1 0).toNat := by
  rw [← simpleClass_typeA1]
  congr 1
  funext i
  rw [Fin.eq_zero i, Int.toNat_of_nonneg ((mem_levelWeights_typeA1 k _).1 x.2).1]

omit [∀ j, DecidableEq (I j)] in
/-- For `SU(2) × ⋯ × SU(2)` the class of `x` at `σ` is a product of quotients of sines. -/
theorem levelClass_typeA1_apply (k : J → ℕ) (x σ : ∀ j, {x // x ∈ levelWeights (typeA 1) (k j)}) :
    (levelClass (fun _ : J => typeA 1) k x).1 σ = ∏ j,
      ((Real.sin ((((x j).1 0 : ℝ) + 1) * (Real.pi * (((σ j).1 0 : ℝ) + 1) / ((k j : ℝ) + 2))) /
        Real.sin (Real.pi * (((σ j).1 0 : ℝ) + 1) / ((k j : ℝ) + 2)) : ℝ) : ℂ) := by
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : (((x j).1 0).toNat : ℝ) = (x j).1 0 := by
    exact_mod_cast Int.toNat_of_nonneg ((mem_levelWeights_typeA1 (k j) _).1 (x j).2).1
  rw [simpleClass_typeA1_eq, classTypeA1, h]

/-- The fusion rule of `SU(2)`. -/
theorem simpleClass_typeA1_mul {k : ℕ} (x y : {x // x ∈ levelWeights (typeA 1) k}) :
    simpleClass (typeA 1) k x.1 * simpleClass (typeA 1) k y.1 =
      ∑ z : {x // x ∈ levelWeights (typeA 1) k} with |x.1 0 - y.1 0| ≤ z.1 0 ∧
        z.1 0 ≤ x.1 0 + y.1 0 ∧ x.1 0 + y.1 0 + z.1 0 ≤ 2 * k ∧ Even (x.1 0 + y.1 0 + z.1 0),
        simpleClass (typeA 1) k z.1 := by
  have hx := (mem_levelWeights_typeA1 k _).1 x.2
  have hy := (mem_levelWeights_typeA1 k _).1 y.2
  simp only [simpleClass_typeA1_eq]
  rw [classTypeA1_mul_truncated k _ _ (by omega) (by omega)]
  refine Finset.sum_bij' (fun l h => ⟨fun _ => x.1 0 + y.1 0 - 2 * l,
      (mem_levelWeights_typeA1 k _).2 (by have := Finset.mem_Icc.1 h; omega)⟩)
    (fun z _ => ((x.1 0 + y.1 0 - z.1 0) / 2).toNat) (fun l h => ?_) (fun z h => ?_)
    (fun l h => ?_) (fun z h => ?_) fun l h => ?_
  · have := Finset.mem_Icc.1 h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, abs_le.2 ⟨?_, ?_⟩, ?_, ?_,
      ⟨x.1 0 + y.1 0 - l, ?_⟩⟩ <;> dsimp only <;> omega
  · obtain ⟨h1, h2, h3, c, h4⟩ := (Finset.mem_filter.1 h).2
    have := abs_le.1 h1
    exact Finset.mem_Icc.2 (by omega)
  · dsimp only
    omega
  · obtain ⟨h1, h2, h3, c, h4⟩ := (Finset.mem_filter.1 h).2
    refine Subtype.ext (funext fun i => ?_)
    rw [Fin.eq_zero i]
    dsimp only
    omega
  · have := Finset.mem_Icc.1 h
    congr 1
    dsimp only
    omega

omit [∀ j, DecidableEq (I j)] in
/-- **The fusion rules of `SU(2) × ⋯ × SU(2)`.**  The product of the classes of `x` and `y` is the
sum of the classes of the weights `z` whose members `z_j` satisfy the triangle inequalities with
`x_j` and `y_j`, have an even sum with them, and a sum of at most `2 k_j`: the last condition cuts
the Clebsch–Gordan rule off. -/
theorem levelClass_typeA1_mul [DecidableEq J] (k : J → ℕ)
    (x y : ∀ j, {x // x ∈ levelWeights (typeA 1) (k j)}) :
    levelClass (fun _ : J => typeA 1) k x * levelClass (fun _ : J => typeA 1) k y =
      ∑ z with ∀ j, |(x j).1 0 - (y j).1 0| ≤ (z j).1 0 ∧ (z j).1 0 ≤ (x j).1 0 + (y j).1 0 ∧
        (x j).1 0 + (y j).1 0 + (z j).1 0 ≤ 2 * k j ∧ Even ((x j).1 0 + (y j).1 0 + (z j).1 0),
        levelClass (fun _ : J => typeA 1) k z := by
  let s (j : J) : Finset {x // x ∈ levelWeights (typeA 1) (k j)} :=
    Finset.univ.filter fun z => |(x j).1 0 - (y j).1 0| ≤ z.1 0 ∧ z.1 0 ≤ (x j).1 0 + (y j).1 0 ∧
      (x j).1 0 + (y j).1 0 + z.1 0 ≤ 2 * k j ∧ Even ((x j).1 0 + (y j).1 0 + z.1 0)
  rw [show (Finset.univ.filter _) = Fintype.piFinset s by ext z; simp [s]]
  refine Subtype.ext (funext fun σ => ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  refine Eq.trans ?_ (Finset.prod_univ_sum s
    fun j z => simpleClass (typeA 1) (k j) z.1 (σ j))
  refine (Finset.prod_mul_distrib).symm.trans (Finset.prod_congr rfl fun j _ => ?_)
  exact (congrFun (simpleClass_typeA1_mul (x j) (y j)) (σ j)).trans (Finset.sum_apply _ _ _)

/-- **A group whose Coxeter number is not the dual one.**  `Spin(5)` has `h = 4` and `h^∨ = 3`.  At
the level `1` the classes `S` of the spin and `V` of the vector representation have the fusion rules
of the Ising model; the adjoint representation in the square of `S` has level `2` and is cut off. -/
theorem exists_levelClass_typeB2 :
    ∃ S V : ∀ _ : Unit, {x // x ∈ levelWeights typeB2 1}, (S ()).1 = ![1, 0] ∧ (V ()).1 = ![0, 1] ∧
      levelClass (fun _ => typeB2) (fun _ => 1) S * levelClass (fun _ => typeB2) (fun _ => 1) S =
        1 + levelClass (fun _ => typeB2) (fun _ => 1) V ∧
      levelClass (fun _ => typeB2) (fun _ => 1) V * levelClass (fun _ => typeB2) (fun _ => 1) S =
        levelClass (fun _ => typeB2) (fun _ => 1) S ∧
      levelClass (fun _ => typeB2) (fun _ => 1) V *
      levelClass (fun _ => typeB2) (fun _ => 1) V = 1 := by
  have hS : ![1, 0] ∈ levelWeights typeB2 1 := by rw [levelWeights_typeB2_one]; decide
  have hV : ![0, 1] ∈ levelWeights typeB2 1 := by rw [levelWeights_typeB2_one]; decide
  have key :
      ∀ (x) (hx : x ∈ levelWeights typeB2 1) (σ : ∀ _ : Unit, {σ // σ ∈ levelWeights typeB2 1}),
      (levelClass (fun _ : Unit => typeB2) (fun _ => 1) (fun _ => ⟨x, hx⟩)).1 σ =
        simpleClass typeB2 1 x (σ ()) := fun x _ σ =>
    Fintype.prod_unique fun j => simpleClass typeB2 1 x (σ j)
  refine ⟨fun _ => ⟨_, hS⟩, fun _ => ⟨_, hV⟩, rfl, rfl, ?_, ?_, ?_⟩ <;>
    refine Subtype.ext (funext fun σ => ?_)
  · exact (congrArg₂ (· * ·) (key _ hS σ) (key _ hS σ)).trans
      ((congrFun simpleClass_typeB2_level_one_spin_mul_spin (σ ())).trans
        (congrArg (1 + ·) (key _ hV σ).symm))
  · exact (congrArg₂ (· * ·) (key _ hV σ) (key _ hS σ)).trans
      ((congrFun simpleClass_typeB2_level_one_fusion.2 (σ ())).trans (key _ hS σ).symm)
  · exact (congrArg₂ (· * ·) (key _ hV σ) (key _ hV σ)).trans
      (congrFun simpleClass_typeB2_level_one_fusion.1 (σ ()))

/-- At the level `1` the classes `V` and `W` of the vector representation of `SU(3)` and of its
dual, which are different, and the unit are a group with three elements. -/
theorem exists_levelClass_typeA2 :
    ∃ V W : ∀ _ : Unit, {x // x ∈ levelWeights (typeA 2) 1},
      (V ()).1 = ![1, 0] ∧ (W ()).1 = ![0, 1] ∧
      levelClass (fun _ => typeA 2) (fun _ => 1) V ≠ levelClass (fun _ => typeA 2) (fun _ => 1) W ∧
      levelClass (fun _ => typeA 2) (fun _ => 1) V *
      levelClass (fun _ => typeA 2) (fun _ => 1) W = 1 ∧
      levelClass (fun _ => typeA 2) (fun _ => 1) V * levelClass (fun _ => typeA 2) (fun _ => 1) V =
        levelClass (fun _ => typeA 2) (fun _ => 1) W := by
  have hV : ![1, 0] ∈ levelWeights (typeA 2) 1 := by rw [levelWeights_typeA2_one]; decide
  have hW : ![0, 1] ∈ levelWeights (typeA 2) 1 := by rw [levelWeights_typeA2_one]; decide
  have key : ∀ (x) (hx : x ∈ levelWeights (typeA 2) 1)
      (σ : ∀ _ : Unit, {σ // σ ∈ levelWeights (typeA 2) 1}),
      (levelClass (fun _ : Unit => typeA 2) (fun _ => 1) (fun _ => ⟨x, hx⟩)).1 σ =
        simpleClass (typeA 2) 1 x (σ ()) := fun x _ σ =>
    Fintype.prod_unique fun j => simpleClass (typeA 2) 1 x (σ j)
  refine ⟨fun _ => ⟨_, hV⟩, fun _ => ⟨_, hW⟩, rfl, rfl, fun h => ?_, ?_, ?_⟩
  · refine simpleClass_typeA2_level_one_ne (funext fun σ => ?_)
    have := congrFun (congrArg Subtype.val h) fun _ => σ
    rwa [key, key] at this
  · refine Subtype.ext (funext fun σ => ?_)
    exact (congrArg₂ (· * ·) (key _ hV σ) (key _ hW σ)).trans
      (congrFun simpleClass_typeA2_level_one_fusion.1 (σ ()))
  · refine Subtype.ext (funext fun σ => ?_)
    exact (congrArg₂ (· * ·) (key _ hV σ) (key _ hV σ)).trans
      ((congrFun simpleClass_typeA2_level_one_fusion.2.1 (σ ())).trans (key _ hW σ).symm)

/-- At the level `1` the class of the vector representation of `SU(3)` has the value
`e^(2 π i (b - a) / 3)` at the weight `(a, b)`. -/
theorem levelClass_typeA2_apply (V : ∀ _ : Unit, {x // x ∈ levelWeights (typeA 2) 1})
    (hV : (V ()).1 = ![1, 0]) (σ : ∀ _ : Unit, {σ // σ ∈ levelWeights (typeA 2) 1}) :
    (levelClass (fun _ : Unit => typeA 2) (fun _ => 1) V).1 σ =
      Complex.exp (2 * Real.pi * Complex.I * (((σ ()).1 1 - (σ ()).1 0 : ℤ) : ℂ) / 3) := by
  rw [← simpleClass_typeA2_level_one, ← hV]
  exact Fintype.prod_unique fun j => simpleClass (typeA 2) 1 (V j).1 (σ j)

end Verlinde.LevelClassSanity

namespace KTheory.ConjugationTwisting.LevelSanity

open LieAlgebra Sl2Chevalley SpecialLinear QuantumGroup.CartanDatum SU2Torus

/-- `SU(2)` with the inclusion of `sl₂` has one simple factor, of type `A₁`. -/
theorem isFactorDecomposition_su :
    IsFactorDecomposition (cartan ℂ) base (fun _ : Fin 1 => typeA 1) numbering where
  isFiniteType _ := typeA1_isFiniteType_and_isIndecomposable.1
  isIndecomposable _ := typeA1_isFiniteType_and_isIndecomposable.2
  pairing_eq j i i' := by
    rw [Subsingleton.elim i' i, RootPairing.pairing_same, Verlinde.TypeA1.cartan_apply]
    norm_num
  pairing_eq_zero j j' i i' hj := absurd (Subsingleton.elim j j') hj

/-- It is adapted to `SU(2)`: the coroot is in `i` times the Lie algebra of the group. -/
theorem isAdaptedDecomposition_su :
    IsAdaptedDecomposition su incl (cartan ℂ) base (fun _ : Fin 1 => typeA 1) numbering :=
  ⟨isFactorDecomposition_su, coroot_mem_su⟩

/-- With `i` times the inclusion it is not adapted: the coroot leaves the Lie algebra of the
group. -/
theorem not_isAdaptedDecomposition_I :
    ¬ IsAdaptedDecomposition su (Complex.I • incl) (cartan ℂ) base (fun _ : Fin 1 => typeA 1)
      numbering := by
  intro hd
  have h := hd.coroot_mem ⟨0, 0⟩
  rw [coroot_numbering, LinearMap.smul_apply, smul_comm, turn_eq, matrixSubmonoid_su,
    Gauge.mem_lieAlgebra_specialUnitaryGroup_iff] at h
  have h0 := congrFun (congrFun h.1 0) 0
  simp [Complex.ext_iff] at h0
  linarith [Real.pi_pos]

/-- An extra empty factor is not allowed. -/
theorem not_isFactorDecomposition_emptyFactor
    (C : ∀ j : Fin 2, CartanDatum (Fin (![1, 0] j)))
    (e : (Σ j : Fin 2, Fin (![1, 0] j)) ≃ ↥base.support) :
    ¬ IsFactorDecomposition (cartan ℂ) base C e := fun hd =>
  let ⟨i⟩ := (hd.isIndecomposable 1).1
  i.elim0

section General

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} {I : J → Type*}
  [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- The Cartan integer `a i i'` is the value of `α_{i'}` at the coroot of `α_i`. -/
theorem root_coroot_eq_cartan (hd : IsFactorDecomposition H b C e) (j : J) (i i' : I j) :
    (rootSystem H).root (e ⟨j, i'⟩ : H.root) ((rootSystem H).coroot (e ⟨j, i⟩ : H.root)) =
      ((C j).cartan i i' : ℂ) := by
  rw [← hd.pairing_eq j i i']
  exact (rootSystem H).root_coroot_eq_pairing _ _

/-- Every simply connected compact form has a decomposition into simple factors, for a Cartan
subalgebra whose coroots are in `i` times the Lie algebra of the group. -/
theorem exists_decomposition (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (r : ℕ) (N : Fin r → ℕ)
      (C : ∀ j, CartanDatum (Fin (N j))) (e : (Σ j, Fin (N j)) ≃ ↥b.support),
      IsFactorDecomposition H b C e ∧ ∀ x, (2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot (e x : H.root) : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G) :=
  let ⟨H, hH, hT, b, r, N, C, e, h⟩ := exists_isFactorDecomposition hG
  ⟨H, hH, hT, b, r, N, C, e, h.toIsFactorDecomposition, h.coroot_mem⟩

/-- No factor is empty. -/
theorem nonempty_factor (hd : IsFactorDecomposition H b C e) (j : J) : Nonempty (I j) :=
  (hd.isIndecomposable j).1

/-- Simple roots in one factor of a decomposition are in one factor of every other one, so the
partition of the simple roots into the factors is unique. -/
theorem sameFactor {J' : Type*} {I' : J' → Type*} [∀ j, Fintype (I' j)]
    {C' : ∀ j, CartanDatum (I' j)} {e' : (Σ j, I' j) ≃ ↥b.support}
    (hd : IsFactorDecomposition H b C e) (hd' : IsFactorDecomposition H b C' e')
    (j : J) (i i' : I j) : (e'.symm (e ⟨j, i⟩)).1 = (e'.symm (e ⟨j, i'⟩)).1 := by
  classical
  let S : Finset (I j) :=
    Finset.univ.filter fun l => (e'.symm (e ⟨j, l⟩)).1 = (e'.symm (e ⟨j, i⟩)).1
  have hS : S = Finset.univ := (hd.isIndecomposable j).2 S ⟨i, by simp [S]⟩ fun l hl l' hl' => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    obtain ⟨⟨a, u⟩, hu⟩ := e'.surjective (e ⟨j, l⟩)
    obtain ⟨⟨a', u'⟩, hu'⟩ := e'.surjective (e ⟨j, l'⟩)
    rw [← hu, Equiv.symm_apply_apply] at hl
    rw [← hu', Equiv.symm_apply_apply] at hl'
    have h0 := hd'.pairing_eq_zero a a' u u' fun h => hl' (h ▸ hl)
    rw [hu, hu', hd.pairing_eq j l l'] at h0
    exact_mod_cast h0
  have h := hS.symm ▸ Finset.mem_univ i'
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
  exact h.symm

/-- The symmetrizers of a factor are proportional to the square lengths of its simple roots, for
every invariant form. -/
theorem d_mul_form_root (hd : IsFactorDecomposition H b C e) (B : (rootSystem H).InvariantForm)
    (j : J) (i i' : I j) :
    (C j).d i' * B.form ((rootSystem H).root (e ⟨j, i⟩)) ((rootSystem H).root (e ⟨j, i⟩)) =
      (C j).d i * B.form ((rootSystem H).root (e ⟨j, i'⟩)) ((rootSystem H).root (e ⟨j, i'⟩)) := by
  classical
  let q (l : I j) : ℂ := B.form ((rootSystem H).root (e ⟨j, l⟩)) ((rootSystem H).root (e ⟨j, l⟩))
  let S : Finset (I j) := Finset.univ.filter fun l => (C j).d l * q i = (C j).d i * q l
  have hS : S = Finset.univ := (hd.isIndecomposable j).2 S ⟨i, by simp [S]⟩ fun l hl l' hl' => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
    by_contra hne
    have h1 : ((C j).cartan l l' : ℂ) * q l = (C j).cartan l' l * q l' := by
      rw [← hd.pairing_eq, ← hd.pairing_eq]
      exact B.pairing_mul_eq_pairing_mul_swap _ _
    have h2 : ((C j).d l : ℂ) * (C j).cartan l l' = (C j).d l' * (C j).cartan l' l := by
      exact_mod_cast (C j).symm l l'
    have h3 : ((C j).d l : ℂ) ≠ 0 := by exact_mod_cast ((C j).d_pos l).ne'
    have h4 : ((C j).cartan l l' : ℂ) ≠ 0 := by exact_mod_cast hne
    refine hl' (mul_left_cancel₀ (mul_ne_zero h3 h4) ?_)
    linear_combination ((C j).d l' * (C j).cartan l l' : ℂ) * hl + (C j).d l' * (C j).d i * h1 -
      (C j).d i * q l' * h2
  have h := hS.symm ▸ Finset.mem_univ i'
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using h

/-- **The factors are the simple ideals of the Lie algebra:** each factor `j` has a simple ideal,
whose simple roots are those of `j`, and every minimal ideal is one of these. -/
theorem exists_simpleIdeals (hd : IsFactorDecomposition H b C e) :
    ∃ F : J ≃ {A : LieIdeal ℂ L // IsAtom A}, ∀ j, LieAlgebra.IsSimple ℂ (F j).1 ∧
      ∀ x, (e x : H.root) ∈ (F j).1.rootSet ↔ x.1 = j :=
  FurtherNotions.SimpleFactors.exists_equiv_isAtom hd

/-- **A semisimple Lie algebra is simple exactly when it has one simple factor.** -/
theorem isSimple_iff (hd : IsFactorDecomposition H b C e) :
    LieAlgebra.IsSimple ℂ L ↔ Nonempty (Unique J) := by
  obtain ⟨F, hF⟩ := exists_simpleIdeals hd
  constructor
  · intro h
    have hu : Unique {A : LieIdeal ℂ L // IsAtom A} :=
      ⟨⟨⟨⊤, isAtom_top⟩⟩, fun A => Subtype.ext
        ((IsSimple.eq_bot_or_eq_top A.1).resolve_left A.2.1)⟩
    exact ⟨F.unique⟩
  · rintro ⟨hJ⟩
    have htop : (F default).1 = ⊤ := by
      rw [← IsSemisimple.sSup_atoms_eq_top (R := ℂ) (L := L)]
      refine le_antisymm (le_sSup (F default).2) (sSup_le fun A hA => ?_)
      obtain ⟨j, hj⟩ := F.surjective ⟨A, hA⟩
      rw [hJ.uniq j] at hj
      exact (congrArg Subtype.val hj).ge
    refine ⟨fun A => ?_, fun h =>
      (hF default).1.non_abelian ⟨fun x y => Subtype.ext (h.trivial x.1 y.1)⟩⟩
    have h := (F default).2.le_iff (x := A)
    rw [htop] at h
    exact h.1 le_top

end General

/-! ### Levels -/

section Levels

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {J : Type*} [Fintype J]
  {I : J → Type*} [∀ j, Fintype (I j)] {C : ∀ j, CartanDatum (I j)}
  {e : (Σ j, I j) ≃ ↥b.support} {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]

omit [Fintype J] in
/-- The square length of the highest root of a factor is not zero. -/
theorem rootNorm_highestRoot_ne_zero (hd : IsFactorDecomposition H b C e) (j : J) :
    ((C j).rootNorm (C j).highestRoot : ℝ) ≠ 0 := by
  exact_mod_cast ((C j).rootNorm_pos_of_mem_roots
    ((hd.isFiniteType j).isGreatest_highestRoot (hd.isIndecomposable j)).1).ne'

/-- A twisting has at most one level. -/
theorem level_unique {τ : CompactOperatorBundle G (Conjugation G) K P} {k k' : J → ℤ}
    (h : HasLevel φ H C e τ k) (h' : HasLevel φ H C e τ k') : k = k' := by
  classical
  have hd := h.isFactorDecomposition
  obtain ⟨a, ha, hk⟩ := h.exists_torus
  obtain ⟨a', ha', hk'⟩ := h'.exists_torus
  obtain rfl : a = a' := funext fun y => Subtype.ext (Subtype.ext ((ha y).trans (ha' y).symm))
  funext j
  obtain ⟨i⟩ := (hd.isIndecomposable j).1
  have he := congrFun ((hk ⟨j, i⟩).unique (hk' ⟨j, i⟩)) ⟨j, i⟩
  simp only [hd.pairingIn_eq, (C j).cartan_diag] at he
  have hd0 : ((C j).d i : ℝ) ≠ 0 := by exact_mod_cast ((C j).d_pos i).ne'
  have hn := rootNorm_highestRoot_ne_zero hd j
  push_cast at he
  field_simp at he
  exact_mod_cast he

open Classical in
/-- The number `B x x'` is the monodromy of `τ` along the loop of the simple coroot `x` at the
simple coroot `x'`. -/
def IsMonodromyForm (φ : L →ₗ[ℂ] Matrix n n ℂ) (e : (Σ j, I j) ≃ ↥b.support)
    (τ : CompactOperatorBundle G (Conjugation G) K P) (B : (Σ j, I j) → (Σ j, I j) → ℝ) : Prop :=
  ∃ a : ((Σ j, I j) → ℝ) → G,
    (∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))) ∧
    ∀ x, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single x s))) (B x)

/-- The monodromies of a twisting are unique. -/
theorem IsMonodromyForm.unique {τ : CompactOperatorBundle G (Conjugation G) K P}
    {B B' : (Σ j, I j) → (Σ j, I j) → ℝ} (h : IsMonodromyForm φ e τ B)
    (h' : IsMonodromyForm φ e τ B') : B = B' := by
  obtain ⟨a, ha, hk⟩ := h
  obtain ⟨a', ha', hk'⟩ := h'
  obtain rfl : a = a' := funext fun y => Subtype.ext (Subtype.ext ((ha y).trans (ha' y).symm))
  exact funext fun x => (hk x).unique (hk' x)

/-- **The basic form.** -/
theorem hasLevel_iff_basicForm (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (hd : IsFactorDecomposition H b C e) (τ : CompactOperatorBundle G (Conjugation G) K P)
    (k : J → ℤ) :
    let c (j : J) (i : I j) : ℝ :=
      2 * (C j).highestRoot i * (C j).d i / (C j).rootNorm (C j).highestRoot
    HasLevel φ H C e τ k ↔ ∃ B : (Σ j, I j) → (Σ j, I j) → ℝ, IsMonodromyForm φ e τ B ∧
      (∀ x x', B x x' = B x' x) ∧ (∀ x x', x.1 ≠ x'.1 → B x x' = 0) ∧
      (∀ j i l, 2 * B ⟨j, i⟩ ⟨j, l⟩ = (C j).cartan l i * B ⟨j, i⟩ ⟨j, i⟩) ∧
      ∀ j, ∑ i, ∑ l, c j i * c j l * B ⟨j, i⟩ ⟨j, l⟩ = 2 * k j := by
  classical
  intro c
  have hd0 : ∀ j (i : I j), ((C j).d i : ℝ) ≠ 0 :=
    fun j i => by exact_mod_cast ((C j).d_pos i).ne'
  have hs : ∀ j (i l : I j), ((C j).d i : ℝ) * (C j).cartan i l = (C j).d l * (C j).cartan l i :=
    fun j i l => by exact_mod_cast (C j).symm i l
  have hN := rootNorm_highestRoot_ne_zero hd
  have hnorm : ∀ j, ((C j).rootNorm (C j).highestRoot : ℝ) =
      ∑ i, ∑ l, (C j).highestRoot i * (C j).highestRoot l *
        ((C j).d i * (C j).cartan i l : ℝ) := fun j => by
    simp only [rootNorm, form, toWeight, simpleRoot, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  -- the form with the value `m * a i l / d l` gives the coroot of the highest root this length
  have hsum : ∀ (j : J) (m : ℝ), ∑ i, ∑ l, c j i * c j l * (m * (C j).cartan i l / (C j).d l) =
      4 * m / (C j).rootNorm (C j).highestRoot := fun j m => by
    calc _ = ∑ i, ∑ l, (4 * m / (C j).rootNorm (C j).highestRoot ^ 2) *
          ((C j).highestRoot i * (C j).highestRoot l * ((C j).d i * (C j).cartan i l)) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
          have := hd0 j l
          have := hN j
          simp only [c]
          field_simp
          ring
      _ = _ := by
          simp only [← Finset.mul_sum]
          rw [← hnorm]
          have := hN j
          field_simp
  constructor
  · intro h
    obtain ⟨a, ha, hk⟩ := h.exists_torus
    refine ⟨fun x y => k y.1 * (rootSystem H).pairingIn ℤ (e y : H.root) (e x : H.root) *
      (C y.1).rootNorm (C y.1).highestRoot / (2 * (C y.1).d y.2), ⟨a, ha, fun x => ?_⟩, ?_, ?_,
      fun j i l => ?_, fun j => ?_⟩
    · convert hk x
    · rintro ⟨j, i⟩ ⟨j', l⟩
      rcases eq_or_ne j j' with rfl | hne
      · simp only [hd.pairingIn_eq]
        have := hd0 j i
        have := hd0 j l
        field_simp
        linear_combination (k j : ℝ) * (C j).rootNorm (C j).highestRoot * hs j i l
      · dsimp only
        rw [hd.pairingIn_eq_zero hne, hd.pairingIn_eq_zero hne.symm]
        simp
    · rintro ⟨j, i⟩ ⟨j', l⟩ hne
      dsimp only
      rw [hd.pairingIn_eq_zero hne]
      simp
    · simp only [hd.pairingIn_eq, (C j).cartan_diag]
      have := hd0 j i
      have := hd0 j l
      push_cast
      field_simp
      linear_combination (k j : ℝ) * (C j).rootNorm (C j).highestRoot * hs j i l
    · have h1 := hsum j (k j * (C j).rootNorm (C j).highestRoot / 2)
      have h2 : 4 * (k j * (C j).rootNorm (C j).highestRoot / 2) /
          (C j).rootNorm (C j).highestRoot = (2 * k j : ℝ) := by
        have := hN j
        field_simp
        ring
      rw [← h2, ← h1]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [hd.pairingIn_eq]
      have := hd0 j l
      field_simp
  · rintro ⟨B, ⟨a, ha, hB⟩, hsymm, hzero, hinv, hlen⟩
    refine ⟨hG, hd, a, ha, fun x => ?_⟩
    -- on one factor the square lengths of the coroots are inversely proportional to the `d i`
    have hq : ∀ j (i l : I j), (C j).d l * B ⟨j, l⟩ ⟨j, l⟩ = (C j).d i * B ⟨j, i⟩ ⟨j, i⟩ := by
      intro j i
      let S : Finset (I j) := Finset.univ.filter fun l =>
        (C j).d l * B ⟨j, l⟩ ⟨j, l⟩ = (C j).d i * B ⟨j, i⟩ ⟨j, i⟩
      have hS : S = Finset.univ := (hd.isIndecomposable j).2 S ⟨i, by simp [S]⟩
        fun l hl l' hl' => by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hl hl'
          by_contra hne
          refine hl' (Eq.trans ?_ hl)
          have h1 : ((C j).cartan l' l : ℝ) * B ⟨j, l⟩ ⟨j, l⟩ =
              (C j).cartan l l' * B ⟨j, l'⟩ ⟨j, l'⟩ := by
            rw [← hinv j l l', ← hinv j l' l, hsymm]
          have h4 : ((C j).cartan l l' : ℝ) ≠ 0 := by exact_mod_cast hne
          refine mul_left_cancel₀ h4 ?_
          linear_combination -((C j).d l' : ℝ) * h1 - B ⟨j, l⟩ ⟨j, l⟩ * hs j l l'
      intro l
      have h := hS.symm ▸ Finset.mem_univ l
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using h
    obtain ⟨j, i⟩ := x
    convert hB ⟨j, i⟩ using 1
    funext ⟨j', l⟩
    rcases eq_or_ne j j' with rfl | hne
    · obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ i' l : I j,
          B ⟨j, i'⟩ ⟨j, l⟩ = m * (C j).cartan i' l / (C j).d l :=
        ⟨(C j).d i * B ⟨j, i⟩ ⟨j, i⟩ / 2, fun i' l => by
          have := hd0 j l
          rw [← hq j i i']
          field_simp
          linear_combination (C j).d l * hinv j i' l - B ⟨j, i'⟩ ⟨j, i'⟩ * hs j i' l⟩
      have h2 := hlen j
      simp only [hm, hsum] at h2
      rw [hm, hd.pairingIn_eq]
      have := hN j
      have := hd0 j l
      field_simp at h2 ⊢
      linear_combination -((C j).cartan i l : ℝ) / 2 * h2
    · rw [hzero _ _ hne, hd.pairingIn_eq_zero hne]
      simp

/-- **The trivial twisting has level zero.** -/
theorem hasLevel_trivial (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    HasLevel φ H C e (trivialTwisting G (Conjugation G) K) 0 := by
  classical
  obtain ⟨B, σ, hB, hpt⟩ := h.exists_isFactorFrame hG
  have hF := hB.toIsCompactFrame
  refine ⟨hG, h.toIsFactorDecomposition, hF.torusElement,
    fun y => (hF.toMatrix_torusElement y).trans (hpt y), fun x => ?_⟩
  have h1 : hF.torusElement (Pi.single x 1) = 1 := by
    rw [← hF.torusElement_intCast (Pi.single x 1)]
    congr 1
    funext y
    rcases eq_or_ne y x with rfl | hne
    · simp
    · simp [Pi.single_eq_of_ne hne]
  have h0 : hF.torusElement (Pi.single x 0) = 1 := by
    rw [← hF.torusElement_intCast 0]
    simp
    rfl
  convert hasLoopMonodromy_trivialTwisting (K := K) hF.torusElement
    (fun s => Conjugation.mk (hF.torusElement (Pi.single x s)))
    (hF.continuous_torusElement.comp
      (continuous_single (A := fun _ : (Σ j, I j) => ℝ) x))
    (congrArg Conjugation.mk (h1.trans h0.symm)) fun y s => ?_ using 1
  · exact funext fun y => by simp
  · show hF.torusElement y * hF.torusElement _ * (hF.torusElement y)⁻¹ = hF.torusElement _
    rw [← hF.torusElement_add, add_comm, hF.torusElement_add, mul_inv_cancel_right]

/-- The Cartan datum with every symmetrizer multiplied by `m`. -/
def scale {ι : Type*} (C : CartanDatum ι) (m : ℕ) (hm : 0 < m) : CartanDatum ι where
  cartan := C.cartan
  d i := m * C.d i
  cartan_diag := C.cartan_diag
  cartan_nonpos := C.cartan_nonpos
  d_pos i := Nat.mul_pos hm (C.d_pos i)
  symm i j := by
    push_cast
    linear_combination (m : ℤ) * C.symm i j

/-- The level does not change with the scale of the symmetrizers. -/
theorem hasLevel_scale_iff (m : ℕ) (hm : 0 < m)
    (τ : CompactOperatorBundle G (Conjugation G) K P) (k : J → ℤ) :
    HasLevel φ H (fun j => scale (C j) m hm) e τ k ↔ HasLevel φ H C e τ k := by
  have h (j : J) : (scale (C j) m hm).IsMultiple (C j) m := ⟨rfl, fun _ => rfl, hm⟩
  exact (hasLevel_iff_of_isMultiple h).symm

/-- **Roots of two lengths.**  For a group of type `B₂`, as `Sp(2)`, a twisting has the level `k`
exactly when its monodromies along the coroots of the short and the long simple root are `k` times
the basic form on these coroots, whose square lengths are `4` and `2`. -/
theorem hasLevel_typeB2_iff (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {e : (Σ _ : Fin 1, Fin 2) ≃ ↥b.support} (hd : IsFactorDecomposition H b (fun _ => typeB2) e)
    (τ : CompactOperatorBundle G (Conjugation G) K P) (k : Fin 1 → ℤ) :
    HasLevel φ H (fun _ => typeB2) e τ k ↔ IsMonodromyForm φ e τ fun x y =>
      (![![4 * k 0, -2 * k 0], ![-2 * k 0, 2 * k 0]] : Fin 2 → Fin 2 → ℤ) x.2 y.2 := by
  have hl : ∀ x y : Σ _ : Fin 1, Fin 2, (k y.1 : ℝ) *
      (rootSystem H).pairingIn ℤ (e y : H.root) (e x : H.root) *
        typeB2.rootNorm typeB2.highestRoot / (2 * typeB2.d y.2) =
      (![![4 * k 0, -2 * k 0], ![-2 * k 0, 2 * k 0]] : Fin 2 → Fin 2 → ℤ) x.2 y.2 := by
    rintro ⟨j, i⟩ ⟨j', l⟩
    obtain rfl := Subsingleton.elim j j'
    have hc : typeB2.cartan i l = (![![2, -2], ![-1, 2]] : Fin 2 → Fin 2 → ℤ) i l := by
      fin_cases i <;> fin_cases l <;> rfl
    have hl : typeB2.d l = (![1, 2] : Fin 2 → ℕ) l := by fin_cases l <;> rfl
    rw [hd.pairingIn_eq, Verlinde.TypeB2.rootNorm_highestRoot, hc, hl, Fin.eq_zero j]
    fin_cases i <;> fin_cases l <;> simp <;> ring
  constructor
  · rintro ⟨-, -, a, ha, hk⟩
    refine ⟨a, ha, fun x => ?_⟩
    convert hk x using 1
    exact funext fun y => (hl x y).symm
  · rintro ⟨a, ha, hm⟩
    refine ⟨hG, hd, a, ha, fun x => ?_⟩
    convert hm x using 1
    exact funext fun y => hl x y

end Levels

/-- **Every level occurs.**  A compact, simply connected group has for each family of integers a
twisting of this level with an isomorphism over the multiplication, as the twistings that are
transgressed from the classifying space have one. -/
theorem exists_hasLevel {n L J : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {C : ∀ j, CartanDatum (I j)}
    {e : (Σ j, I j) ≃ ↥b.support} (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (k : J → ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G (Conjugation G) K P),
      HasLevel φ H C e τ k ∧ Nonempty (MultiplicationIso τ) :=
  exists_multiplicative_twisting h hG k

/-- **The level does not depend on the torus.**  The simple roots of any other maximal torus can be
numbered by the same Cartan data so that every twisting has the same level for both tori. -/
theorem exists_hasLevel_conj {n L J : Type} [Fintype n] [DecidableEq n] [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
    {H H' : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H' L] {b : (rootSystem H).Base}
    {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
    (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) (b' : (rootSystem H').Base)
    (hb' : ∀ a ∈ b'.support, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H').coroot a : H') ∈ Gauge.lieAlgebra (matrixSubmonoid G)) :
    ∃ e' : (Σ j, I j) ≃ ↥b'.support, IsAdaptedDecomposition G φ H' b' C e' ∧
      ∀ {K P : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        [Nontrivial K] [TopologicalSpace P] [MulAction G P]
        (τ : CompactOperatorBundle G (Conjugation G) K P) (k : J → ℤ),
        HasLevel φ H C e τ k ↔ HasLevel φ H' C e' τ k := by
  have hb : ∀ a ∈ b.support, (2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot a : H) ∈ Gauge.lieAlgebra (matrixSubmonoid G) := fun a ha => by
    simpa using h.coroot_mem (e.symm ⟨a, ha⟩)
  obtain ⟨u, f, hf, hp⟩ := exists_conj_coroot hG b b' hb hb'
  have h' : IsFactorDecomposition H' b' C (e.trans f) := ⟨h.isFiniteType, h.isIndecomposable,
    fun j i i' => (hp _ _).trans (h.pairing_eq j i i'),
    fun j j' i i' hj => (hp _ _).trans (h.pairing_eq_zero j j' i i' hj)⟩
  refine ⟨e.trans f, ⟨h', fun x => hb' _ (f (e x)).2⟩, fun τ k => ⟨fun hk => hk.conj hf h',
    fun hk => ?_⟩⟩
  have he : (e.trans f).trans f.symm = e := by ext; simp
  refine he ▸ hk.conj (u := u⁻¹) (f := f.symm) (fun a => ?_) (he.symm ▸ h.toIsFactorDecomposition)
  have ha := hf (f.symm a)
  rw [Equiv.apply_symm_apply] at ha
  rw [ha, toMatrix_inv, star_star]
  simp only [mul_assoc, star_toMatrix_mul, mul_one]
  rw [← mul_assoc, star_toMatrix_mul, one_mul]

set_option synthInstance.maxHeartbeats 40000 in
/-- **Levels add**: a tensor product of two twistings, the pull-back of their exterior product to
the diagonal, has the sum of their levels. -/
theorem hasLevel_tensor {n L J K₁ K₂ K P₁ P₂ P : Type} [Fintype n] [DecidableEq n] [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L] [Fintype J] {I : J → Type}
    [∀ j, Fintype (I j)] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ}
    {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
    {b : (rootSystem H).Base} {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
    [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G (Conjugation G) K₁ P₁}
    {τ₂ : CompactOperatorBundle G (Conjugation G) K₂ P₂}
    {τ : CompactOperatorBundle G (Conjugation G × Conjugation G) K P}
    (ν : CompactOperatorBundle.Pairing τ₁ τ₂ τ ⟨.id _, fun _ _ => rfl⟩) {k₁ k₂ : J → ℤ}
    (h₁ : HasLevel φ H C e τ₁ k₁) (h₂ : HasLevel φ H C e τ₂ k₂) :
    HasLevel φ H C e (τ.pullback (⟨(ContinuousMap.id _).prodMk (.id _), fun _ _ => rfl⟩ :
      EquivariantMap G (Conjugation G) (Conjugation G × Conjugation G))) (k₁ + k₂) :=
  FurtherNotions.TensorMonodromy.hasLevel_tensor ν h₁ h₂

/-- The group `SU(2)` is a simply connected compact form of `sl₂`. -/
theorem isSimplyConnectedCompactForm_su :
    IsSimplyConnectedCompactForm (matrixSubmonoid su) incl := by
  rw [matrixSubmonoid_su]
  exact CompactFormSanity.isSimplyConnectedCompactForm_specialUnitaryGroup_two

/-- On `SU(2)` the trivial twisting has the level `0` and no other. -/
theorem hasLevel_trivial_su_iff (k : Fin 1 → ℤ) :
    HasLevel incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering
      (trivialTwisting su (Conjugation su) ℂ) k ↔ k = 0 := by
  have h0 := hasLevel_trivial (K := ℂ) isAdaptedDecomposition_su isSimplyConnectedCompactForm_su
  exact ⟨fun h => level_unique h h0, fun h => h ▸ h0⟩

/-- An extra empty factor is not allowed, so that the level is unique. -/
theorem not_hasLevel_emptyFactor (C : ∀ j : Fin 2, CartanDatum (Fin (![1, 0] j)))
    (e : (Σ j : Fin 2, Fin (![1, 0] j)) ≃ ↥base.support) {K P : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction su P]
    (τ : CompactOperatorBundle su (Conjugation su) K P) (k : Fin 2 → ℤ) :
    ¬ HasLevel incl (cartan ℂ) C e τ k := fun h =>
  not_isFactorDecomposition_emptyFactor C e h.isFactorDecomposition

/-- **The normalisation.**  On `SU(2)` a twisting has the level `k` exactly when its monodromy
along the loop of the diagonal torus is `y ↦ 2 k y`: the basic form gives the coroot the square
length `2`. -/
theorem hasLevel_iff_monodromy {K P : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P] [MulAction su P] (τ : CompactOperatorBundle su (Conjugation su) K P)
    (k : Fin 1 → ℤ) :
    HasLevel incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering τ k ↔
      ∃ a : ((Σ _ : Fin 1, Fin 1) → ℝ) → su,
        (∀ y, toMatrix su (a y) = Matrix.diagonal
          ![Complex.exp (2 * Real.pi * Complex.I * y ⟨0, 0⟩),
            Complex.exp (-(2 * Real.pi * Complex.I * y ⟨0, 0⟩))]) ∧
        τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, 0⟩ s)))
          (fun _ => 2 * (k 0 : ℝ)) := by
  have hl : ∀ x y : Σ _ : Fin 1, Fin 1, (k y.1 : ℝ) *
      (rootSystem (cartan ℂ)).pairingIn ℤ (numbering y : (cartan ℂ).root)
        (numbering x : (cartan ℂ).root) * (typeA 1).rootNorm (typeA 1).highestRoot /
      (2 * (typeA 1).d y.2) = 2 * (k 0 : ℝ) := by
    rintro ⟨j, i⟩ ⟨j', l⟩
    obtain rfl := Subsingleton.elim j j'
    rw [isFactorDecomposition_su.pairingIn_eq, Verlinde.TypeA1.cartan_apply,
      Verlinde.TypeA1.rootNorm_highestRoot, Verlinde.TypeA1.d_apply, Fin.eq_zero j]
    push_cast
    ring
  constructor
  · rintro ⟨-, -, a, ha, hk⟩
    refine ⟨a, fun y => (ha y).trans (exp_sum y), ?_⟩
    convert hk ⟨0, 0⟩ using 1
    · congr!
    · exact funext fun y => (hl ⟨0, 0⟩ y).symm
  · rintro ⟨a, ha, hm⟩
    refine ⟨isSimplyConnectedCompactForm_su, isFactorDecomposition_su, a,
      fun y => (ha y).trans (exp_sum y).symm, fun x => ?_⟩
    obtain rfl : x = ⟨0, 0⟩ := by obtain ⟨j, i⟩ := x; rw [Fin.eq_zero j, Fin.eq_zero i]
    convert hm using 1
    · congr!
    · exact funext fun y => hl ⟨0, 0⟩ y

/-- **Every level occurs on `SU(2)`**: for each integer `k` some twisting of `SU(2)` acting on
itself by conjugation has the level `k` and no other, and its monodromy along the coroot loop is
`2 k`. -/
theorem exists_hasLevel_su (k : ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P)
      (_ : MulAction su P) (τ : CompactOperatorBundle su (Conjugation su) K P),
      (∀ k' : Fin 1 → ℤ,
        HasLevel incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering τ k' ↔ k' 0 = k) ∧
      ∃ a : ((Σ _ : Fin 1, Fin 1) → ℝ) → su,
        (∀ y, toMatrix su (a y) = Matrix.diagonal
          ![Complex.exp (2 * Real.pi * Complex.I * y ⟨0, 0⟩),
            Complex.exp (-(2 * Real.pi * Complex.I * y ⟨0, 0⟩))]) ∧
        τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, 0⟩ s)))
          fun _ => 2 * (k : ℝ) := by
  have hG := isSimplyConnectedCompactForm_su
  have : CompactSpace su := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  obtain ⟨K, _, _, _, _, P, _, _, τ, h, -⟩ :=
    exists_hasLevel isAdaptedDecomposition_su hG fun _ => k
  have hm := (hasLevel_iff_monodromy τ _).1 h
  refine ⟨K, _, _, ‹_›, ‹_›, P, _, _, τ, fun k' => ⟨fun h' => ?_, fun h' => ?_⟩, hm⟩
  · exact congrFun (level_unique h' h) 0
  · rwa [show k' = fun _ => k from funext fun j => by rw [Fin.eq_zero j, h']]

/-- **The group must be simply connected.**  On the diagonal torus of `SU(2)` no twisting has a
level: the torus is not a compact form of `sl₂`. -/
theorem not_hasLevel_torus {K P : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction torus P]
    (τ : CompactOperatorBundle torus (Conjugation torus) K P) (k : Fin 1 → ℤ) :
    ¬ HasLevel incl (cartan ℂ) (fun _ : Fin 1 => typeA 1) numbering τ k := fun h => by
  have hdiag : ∀ X ∈ Gauge.lieAlgebra (matrixSubmonoid torus), X 0 1 = 0 := fun X hX => by
    have h0 : ∀ t : ℝ, NormedSpace.exp (t • X) 0 1 = 0 := fun t => by
      obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hX t
      rw [← hz]
      rfl
    have h1 := (hasDerivAt_pi.1 ((hasDerivAt_pi.1 (hasDerivAt_exp_smul_const X (0 : ℝ))) 0)) 1
    have h2 := h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall h0))
    simpa using h2
  have hle : Submodule.span ℂ (Gauge.lieAlgebra (matrixSubmonoid torus)) ≤
      LinearMap.ker (Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2)) :=
    Submodule.span_le.2 hdiag
  have hmem := hle (h.isCompactForm.range_eq ▸ LinearMap.mem_range_self incl
    (SpecialLinear.single (R := ℂ) (0 : Fin 2) 1 (by decide) 1))
  have h1 : (SpecialLinear.single (R := ℂ) (0 : Fin 2) 1 (by decide) 1).val 0 1 = 1 := by simp
  exact one_ne_zero (h1.symm.trans hmem)

/-! ### Roots of two lengths -/

section Symplectic

open LieAlgebra.Symplectic FurtherNotions.TorusMonodromy

/-- The compact group of a basis with an indecomposable Cartan matrix has one simple factor. -/
theorem isAdaptedDecomposition_of_basis {I L : Type*} [Fintype I] [DecidableEq I] [LieRing L]
    [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] {n : Type*} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis I H}
    {σ : L →ₛₗ[starRingEnd ℂ] L} (hF : LieStrata.IsCompactFrame (matrixSubmonoid G) φ B σ)
    {C : CartanDatum I} (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (hA : ∀ i j, B.A i j = C.cartan j i) :
    IsAdaptedDecomposition G φ H B.base (fun _ : Fin 1 => C)
      ((Equiv.uniqueSigma fun _ : Fin 1 => I).trans B.baseSupportEquiv) := by
  have he : ∀ (j : Fin 1) (i : I), ((Equiv.uniqueSigma fun _ : Fin 1 => I).trans
      B.baseSupportEquiv) ⟨j, i⟩ = B.baseSupportEquiv i := fun j i => by rw [Fin.eq_zero j]; rfl
  refine ⟨⟨fun _ => hC, fun _ => hI, fun j i i' => ?_,
    fun j j' _ _ hj => absurd (Subsingleton.elim j j') hj⟩, fun ⟨j, i⟩ => ?_⟩
  · rw [he, he, pairing_baseSupportEquiv, hA]
  · have h := hF.torusDir_mem (Pi.single i 1)
    rw [LieStrata.torusDir, map_smul] at h
    rw [he, show (rootSystem H).coroot (B.baseSupportEquiv i : H.root) = B.h' i from
      B.coroot_eq_h' i]
    convert h using 3
    simp [LieStrata.cartanVec, Pi.single_apply, LieAlgebra.Basis.h']

/-- The simply connected compact group `Sp(2)` has one simple factor, of type `B₂`. -/
theorem exists_isAdaptedDecomposition_typeB2 :
    ∃ (_ : IsKilling ℂ (sp (Fin 2) ℂ)) (H : LieSubalgebra ℂ (sp (Fin 2) ℂ))
      (_ : H.IsCartanSubalgebra) (b : (rootSystem H).Base)
      (e : (Σ _ : Fin 1, Fin 2) ≃ ↥b.support) (N : ℕ)
      (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
      (φ : sp (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ),
      IsSimplyConnectedCompactForm (matrixSubmonoid G) φ ∧
        IsAdaptedDecomposition G φ H b (fun _ => typeB2) e := by
  obtain ⟨H, B, hB, -⟩ := exists_basis_sp 1
  have hA (i j : Fin 2) : B.A i j = typeB2.cartan j i := by
    rw [hB]
    fin_cases i <;> fin_cases j <;> rfl
  have hC := typeB2_isFiniteType_and_isIndecomposable
  have hK : IsKilling ℂ (sp (Fin 2) ℂ) := B.isKilling typeB2 hA hC.1
  have := B.isCartanSubalgebra
  obtain ⟨N, G, φ, σ, hF⟩ := LieStrata.exists_isCompactFrame_unitary B
  exact ⟨hK, H, this, B.base, _, N, G, φ, hF.isCompactForm,
    isAdaptedDecomposition_of_basis hF hC.1 hC.2 hA⟩

/-- The twistings of a group of type `B₂`. -/
theorem exists_hasLevel_monodromies {n L : Type} [Fintype n] [DecidableEq n] [LieRing L]
    [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
    [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {e : (Σ _ : Fin 1, Fin 2) ≃ ↥b.support}
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    (h : IsAdaptedDecomposition G φ H b (fun _ => typeB2) e) (k : ℤ) :
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P)
      (_ : MulAction G P) (τ : CompactOperatorBundle G (Conjugation G) K P),
      HasLevel φ H (fun _ => typeB2) e τ (fun _ => k) ∧
      ∃ a : ((Σ _ : Fin 1, Fin 2) → ℝ) → G,
        (∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
          ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))) ∧
        ∀ i, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, i⟩ s)))
          fun x => (![![4 * k, -2 * k], ![-2 * k, 2 * k]] : Fin 2 → Fin 2 → ℤ) i x.2 := by
  have : CompactSpace G := isCompact_iff_compactSpace.1 <|
    Topology.IsInducing.subtypeVal.isCompact_iff.2 hG.isCompact
  obtain ⟨K, _, _, _, _, P, _, _, τ, hk, -⟩ := exists_hasLevel h hG fun _ => k
  obtain ⟨a, ha, hm⟩ := (hasLevel_typeB2_iff hG h.toIsFactorDecomposition τ _).1 hk
  refine ⟨K, _, _, ‹_›, ‹_›, P, _, _, τ, hk, a, ha, fun i => ?_⟩
  convert hm ⟨0, i⟩

/-- **Roots of two lengths.**  On the simply connected compact group `Sp(2)` there is for every
integer `k` a twisting of level `k`, and its monodromies along the coroots of the short and the long
simple root are `k` times the basic form, for which these coroots have the square lengths `4` and
`2`. -/
theorem exists_hasLevel_typeB2 :
    ∃ (_ : IsKilling ℂ (sp (Fin 2) ℂ)) (H : LieSubalgebra ℂ (sp (Fin 2) ℂ))
      (_ : H.IsCartanSubalgebra) (b : (rootSystem H).Base)
      (e : (Σ _ : Fin 1, Fin 2) ≃ ↥b.support) (N : ℕ)
      (G : Subgroup (Matrix.unitaryGroup (Fin N) ℂ))
      (φ : sp (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ),
      ∀ k : ℤ, ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
        (_ : CompleteSpace K) (_ : Nontrivial K) (P : Type) (_ : TopologicalSpace P)
        (_ : MulAction G P) (τ : CompactOperatorBundle G (Conjugation G) K P),
        HasLevel φ H (fun _ => typeB2) e τ (fun _ => k) ∧
        ∃ a : ((Σ _ : Fin 1, Fin 2) → ℝ) → G,
          (∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
            ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H)))) ∧
          ∀ i, τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨0, i⟩ s)))
            fun x => (![![4 * k, -2 * k], ![-2 * k, 2 * k]] : Fin 2 → Fin 2 → ℤ) i x.2 := by
  obtain ⟨_, H, _, b, e, N, G, φ, hG, h⟩ := exists_isAdaptedDecomposition_typeB2
  exact ⟨_, H, _, b, e, N, G, φ, fun k => exists_hasLevel_monodromies hG h k⟩

end Symplectic

end KTheory.ConjugationTwisting.LevelSanity

end
