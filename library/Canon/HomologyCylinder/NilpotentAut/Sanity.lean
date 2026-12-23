/-
Tests for the automorphisms of the nilpotent quotients given by homology cylinders.
-/
import Canon.HomologyCylinder.NilpotentAut
import Canon.HomologyCylinder.Johnson.Sanity
import Canon.HomologyCylinder.Surface.Sanity
import Canon.Lemmas.Algebra.Lie.FreeElimination
import Canon.Lemmas.HomologyCylinder.BoundaryLoop
import Canon.Lemmas.HomologyCylinder.ClassesMonoid
import Canon.Lemmas.HomologyCylinder.JohnsonFiltration
import Canon.Lemmas.HomologyCylinder.SymplecticBoundaryBasis
import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Tests for `σ_n`

`σ_1` is trivial, `σ_n` is trivial exactly on `H[n]`, it is `φ_*` for a mapping cylinder, it is
multiplicative and depends on the class alone, also on cylinders joined inside a larger space
as by a homology cobordism, and it is not its own inverse in general.  It lies in the group
`A₀` of automorphisms whose lifts fix the boundary word modulo the next term; for `n = 2` its
matrix is symplectic.
-/

noncomputable section

namespace HomologyCylinder.NilpotentAutTests

open CategoryTheory AlgebraicTopology TopManifold Set
open scoped commutatorElement

variable {g : ℕ} {S : Surface.OneBoundary g}

/-- `σ_1` is the identity of the trivial group. -/
theorem nilpotentAut_one (M : HomologyCylinder S) : M.nilpotentAut 1 = 1 :=
  MulEquiv.ext fun x => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨w', hw'⟩ := QuotientGroup.mk_surjective (M.nilpotentAut 1 (QuotientGroup.mk w))
    rw [← hw', MulAut.one_apply]
    exact QuotientGroup.eq.2 (Subgroup.mem_top _)

/-- `σ_n` is the identity exactly on `H[n]`. -/
theorem nilpotentAut_eq_one_iff (M : HomologyCylinder S) (n : ℕ) :
    M.nilpotentAut n = 1 ↔ M.InJohnsonTerm n := by
  refine ⟨fun h => MonoidHom.ext fun x => ?_, fun h => M.nilpotentAut_eq fun x => ?_⟩
  · rw [← M.piMinus_nilpotentAut n x, h, MulAut.one_apply]
  · rw [MulAut.one_apply]
    exact (DFunLike.congr_fun h x).symm

/-- For a mapping cylinder it is the map induced by `φ_*`. -/
theorem nilpotentAut_mappingCylinder {φ : S.homeoGroup} {M : HomologyCylinder S}
    (h : IsMappingCylinder φ M) (k : ℕ) :
    M.nilpotentAut (k + 1) =
      Surface.OneBoundary.Sanity.quotientAut S (S.piMap (QuotientGroup.mk φ)).1 k :=
  M.nilpotentAut_eq fun x => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg QuotientGroup.mk
      (DFunLike.congr_fun (piPlus_eq_piMinus_comp_piMap h) w).symm

/-- It depends on the class alone and turns the product into the composite. -/
theorem nilpotentAut_equivalent_and_product (k : ℕ) :
    (∀ M N : HomologyCylinder S, Equivalent M N →
      M.nilpotentAut (k + 1) = N.nilpotentAut (k + 1)) ∧
      ∀ M N P : HomologyCylinder S, IsProduct N M P →
        P.nilpotentAut (k + 1) = M.nilpotentAut (k + 1) * N.nilpotentAut (k + 1) := by
  obtain ⟨inst, c, hmul, hone, hc⟩ := exists_monoid_classes S
  let := inst
  obtain ⟨ρ, C, hρ, -⟩ := exists_johnsonFiltration JohnsonTests.bijective_quotientMaps c
    exists_isProduct hmul exists_isMappingCylinder hone hc
  have e : ∀ M : HomologyCylinder S, M.nilpotentAut (k + 1) = ρ k ⟦M⟧ :=
    fun M => M.nilpotentAut_eq (hρ M k)
  refine ⟨fun M N h => ?_, fun M N P h => ?_⟩
  · rw [e, e, show (⟦M⟧ : Classes S) = ⟦N⟧ from Quotient.sound h]
  · rw [e, e, e, ← hmul M N P h, map_mul]

/-- Some `σ_2` is not the identity, though `σ_1` is. -/
theorem exists_nilpotentAut_one_nontrivial :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S) (x : _), M.nilpotentAut 1 = 1 ∧
      (M.piMinus x)⁻¹ * M.piPlus x ∉
        (⊤ : Subgroup (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries 1 := by
  obtain ⟨S, M, x, -, hx⟩ := JohnsonTests.exists_inJohnsonTerm_one_nontrivial
  exact ⟨S, M, x, nilpotentAut_one M, hx⟩

/-- The order matters: some `σ_4` takes `i₊` to `i₋` and not `i₋` to `i₊`, so is not its own
inverse. -/
theorem exists_nilpotentAut_ne_inv :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S) (x : _),
      QuotientGroup.map _ _ M.piMinus
          (Group.lowerCentralSeries_le_comap _ (4 - 1)) (M.nilpotentAut 4 x) =
        QuotientGroup.map _ _ M.piPlus (Group.lowerCentralSeries_le_comap _ (4 - 1)) x ∧
      (QuotientGroup.map _ _ M.piPlus
          (Group.lowerCentralSeries_le_comap _ (4 - 1))) (M.nilpotentAut 4 x) ≠
        QuotientGroup.map _ _ M.piMinus (Group.lowerCentralSeries_le_comap _ (4 - 1)) x := by
  obtain ⟨S, φ, -, τ, hτ, hne⟩ := Surface.OneBoundary.Sanity.exists_isJohnsonHom_two
  obtain ⟨M, hM⟩ := exists_isMappingCylinder φ
  rw [← nilpotentAut_mappingCylinder hM (2 + 1)] at hτ
  obtain ⟨τ', hτ', hneg, -⟩ := Surface.OneBoundary.Sanity.isJohnsonHom_inv S one_le_two hτ
  by_contra H
  refine hne ?_
  have hinv : (M.nilpotentAut 4)⁻¹ = M.nilpotentAut 4 := by
    refine MulEquiv.ext fun x => (JohnsonTests.bijective_quotientMaps M (4 - 1)).1.1 ?_
    rw [M.piPlus_nilpotentAut_inv]
    exact (not_not.1 fun h => H ⟨S, M, x, M.piMinus_nilpotentAut 4 x, h⟩).symm
  have hh : τ' = τ := Surface.OneBoundary.IsJohnsonHom.eq hτ' (hinv.symm ▸ hτ)
  obtain ⟨b⟩ := S.nonempty_freeGroupBasis
  obtain ⟨Φ, -, -⟩ := b.exists_isLieClassEquiv 2
  refine AddMonoidHom.ext fun c => Φ.injective ?_
  rw [AddMonoidHom.zero_apply, map_zero]
  refine Subtype.ext (FreeLieAlgebra.eq_zero_of_smul_eq_zero (c := (2 : ℤ))
    (fun r hr => (mul_eq_zero.1 hr).resolve_left two_ne_zero) (fun _ => Nat.one_pos)
    (by rw [FreeLieAlgebra.weightPart_one]; exact (Φ (τ c)).2) ?_)
  have h2 : τ c = -τ c := (DFunLike.congr_fun hh c).symm.trans (hneg c)
  have h3 : τ c + τ c = 0 := by
    conv_lhs => arg 2; rw [h2]
    exact add_neg_cancel _
  have h4 := congrArg (fun z => (Φ z : FreeLieAlgebra ℤ (Fin (2 * 1)))) h3
  simp only [map_add, map_zero, Submodule.coe_add, Submodule.coe_zero] at h4
  exact (two_smul ℤ _).trans h4

/-- A commutator depends on its entries modulo a term only, when read modulo the next term. -/
theorem commutator_congr_mod_succ {G : Type*} [Group G] {m : ℕ} {a a' c c' : G}
    (ha : a⁻¹ * a' ∈ (⊤ : Subgroup G).lowerCentralSeries m)
    (hc : c⁻¹ * c' ∈ (⊤ : Subgroup G).lowerCentralSeries m) :
    (QuotientGroup.mk ⁅a, c⁆ : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (m + 1)) =
      QuotientGroup.mk ⁅a', c'⁆ := by
  have hz : ∀ z ∈ (⊤ : Subgroup G).lowerCentralSeries m, ∀ x : G,
      (QuotientGroup.mk (z * x) : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (m + 1)) =
        QuotientGroup.mk (x * z) := by
    intro z hz x
    have h : ⁅x⁻¹, z⁻¹⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (m + 1) := by
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_comm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (inv_mem hz)
    refine QuotientGroup.eq.2 ?_
    rwa [show (z * x)⁻¹ * (x * z) = ⁅x⁻¹, z⁻¹⁆ by rw [commutatorElement_def]; group]
  have key : ∀ (x y z : G), z ∈ (⊤ : Subgroup G).lowerCentralSeries m →
      (QuotientGroup.mk ⁅x * z, y⁆ : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (m + 1)) =
          QuotientGroup.mk ⁅x, y⁆ ∧
        (QuotientGroup.mk ⁅x, y * z⁆ : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (m + 1)) =
          QuotientGroup.mk ⁅x, y⁆ := by
    intro x y z hmem
    have hc1 := hz z hmem
    have hc2 := hz z⁻¹ (inv_mem hmem)
    constructor
    · rw [show ⁅x * z, y⁆ = x * (z * y) * (z⁻¹ * x⁻¹ * y⁻¹) by
        rw [commutatorElement_def]; group]
      simp only [QuotientGroup.mk_mul] at hc1 hc2 ⊢
      rw [hc1 y]
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      group
    · rw [show ⁅x, y * z⁆ = x * y * (z * x⁻¹) * (z⁻¹ * y⁻¹) by
        rw [commutatorElement_def]; group]
      simp only [QuotientGroup.mk_mul] at hc1 ⊢
      rw [hc1 x⁻¹]
      simp only [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      group
  have e1 := (key a c _ ha).1
  have e2 := (key a' c _ hc).2
  rw [mul_inv_cancel_left] at e1 e2
  rw [e2, e1]

/-- **`σ_n` lies in `A₀`**: a lift of `σ_n(M)` to an endomorphism of `π` fixes the product of
commutators of a basis that represents the boundary, modulo `Γ_{n+1}`. -/
theorem nilpotentAut_fixes_boundary (S : Surface.OneBoundary g) :
    ∃ (b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint))
      (γ : Path S.basepoint S.basepoint), (∀ t, γ t ∈ S.boundary) ∧
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
        (List.ofFn fun i => ⁅b (.inl i), b (.inr i)⁆).prod ∧
      ∀ (M : HomologyCylinder S) (n : ℕ), 1 ≤ n →
      ∀ φ : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint,
        (∀ x, (QuotientGroup.mk (φ x) : FundamentalGroup S.carrier S.basepoint ⧸
            (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (n - 1)) =
          M.nilpotentAut n (QuotientGroup.mk x)) →
        (φ (List.ofFn fun i => ⁅b (.inl i), b (.inr i)⁆).prod)⁻¹ *
            (List.ofFn fun i => ⁅b (.inl i), b (.inr i)⁆).prod ∈
          (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries n := by
  obtain ⟨-, b₀, e, -, γ, -, -, hγ, hw⟩ := S.exists_isSymplecticBasis
  refine ⟨b₀.reindex e.symm, γ, hγ, by simpa [FreeGroupBasis.reindex_apply] using hw,
    fun M n hn φ hφ => ?_⟩
  simp only [FreeGroupBasis.reindex_apply, Equiv.symm_symm]
  set w := (List.ofFn fun i => ⁅b₀ (e (.inl i)), b₀ (e (.inr i))⁆).prod with hwdef
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hcong : ∀ x, (M.piMinus (φ x))⁻¹ * M.piPlus x ∈
      (⊤ : Subgroup (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries m := by
    intro x
    have h := M.piMinus_nilpotentAut (m + 1) (QuotientGroup.mk x)
    rw [← hφ x] at h
    exact QuotientGroup.eq.1 h
  have hb : M.piMinus w = M.piPlus w := by
    rw [← hw]
    exact M.piMinus_eq_piPlus_of_subset_boundary γ hγ
  have hmain : (QuotientGroup.mk (M.piMinus (φ w)) :
      FundamentalGroup M.carrier (M.plus S.basepoint) ⧸
        (⊤ : Subgroup _).lowerCentralSeries (m + 1)) = QuotientGroup.mk (M.piMinus w) := by
    rw [hb, hwdef]
    simp only [map_list_prod, List.map_ofFn]
    rw [← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply, map_list_prod, map_list_prod,
      List.map_ofFn, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    simp only [Function.comp_apply, map_commutatorElement, QuotientGroup.mk'_apply]
    exact commutator_congr_mod_succ (hcong _) (hcong _)
  exact QuotientGroup.eq.1 ((M.bijective_piPlus_piMinus S.nonempty_freeGroupBasis.some.repr.symm
    S.subsingleton_homology_two (m + 1)).2.1 hmain)

/-- The integral Heisenberg group, to read the first commutators. -/
@[ext]
structure Heisenberg where
  /-- The first coordinate. -/
  a : ℤ
  /-- The second coordinate. -/
  b : ℤ
  /-- The central coordinate. -/
  c : ℤ

namespace Heisenberg

instance : Mul Heisenberg := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩⟩
instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩
instance : Inv Heisenberg := ⟨fun x => ⟨-x.a, -x.b, -x.c + x.a * x.b⟩⟩

theorem mul_def (x y : Heisenberg) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ :=
  rfl

theorem one_def : (1 : Heisenberg) = ⟨0, 0, 0⟩ :=
  rfl

theorem inv_def (x : Heisenberg) : x⁻¹ = ⟨-x.a, -x.b, -x.c + x.a * x.b⟩ :=
  rfl

instance : Group Heisenberg where
  mul_assoc x y z := by ext <;> simp [mul_def] <;> ring
  one_mul x := by ext <;> simp [mul_def, one_def]
  mul_one x := by ext <;> simp [mul_def, one_def]
  inv_mul_cancel x := by ext <;> simp [mul_def, one_def, inv_def]

/-- The first coordinate as a homomorphism. -/
def projA : Heisenberg →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.a
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The second coordinate as a homomorphism. -/
def projB : Heisenberg →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd x.b
  map_one' := rfl
  map_mul' _ _ := rfl

theorem commutator_eq (x y : Heisenberg) : ⁅x, y⁆ = ⟨0, 0, x.a * y.b - y.a * x.b⟩ := by
  ext <;> simp [commutatorElement_def, mul_def, inv_def] <;> ring

theorem prod_central {n : ℕ} (v : Fin n → ℤ) :
    (List.ofFn fun i => (⟨0, 0, v i⟩ : Heisenberg)).prod = ⟨0, 0, ∑ i, v i⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => simp [List.ofFn_succ, ih, mul_def, Fin.sum_univ_succ]

theorem lowerCentralSeries_two : (⊤ : Subgroup Heisenberg).lowerCentralSeries 2 = ⊥ := by
  rw [eq_bot_iff, Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
  have h1 : (⊤ : Subgroup Heisenberg).lowerCentralSeries 1 ≤ projA.ker ⊓ projB.ker := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, Subgroup.commutator_le]
    exact fun x _ y _ => ⟨by simp [commutator_eq, projA], by simp [commutator_eq, projB]⟩
  intro x hx y _
  obtain ⟨ha, hb⟩ := h1 hx
  simp [projA, projB] at ha hb
  simp [commutator_eq, ha, hb, one_def]

end Heisenberg

/-- `A₀(π/Γ₂) = Sp`: the matrix of `σ_2(M)` on the classes of a symplectic basis is symplectic. -/
theorem nilpotentAut_two_symplectic (S : Surface.OneBoundary g) :
    ∃ b : FreeGroupBasis (Fin g ⊕ Fin g) (FundamentalGroup S.carrier S.basepoint),
      ∀ (M : HomologyCylinder S)
        (φ : FundamentalGroup S.carrier S.basepoint →* FundamentalGroup S.carrier S.basepoint),
        (∀ x, (QuotientGroup.mk (φ x) : FundamentalGroup S.carrier S.basepoint ⧸
            (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (2 - 1)) =
          M.nilpotentAut 2 (QuotientGroup.mk x)) →
        Matrix.of (fun p q => (b.lift (fun j => Multiplicative.ofAdd
            (if j = p then (1 : ℤ) else 0)) (φ (b q))).toAdd) ∈
          Matrix.symplecticGroup (Fin g) ℤ := by
  obtain ⟨b, -, -, -, h⟩ := nilpotentAut_fixes_boundary S
  refine ⟨b, fun M φ hφ => SymplecticGroup.mem_iff.2 (Matrix.ext fun p q => ?_)⟩
  set u : Fin g ⊕ Fin g → ℤ := fun j => if j = p then 1 else 0 with hu
  set v : Fin g ⊕ Fin g → ℤ := fun j => if j = q then 1 else 0 with hv
  let f : FundamentalGroup S.carrier S.basepoint →* Heisenberg :=
    b.lift fun j => ⟨u j, v j, 0⟩
  have hf : ∀ j, f (b j) = ⟨u j, v j, 0⟩ := fun j =>
    congrFun (b.lift.symm_apply_apply _) j
  have hA : ∀ x, (f x).a = (b.lift (fun j => Multiplicative.ofAdd (u j)) x).toAdd := fun x => by
    rw [← DFunLike.congr_fun (b.ext_hom (Heisenberg.projA.comp f)
      (b.lift fun j => Multiplicative.ofAdd (u j)) fun j => by
        rw [MonoidHom.comp_apply, hf]
        exact (congrFun (b.lift.symm_apply_apply fun j => Multiplicative.ofAdd (u j)) j).symm) x]
    rfl
  have hB : ∀ x, (f x).b = (b.lift (fun j => Multiplicative.ofAdd (v j)) x).toAdd := fun x => by
    rw [← DFunLike.congr_fun (b.ext_hom (Heisenberg.projB.comp f)
      (b.lift fun j => Multiplicative.ofAdd (v j)) fun j => by
        rw [MonoidHom.comp_apply, hf]
        exact (congrFun (b.lift.symm_apply_apply fun j => Multiplicative.ofAdd (v j)) j).symm) x]
    rfl
  have hker : ∀ x ∈ (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries 2,
      f x = 1 := fun x hx => by
    have h2 := Group.lowerCentralSeries_le_comap f 2 hx
    rwa [Subgroup.mem_comap, Heisenberg.lowerCentralSeries_two, Subgroup.mem_bot] at h2
  have e := hker _ (h M 2 one_le_two φ hφ)
  rw [map_mul, map_inv, inv_mul_eq_one, map_list_prod, map_list_prod, map_list_prod, List.map_ofFn,
    List.map_ofFn, List.map_ofFn] at e
  simp only [Function.comp_def, map_commutatorElement, Heisenberg.commutator_eq,
    Heisenberg.prod_central, hA (φ _), hB (φ _), hf] at e
  have e' := congrArg Heisenberg.c e
  simp only [hu, hv] at e'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.J,
    Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
    Matrix.one_apply, mul_zero, Finset.sum_const_zero, zero_add, add_zero, mul_ite,
    mul_one, mul_neg, neg_mul, Finset.sum_neg_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [Finset.sum_sub_distrib] at e'
  rcases p with i | i <;> rcases q with j | j <;>
    simp [Matrix.fromBlocks, Matrix.one_apply, eq_comm] at e' ⊢ <;> linarith

/-- Two cylinders inside one space, agreeing on both ends, with the bottom injective on the
nilpotent quotient, have the same `σ_n`; a homology cobordism is such a space, by Stallings. -/
theorem nilpotentAut_eq_of_common_target {M N : HomologyCylinder S} {W : Type}
    [TopologicalSpace W] (j : C(M.carrier, W)) (j' : C(N.carrier, W))
    (hp : ∀ x, j (M.plus x) = j' (N.plus x)) (hm : ∀ x, j (M.minus x) = j' (N.minus x)) (n : ℕ)
    (hW : Function.Injective (QuotientGroup.map _ _
      (FundamentalGroup.mapOfEq (j'.comp N.minus)
        (congrArg j' (N.eq_on_boundary S.basepoint S.basepoint_mem).symm :
          (j'.comp N.minus) S.basepoint = j' (N.plus S.basepoint)))
      (Group.lowerCentralSeries_le_comap _ (n - 1)))) :
    M.nilpotentAut n = N.nilpotentAut n := by
  have hz : (j'.comp N.minus) S.basepoint = j' (N.plus S.basepoint) :=
    congrArg j' (N.eq_on_boundary S.basepoint S.basepoint_mem).symm
  have eM := mapOfEq_comp_piMinus M j (j'.comp N.minus) hm (hp S.basepoint) hz
  have eN := mapOfEq_comp_piMinus N j' (j'.comp N.minus) (fun _ => rfl) rfl hz
  have fM := mapOfEq_comp_piPlus M j (j'.comp N.plus) hp (hp S.basepoint) rfl
  have fN := mapOfEq_comp_piPlus N j' (j'.comp N.plus) (fun _ => rfl) rfl rfl
  refine MulEquiv.ext fun x => hW ?_
  have key : ∀ (P : HomologyCylinder S) (i : C(P.carrier, W))
      (hi : i (P.plus S.basepoint) = j' (N.plus S.basepoint)),
      (FundamentalGroup.mapOfEq i hi).comp P.piMinus =
        FundamentalGroup.mapOfEq (j'.comp N.minus) hz →
      (FundamentalGroup.mapOfEq i hi).comp P.piPlus =
        FundamentalGroup.mapOfEq (j'.comp N.plus) rfl →
      QuotientGroup.map _ _ (FundamentalGroup.mapOfEq (j'.comp N.minus) hz)
          (Group.lowerCentralSeries_le_comap _ (n - 1)) (P.nilpotentAut n x) =
        QuotientGroup.map _ _ (FundamentalGroup.mapOfEq (j'.comp N.plus) rfl)
          (Group.lowerCentralSeries_le_comap _ (n - 1)) x := by
    intro P i hi h1 h2
    simp only [← h1, ← h2, Group.map_lowerCentralQuotient_comp, piMinus_nilpotentAut]
  exact (key M j _ eM fM).trans (key N j' _ eN fN).symm

/-- Some `σ_2` is not the identity. -/
theorem exists_nilpotentAut_two_ne_one :
    ∃ (S : Surface.OneBoundary 1) (M : HomologyCylinder S), M.nilpotentAut 2 ≠ 1 := by
  obtain ⟨S, M, x, -, hx⟩ := JohnsonTests.exists_inJohnsonTerm_one_nontrivial
  refine ⟨S, M, fun h => hx ?_⟩
  have e := M.piMinus_nilpotentAut 2 (QuotientGroup.mk x)
  rw [h, MulAut.one_apply] at e
  exact QuotientGroup.eq.1 e

end HomologyCylinder.NilpotentAutTests

end
