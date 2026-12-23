import Canon.AlgebraicGeometry.DModule.Filtration
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Complex.Basic

noncomputable section

open scoped TensorProduct
open Polynomial

namespace Algebra

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- An operator has order `< 1` iff it is `A`-linear. -/
private lemma mem_diffOpOrderLT_one_iff (P : Module.End k A) :
    P ∈ diffOpOrderLT (AlgHom.id k A) 1 ↔ ∀ b x, P (b * x) = b * P x := by
  rw [mem_diffOpOrderLT_succ]
  simp only [diffOpOrderLT_zero, Submodule.mem_bot, LinearMap.ext_iff, diffOpCommutator,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply, AlgHom.coe_id, id_eq,
    sub_eq_zero]

/-- The identity operator has order `≤ n` for every `n`. -/
private lemma one_mem_diffOpOrderLT (n : ℕ) :
    ((1 : diffOp k A) : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (n + 1) := by
  rw [mem_diffOpOrderLT_succ]
  intro b
  convert zero_mem (diffOpOrderLT (AlgHom.id k A) n)
  ext x
  simp [diffOpCommutator]

/-- Multiplication by `a ∈ A = Γ(X, O_X)`, an operator of order `0`. -/
def mulOp (a : A) : diffOp k A :=
  ⟨LinearMap.mulLeft k a, show LinearMap.mulLeft k a ∈ diffOpAlong (AlgHom.id k A) from
    Submodule.mem_iSup_of_mem 1 ((mem_diffOpOrderLT_one_iff _).2 fun b x => by
      simp only [LinearMap.mulLeft_apply, mul_left_comm])⟩

/-- The filtration of a `D_X`-module `F` with `F^0 = 0` and `F^j = F` for `j ≥ 1`. -/
def shiftFiltration (F : Type*) [AddCommGroup F] [Module (diffOp k A) F] :
    DModuleFiltration k A F where
  piece j := match j with
    | 0 => ⊥
    | _ + 1 => ⊤
  smul_mem {i j} P _ m hm := by
    cases j with
    | zero => rw [show m = 0 from hm, smul_zero]; exact zero_mem _
    | succ j => exact AddSubgroup.mem_top _
  exhaustive m := ⟨1, AddSubgroup.mem_top m⟩

/-- The constant filtration `F^j = F` of a `D_X`-module `F`. -/
def topFiltration (F : Type*) [AddCommGroup F] [Module (diffOp k A) F] :
    DModuleFiltration k A F where
  piece _ := ⊤
  smul_mem _ _ _ _ := AddSubgroup.mem_top _
  exhaustive m := ⟨0, AddSubgroup.mem_top m⟩

namespace DModuleFiltration

variable {F : Type*} [AddCommGroup F] [Module (diffOp k A) F]

/-- The pieces of a filtration increase, `F^j ⊆ F^{j+1}` (from `1 ∈ D^1`).
Catalogue: rt-def-filtration-d-x-module. -/
theorem piece_le_succ (θ : DModuleFiltration k A F) (j : ℕ) : θ.piece j ≤ θ.piece (j + 1) := by
  intro m hm
  have h := θ.smul_mem (i := 1) 1 (one_mem_diffOpOrderLT 1) m hm
  rw [one_smul, Nat.add_comm] at h
  exact h

/-- Each piece is an `O_X`-submodule: stable under multiplication by `a ∈ A`.
Catalogue: rt-def-filtration-d-x-module. -/
theorem mulOp_smul_mem (θ : DModuleFiltration k A F) (a : A) {j : ℕ} {m : F}
    (hm : m ∈ θ.piece j) : mulOp (k := k) a • m ∈ θ.piece j := by
  have h := θ.smul_mem (i := 0) (mulOp (k := k) a)
    ((mem_diffOpOrderLT_one_iff _).2 fun b x => by
      simp only [mulOp, LinearMap.mulLeft_apply, mul_left_comm]) m hm
  rw [Nat.zero_add] at h
  exact h

/-- On the regular module `D_X`, `F^0 = D^0` (order `0`) and `F^j = D_X` for `j ≥ 1` is a
filtration: it needs `D^i F^0 ⊆ F^i`, not `⊆ F^0`.
Catalogue: rt-def-filtration-d-x-module. -/
theorem exists_orderZero_filtration :
    ∃ θ : DModuleFiltration k A (diffOp k A),
      (∀ P, P ∈ θ.piece 0 ↔ (P : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) 1) ∧
        ∀ j, θ.piece (j + 1) = ⊤ := by
  let D0 : AddSubgroup (diffOp k A) :=
    (diffOpOrderLT (AlgHom.id k A) 1).toAddSubgroup.comap
      (diffOp k A).val.toLinearMap.toAddMonoidHom
  refine ⟨⟨fun j => match j with | 0 => D0 | _ + 1 => ⊤, ?_, fun m => ⟨1, AddSubgroup.mem_top m⟩⟩,
    fun P => Iff.rfl, fun j => rfl⟩
  intro i j P hP m hm
  cases j with
  | succ j => exact AddSubgroup.mem_top _
  | zero =>
    cases i with
    | succ i => exact AddSubgroup.mem_top _
    | zero =>
      have hP' := (mem_diffOpOrderLT_one_iff _).1 hP
      have hm' := (mem_diffOpOrderLT_one_iff (m : Module.End k A)).1 hm
      show ((P * m : diffOp k A) : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) 1
      refine (mem_diffOpOrderLT_one_iff _).2 fun b x => ?_
      simp only [Subalgebra.coe_mul, Module.End.mul_apply, hm', hP']

/-- Non-instance: a nonzero module admits no filtration with all pieces zero (`F = ⋃ F^j`).
Catalogue: rt-def-filtration-d-x-module. -/
theorem not_forall_piece_eq_bot [Nontrivial A] :
    ¬ ∃ θ : DModuleFiltration k A (diffOp k A), ∀ j, θ.piece j = ⊥ := by
  rintro ⟨θ, h⟩
  obtain ⟨j, hj⟩ := θ.exhaustive 1
  rw [h j, AddSubgroup.mem_bot] at hj
  have h1 := congrArg (fun P : diffOp k A => (P : Module.End k A) 1) hj
  simp at h1

/-- For the constant filtration `F^j = F`, `gr_1 F = F^1 / F^0 = 0`.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
theorem topFiltration_gradedPiece_one_subsingleton :
    Subsingleton ((topFiltration (k := k) (A := A) F).gradedPiece 1) := by
  constructor
  intro x y
  induction x using QuotientAddGroup.induction_on with | H x => ?_
  induction y using QuotientAddGroup.induction_on with | H y => ?_
  rw [QuotientAddGroup.eq]
  exact AddSubgroup.mem_addSubgroupOf.2 (AddSubgroup.mem_top _)

/-- For the constant filtration of a nonzero `F`, `gr_0 F = F^0 = F ≠ 0` (`F^{-1} = 0`).
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
theorem topFiltration_gradedPiece_zero_nontrivial [Nontrivial F] :
    Nontrivial ((topFiltration (k := k) (A := A) F).gradedPiece 0) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  refine ⟨⟨QuotientAddGroup.mk ⟨x, AddSubgroup.mem_top x⟩, 0, fun h => hx ?_⟩⟩
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  exact AddSubgroup.mem_bot.1 h

/-- For the shifted filtration (`F^0 = 0`, `F^j = F` for `j ≥ 1`) of a nonzero `F`,
`gr_1 F = F / 0 ≠ 0`: `gr_i` divides by `F^{i-1}`, not by `F^i`.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
theorem shiftFiltration_gradedPiece_one_nontrivial [Nontrivial F] :
    Nontrivial ((shiftFiltration (k := k) (A := A) F).gradedPiece 1) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : F)
  refine ⟨⟨QuotientAddGroup.mk ⟨x, AddSubgroup.mem_top x⟩, 0, fun h => hx ?_⟩⟩
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  exact AddSubgroup.mem_bot.1 h

/-- The symbol of the identity (order `0`) acts on `gr_j F` as the identity.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
theorem symbolAction_one (θ : DModuleFiltration k A F) (j : ℕ) (m : θ.piece j) :
    θ.symbolAction (i := 0) 1 (one_mem_diffOpOrderLT 0) j (QuotientAddGroup.mk m) =
      QuotientAddGroup.mk ⟨(m : F), by rw [Nat.zero_add]; exact m.2⟩ := by
  rw [symbolAction, QuotientAddGroup.map_mk]
  exact congrArg _ (Subtype.ext (one_smul _ (m : F)))

/-- `symbolAction` of an operator of order `≤ i`, taken as an operator of order `≤ i + 1`, is
zero: the action of `σ_{i+1}(P)` only depends on the symbol.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
theorem symbolAction_eq_zero_of_lower_order (θ : DModuleFiltration k A F) {i : ℕ}
    (P : diffOp k A) (hP : (P : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (i + 1))
    (hP' : (P : Module.End k A) ∈ diffOpOrderLT (AlgHom.id k A) (i + 1 + 1)) (j : ℕ)
    (x : θ.gradedPiece j) :
    θ.symbolAction P hP' j x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H m => ?_
  rw [symbolAction, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf]
  have h : P • (m : F) ∈ θ.pieceBelow (i + j + 1) := θ.smul_mem P hP m m.2
  rw [show i + j + 1 = i + 1 + j by omega] at h
  exact h

/-- `F̄ = 0` iff `F = 0`.
Catalogue: rt-def-associated-graded-module-f-filtered-d-module. -/
theorem associatedGraded_subsingleton_iff (θ : DModuleFiltration k A F) :
    Subsingleton θ.associatedGraded ↔ Subsingleton F := by
  constructor
  · intro h
    have hgr : ∀ j (x : θ.gradedPiece j), x = 0 := fun j x =>
      DirectSum.of_injective (β := fun j => θ.gradedPiece j) j (@Subsingleton.elim _ h _ _)
    have key : ∀ j, ∀ m ∈ θ.piece j, m = 0 := by
      intro j
      induction j with
      | zero =>
        intro m hm
        have h1 := hgr 0 (QuotientAddGroup.mk ⟨m, hm⟩)
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h1
        exact AddSubgroup.mem_bot.1 h1
      | succ j ih =>
        intro m hm
        have h1 := hgr (j + 1) (QuotientAddGroup.mk ⟨m, hm⟩)
        rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h1
        exact ih m h1
    refine ⟨fun m m' => ?_⟩
    obtain ⟨j, hj⟩ := θ.exhaustive m
    obtain ⟨j', hj'⟩ := θ.exhaustive m'
    rw [key j m hj, key j' m' hj']
  · intro hF
    have hs : ∀ j (a : θ.gradedPiece j), a = 0 := by
      intro j a
      induction a using QuotientAddGroup.induction_on with | H m => ?_
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf,
        Subsingleton.elim (m : F) 0]
      exact zero_mem _
    have h0 : ∀ x : θ.associatedGraded, x = 0 := by
      intro x
      induction x using DirectSum.induction_on with
      | zero => rfl
      | of j a => rw [hs j a, map_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

end DModuleFiltration

end Algebra

namespace LieModule

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]

/-- `O_X` itself, with `g = Der_k(A)` acting by derivations, is a `U°`-module.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem isLeibnizCompatible_self :
    IsLeibnizCompatible (LieHom.id : Derivation k A A →ₗ⁅k⁆ Derivation k A A) A := by
  refine ⟨fun D a b => ?_⟩
  show D (a • b) = D a • b + a • D b
  simp only [smul_eq_mul, Derivation.leibniz]
  ring

/-- `O_X` for the affine line `X = 𝔸¹_ℚ` (`A = ℚ[X]`), with the vector fields `g = Der_ℚ(ℚ[X])`
acting by derivations (`α = id`), is a `U°`-module: `ξ(a f) = ξ(a) f + a ξ(f)`.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem isLeibnizCompatible_polynomial :
    IsLeibnizCompatible (LieHom.id : Derivation ℚ ℚ[X] ℚ[X] →ₗ⁅ℚ⁆ Derivation ℚ ℚ[X] ℚ[X])
      ℚ[X] :=
  isLeibnizCompatible_self

/-- Non-instance: `O_X = ℚ[X]` with the vector fields `Der_ℚ(ℚ[X])` acting by derivations is not
a `U°`-module for the zero anchor `α = 0`: the Leibniz rule at `ξ = d/dX`, `a = X`, `v = 1` reads
`1 = 0`.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem not_isLeibnizCompatible_zero_anchor :
    ¬ IsLeibnizCompatible (0 : Derivation ℚ ℚ[X] ℚ[X] →ₗ⁅ℚ⁆ Derivation ℚ ℚ[X] ℚ[X]) ℚ[X] := by
  intro h
  have h1 := h.lie_smul Polynomial.derivative' X 1
  change Polynomial.derivative' (X • (1 : ℚ[X])) =
    (0 : Derivation ℚ ℚ[X] ℚ[X]) X • (1 : ℚ[X]) + X • Polynomial.derivative' (1 : ℚ[X]) at h1
  simp at h1

section ConjLine

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `ℂ` as a type synonym, so that it carries no Lie action of its own. -/
def ConjLine : Type := ℂ

instance : AddCommGroup ConjLine := inferInstanceAs (AddCommGroup ℂ)

instance : Module ℂ ConjLine := inferInstanceAs (Module ℂ ℂ)

/-- The conjugate-linear action `⁅ξ, v⁆ = conj ξ * v` of `g = ℂ` on `ConjLine`. -/
instance : LieRingModule ℂ ConjLine where
  bracket x v := show ℂ from starRingEnd ℂ x * (show ℂ from v)
  add_lie x y v := by
    show (starRingEnd ℂ (x + y) * (show ℂ from v) : ℂ) = _ + _
    rw [map_add, add_mul]
  lie_add x v w := mul_add (starRingEnd ℂ x) (show ℂ from v) (show ℂ from w)
  leibniz_lie x y v := by
    show (starRingEnd ℂ x * (starRingEnd ℂ y * (show ℂ from v)) : ℂ) =
      starRingEnd ℂ (x * y - y * x) * (show ℂ from v) +
        starRingEnd ℂ y * (starRingEnd ℂ x * (show ℂ from v))
    rw [mul_comm x y, sub_self, map_zero, zero_mul, zero_add, mul_left_comm]

/-- Example (documentation only, not a test of `IsLeibnizCompatible`): `g = ℂ` acting on `V = ℂ`
by `⁅ξ, v⁆ = conj ξ * v` satisfies the Leibniz rule for the anchor `α = 0` (forced by
`Der_ℂ(ℂ) = 0`), but there is no `ℂ`-linear Lie module structure `LieModule ℂ ℂ ConjLine`, so
this action is excluded by the binders of `IsLeibnizCompatible`, not by its Leibniz field. -/
theorem conjLine_not_lieModule :
    (∀ (x a : ℂ) (v : ConjLine),
      ⁅x, a • v⁆ = (0 : ℂ →ₗ⁅ℂ⁆ Derivation ℂ ℂ ℂ) x a • v + a • ⁅x, v⁆) ∧
    ¬ Nonempty (LieModule ℂ ℂ ConjLine) := by
  refine ⟨fun x a v => ?_, ?_⟩
  · show (starRingEnd ℂ x * (a * (show ℂ from v)) : ℂ) =
      (0 : ℂ) * (show ℂ from v) + a * (starRingEnd ℂ x * (show ℂ from v))
    rw [zero_mul, zero_add, mul_left_comm]
  · rintro ⟨_⟩
    have h := smul_lie (R := ℂ) (L := ℂ) Complex.I (1 : ℂ) (show ConjLine from (1 : ℂ))
    have h1 := congrArg Complex.im h
    change (starRingEnd ℂ (Complex.I • 1) * 1 : ℂ).im =
      (Complex.I * (starRingEnd ℂ 1 * 1)).im at h1
    norm_num at h1

end ConjLine

variable (α : L →ₗ⁅k⁆ Derivation k A A)
  (V F : Type*) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
  [AddCommGroup F] [Module k F]

/-- `V ⊗_k F` with `ξ(v ⊗ s) = ξv ⊗ s + v ⊗ ξs` is a `U°`-module when `V` is.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem isLeibnizCompatible_tensor [LieRingModule L V] [LieModule k L V]
    [LieRingModule L F] [LieModule k L F] [h : IsLeibnizCompatible α V] :
    IsLeibnizCompatible α (V ⊗[k] F) := by
  refine ⟨fun x a t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp only [smul_zero, lie_zero, add_zero]
  | tmul v s =>
    rw [TensorProduct.smul_tmul', TensorProduct.LieModule.lie_tmul_right, h.lie_smul,
      TensorProduct.add_tmul, TensorProduct.LieModule.lie_tmul_right, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    abel
  | add t t' ht ht' =>
    rw [smul_add, lie_add, ht, ht', lie_add, smul_add, smul_add]
    abel

/-- `v ⊗ s ∈ V ⊗ F_i` whenever `1 ⊗ s ∈ F_i`.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem tmul_mem_tensorFiltration (Fil : ℕ → Submodule A (A ⊗[k] F)) (i : ℕ) (v : V) (s : F)
    (hs : (1 : A) ⊗ₜ[k] s ∈ Fil i) : v ⊗ₜ[k] s ∈ tensorFiltration V F Fil i :=
  ⟨v ⊗ₜ ⟨(1 : A) ⊗ₜ[k] s, hs⟩, by simp⟩

/-- `F_i = 0` gives `V ⊗ F_i = 0`.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem tensorFiltration_eq_bot (Fil : ℕ → Submodule A (A ⊗[k] F)) (i : ℕ) (h : Fil i = ⊥) :
    tensorFiltration V F Fil i = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨t, rfl⟩
  rw [Submodule.mem_bot]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v s =>
    have hs : (s : A ⊗[k] F) = 0 := by simpa [h] using s.2
    simp [hs]
  | add t t' ht ht' => rw [map_add, ht, ht', add_zero]

/-- `F_i = O_X ⊗ F` gives `V ⊗ F_i = V ⊗ F`.
Catalogue: rt-con-u-module-structure-v-o-x-f-induced-filtration. -/
theorem tensorFiltration_eq_top (Fil : ℕ → Submodule A (A ⊗[k] F)) (i : ℕ) (h : Fil i = ⊤) :
    tensorFiltration V F Fil i = ⊤ := by
  rw [eq_top_iff]
  rintro t -
  induction t using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul v s => exact tmul_mem_tensorFiltration V F Fil i v s (h ▸ Submodule.mem_top)
  | add t t' ht ht' => exact add_mem ht ht'

end LieModule
