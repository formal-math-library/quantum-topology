/-
Tests for comodules and for the category of the finite-dimensional ones.
-/
import Canon.Comodule.Basic
import Canon.Lemmas.Comodule.Simple
import Canon.RingTheory.Coalgebra.Comodule
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Tests for `Comod` and `FDComod`

Examples of comodules: every coalgebra, of any dimension, coacting on itself by its
comultiplication (`Comod.regular`), for instance a monoid algebra, where each element of the
monoid spans a subcomodule; a subspace of a comodule that the coaction preserves
(`Comod.sub`). Finite-dimensional examples: the line on which a group-like element coacts
(`FDComod.ofGroupLike`); the plane on which two group-like elements `g`, `h` and an element `x`
with `Δ x = g ⊗ x + x ⊗ h` coact (`FDComod.extension`); a finite-dimensional subcomodule of any
comodule (`FDComod.sub`).
Non-examples: the zero map on a nonzero space; `v ↦ v ⊗ x` for `x` not group-like, such
as a multiple `c • g`, `c ≠ 1`, of a group-like element `g`; and `v₀ ↦ v₀ ⊗ g`,
`v₁ ↦ v₀ ⊗ x + v₁ ⊗ h` for `x` with `Δ x ≠ g ⊗ x + x ⊗ h`. The regular comodule of a monoid
algebra is finite-dimensional only for a finite monoid.
Properties: coactions are injective; every element of a comodule, of any dimension, lies
in a finite-dimensional subcomodule; the linear functionals on the coalgebra, with their
convolution product, act on every comodule (`Comod.dualAction`), compatibly with one and with
products, and the maps of finite-dimensional comodules are exactly the linear maps commuting
with this action; the category of finite-dimensional comodules is abelian and locally finite:
its spaces of maps are finite-dimensional and its objects have finite length; its isomorphisms
are the bijective comodule maps, and an injective endomorphism is surjective; the maps between the lines of two group-like elements
are computed; changing `x` by a multiple of `g - h` gives an isomorphic extension.
-/

namespace Comod

open scoped TensorProduct

universe u v w

section Fixtures

variable (k : Type u) [Field k]

/-- The regular comodule: a coalgebra, of any dimension, coacting on itself by its
comultiplication. -/
def regular (C : Type v) [AddCommGroup C] [Module k C] [Coalgebra k C] : Comod.{u, v, v} k C where
  carrier := C
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc
  counit := Coalgebra.lTensor_counit_comp_comul

variable {k} {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]

section Sub

variable (M : Comod.{u, v, w} k A) (W : Submodule k M)

omit [Coalgebra k A] in
/-- Tensoring the inclusion of a subspace with a vector space gives an injective map. -/
theorem rTensor_subtype_injective {V : Type w} [AddCommGroup V] [Module k V] (W : Submodule k V)
    (P : Type v) [AddCommMonoid P] [Module k P] : Function.Injective (W.subtype.rTensor P) := by
  let _ : AddCommGroup P := Module.addCommMonoidToAddCommGroup k
  exact Module.Flat.rTensor_preserves_injective_linearMap _ W.injective_subtype

/-- The coaction of `M` on a subspace `W` with `coact W ⊆ W ⊗ A`, as a map `W → W ⊗ A`. -/
noncomputable def subCoact
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) : W →ₗ[k] W ⊗[k] A :=
  (LinearEquiv.ofInjective (W.subtype.rTensor A) (rTensor_subtype_injective W A)).symm ∘ₗ
    (M.coact ∘ₗ W.subtype).codRestrict (LinearMap.range (W.subtype.rTensor A))
      fun w => hW w w.2

theorem rTensor_subtype_subCoact
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) (w : W) :
    W.subtype.rTensor A (subCoact M W hW w) = M.coact (w : M) :=
  congrArg Subtype.val ((LinearEquiv.ofInjective (W.subtype.rTensor A)
    (rTensor_subtype_injective W A)).apply_symm_apply
      ((M.coact ∘ₗ W.subtype).codRestrict (LinearMap.range (W.subtype.rTensor A))
        (fun w => hW w w.2) w))

/-- A subcomodule: a subspace `W` of a comodule `M` with `coact W ⊆ W ⊗ A`, coacted on by the
coaction of `M`. -/
noncomputable def sub (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) :
    Comod.{u, v, w} k A where
  carrier := W
  coact := subCoact M W hW
  coassoc := by
    apply LinearMap.ext
    intro v
    apply rTensor_subtype_injective W (A ⊗[k] A)
    have hassoc : ∀ t : (W ⊗[k] A) ⊗[k] A,
        W.subtype.rTensor (A ⊗[k] A) (TensorProduct.assoc k W A A t) =
          TensorProduct.assoc k M A A ((W.subtype.rTensor A).rTensor A t) := fun t =>
      LinearMap.congr_fun (show W.subtype.rTensor (A ⊗[k] A) ∘ₗ
        (TensorProduct.assoc k W A A).toLinearMap = (TensorProduct.assoc k M A A).toLinearMap ∘ₗ
          (W.subtype.rTensor A).rTensor A from TensorProduct.ext_threefold fun _ _ _ => rfl) t
    have h1 : ∀ t : W ⊗[k] A,
        (W.subtype.rTensor A).rTensor A ((subCoact M W hW).rTensor A t) =
          M.coact.rTensor A (W.subtype.rTensor A t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a c =>
        simp only [LinearMap.rTensor_tmul, rTensor_subtype_subCoact, Submodule.subtype_apply]
      | add x y hx hy => simp only [map_add, hx, hy]
    have h2 : ∀ t : W ⊗[k] A,
        W.subtype.rTensor (A ⊗[k] A) ((Coalgebra.comul (R := k) (A := A)).lTensor W t) =
          (Coalgebra.comul (R := k) (A := A)).lTensor M (W.subtype.rTensor A t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a c => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hassoc, h1,
      LinearMap.comp_apply, h2, rTensor_subtype_subCoact, coassoc_apply]
  counit := by
    apply LinearMap.ext
    intro v
    apply rTensor_subtype_injective W k
    have h2 : ∀ t : W ⊗[k] A,
        W.subtype.rTensor k ((Coalgebra.counit (R := k) (A := A)).lTensor W t) =
          (Coalgebra.counit (R := k) (A := A)).lTensor M (W.subtype.rTensor A t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a c => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [LinearMap.comp_apply, h2, rTensor_subtype_subCoact, counit_apply]
    rfl

end Sub

/-- The action of a linear functional `φ` on the coalgebra on a comodule:
`v ↦ (id ⊗ φ) (coact v)`, read in `M ⊗ k = M`. The functionals are taken with their
convolution product. -/
def dualAction (M : Comod.{u, v, w} k A) (φ : WithConv (A →ₗ[k] k)) : Module.End k M :=
  (TensorProduct.rid k M).toLinearMap ∘ₗ φ.ofConv.lTensor M ∘ₗ M.coact

end Fixtures

section Tests

variable {k : Type u} [Field k] {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- The regular comodule coacts by the comultiplication. -/
theorem regular_coact : ∀ (C : Type v) [AddCommGroup C] [Module k C] [Coalgebra k C],
    (regular k C).coact = (Coalgebra.comul : C →ₗ[k] C ⊗[k] C) :=
  fun _ _ _ _ => rfl

/-- In the regular comodule of a monoid algebra each element `g` of the monoid spans a
subcomodule: the coaction sends it to `g ⊗ g`. -/
theorem regular_monoidAlgebra_coact_single : ∀ (G : Type v) (g : G),
    (regular k (MonoidAlgebra k G)).coact (MonoidAlgebra.single g 1) =
      MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single g (1 : k) := by
  intro G g
  change Coalgebra.comul (R := k) (MonoidAlgebra.single g (1 : k)) = _
  rw [MonoidAlgebra.comul_single]
  simp

/-- A coaction is injective: the counit recovers the vector. -/
theorem coact_injective : ∀ M : Comod.{u, v, w} k A, Function.Injective M.coact := by
  intro M v w h
  have h1 := congrArg ((Coalgebra.counit (R := k) (A := A)).lTensor M) h
  rw [counit_apply, counit_apply] at h1
  have h2 := congrArg (TensorProduct.rid k M) h1
  simpa only [TensorProduct.rid_tmul, one_smul] using h2

/-- The zero map is not a coaction on a nonzero space. -/
theorem coact_ne_zero : ∀ M : Comod.{u, v, w} k A, Nontrivial M → M.coact ≠ 0 := by
  intro M hM h0
  obtain ⟨v, w, hvw⟩ := hM
  exact hvw (coact_injective M (by rw [h0, LinearMap.zero_apply, LinearMap.zero_apply]))

/-- If a coaction sends a nonzero vector `v` to `v ⊗ x`, then `x` is group-like. -/
theorem isGroupLikeElem_of_coact_eq_tmul : ∀ (M : Comod.{u, v, w} k A) (v : M) (x : A), v ≠ 0 →
    M.coact v = v ⊗ₜ[k] x → IsGroupLikeElem k x := by
  intro M v x hv h
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual k M, f v ≠ 0 := by
    by_contra hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1
      fun f => not_not.1 fun hf => hcon ⟨f, hf⟩)
  constructor
  · have h1 := counit_apply M v
    rw [h, LinearMap.lTensor_tmul] at h1
    have h2 := congrArg (TensorProduct.rid k M) h1
    rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul] at h2
    have h3 : (Coalgebra.counit (R := k) x - 1) • v = 0 := by rw [sub_smul, h2, one_smul, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · exact absurd h4 hv
  · have h1 := coassoc_apply M v
    rw [h, LinearMap.rTensor_tmul, h, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul] at h1
    have h2 := congrArg (fun t => TensorProduct.lid k (A ⊗[k] A) (f.rTensor (A ⊗[k] A) t)) h1
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at h2
    exact ((smul_right_injective (A ⊗[k] A) hf) h2).symm

/-- A scalar multiple `c • g` of a group-like element with `c ≠ 1` is not group-like, so
`v ↦ v ⊗ (c • g)` is not the coaction of any comodule on a nonzero vector. -/
theorem not_exists_coact_eq_tmul_smul : ∀ (g : A) (c : k), IsGroupLikeElem k g → c ≠ 1 →
    ¬ ∃ (M : Comod.{u, v, w} k A) (v : M), v ≠ 0 ∧ M.coact v = v ⊗ₜ[k] (c • g) := by
  rintro g c hg hc ⟨M, v, hv, h⟩
  have h1 := (isGroupLikeElem_of_coact_eq_tmul M v (c • g) hv h).counit_eq_one
  rw [map_smul, hg.counit_eq_one, smul_eq_mul, mul_one] at h1
  exact hc h1

/-- The unit of the convolution algebra of functionals, the counit, acts as the identity. -/
theorem dualAction_one : ∀ M : Comod.{u, v, w} k A, dualAction M 1 = 1 := by
  intro M
  apply LinearMap.ext
  intro v
  change TensorProduct.rid k M
    ((Algebra.linearMap k k ∘ₗ Coalgebra.counit (R := k) (A := A)).lTensor M (M.coact v)) = v
  rw [LinearMap.lTensor_comp, LinearMap.comp_apply, counit_apply, LinearMap.lTensor_tmul,
    Algebra.linearMap_apply, map_one, TensorProduct.rid_tmul, one_smul]

/-- The action of functionals is multiplicative for the convolution product: acting by `ψ`
and then by `φ` is acting by `φ * ψ`. A right comodule is a left module over the dual
algebra. -/
theorem dualAction_mul : ∀ (M : Comod.{u, v, w} k A) (φ ψ : WithConv (A →ₗ[k] k)),
    dualAction M (φ * ψ) = dualAction M φ * dualAction M ψ := by
  intro M φ ψ
  have h1 : dualAction M φ ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ ψ.ofConv.lTensor M =
      (TensorProduct.rid k M).toLinearMap ∘ₗ
        (LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv).lTensor M ∘ₗ
          (TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A := by
    apply TensorProduct.ext'
    intro m a
    have key : ∀ t : M ⊗[k] A, TensorProduct.rid k M
        ((LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv).lTensor M
          (TensorProduct.assoc k M A A (t ⊗ₜ[k] a))) =
        ψ.ofConv a • TensorProduct.rid k M (φ.ofConv.lTensor M t) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m' a' =>
        simp only [TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, LinearMap.comp_apply,
          TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.rid_tmul, smul_smul]
        rw [mul_comm]
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy, smul_add]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
    rw [key]
    rfl
  symm
  calc dualAction M φ * dualAction M ψ
      = (dualAction M φ ∘ₗ (TensorProduct.rid k M).toLinearMap ∘ₗ ψ.ofConv.lTensor M) ∘ₗ
          M.coact := rfl
    _ = (TensorProduct.rid k M).toLinearMap ∘ₗ
          (LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv).lTensor M ∘ₗ
            ((TensorProduct.assoc k M A A).toLinearMap ∘ₗ M.coact.rTensor A ∘ₗ M.coact) := by
        rw [h1]
        rfl
    _ = dualAction M (φ * ψ) := by
        have h2 : (φ * ψ).ofConv =
            (LinearMap.mul' k k ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv) ∘ₗ
              Coalgebra.comul (R := k) (A := A) := rfl
        rw [M.coassoc, dualAction, h2]
        conv_rhs => rw [LinearMap.lTensor_comp]
        rfl

/-- On the regular comodule a functional `φ` acts faithfully: the counit of `φ` acting on
`c` is `φ c`. -/
theorem counit_dualAction_regular : ∀ (C : Type v) [AddCommGroup C] [Module k C]
    [Coalgebra k C] (φ : WithConv (C →ₗ[k] k)) (c : C),
    Coalgebra.counit (R := k) (A := C) (dualAction (regular k C) φ c) = φ.ofConv c := by
  intro C _ _ _ φ c
  have key : ∀ t : C ⊗[k] C, Coalgebra.counit (R := k) (A := C)
      (TensorProduct.rid k C (φ.ofConv.lTensor C t)) =
      φ.ofConv (TensorProduct.lid k C ((Coalgebra.counit (R := k) (A := C)).rTensor C t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, LinearMap.rTensor_tmul,
        TensorProduct.lid_tmul, map_smul, smul_eq_mul]
      rw [mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  change Coalgebra.counit (R := k) (A := C)
    (TensorProduct.rid k C (φ.ofConv.lTensor C (Coalgebra.comul (R := k) c))) = φ.ofConv c
  rw [key, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- The coaction on a subcomodule is the coaction of the comodule. -/
theorem sub_coact : ∀ (M : Comod.{u, v, w} k A) (W : Submodule k M)
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) (w : W),
    W.subtype.rTensor A ((sub M W hW).coact w) = M.coact (w : M) :=
  fun M W hW w => rTensor_subtype_subCoact M W hW w

/-- Every element of a comodule, of any dimension, lies in a finite-dimensional subspace that
the coaction preserves. -/
theorem exists_finite_sub_mem : ∀ (M : Comod.{u, v, w} k A) (m : M),
    ∃ W : Submodule k M, Module.Finite k W ∧
      (∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) ∧ m ∈ W := by
  classical
  intro M m
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  let b := Module.Basis.ofVectorSpace k A
  let f := TensorProduct.equivFinsuppOfBasisRight b (M.coact m)
  have hf : M.coact m = f.sum fun i x => x ⊗ₜ[k] b i := by
    rw [← TensorProduct.equivFinsuppOfBasisRight_symm_apply, LinearEquiv.symm_apply_apply]
  let W : Submodule k M := Submodule.span k (f.support.image f : Set M)
  have hmem : ∀ i, f i ∈ W := by
    intro i
    by_cases hi : i ∈ f.support
    · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem f hi))
    · rw [Finsupp.notMem_support_iff.1 hi]
      exact W.zero_mem
  have hρm : M.coact m ∈ LinearMap.range (W.subtype.rTensor A) := by
    rw [hf]
    apply Submodule.sum_mem
    intro i _
    exact ⟨(⟨f i, hmem i⟩ : W) ⊗ₜ[k] b i, rfl⟩
  have keyA : ∀ (φ : A →ₗ[k] k) (t : M ⊗[k] A),
      M.coact (TensorProduct.rid k M (φ.lTensor M t)) =
        TensorProduct.rid k (M ⊗[k] A)
          (φ.lTensor (M ⊗[k] A) (M.coact.rTensor A t)) := by
    intro φ t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.rTensor_tmul]
    | add x y hx hy => simp only [map_add, hx, hy]
  have keyB : ∀ (φ : A →ₗ[k] k) (s : (M ⊗[k] A) ⊗[k] A),
      TensorProduct.rid k (M ⊗[k] A) (φ.lTensor (M ⊗[k] A) s) =
        ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor M
          (TensorProduct.assoc k M A A s) := fun φ s =>
    LinearMap.congr_fun (show (TensorProduct.rid k (M ⊗[k] A)).toLinearMap ∘ₗ
      φ.lTensor (M ⊗[k] A) = ((TensorProduct.rid k A).toLinearMap ∘ₗ φ.lTensor A).lTensor M ∘ₗ
        (TensorProduct.assoc k M A A).toLinearMap from TensorProduct.ext_threefold fun x y z => by
          simp [TensorProduct.tmul_smul]) s
  have hcomm : ∀ (T : A →ₗ[k] A) (w : W ⊗[k] A),
      W.subtype.rTensor A (T.lTensor W w) = T.lTensor M (W.subtype.rTensor A w) := by
    intro T w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  refine ⟨W, FiniteDimensional.span_finset k _, ?_, ?_⟩
  · intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      have hfi : f i = TensorProduct.rid k M ((b.coord i).lTensor M (M.coact m)) :=
        TensorProduct.equivFinsuppOfBasisRight_apply b _ i
      obtain ⟨w, hw⟩ := hρm
      rw [hfi, keyA, keyB, coassoc_apply, ← LinearMap.lTensor_comp_apply, ← hw]
      exact ⟨((TensorProduct.rid k A).toLinearMap ∘ₗ (b.coord i).lTensor A ∘ₗ
        Coalgebra.comul).lTensor W w, hcomm _ w⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hx
  · have h1 := counit_apply M m
    have h2 : m = TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := A)).lTensor M
        (M.coact m)) := by
      rw [h1, TensorProduct.rid_tmul, one_smul]
    rw [h2, hf, Finsupp.sum, map_sum, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    exact W.smul_mem _ (hmem i)

/-- The coaction of a comodule is that of exactly one right comodule structure
(`RightComodule`) on its vector space. -/
theorem existsUnique_rightComodule (M : Comod.{u, v, w} k A) :
    ∃! P : RightComodule k A M, P.coact = M.coact := by
  refine ⟨⟨M.coact, M.coassoc, LinearMap.ext fun m => ?_⟩, rfl, fun P hP => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, M.counit_apply, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, one_smul, LinearMap.id_apply]
  · cases P
    cases hP
    rfl

/-- Conversely, a vector space with a right comodule structure (`RightComodule`) is a comodule:
there is one with the same space and coaction. -/
theorem exists_equiv_of_rightComodule {V : Type w} [AddCommGroup V] [Module k V]
    (P : RightComodule k A V) : ∃ (M : Comod.{u, v, w} k A) (e : M ≃ₗ[k] V),
      P.coact ∘ₗ e.toLinearMap = e.toLinearMap.rTensor A ∘ₗ M.coact := by
  refine ⟨⟨V, P.coact, P.coassoc, LinearMap.ext fun m => ?_⟩, LinearEquiv.refl k V, ?_⟩
  · exact ((TensorProduct.rid k V).eq_symm_apply.2 (LinearMap.congr_fun P.coact_counit m)).trans
      (TensorProduct.rid_symm_apply m)
  · change P.coact = (LinearMap.id : V →ₗ[k] V).rTensor A ∘ₗ P.coact
    rw [LinearMap.rTensor_id, LinearMap.id_comp]

end Tests

end Comod

namespace FDComod

open scoped TensorProduct

open CategoryTheory

universe u v

section Fixtures

variable (k : Type u) [Field k]

/-- The regular comodule of a finite-dimensional coalgebra. -/
def regular (C : Type u) [AddCommGroup C] [Module k C] [Module.Finite k C] [Coalgebra k C] :
    FDComod k C where
  toComod := Comod.regular k C
  isFinite := inferInstanceAs (Module.Finite k C)

variable {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A finite-dimensional subcomodule: a finite-dimensional subspace `W` of a comodule `M` with
`coact W ⊆ W ⊗ A`, coacted on by the coaction of `M`. -/
noncomputable def sub (M : Comod.{u, v, u} k A) (W : Submodule k M) [Module.Finite k W]
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) : FDComod k A where
  toComod := Comod.sub M W hW
  isFinite := inferInstanceAs (Module.Finite k W)

/-- The line on which the coalgebra coacts through a group-like element `g`: the coaction
sends `c` to `c ⊗ g`. -/
def ofGroupLike (g : A) (hg : IsGroupLikeElem k g) : FDComod k A where
  carrier := k
  coact := (TensorProduct.mk k k A).flip g
  coassoc := by
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
      LinearMap.lTensor_tmul, hg.comul_eq_tmul_self]
  counit := by
    apply LinearMap.ext_ring
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, hg.counit_eq_one]

/-- The plane with basis `v₀`, `v₁` and coaction `v₀ ↦ v₀ ⊗ g`, `v₁ ↦ v₀ ⊗ x + v₁ ⊗ h`, for
group-like `g`, `h` and an element `x` with `Δ x = g ⊗ x + x ⊗ h`: an extension of the line of
`h` by the line of `g`. -/
noncomputable def extension (g h x : A) (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h)
    (hx : Coalgebra.comul (R := k) x = g ⊗ₜ[k] x + x ⊗ₜ[k] h) : FDComod k A where
  carrier := Fin 2 → k
  coact := (Pi.basisFun k (Fin 2)).constr k
    ![Pi.single 0 1 ⊗ₜ[k] g, Pi.single 0 1 ⊗ₜ[k] x + Pi.single 1 1 ⊗ₜ[k] h]
  coassoc := by
    apply (Pi.basisFun k (Fin 2)).ext
    intro i
    fin_cases i
    · simp [hg.comul_eq_tmul_self]
    · simp [hh.comul_eq_tmul_self, hx, TensorProduct.tmul_add, TensorProduct.add_tmul, add_assoc]
  counit := by
    have hε : Coalgebra.counit (R := k) x = 0 := by
      have h1 := Coalgebra.rTensor_counit_comul (R := k) x
      rw [hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hg.counit_eq_one] at h1
      have h2 := congrArg (fun t => Coalgebra.counit (R := k) (TensorProduct.lid k A t)) h1
      simp only [map_add, TensorProduct.lid_tmul, map_smul, smul_eq_mul, one_mul,
        hh.counit_eq_one, mul_one] at h2
      exact add_eq_left.mp h2
    apply (Pi.basisFun k (Fin 2)).ext
    intro i
    fin_cases i
    · simp [hg.counit_eq_one]
    · simp [hh.counit_eq_one, hε]

/-- The basis `v₀`, `v₁` of the extension. -/
noncomputable def extensionBasis (g h x : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h) (hx : Coalgebra.comul (R := k) x = g ⊗ₜ[k] x + x ⊗ₜ[k] h) :
    Module.Basis (Fin 2) k (extension k g h x hg hh hx) :=
  Pi.basisFun k (Fin 2)

end Fixtures

section Tests

variable {k : Type u} [Field k] {A : Type v} [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- A finite-dimensional comodule is a comodule, in the universe of the field, whose space is
finite-dimensional, and every such comodule underlies exactly one. -/
theorem existsUnique_toComod_eq : ∀ N : Comod.{u, v, u} k A, Module.Finite k N →
    ∃! M : FDComod k A, M.toComod = N := by
  intro N hN
  refine ⟨{ toComod := N }, rfl, ?_⟩
  rintro ⟨M⟩ rfl
  rfl

/-- The regular comodule of a monoid algebra is finite-dimensional only for a finite monoid:
for an infinite monoid it is a comodule that underlies no finite-dimensional comodule. -/
theorem finite_of_toComod_eq_regular_monoidAlgebra : ∀ (G : Type u)
    (M : FDComod k (MonoidAlgebra k G)), M.toComod = Comod.regular k (MonoidAlgebra k G) →
    Finite G := by
  intro G M hM
  have h1 : Module.Finite k (Comod.regular k (MonoidAlgebra k G)) := by
    rw [← hM]
    exact M.isFinite
  have h2 : Module.Finite k (MonoidAlgebra k G) := h1
  exact Module.Finite.finite_basis (MonoidAlgebra.basis G k)

/-- The line of a group-like element `g` coacts by `c ↦ c ⊗ g`. -/
theorem ofGroupLike_coact : ∀ (g : A) (hg : IsGroupLikeElem k g) (c : k),
    (ofGroupLike k g hg).coact c = c ⊗ₜ[k] g :=
  fun _ _ _ => rfl

/-- The elements `x` for which some finite-dimensional comodule has a nonzero vector `v` with
coaction `v ⊗ x` are exactly the group-like elements. -/
theorem exists_coact_eq_tmul_iff : ∀ x : A,
    (∃ (M : FDComod k A) (v : M), v ≠ 0 ∧ M.coact v = v ⊗ₜ[k] x) ↔ IsGroupLikeElem k x := by
  intro x
  constructor
  · rintro ⟨M, v, hv, h⟩
    exact Comod.isGroupLikeElem_of_coact_eq_tmul M.toComod v x hv h
  · intro hx
    exact ⟨ofGroupLike k x hx, (1 : k), one_ne_zero (α := k), rfl⟩

/-- The coaction of the extension on its two basis vectors. -/
theorem extension_coact : ∀ (g h x : A) (hg : IsGroupLikeElem k g) (hh : IsGroupLikeElem k h)
    (hx : Coalgebra.comul (R := k) x = g ⊗ₜ[k] x + x ⊗ₜ[k] h),
    (extension k g h x hg hh hx).coact (extensionBasis k g h x hg hh hx 0) =
        extensionBasis k g h x hg hh hx 0 ⊗ₜ[k] g ∧
      (extension k g h x hg hh hx).coact (extensionBasis k g h x hg hh hx 1) =
        extensionBasis k g h x hg hh hx 0 ⊗ₜ[k] x +
          extensionBasis k g h x hg hh hx 1 ⊗ₜ[k] h := by
  intro g h x hg hh hx
  constructor
  · change (Pi.basisFun k (Fin 2)).constr k
      ![Pi.single 0 1 ⊗ₜ[k] g, Pi.single 0 1 ⊗ₜ[k] x + Pi.single 1 1 ⊗ₜ[k] h]
      (Pi.basisFun k (Fin 2) 0) = Pi.basisFun k (Fin 2) 0 ⊗ₜ[k] g
    rw [Module.Basis.constr_basis]
    simp
  · change (Pi.basisFun k (Fin 2)).constr k
      ![Pi.single 0 1 ⊗ₜ[k] g, Pi.single 0 1 ⊗ₜ[k] x + Pi.single 1 1 ⊗ₜ[k] h]
      (Pi.basisFun k (Fin 2) 1) =
        Pi.basisFun k (Fin 2) 0 ⊗ₜ[k] x + Pi.basisFun k (Fin 2) 1 ⊗ₜ[k] h
    rw [Module.Basis.constr_basis]
    simp

/-- For group-like `g` and `h`, some comodule has a basis `v₀`, `v₁` with coaction
`v₀ ↦ v₀ ⊗ g`, `v₁ ↦ v₀ ⊗ x + v₁ ⊗ h` exactly when `Δ x = g ⊗ x + x ⊗ h`, that is, when `x` is
skew-primitive of type `(g, h)`. -/
theorem exists_basis_coact_iff_comul_eq : ∀ g h x : A, IsGroupLikeElem k g →
    IsGroupLikeElem k h →
    ((∃ (M : FDComod k A) (b : Module.Basis (Fin 2) k M), M.coact (b 0) = b 0 ⊗ₜ[k] g ∧
        M.coact (b 1) = b 0 ⊗ₜ[k] x + b 1 ⊗ₜ[k] h) ↔
      Coalgebra.comul (R := k) x = g ⊗ₜ[k] x + x ⊗ₜ[k] h) := by
  intro g h x hg hh
  constructor
  · rintro ⟨M, b, h0, h1⟩
    have hc := coassoc_apply M (b 1)
    rw [h1, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, h0, h1, map_add,
      TensorProduct.add_tmul, map_add, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul,
      TensorProduct.assoc_tmul, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      hh.comul_eq_tmul_self] at hc
    have h2 := congrArg
      (fun t => TensorProduct.lid k (A ⊗[k] A) ((b.coord 0).rTensor (A ⊗[k] A) t)) hc
    simp only [map_add, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, one_smul] at h2
    have hz : (Finsupp.single (1 : Fin 2) (1 : k)) 0 = 0 := by simp
    rw [hz, zero_smul, add_zero, add_zero] at h2
    exact h2.symm
  · intro hx
    exact ⟨extension k g h x hg hh hx, extensionBasis k g h x hg hh hx,
      (extension_coact g h x hg hh hx).1, (extension_coact g h x hg hh hx).2⟩

/-- Comodule maps commute with the action of every functional. -/
theorem dualAction_comm : ∀ (M N : FDComod k A) (f : M ⟶ N) (φ : WithConv (A →ₗ[k] k)),
    Hom.toLinearMap f ∘ₗ Comod.dualAction M.toComod φ =
      Comod.dualAction N.toComod φ ∘ₗ Hom.toLinearMap f := by
  intro M N f φ
  have h1 : Hom.toLinearMap f ∘ₗ (TensorProduct.rid k M).toLinearMap =
      (TensorProduct.rid k N).toLinearMap ∘ₗ (Hom.toLinearMap f).rTensor k := by
    apply TensorProduct.ext'
    intro m c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
      LinearMap.rTensor_tmul, map_smul]
  calc Hom.toLinearMap f ∘ₗ Comod.dualAction M.toComod φ
      = (Hom.toLinearMap f ∘ₗ (TensorProduct.rid k M).toLinearMap) ∘ₗ
          φ.ofConv.lTensor M ∘ₗ M.coact := rfl
    _ = (TensorProduct.rid k N).toLinearMap ∘ₗ
          ((Hom.toLinearMap f).rTensor k ∘ₗ φ.ofConv.lTensor M) ∘ₗ M.coact := by
        rw [h1]
        rfl
    _ = (TensorProduct.rid k N).toLinearMap ∘ₗ φ.ofConv.lTensor N ∘ₗ
          ((Hom.toLinearMap f).rTensor A ∘ₗ M.coact) := by
        rw [LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
        rfl
    _ = Comod.dualAction N.toComod φ ∘ₗ Hom.toLinearMap f := by
        rw [← Hom.comm f]
        rfl

omit [Coalgebra k A] in
/-- A tensor in `V ⊗ A` vanishes as soon as every functional on `A` sends it to zero. -/
theorem eq_zero_of_forall_lTensor_eq_zero {V : Type u} [AddCommGroup V] [Module k V]
    (t : V ⊗[k] A) (h : ∀ φ : A →ₗ[k] k, TensorProduct.rid k V (φ.lTensor V t) = 0) : t = 0 := by
  classical
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup k
  let b := Module.Basis.ofVectorSpace k A
  apply (TensorProduct.equivFinsuppOfBasisRight b).injective
  ext i
  rw [TensorProduct.equivFinsuppOfBasisRight_apply, h, map_zero, Finsupp.zero_apply]

/-- The comodule maps are exactly the linear maps that commute with the action of every
functional: a map of comodules is a map of modules over the dual algebra, and conversely. -/
theorem exists_hom_iff_forall_dualAction_comm : ∀ (M N : FDComod k A) (f : M →ₗ[k] N),
    (∃ g : M ⟶ N, Hom.toLinearMap g = f) ↔
      ∀ φ : WithConv (A →ₗ[k] k),
        f ∘ₗ Comod.dualAction M.toComod φ = Comod.dualAction N.toComod φ ∘ₗ f := by
  intro M N f
  constructor
  · rintro ⟨g, rfl⟩ φ
    exact dualAction_comm M N g φ
  · intro h
    refine ⟨ofHom f ?_, rfl⟩
    apply LinearMap.ext
    intro v
    rw [← sub_eq_zero]
    apply eq_zero_of_forall_lTensor_eq_zero
    intro φ
    have key : ∀ t : M ⊗[k] A, TensorProduct.rid k N (φ.lTensor N (f.rTensor A t)) =
        f (TensorProduct.rid k M (φ.lTensor M t)) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul m a =>
        simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
          map_smul]
      | add x y hx hy => simp only [map_add, hx, hy]
    have h1 : f (Comod.dualAction M.toComod (WithConv.toConv φ) v) =
        Comod.dualAction N.toComod (WithConv.toConv φ) (f v) :=
      LinearMap.congr_fun (h (WithConv.toConv φ)) v
    rw [map_sub, map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, key]
    exact h1.symm

/-- The coaction on a finite-dimensional subcomodule is the coaction of the comodule. -/
theorem sub_coact : ∀ (M : Comod.{u, v, u} k A) (W : Submodule k M) [Module.Finite k W]
    (hW : ∀ w ∈ W, M.coact w ∈ LinearMap.range (W.subtype.rTensor A)) (w : W),
    W.subtype.rTensor A ((sub k M W hW).coact w) = M.coact (w : M) :=
  fun M W _ hW w => Comod.rTensor_subtype_subCoact M W hW w

/-- A comodule is the sum of its finite-dimensional subcomodules: every element lies in the
image of a finite-dimensional comodule embedded compatibly with the coactions. In particular
a coalgebra coacting on itself is the sum of its finite-dimensional subcomodules. -/
theorem exists_subcomodule_mem : ∀ (M : Comod.{u, v, u} k A) (m : M),
    ∃ (N : FDComod k A) (ι : N →ₗ[k] M), Function.Injective ι ∧
      (∀ v : N, ι.rTensor A (N.coact v) = M.coact (ι v)) ∧ m ∈ LinearMap.range ι := by
  intro M m
  obtain ⟨W, hfin, hW, hm⟩ := Comod.exists_finite_sub_mem M m
  exact ⟨sub k M W hW, W.subtype, W.injective_subtype,
    fun v => Comod.rTensor_subtype_subCoact M W hW v, ⟨⟨m, hm⟩, rfl⟩⟩

/-- Morphisms compose as linear maps. -/
theorem comp_apply : ∀ (M N P : FDComod k A) (f : M ⟶ N) (g : N ⟶ P) (v : M),
    Hom.toLinearMap (f ≫ g) v = Hom.toLinearMap g (Hom.toLinearMap f v) :=
  fun _ _ _ _ _ _ => rfl

/-- The isomorphisms of the category are the bijective comodule maps. -/
theorem isIso_iff_bijective : ∀ (M N : FDComod k A) (f : M ⟶ N),
    IsIso f ↔ Function.Bijective (Hom.toLinearMap f) := by
  intro M N f
  constructor
  · intro hf
    have h1 : Hom.toLinearMap (inv f) ∘ₗ Hom.toLinearMap f = LinearMap.id := by
      rw [← toLinearMap_comp, IsIso.hom_inv_id, toLinearMap_id]
    have h2 : Hom.toLinearMap f ∘ₗ Hom.toLinearMap (inv f) = LinearMap.id := by
      rw [← toLinearMap_comp, IsIso.inv_hom_id, toLinearMap_id]
    exact ⟨Function.LeftInverse.injective (g := Hom.toLinearMap (inv f))
        fun v => LinearMap.congr_fun h1 v,
      Function.RightInverse.surjective (g := Hom.toLinearMap (inv f))
        fun v => LinearMap.congr_fun h2 v⟩
  · intro hf
    let e : M ≃ₗ[k] N := LinearEquiv.ofBijective (Hom.toLinearMap f) hf
    have he : e.toLinearMap = Hom.toLinearMap f := rfl
    have h1 : e.symm.toLinearMap ∘ₗ Hom.toLinearMap f = LinearMap.id := by
      rw [← he, LinearEquiv.symm_comp]
    have h2 : Hom.toLinearMap f ∘ₗ e.symm.toLinearMap = LinearMap.id := by
      rw [← he, LinearEquiv.comp_symm]
    have hcomm : M.coact ∘ₗ e.symm.toLinearMap = e.symm.toLinearMap.rTensor A ∘ₗ N.coact := by
      calc M.coact ∘ₗ e.symm.toLinearMap
          = (e.symm.toLinearMap.rTensor A ∘ₗ (Hom.toLinearMap f).rTensor A) ∘ₗ M.coact ∘ₗ
              e.symm.toLinearMap := by
            rw [← LinearMap.rTensor_comp, h1, LinearMap.rTensor_id, LinearMap.id_comp]
        _ = e.symm.toLinearMap.rTensor A ∘ₗ ((Hom.toLinearMap f).rTensor A ∘ₗ M.coact) ∘ₗ
              e.symm.toLinearMap := rfl
        _ = e.symm.toLinearMap.rTensor A ∘ₗ N.coact ∘ₗ (Hom.toLinearMap f ∘ₗ
              e.symm.toLinearMap) := by
            rw [← Hom.comm f]
            rfl
        _ = e.symm.toLinearMap.rTensor A ∘ₗ N.coact := by rw [h2, LinearMap.comp_id]
    exact ⟨⟨ofHom e.symm.toLinearMap hcomm, hom_ext h1, hom_ext h2⟩⟩

/-- Changing `x` by a multiple of `g - h`, a trivial skew-primitive element, gives an isomorphic
extension: if `x' + c • h = x + c • g`, the change of basis `v₁ ↦ v₁ + c • v₀` is an
isomorphism from the extension of `x'` to the extension of `x`. -/
theorem nonempty_extension_iso : ∀ (g h x x' : A) (c : k) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h) (hx : Coalgebra.comul (R := k) x = g ⊗ₜ[k] x + x ⊗ₜ[k] h)
    (hx' : Coalgebra.comul (R := k) x' = g ⊗ₜ[k] x' + x' ⊗ₜ[k] h), x' + c • h = x + c • g →
    Nonempty (extension k g h x' hg hh hx' ≅ extension k g h x hg hh hx) := by
  intro g h x x' c hg hh hx hx' hxx'
  let b := Pi.basisFun k (Fin 2)
  let ρ : A → (Fin 2 → k) →ₗ[k] (Fin 2 → k) ⊗[k] A := fun y =>
    b.constr k ![Pi.single 0 1 ⊗ₜ[k] g, Pi.single 0 1 ⊗ₜ[k] y + Pi.single 1 1 ⊗ₜ[k] h]
  have hb : ∀ i, b i = Pi.single i 1 := fun i => Pi.basisFun_apply k (Fin 2) i
  have hρ0 : ∀ y, ρ y (b 0) = b 0 ⊗ₜ[k] g := by
    intro y
    rw [Module.Basis.constr_basis, hb]
    rfl
  have hρ1 : ∀ y, ρ y (b 1) = b 0 ⊗ₜ[k] y + b 1 ⊗ₜ[k] h := by
    intro y
    rw [Module.Basis.constr_basis, hb, hb]
    rfl
  let F : (Fin 2 → k) →ₗ[k] (Fin 2 → k) := b.constr k ![b 0, b 1 + c • b 0]
  let G : (Fin 2 → k) →ₗ[k] (Fin 2 → k) := b.constr k ![b 0, b 1 - c • b 0]
  have hF0 : F (b 0) = b 0 := by
    rw [Module.Basis.constr_basis]
    rfl
  have hF1 : F (b 1) = b 1 + c • b 0 := by
    rw [Module.Basis.constr_basis]
    rfl
  have hG0 : G (b 0) = b 0 := by
    rw [Module.Basis.constr_basis]
    rfl
  have hG1 : G (b 1) = b 1 - c • b 0 := by
    rw [Module.Basis.constr_basis]
    rfl
  have hGF : G ∘ₗ F = LinearMap.id := by
    apply b.ext
    intro i
    fin_cases i
    · change G (F (b 0)) = b 0
      rw [hF0, hG0]
    · change G (F (b 1)) = b 1
      rw [hF1, map_add, map_smul, hG0, hG1, sub_add_cancel]
  have hFG : F ∘ₗ G = LinearMap.id := by
    apply b.ext
    intro i
    fin_cases i
    · change F (G (b 0)) = b 0
      rw [hG0, hF0]
    · change F (G (b 1)) = b 1
      rw [hG1, map_sub, map_smul, hF0, hF1, add_sub_cancel_right]
  have hF : ρ x ∘ₗ F = F.rTensor A ∘ₗ ρ x' := by
    apply b.ext
    intro i
    fin_cases i
    · change ρ x (F (b 0)) = F.rTensor A (ρ x' (b 0))
      rw [hF0, hρ0, hρ0, LinearMap.rTensor_tmul, hF0]
    · change ρ x (F (b 1)) = F.rTensor A (ρ x' (b 1))
      rw [hF1, map_add, map_smul, hρ0, hρ1, hρ1, map_add, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, hF0, hF1, TensorProduct.add_tmul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul, TensorProduct.smul_tmul, add_right_comm,
        ← TensorProduct.tmul_add, ← hxx', TensorProduct.tmul_add, add_right_comm, add_assoc]
  let f : extension k g h x' hg hh hx' ⟶ extension k g h x hg hh hx := ofHom F hF
  have hbij : Function.Bijective (Hom.toLinearMap f) :=
    ⟨Function.LeftInverse.injective (g := G) fun v => LinearMap.congr_fun hGF v,
      Function.RightInverse.surjective (g := G) fun v => LinearMap.congr_fun hFG v⟩
  have hiso : IsIso f := (isIso_iff_bijective _ _ f).2 hbij
  exact ⟨asIso f⟩

/-- There is no nonzero comodule map between the lines of two different group-like
elements. -/
theorem hom_ofGroupLike_eq_zero : ∀ (g h : A) (hg : IsGroupLikeElem k g)
    (hh : IsGroupLikeElem k h), g ≠ h → ∀ f : ofGroupLike k g hg ⟶ ofGroupLike k h hh, f = 0 := by
  intro g h hg hh hne f
  let F : k →ₗ[k] k := Hom.toLinearMap f
  have h1 : (TensorProduct.mk k k A).flip h (F 1) =
      F.rTensor A ((TensorProduct.mk k k A).flip g 1) := Hom.comm_apply f (1 : k)
  have h2 : F 1 ⊗ₜ[k] h = F 1 ⊗ₜ[k] g := h1
  have h3 := congrArg (TensorProduct.lid k A) h2
  rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at h3
  have hF : F = 0 := by
    apply LinearMap.ext_ring
    by_contra h5
    exact hne (smul_right_injective A h5 h3).symm
  exact hom_ext hF

/-- Every endomorphism of the line of a group-like element is a unique scalar multiple of the
identity. -/
theorem end_ofGroupLike : ∀ (g : A) (hg : IsGroupLikeElem k g)
    (f : ofGroupLike k g hg ⟶ ofGroupLike k g hg), ∃! c : k, f = c • 𝟙 (ofGroupLike k g hg) := by
  intro g hg f
  let F : k →ₗ[k] k := Hom.toLinearMap f
  refine ⟨F 1, ?_, ?_⟩
  · have hF : F = F 1 • (LinearMap.id : k →ₗ[k] k) := by
      apply LinearMap.ext_ring
      rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]
    exact hom_ext hF
  · rintro c rfl
    change c = (c • (LinearMap.id : k →ₗ[k] k)) 1
    rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

/-- An injective endomorphism of a finite-dimensional comodule is surjective. -/
theorem surjective_of_injective : ∀ (M : FDComod k A) (f : M ⟶ M),
    Function.Injective (Hom.toLinearMap f) → Function.Surjective (Hom.toLinearMap f) :=
  fun _ _ hf => LinearMap.surjective_of_injective hf

/-- The category of finite-dimensional comodules is abelian. -/
theorem nonempty_abelian : Nonempty (Abelian (FDComod k A)) :=
  ⟨inferInstance⟩

/-- The spaces of comodule maps are finite-dimensional. -/
theorem finite_hom : ∀ M N : FDComod k A, Module.Finite k (M ⟶ N) :=
  fun M N => inferInstanceAs (Module.Finite k (homSubmodule M N))

/-- The category of finite-dimensional comodules is a locally finite `k`-linear abelian
category: it is abelian, its spaces of maps are finite-dimensional and its objects have finite
length. -/
theorem isLocallyFinite : TensorCat.IsLocallyFinite k (FDComod k A) where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := finite_hom
  hasFiniteLength := hasFiniteLength

end Tests

end FDComod
