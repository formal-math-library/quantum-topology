import Canon.Algebra.FreeAlgebra.Completion
import Mathlib.Algebra.Lie.Derivation.Basic
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.FreeAlgebra
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Tangential derivations, cyclic words and the divergence

The objects here are due to Alekseev–Torossian and are set up as Bar-Natan–Dancso recall them.
A derivation of the free Lie algebra is called tangential when each generator is sent to a bracket
of itself with some element. Such derivations make up the Lie algebra `tder_n`. We also define the
space `tr_n` of cyclic words in `n` letters, the trace with values in it, and the divergence, and
let `tder_n` act on `Ass_n`, on its positive part, and on `tr_n`.
-/

noncomputable section

namespace LieDerivation

variable (K : Type*) [CommRing K]
variable {L : Type*} [LieRing L] [LieAlgebra K L]
variable {J : Type*}

/-- The Lie subalgebra of those derivations `δ` of `L` that send every `g j` to a bracket
`⁅g j, m⁆`. -/
def tangential (g : J → L) :
    LieSubalgebra K (LieDerivation K L L) where
  carrier := {δ | ∀ j, ∃ m, δ (g j) = ⁅g j, m⁆}
  zero_mem' j := ⟨0, (lie_zero (g j)).symm⟩
  add_mem' {δ θ} hδ hθ j := by
    obtain ⟨p, hp⟩ := hδ j
    obtain ⟨q, hq⟩ := hθ j
    exact ⟨p + q, by rw [lie_add, add_apply, hp, hq]⟩
  smul_mem' c δ hδ j := by
    obtain ⟨p, hp⟩ := hδ j
    exact ⟨c • p, by rw [lie_smul, smul_apply, hp]⟩
  lie_mem' {δ θ} hδ hθ j := by
    obtain ⟨p, hp⟩ := hδ j
    obtain ⟨q, hq⟩ := hθ j
    refine ⟨δ q - θ p - ⁅q, p⁆, ?_⟩
    simp only [commutator_apply, hp, hq, lie_sub,
      apply_lie_eq_add δ, apply_lie_eq_add θ,
      ← lie_skew q ⁅g j, p⁆, leibniz_lie (g j) q p]
    abel

/-- Membership in `tangential`, spelled out. -/
@[simp]
theorem mem_tangential (g : J → L) (δ : LieDerivation K L L) :
    δ ∈ tangential K g ↔ ∀ j, ∃ m, δ (g j) = ⁅g j, m⁆ :=
  Iff.rfl

end LieDerivation

namespace FreeLieAlgebra

variable (K : Type*) [CommRing K]
variable (N : ℕ)

/-- The Lie algebra `tder_n`: derivations of `lie_n` tangential to its free generators. -/
def tangentialDerivations : LieSubalgebra K
    (LieDerivation K (FreeLieAlgebra K (Fin N)) (FreeLieAlgebra K (Fin N))) :=
  LieDerivation.tangential K (FreeLieAlgebra.of K)

end FreeLieAlgebra

namespace AlekseevTorossian

open FreeAlgebra

variable (K : Type*) [CommRing K]
variable (N : ℕ)

/-- The positive part of `Ass_n` contains every commutator. -/
theorem mul_sub_mul_mem_augmentationIdeal (a b : FreeAlgebra K (Fin N)) :
    a * b - b * a ∈ (augmentationIdeal K (Fin N)).restrictScalars K := by
  simp only [Submodule.restrictScalars_mem, augmentationIdeal, RingHom.mem_ker, map_sub, map_mul]
  exact sub_eq_zero.2 (mul_comm _ _)

/-- The space `tr_n` of cyclic words in `n` letters, where `n` is the argument `N`. It is the
quotient of the positive part `Ass_n^+` of the free associative algebra by the linear span of all
`x_{i_1} x_{i_2} ⋯ x_{i_m} - x_{i_2} ⋯ x_{i_m} x_{i_1}` with `m ≥ 1`. Thus moving the first letter
of a word to its end does not change the class. Nothing is completed: elements are finite
combinations of words.

See more: bar-natan-dancso-w-knotted-ii p.22
See more: bar-natan-dancso-w-knotted-ii p.21
Convention: the ground ring may be any commutative ring, and `n = 0` is allowed, where the space is zero. -/
abbrev CyclicWords : Type _ :=
  ↥((augmentationIdeal K (Fin N)).restrictScalars K) ⧸
    Submodule.span K {c : ↥((augmentationIdeal K (Fin N)).restrictScalars K) |
      ∃ (j : Fin N) (w : List (Fin N)),
        (c : FreeAlgebra K (Fin N)) =
          ((j :: w).map (ι K)).prod - ((w ++ [j]).map (ι K)).prod}

/-- The quotient map `tr : Ass_n^+ → tr_n`. -/
def cyclicTrace :
    ↥((augmentationIdeal K (Fin N)).restrictScalars K) →ₗ[K] CyclicWords K N :=
  Submodule.mkQ _

/-- `cyclicTrace` sends an element to its class. -/
@[simp]
theorem cyclicTrace_apply (c : ↥((augmentationIdeal K (Fin N)).restrictScalars K)) :
    cyclicTrace K N c = Submodule.Quotient.mk c :=
  rfl

/-- The linear map `∂_j`. On a word ending in `x_j` it deletes that last letter; all other words,
including the empty one, go to zero. -/
def dropLastLetter (j : Fin N) :
    FreeAlgebra K (Fin N) →ₗ[K] FreeAlgebra K (Fin N) :=
  (basisFreeMonoid K (Fin N)).constr K fun m =>
    match (FreeMonoid.toList m).reverse with
    | [] => 0
    | i :: t => if i = j then (t.reverse.map (ι K)).prod else 0

/-- A product whose right factor is a letter lies in the positive part. -/
theorem mul_ι_mem_augmentationIdeal (a : FreeAlgebra K (Fin N)) (j : Fin N) :
    a * ι K j ∈ (augmentationIdeal K (Fin N)).restrictScalars K := by
  simp only [Submodule.restrictScalars_mem, augmentationIdeal, RingHom.mem_ker, map_mul]
  simp [algebraMapInv]

section Action

attribute [local instance 100]
  LieRing.ofAssociativeRing

/-- The divergence of Lie words `w_1, …, w_n`, namely `∑ j, tr ((∂_j w_j) x_j)`. -/
def divergence (w : Fin N → FreeLieAlgebra K (Fin N)) :
    CyclicWords K N :=
  ∑ j, cyclicTrace K N
    ⟨_, mul_ι_mem_augmentationIdeal K N
      (dropLastLetter K N j (FreeLieAlgebra.lift K (ι K) (w j))) j⟩

/-- The algebra homomorphism `a ↦ a + (δ a) ε` from `Ass_n` to `Ass_n ⊕ Ass_n ε`, `ε² = 0`, which
is the graph of the derivation given by `δ`. -/
def tderGraph (δ : FreeLieAlgebra.tangentialDerivations K N) :
    FreeAlgebra K (Fin N) →ₐ[K]
      TrivSqZeroExt (FreeAlgebra K (Fin N)) (FreeAlgebra K (Fin N)) :=
  FreeAlgebra.lift K fun j =>
    TrivSqZeroExt.inl (ι K j) + TrivSqZeroExt.inr
      (FreeLieAlgebra.lift K (ι K) ((δ : LieDerivation K _ _) (FreeLieAlgebra.of K j)))

/-- The first component of `tderGraph δ a` is `a` itself. -/
theorem fst_tderGraph (δ : FreeLieAlgebra.tangentialDerivations K N)
    (a : FreeAlgebra K (Fin N)) :
    (tderGraph K N δ a).fst = a := by
  induction a using FreeAlgebra.induction with
  | grade0 c => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | grade1 j => simp [tderGraph]
  | mul b c hb hc => rw [map_mul, TrivSqZeroExt.fst_mul, hb, hc]
  | add b c hb hc => rw [map_add, TrivSqZeroExt.fst_add, hb, hc]

/-- The action of `δ ∈ tder_n` on `Ass_n`, by the derivation of that algebra which extends it. -/
def tderActionFreeAlgebra (δ : FreeLieAlgebra.tangentialDerivations K N) :
    FreeAlgebra K (Fin N) →ₗ[K] FreeAlgebra K (Fin N) :=
  ((TrivSqZeroExt.sndHom (FreeAlgebra K (Fin N)) (FreeAlgebra K (Fin N))).restrictScalars K) ∘ₗ
    (tderGraph K N δ).toLinearMap

/-- On a generator, the action on `Ass_n` is given by `δ`. -/
theorem tderActionFreeAlgebra_ι (δ : FreeLieAlgebra.tangentialDerivations K N) (j : Fin N) :
    tderActionFreeAlgebra K N δ (ι K j) =
      FreeLieAlgebra.lift K (ι K) ((δ : LieDerivation K _ _) (FreeLieAlgebra.of K j)) := by
  simp [tderGraph, tderActionFreeAlgebra]

/-- The action on `Ass_n` obeys the Leibniz rule. -/
theorem tderActionFreeAlgebra_mul (δ : FreeLieAlgebra.tangentialDerivations K N)
    (a b : FreeAlgebra K (Fin N)) :
    tderActionFreeAlgebra K N δ (a * b) =
      a * tderActionFreeAlgebra K N δ b + tderActionFreeAlgebra K N δ a * b := by
  simp [fst_tderGraph, tderActionFreeAlgebra]

/-- The action takes values in the positive part, since the brackets `⁅x_j, m⁆` lie there. -/
theorem tderActionFreeAlgebra_mem (δ : FreeLieAlgebra.tangentialDerivations K N)
    (a : FreeAlgebra K (Fin N)) :
    tderActionFreeAlgebra K N δ a ∈ (augmentationIdeal K (Fin N)).restrictScalars K := by
  induction a using FreeAlgebra.induction with
  | grade0 c => simp [tderActionFreeAlgebra, TrivSqZeroExt.algebraMap_eq_inl']
  | grade1 j =>
    obtain ⟨m, hm⟩ := δ.2 j
    rw [tderActionFreeAlgebra_ι, hm, LieHom.map_lie, LieRing.of_associative_ring_bracket]
    exact mul_sub_mul_mem_augmentationIdeal K N _ _
  | mul b c hb hc =>
    simp only [Submodule.restrictScalars_mem, augmentationIdeal, RingHom.mem_ker] at hb hc ⊢
    rw [tderActionFreeAlgebra_mul, map_add, map_mul, map_mul, hb, hc, mul_zero, zero_mul, add_zero]
  | add b c hb hc =>
    rw [map_add]
    exact add_mem hb hc

/-- Commutators have trace zero. If one factor is a letter, this is the defining relation of
`tr_n`; and if it holds for two elements against everything, it holds for their product. -/
theorem mk_mul_sub_mul_mem_span (a b : FreeAlgebra K (Fin N)) :
    cyclicTrace K N ⟨a * b - b * a, mul_sub_mul_mem_augmentationIdeal K N a b⟩ = 0 := by
  -- every list of generators is the image of a list of indices
  have letters : ∀ t : List (FreeAlgebra K (Fin N)),
      (∀ g ∈ t, g ∈ Set.range (ι K (X := Fin N))) → ∃ w : List (Fin N), w.map (ι K) = t := by
    intro t
    induction t with
    | nil => exact fun _ => ⟨[], rfl⟩
    | cons g t ih =>
      intro ht
      obtain ⟨i, rfl⟩ := ht g (List.mem_cons_self ..)
      obtain ⟨w, rfl⟩ := ih fun g' hg' => ht g' (List.mem_cons_of_mem _ hg')
      exact ⟨i :: w, rfl⟩
  set κ : FreeAlgebra K (Fin N) → FreeAlgebra K (Fin N) → CyclicWords K N := fun p q =>
    cyclicTrace K N ⟨p * q - q * p, mul_sub_mul_mem_augmentationIdeal K N p q⟩
  -- traces add up whenever the commutators do
  have split : ∀ p q p₁ q₁ p₂ q₂ : FreeAlgebra K (Fin N),
      p * q - q * p = (p₁ * q₁ - q₁ * p₁) + (p₂ * q₂ - q₂ * p₂) →
        κ p q = κ p₁ q₁ + κ p₂ q₂ := by
    intro p q p₁ q₁ p₂ q₂ hsum
    simp only [κ, ← map_add]
    refine congrArg _ (Subtype.ext ?_)
    exact hsum
  change κ a b = 0
  induction a using FreeAlgebra.induction generalizing b with
  | grade0 c =>
    simp only [κ, Algebra.commutes, sub_self]
    exact map_zero _
  | grade1 j =>
    have hb : b ∈ Submodule.span K
        ((Submonoid.closure (Set.range (ι K (X := Fin N))) : Submonoid _) : Set _) := by
      rw [← Algebra.adjoin_eq_span, adjoin_range_ι]
      exact trivial
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t, ht, rfl⟩ := Submonoid.exists_list_of_mem_closure hy
      obtain ⟨w, rfl⟩ := letters t ht
      exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨j, w, by simp⟩)
    | zero =>
      simp only [κ, mul_zero, zero_mul, sub_self]
      exact map_zero _
    | add y y' _ _ hy hy' =>
      have hsum := split (ι K j) (y + y') (ι K j) y (ι K j) y'
        (by simp only [mul_add, add_mul]; abel)
      rw [hsum, hy, hy', add_zero]
    | smul c y _ hy =>
      have hc : κ (ι K j) (c • y) = c • κ (ι K j) y := by
        simp only [κ, ← map_smul]
        refine congrArg _ (Subtype.ext ?_)
        simp [smul_sub]
      rw [hc, hy, smul_zero]
  | mul p q hp hq =>
    have hsum := split (p * q) b p (q * b) q (b * p) (by simp only [← mul_assoc]; abel)
    rw [hsum, hp, hq, add_zero]
  | add p q hp hq =>
    have hsum := split (p + q) b p b q b (by simp only [mul_add, add_mul]; abel)
    rw [hsum, hp, hq, add_zero]

/-- The action of `δ ∈ tder_n` on `Ass_n^+`, by restriction. -/
def tderActionAugmentationIdeal (δ : FreeLieAlgebra.tangentialDerivations K N) :
    ↥((augmentationIdeal K (Fin N)).restrictScalars K) →ₗ[K]
      ↥((augmentationIdeal K (Fin N)).restrictScalars K) :=
  (tderActionFreeAlgebra K N δ).restrict
    fun a _ => tderActionFreeAlgebra_mem K N δ a

/-- The action of `δ ∈ tder_n` on `tr_n`, by passage to the quotient. -/
def tderActionCyclicWords (δ : FreeLieAlgebra.tangentialDerivations K N) :
    CyclicWords K N →ₗ[K] CyclicWords K N :=
  Submodule.mapQ _ _ (tderActionAugmentationIdeal K N δ) <|
    Submodule.span_le.2 <| by
    rintro c ⟨j, w, hc⟩
    -- by the Leibniz rule, `x_j w - w x_j` is sent to a sum of two commutators
    have t₁ := mk_mul_sub_mul_mem_span K N (tderActionFreeAlgebra K N δ (ι K j)) (w.map (ι K)).prod
    have t₂ := mk_mul_sub_mul_mem_span K N (ι K j) (tderActionFreeAlgebra K N δ (w.map (ι K)).prod)
    have t := congrArg₂ (· + ·) t₁ t₂
    rw [add_zero, ← map_add] at t
    rw [SetLike.mem_coe]
    refine Submodule.mem_comap.2 ?_
    refine (Submodule.Quotient.mk_eq_zero _).1
      ((congrArg (cyclicTrace K N) (Subtype.ext ?_)).trans t)
    simp only [tderActionAugmentationIdeal, LinearMap.restrict_apply, Submodule.coe_add, hc,
      List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, map_sub, tderActionFreeAlgebra_mul]
    abel

end Action

end AlekseevTorossian

end
