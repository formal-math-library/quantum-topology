/-
The universal coefficient theorem for singular cochains with values in an injective abelian
group, in terms of chains and cochains.
-/
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Divisible

/-!
# The universal coefficient theorem over an injective group of coefficients

Let `A` be an abelian group which is injective as a `ℤ`-module (Baer's condition
`Module.Baer ℤ A`; every divisible group, in particular the rational numbers).  The cohomology
with coefficients in `A` is then the group of homomorphisms from the integral homology to `A`.
This file proves that statement for singular cochains, in the form in which it is used: with
cochains as functions on the singular simplices of one space `X`, integral chains as finite
combinations of simplices, and the evaluation `Finsupp.linearCombination ℤ φ z` of a cochain `φ`
on a chain `z`.

Relative form, for a subset `S` of `X` (cochains that vanish on `S`, chains whose boundary is
carried by `S`):

* `AlgebraicTopology.exists_isVanishingOn_coboundary_eq`: a cochain of positive degree which
  vanishes on `S` and takes the value zero on all relative cycles is the coboundary of a cochain
  vanishing on `S`; in degree zero it is zero
  (`AlgebraicTopology.eq_zero_of_forall_relativeCycles`).
* `AlgebraicTopology.exists_isVanishingOn_cocycle_eq`: every homomorphism from the relative
  cycles to `A` which vanishes on the chains carried by `S` and on the boundaries is the
  evaluation of a cocycle vanishing on `S`.

The statements for rational coefficients are the case `Module.Baer.of_divisible ℚ`.
-/

open CategoryTheory Simplicial Opposite

universe u v w

noncomputable section

namespace AlgebraicTopology

section Extension

variable {A : Type v} [AddCommGroup A]

/-- **Extension through a homomorphism into an injective group.**  Let `A` satisfy Baer's
condition over the integers.  A homomorphism `f : P → A` which vanishes on the kernel of a
homomorphism `g : P → C` is of the form `e ∘ g` for a homomorphism `e : C → A`. -/
theorem exists_linearMap_comp_eq_of_ker_le (hA : Module.Baer ℤ A) {P : Type*} {C : Type*}
    [AddCommGroup P] [AddCommGroup C] (g : P →ₗ[ℤ] C) (f : P →ₗ[ℤ] A)
    (h : LinearMap.ker g ≤ LinearMap.ker f) : ∃ e : C →ₗ[ℤ] A, e ∘ₗ g = f := by
  obtain ⟨e, he⟩ := hA.extension_property (LinearMap.range g).subtype
    (Submodule.injective_subtype _)
    (((LinearMap.ker g).liftQ f h).comp g.quotKerEquivRange.symm.toLinearMap)
  refine ⟨e, LinearMap.ext fun p => ?_⟩
  have h1 := LinearMap.congr_fun he ⟨g p, LinearMap.mem_range_self g p⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [LinearMap.comp_apply, h1, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]

end Extension

variable {X : Type u} [TopologicalSpace X]

/-! ### Chains: relative cycles -/

/-- The boundary of the boundary of a singular chain is zero, in every degree. -/
theorem singularChainBoundary_singularChainBoundary_succ (k : ℕ) (w : singularChain X (k + 1)) :
    singularChainBoundary X k (singularChainBoundary X (k + 1) w) = 0 := by
  cases k with
  | zero => rfl
  | succ m => exact singularChainBoundary_singularChainBoundary m w

variable (X) in
/-- The **relative cycles** of the pair `(X, S)` in degree `k`: the singular `k`-chains of `X`
whose boundary is carried by `S`. -/
def relativeCycles (S : Set X) (k : ℕ) : Submodule ℤ (singularChain X k) :=
  (singularChainsIn X S (k - 1)).comap (singularChainBoundary X k)

theorem mem_relativeCycles {S : Set X} {k : ℕ} {z : singularChain X k} :
    z ∈ relativeCycles X S k ↔ singularChainBoundary X k z ∈ singularChainsIn X S (k - 1) :=
  Iff.rfl

/-- A chain carried by `S` is a relative cycle of `(X, S)`. -/
theorem singularChainsIn_le_relativeCycles (S : Set X) (k : ℕ) :
    singularChainsIn X S k ≤ relativeCycles X S k := fun _ hz =>
  singularChainBoundary_mem_singularChainsIn hz

/-- A boundary is a relative cycle of `(X, S)`. -/
theorem singularChainBoundary_mem_relativeCycles (S : Set X) (k : ℕ)
    (w : singularChain X (k + 1)) : singularChainBoundary X (k + 1) w ∈ relativeCycles X S k := by
  rw [mem_relativeCycles, singularChainBoundary_singularChainBoundary_succ]
  exact Submodule.zero_mem _

/-! ### Cochains from homomorphisms on chains -/

section Cochain

variable {A : Type v} [AddCommGroup A]

/-- The cochain given by a homomorphism on the chains: its value on a simplex `σ` is the value
of the homomorphism on the chain `σ`. -/
def cochainOfLinearMap {k : ℕ} (e : singularChain X k →ₗ[ℤ] A) : singularCochain X A k :=
  fun σ => e (Finsupp.single σ 1)

/-- The evaluation of the cochain of a homomorphism `e` on a chain is the value of `e`. -/
theorem linearCombination_cochainOfLinearMap {k : ℕ} (e : singularChain X k →ₗ[ℤ] A)
    (c : singularChain X k) :
    Finsupp.linearCombination ℤ (cochainOfLinearMap e) c = e c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | single s a =>
    rw [Finsupp.linearCombination_single, ← Finsupp.smul_single_one s a, map_smul]
    rfl

variable {R : Type w} [CommRing R] [Module R A]

/-- The value of the coboundary of the cochain of a homomorphism `e` on a simplex `τ` is the
value of `e` on the boundary of `τ`. -/
theorem singularCoboundary_cochainOfLinearMap_apply {k : ℕ} (e : singularChain X k →ₗ[ℤ] A)
    (τ : (TopCat.toSSet.obj (TopCat.of X)) _⦋k + 1⦌) :
    singularCoboundary R X A k (cochainOfLinearMap e) τ =
      e (singularChainBoundary X (k + 1) (Finsupp.single τ 1)) := by
  rw [singularCoboundary_apply_eq_linearCombination (R := R),
    linearCombination_cochainOfLinearMap]

end Cochain

/-! ### The relative form -/

section Relative

variable {A : Type v} [AddCommGroup A] {R : Type w} [CommRing R] [Module R A] {S : Set X}

/-- **Universal coefficients, relative form, degree zero.**  A `0`-cochain which takes the value
zero on all relative `0`-cycles of `(X, S)`, that is, on all `0`-chains, is zero. -/
theorem eq_zero_of_forall_relativeCycles {φ : singularCochain X A 0}
    (h : ∀ z ∈ relativeCycles X S 0, Finsupp.linearCombination ℤ φ z = 0) : φ = 0 := by
  funext σ
  have h1 := h (Finsupp.single σ 1) (by
    rw [mem_relativeCycles]
    exact Submodule.zero_mem _)
  rwa [Finsupp.linearCombination_single, one_smul] at h1

/-- **Universal coefficients, relative form: injectivity.**  Let `A` be an injective abelian
group.  A cochain `φ` of degree `m + 1` which takes the value zero on all relative cycles of
`(X, S)` is the coboundary of a cochain that vanishes on `S`.  (Such a `φ` vanishes on `S` and
is a cocycle.) -/
theorem exists_isVanishingOn_coboundary_eq (hA : Module.Baer ℤ A) {m : ℕ}
    {φ : singularCochain X A (m + 1)}
    (h : ∀ z ∈ relativeCycles X S (m + 1), Finsupp.linearCombination ℤ φ z = 0) :
    ∃ χ : singularCochain X A m, IsVanishingOn χ S ∧ singularCoboundary R X A m χ = φ := by
  set g : singularChain X (m + 1) × singularChainsIn X S m →ₗ[ℤ] singularChain X m :=
    (singularChainBoundary X (m + 1)).coprod (singularChainsIn X S m).subtype with hg
  set f : singularChain X (m + 1) × singularChainsIn X S m →ₗ[ℤ] A :=
    (Finsupp.linearCombination ℤ φ).comp (LinearMap.fst ℤ _ _) with hf
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le hA g f (by
    rintro ⟨c, s⟩ hcs
    rw [LinearMap.mem_ker, hg, LinearMap.coprod_apply, Submodule.subtype_apply] at hcs
    rw [LinearMap.mem_ker, hf, LinearMap.comp_apply, LinearMap.fst_apply]
    refine h c ?_
    rw [mem_relativeCycles, eq_neg_of_add_eq_zero_left hcs]
    exact Submodule.neg_mem _ s.2)
  have he' : ∀ (c : singularChain X (m + 1)) (s : singularChainsIn X S m),
      e (g (c, s)) = Finsupp.linearCombination ℤ φ c := fun c s => LinearMap.congr_fun he (c, s)
  refine ⟨cochainOfLinearMap e, fun σ hσ => ?_, funext fun τ => ?_⟩
  · have h1 := he' 0 ⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩
    rw [hg, LinearMap.coprod_apply, map_zero, zero_add, Submodule.subtype_apply, map_zero] at h1
    exact h1
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    have h1 := he' (Finsupp.single τ 1) 0
    rw [hg, LinearMap.coprod_apply, map_zero, add_zero, Finsupp.linearCombination_single,
      one_smul] at h1
    exact h1

/-- **Universal coefficients, relative form: surjectivity.**  Let `A` be an injective abelian
group.  Every homomorphism `l` from the relative `k`-cycles of `(X, S)` to `A` which vanishes on
the chains carried by `S` and on the boundaries of `(k + 1)`-chains is the evaluation of a
cocycle that vanishes on `S`. -/
theorem exists_isVanishingOn_cocycle_eq (hA : Module.Baer ℤ A) {k : ℕ}
    (l : relativeCycles X S k →ₗ[ℤ] A)
    (hS : ∀ z : relativeCycles X S k, (z : singularChain X k) ∈ singularChainsIn X S k → l z = 0)
    (hB : ∀ (w : singularChain X (k + 1)) (z : relativeCycles X S k),
      (z : singularChain X k) = singularChainBoundary X (k + 1) w → l z = 0) :
    ∃ φ : singularCochain X A k, IsVanishingOn φ S ∧ singularCoboundary R X A k φ = 0 ∧
      ∀ z : relativeCycles X S k, Finsupp.linearCombination ℤ φ (z : singularChain X k) = l z := by
  obtain ⟨e, he⟩ := hA.extension_property (relativeCycles X S k).subtype
    (Submodule.injective_subtype _) l
  have he' : ∀ z : relativeCycles X S k, e (z : singularChain X k) = l z := fun z =>
    LinearMap.congr_fun he z
  refine ⟨cochainOfLinearMap e, fun σ hσ => ?_, funext fun τ => ?_, fun z => ?_⟩
  · have hmem := single_mem_singularChainsIn_of_forall_mem σ hσ 1
    exact (he' ⟨Finsupp.single σ 1, singularChainsIn_le_relativeCycles S k hmem⟩).trans
      (hS _ hmem)
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    exact (he' ⟨_, singularChainBoundary_mem_relativeCycles S k (Finsupp.single τ 1)⟩).trans
      (hB (Finsupp.single τ 1) _ rfl)
  · rw [linearCombination_cochainOfLinearMap, he']

end Relative

end AlgebraicTopology
