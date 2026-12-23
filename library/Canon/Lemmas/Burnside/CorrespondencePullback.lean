/-
The pull-back of functions along a correspondence of finite sets.
-/
import Canon.Burnside.Correspondence
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Pi
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# The pull-back of functions along a correspondence

A correspondence `A` from a finite set `X` to a finite set `Y`, with source map `s` and target
map `t`, pulls functions on `Y` with values in a module back to functions on `X`: the function
`φ` goes to `x ↦ ∑_{a, s(a) = x} φ(t(a))`.  This is the map that the correspondence induces on
the cochains of the Khovanov functor, and the map that a disjoint box map refining the
correspondence induces on the cohomology of the wedges of spheres.

The file computes the kernel and the cokernel of the pull-back in the three cases that occur
along the edge of the cube of a diagram of the unknot with one crossing, and for parallel
elements between two sets with one element.

## Main definitions

* `Burnside.Correspondence.pullback A S M`: the pull-back of functions along a correspondence.

## Main results

* `Burnside.Correspondence.bijective_pullback`: the pull-back along a correspondence with
  bijective source and target maps is bijective.
* `Burnside.Correspondence.pullback_apply_of_bijective_target`,
  `Burnside.Correspondence.surjective_pullback_of_bijective_target`,
  `Burnside.Correspondence.nonempty_ker_pullback_linearEquiv`: a merge.  If `X` has one element
  and the target map is bijective, the pull-back is the sum of the values; it is surjective,
  and for `Y` with two elements its kernel is a copy of the module.
* `Burnside.Correspondence.pullback_apply_of_bijective_source`,
  `Burnside.Correspondence.injective_pullback_of_bijective_source`,
  `Burnside.Correspondence.nonempty_quotient_range_pullback_linearEquiv`: a split.  If `Y` has
  one element and the source map is bijective, the pull-back is the diagonal; it is injective,
  and for `X` with two elements its cokernel is a copy of the module.
* `Burnside.Correspondence.pullback_apply_of_subsingleton`,
  `Burnside.Correspondence.injective_pullback_of_subsingleton`,
  `Burnside.Correspondence.nonempty_quotient_range_pullback_linearEquiv_zmod`: parallel
  elements.  Between sets with one element the pull-back multiplies by the number `n` of
  elements of the correspondence, and with integer coefficients its cokernel is `ℤ / n`.
-/

universe u v w

namespace Burnside

namespace Correspondence

variable {X Y : FiniteSet.{u}}

/-- The pull-back of functions along a correspondence `A` from `X` to `Y`: a function `φ` on
`Y` with values in a module `M` goes to the function `x ↦ ∑_{a, s(a) = x} φ(t(a))` on `X`, the
sum over the elements of `A` with source `x` of the values of `φ` at their targets. -/
noncomputable def pullback (A : Correspondence X Y) (S : Type w) [Semiring S] (M : Type v)
    [AddCommMonoid M] [Module S M] : (Y.carrier → M) →ₗ[S] (X.carrier → M) where
  toFun φ x := ∑ᶠ a ∈ {a | A.source a = x}, φ (A.target a)
  map_add' φ ψ := by
    have := A.finite
    funext x
    exact finsum_mem_add_distrib (Set.toFinite {a | A.source a = x})
  map_smul' c φ := by
    have := A.finite
    funext x
    exact (smul_finsum_mem (r := c) (f := fun a => φ (A.target a))
      (Set.toFinite {a | A.source a = x})).symm

/-- The pull-back of a function `φ` along a correspondence takes at `x` the sum of the values of `φ`
at the targets of the elements with source `x`. -/
theorem pullback_apply (A : Correspondence X Y) (S : Type w) [Semiring S] (M : Type v)
    [AddCommMonoid M] [Module S M] (φ : Y.carrier → M) (x : X.carrier) :
    A.pullback S M φ x = ∑ᶠ a ∈ {a | A.source a = x}, φ (A.target a) :=
  rfl

section Semiring

variable (A : Correspondence X Y) (S : Type w) [Semiring S] (M : Type v) [AddCommMonoid M]
  [Module S M]

/-- Along a correspondence with an injective source map, the pulled back function takes at
the source of an element the value of the function at its target. -/
theorem pullback_apply_source (hs : Function.Injective A.source) (φ : Y.carrier → M)
    (a : A.carrier) : A.pullback S M φ (A.source a) = φ (A.target a) := by
  have hset : {a' | A.source a' = A.source a} = {a} := by
    ext a'
    exact ⟨fun h => hs h, fun h => congrArg A.source h⟩
  rw [pullback_apply, hset, finsum_mem_singleton]

/-- Along a correspondence with an injective target map, the pulled back function takes at
`x` the sum of the values of the function at the targets of the elements with source `x`. -/
theorem pullback_apply_eq_finsum_mem_image (ht : Function.Injective A.target)
    (φ : Y.carrier → M) (x : X.carrier) :
    A.pullback S M φ x = ∑ᶠ y ∈ A.target '' {a | A.source a = x}, φ y := by
  rw [pullback_apply, finsum_mem_image ht.injOn]

/-- **The pull-back along a correspondence with bijective source and target maps is
bijective**: it is the composition with the bijection of `X` with `Y` of the
correspondence. -/
theorem bijective_pullback (hs : Function.Bijective A.source)
    (ht : Function.Bijective A.target) : Function.Bijective (A.pullback S M) := by
  constructor
  · intro φ ψ h
    funext y
    obtain ⟨a, rfl⟩ := ht.2 y
    rw [← pullback_apply_source A S M hs.1 φ a, ← pullback_apply_source A S M hs.1 ψ a, h]
  · intro χ
    obtain ⟨g, hg⟩ := Function.bijective_iff_has_inverse.1 ht
    refine ⟨fun y => χ (A.source (g y)), funext fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hs.2 x
    rw [pullback_apply_source A S M hs.1, hg.1 a]

/-- **A merge: the pull-back is the sum of the values.**  If `X` has one element and the
target map of the correspondence is bijective, the pulled back function takes at the element
of `X` the sum of all values of the function. -/
theorem pullback_apply_of_bijective_target [Subsingleton X.carrier]
    (ht : Function.Bijective A.target) (φ : Y.carrier → M) (x : X.carrier) :
    A.pullback S M φ x = ∑ᶠ y, φ y := by
  have hset : A.target '' {a | A.source a = x} = Set.univ := by
    ext y
    obtain ⟨a, rfl⟩ := ht.2 y
    exact ⟨fun _ => Set.mem_univ _, fun _ => ⟨a, Subsingleton.elim _ _, rfl⟩⟩
  rw [pullback_apply_eq_finsum_mem_image A S M ht.1, hset, finsum_mem_univ]

/-- **A split: the pull-back is the diagonal.**  If `Y` has one element `y` and the source map
of the correspondence is bijective, the pulled back function is constant, with the value of
the function at `y`. -/
theorem pullback_apply_of_bijective_source [Subsingleton Y.carrier]
    (hs : Function.Bijective A.source) (φ : Y.carrier → M) (x : X.carrier) (y : Y.carrier) :
    A.pullback S M φ x = φ y := by
  obtain ⟨a, rfl⟩ := hs.2 x
  rw [pullback_apply_source A S M hs.1, Subsingleton.elim (A.target a) y]

/-- For a split with `X` not empty the pull-back is injective. -/
theorem injective_pullback_of_bijective_source [Subsingleton Y.carrier] [Nonempty X.carrier]
    (hs : Function.Bijective A.source) : Function.Injective (A.pullback S M) := by
  intro φ ψ h
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  funext y
  rw [← pullback_apply_of_bijective_source A S M hs φ x y,
    ← pullback_apply_of_bijective_source A S M hs ψ x y, h]

/-- For a merge with `Y` not empty the pull-back is surjective. -/
theorem surjective_pullback_of_bijective_target [Subsingleton X.carrier] [Nonempty Y.carrier]
    (ht : Function.Bijective A.target) : Function.Surjective (A.pullback S M) := by
  classical
  intro χ
  obtain ⟨y₀⟩ := ‹Nonempty Y.carrier›
  obtain ⟨a₀, -⟩ := ht.2 y₀
  refine ⟨fun y => if y = y₀ then χ (A.source a₀) else 0, funext fun x => ?_⟩
  rw [pullback_apply_of_bijective_target A S M ht, Subsingleton.elim x (A.source a₀)]
  rw [finsum_eq_single _ y₀ fun y hy => if_neg hy, if_pos rfl]

/-- **Parallel elements: the pull-back multiplies by their number.**  Between sets with one
element, the pulled back function takes the value of the function multiplied by the number of
elements of the correspondence. -/
theorem pullback_apply_of_subsingleton [Subsingleton X.carrier] [Subsingleton Y.carrier]
    (φ : Y.carrier → M) (x : X.carrier) (y : Y.carrier) :
    A.pullback S M φ x = Nat.card A.carrier • φ y := by
  have hfin := A.finite
  let _ := Fintype.ofFinite A.carrier
  have hset : {a | A.source a = x} = Set.univ :=
    Set.eq_univ_of_forall fun a => Subsingleton.elim _ _
  have hfun : (fun a => φ (A.target a)) = fun _ => φ y :=
    funext fun a => congrArg φ (Subsingleton.elim _ _)
  rw [pullback_apply, hset, finsum_mem_univ, hfun, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card]

end Semiring

section Ring

variable (A : Correspondence X Y) (S : Type w) [Ring S] (M : Type v) [AddCommGroup M]
  [Module S M]

/-- **The kernel of the pull-back along a merge of two elements** is a copy of the module: if
`X` has one element, `Y` has two and the target map is bijective, the functions in the kernel
are those with opposite values at the two elements of `Y`. -/
theorem nonempty_ker_pullback_linearEquiv [Subsingleton X.carrier] [Nonempty X.carrier]
    (hY : Nat.card Y.carrier = 2) (ht : Function.Bijective A.target) :
    Nonempty (LinearMap.ker (A.pullback S M) ≃ₗ[S] M) := by
  classical
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  obtain ⟨y₀, y₁, hne, huniv⟩ := Nat.card_eq_two_iff.1 hY
  have hy : ∀ y, y = y₀ ∨ y = y₁ := fun y => by
    have := Set.mem_univ y
    rwa [← huniv] at this
  have hsum : ∀ φ : Y.carrier → M, A.pullback S M φ x = φ y₀ + φ y₁ := fun φ => by
    have hfin := Y.finite
    rw [pullback_apply_of_bijective_target A S M ht, ← finsum_mem_univ, ← huniv,
      finsum_mem_pair hne]
  let p : LinearMap.ker (A.pullback S M) →ₗ[S] M :=
    (LinearMap.proj y₀).comp (LinearMap.ker (A.pullback S M)).subtype
  have hp : ∀ φ : LinearMap.ker (A.pullback S M), p φ = φ.1 y₀ := fun _ => rfl
  refine ⟨LinearEquiv.ofBijective p ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    have h0 : φ.1 y₀ = 0 := hφ
    have h1 : φ.1 y₀ + φ.1 y₁ = 0 := by
      rw [← hsum, LinearMap.mem_ker.1 φ.2]
      rfl
    rw [h0, zero_add] at h1
    refine Subtype.ext (funext fun y => ?_)
    rcases hy y with rfl | rfl
    · exact h0
    · exact h1
  · intro m
    refine ⟨⟨fun y => if y = y₀ then m else -m, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker]
      funext x'
      rw [Subsingleton.elim x' x, hsum, if_pos rfl, if_neg hne.symm, add_neg_cancel]
      rfl
    · rw [hp]
      exact if_pos rfl

/-- **The cokernel of the pull-back along a split into two elements** is a copy of the
module: if `Y` has one element, `X` has two and the source map is bijective, the range of the
pull-back is the module of constant functions, and the difference of the two values
identifies the quotient with the module. -/
theorem nonempty_quotient_range_pullback_linearEquiv [Subsingleton Y.carrier]
    [Nonempty Y.carrier] (hX : Nat.card X.carrier = 2) (hs : Function.Bijective A.source) :
    Nonempty (((X.carrier → M) ⧸ LinearMap.range (A.pullback S M)) ≃ₗ[S] M) := by
  classical
  obtain ⟨y⟩ := ‹Nonempty Y.carrier›
  obtain ⟨x₀, x₁, hne, huniv⟩ := Nat.card_eq_two_iff.1 hX
  have hx : ∀ x, x = x₀ ∨ x = x₁ := fun x => by
    have := Set.mem_univ x
    rwa [← huniv] at this
  let δ : (X.carrier → M) →ₗ[S] M :=
    (LinearMap.proj x₀ : (X.carrier → M) →ₗ[S] M) - LinearMap.proj x₁
  have hδ : ∀ χ : X.carrier → M, δ χ = χ x₀ - χ x₁ := fun _ => rfl
  have hsurj : Function.Surjective δ := fun m =>
    ⟨fun x => if x = x₀ then m else 0, by rw [hδ, if_pos rfl, if_neg hne.symm, sub_zero]⟩
  have hker : LinearMap.range (A.pullback S M) = LinearMap.ker δ := by
    ext χ
    rw [LinearMap.mem_range, LinearMap.mem_ker, hδ]
    constructor
    · rintro ⟨φ, rfl⟩
      rw [pullback_apply_of_bijective_source A S M hs φ x₀ y,
        pullback_apply_of_bijective_source A S M hs φ x₁ y, sub_self]
    · intro h
      refine ⟨fun _ => χ x₀, funext fun x => ?_⟩
      rw [pullback_apply_of_bijective_source A S M hs _ x y]
      rcases hx x with rfl | rfl
      · rfl
      · exact sub_eq_zero.1 h
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (δ.quotKerEquivOfSurjective hsurj)⟩

/-- Between sets with one element, the pull-back is injective if the module has no element
other than zero that the number of elements of the correspondence annihilates. -/
theorem injective_pullback_of_subsingleton [Subsingleton X.carrier] [Nonempty X.carrier]
    [Subsingleton Y.carrier] (hM : ∀ m : M, Nat.card A.carrier • m = 0 → m = 0) :
    Function.Injective (A.pullback S M) := by
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro φ hφ
  funext y
  refine hM _ ?_
  rw [← pullback_apply_of_subsingleton A S M φ x y, hφ]
  rfl

/-- **The cokernel of the pull-back along parallel elements, with integer coefficients.**
Between sets with one element, the cokernel of the pull-back of integer functions along a
correspondence with `n` elements is the group of the integers modulo `n`. -/
theorem nonempty_quotient_range_pullback_linearEquiv_zmod (A : Correspondence X Y)
    [Subsingleton X.carrier] [Nonempty X.carrier] [Subsingleton Y.carrier]
    [Nonempty Y.carrier] :
    Nonempty (((X.carrier → ℤ) ⧸ LinearMap.range (A.pullback ℤ ℤ)) ≃ₗ[ℤ]
      ZMod (Nat.card A.carrier)) := by
  obtain ⟨x⟩ := ‹Nonempty X.carrier›
  obtain ⟨y⟩ := ‹Nonempty Y.carrier›
  let ψ : (X.carrier → ℤ) →ₗ[ℤ] ZMod (Nat.card A.carrier) :=
    (Int.castAddHom (ZMod (Nat.card A.carrier))).toIntLinearMap.comp (LinearMap.proj x)
  have hψ : ∀ χ : X.carrier → ℤ, ψ χ = ((χ x : ℤ) : ZMod (Nat.card A.carrier)) := fun _ => rfl
  have hsurj : Function.Surjective ψ := fun z => by
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨fun _ => c, rfl⟩
  have hker : LinearMap.range (A.pullback ℤ ℤ) = LinearMap.ker ψ := by
    ext χ
    rw [LinearMap.mem_range, LinearMap.mem_ker, hψ,
      CharP.intCast_eq_zero_iff (ZMod (Nat.card A.carrier)) (Nat.card A.carrier)]
    constructor
    · rintro ⟨φ, rfl⟩
      rw [pullback_apply_of_subsingleton A ℤ ℤ φ x y, nsmul_eq_mul]
      exact ⟨φ y, rfl⟩
    · rintro ⟨c, hc⟩
      refine ⟨fun _ => c, funext fun x' => ?_⟩
      rw [pullback_apply_of_subsingleton A ℤ ℤ _ x' y, Subsingleton.elim x' x, hc, nsmul_eq_mul]
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hsurj)⟩

end Ring

section Fibre

variable (A : Correspondence X Y)

/-- If `X` has at most one element and no two elements of the correspondence have the same
source and the same target, the target map is injective. -/
theorem injective_target_of_card_fibre_le_one [Subsingleton X.carrier]
    (h : ∀ x y, Nat.card {a : A.carrier // A.source a = x ∧ A.target a = y} ≤ 1) :
    Function.Injective A.target := by
  intro a a' haa'
  have hfin := A.finite
  have hsub := Finite.card_le_one_iff_subsingleton.1 (h (A.source a) (A.target a))
  exact congrArg Subtype.val (hsub.elim ⟨a, rfl, rfl⟩ ⟨a', Subsingleton.elim _ _, haa'.symm⟩)

/-- If `Y` has at most one element and no two elements of the correspondence have the same
source and the same target, the source map is injective. -/
theorem injective_source_of_card_fibre_le_one [Subsingleton Y.carrier]
    (h : ∀ x y, Nat.card {a : A.carrier // A.source a = x ∧ A.target a = y} ≤ 1) :
    Function.Injective A.source := by
  intro a a' haa'
  have hfin := A.finite
  have hsub := Finite.card_le_one_iff_subsingleton.1 (h (A.source a) (A.target a))
  exact congrArg Subtype.val (hsub.elim ⟨a, rfl, rfl⟩ ⟨a', haa'.symm, Subsingleton.elim _ _⟩)

end Fibre

end Correspondence

end Burnside
