/-
Homomorphisms to a commutative group from a group with meridians, parallels and winding
functionals: the algebra behind the invariance of the first homology under surgery on claspers.
-/
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Int.Order.Units

/-!
# Meridians, parallels and winding functionals

The abstract setting: a group `G` (the group of a link complement) with elements `m c` and `l c`
for each component `c` (a meridian and a parallel), a set `N` of components, an involution
`partner` of the components, and for each component `x` in `N` a homomorphism `I x` from `G` to
the integers which sees the meridian of `x` and the parallel of the partner of `x`, each with a
sign, and no other meridian or parallel.
-/

namespace Clasper.SurgeryAlgebra

variable {ι G G₁ Q A : Type*} [DecidableEq ι] [Group G] [Group G₁] [Group Q] [CommGroup A]

/-- An element of a group is trivial if its power with exponent a unit of the integers is. -/
theorem eq_one_of_zpow_units_eq_one {a : A} {u : ℤˣ} (h : a ^ (u : ℤ) = 1) : a = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using h
  · simpa using h

omit [DecidableEq ι] in
/-- The value of a homomorphism to a commutative group multiplied by powers of elements `a x`
with exponents given by homomorphisms `J x` to the integers. -/
theorem mul_prod_zpowersHom_comp_apply (ψ : G →* A) (S : Finset ι) (a : ι → A)
    (J : ι → G →* Multiplicative ℤ) (g : G) :
    (ψ * ∏ x ∈ S, (zpowersHom A (a x)).comp (J x)) g =
      ψ g * ∏ x ∈ S, a x ^ (J x g).toAdd := by
  rw [MonoidHom.mul_apply, MonoidHom.finsetProd_apply]
  rfl

/-- The value of a homomorphism multiplied by powers at an element on which at most the
homomorphism `J c` to the integers is nontrivial. -/
theorem mul_prod_zpowersHom_comp_apply_of_ite (ψ : G →* A) (S : Finset ι) (a : ι → A)
    (J : ι → G →* Multiplicative ℤ) (n : ι → ℤ) (c : ι) (g : G)
    (hJ : ∀ x ∈ S, J x g = Multiplicative.ofAdd (if c = x then n x else 0)) :
    (ψ * ∏ x ∈ S, (zpowersHom A (a x)).comp (J x)) g =
      ψ g * if c ∈ S then a c ^ n c else 1 := by
  rw [mul_prod_zpowersHom_comp_apply, ← Finset.prod_ite_eq S c fun x => a x ^ n x]
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  rw [hJ x hx, toAdd_ofAdd]
  split_ifs
  · rfl
  · exact zpow_zero _

/-- **From the manifold to the surgered manifold.**  Suppose that every homomorphism of `G` to
`A` that kills the meridians of the components in `N` factors through `π₁ : G →* G₁`, that every
homomorphism of `G₁` to `A` that kills the images of the other meridians factors through
`π₂ : G₁ →* Q`, that every homomorphism of `Q` to `A` is trivial, and that a homomorphism of
`G₁` to `A` that kills the image of the parallel of the partner of a component `y` outside `N`
kills the image of the meridian of `y`.  Then a homomorphism of `G` to `A` that kills all
parallels is trivial. -/
theorem eq_one_of_forall_parallel (N : Finset ι) (partner : ι → ι) (m l : ι → G)
    (I : ι → G →* Multiplicative ℤ) (σ τ : ι → ℤˣ) (π₁ : G →* G₁) (π₂ : G₁ →* Q)
    (hpartner : ∀ c, partner (partner c) = c)
    (hIm : ∀ x ∈ N, ∀ c, I x (m c) = Multiplicative.ofAdd (if c = x then (σ x : ℤ) else 0))
    (hIl : ∀ x ∈ N, ∀ c,
      I x (l c) = Multiplicative.ofAdd (if c = partner x then (τ x : ℤ) else 0))
    (h1 : ∀ ψ : G →* A, (∀ x ∈ N, ψ (m x) = 1) → ∃ ψ₁ : G₁ →* A, ψ₁.comp π₁ = ψ)
    (h2 : ∀ ψ₁ : G₁ →* A, (∀ y, y ∉ N → ψ₁ (π₁ (m y)) = 1) → ∃ φ : Q →* A, φ.comp π₂ = ψ₁)
    (h3 : ∀ φ : Q →* A, φ = 1)
    (h4 : ∀ ψ₁ : G₁ →* A, ∀ y, y ∉ N → ψ₁ (π₁ (l (partner y))) = 1 → ψ₁ (π₁ (m y)) = 1)
    (ψ : G →* A) (hψ : ∀ c, ψ (l c) = 1) : ψ = 1 := by
  -- the homomorphism `ψ₂` that agrees with `ψ` up to powers of the `ψ (m x)` and kills the
  -- meridians of the components in `N`
  have hm₂ : ∀ c, (ψ * ∏ x ∈ N, (zpowersHom A (ψ (m x) ^ (-(σ x : ℤ)))).comp (I x)) (m c) =
      ψ (m c) * if c ∈ N then (ψ (m c) ^ (-(σ c : ℤ))) ^ (σ c : ℤ) else 1 := fun c =>
    mul_prod_zpowersHom_comp_apply_of_ite ψ N _ I (fun x => (σ x : ℤ)) c (m c)
      fun x hx => hIm x hx c
  have hl₂ : ∀ c, (ψ * ∏ x ∈ N, (zpowersHom A (ψ (m x) ^ (-(σ x : ℤ)))).comp (I x)) (l c) =
      if partner c ∈ N then
        (ψ (m (partner c)) ^ (-(σ (partner c) : ℤ))) ^ (τ (partner c) : ℤ) else 1 := fun c => by
    rw [mul_prod_zpowersHom_comp_apply_of_ite ψ N _ I (fun x => (τ x : ℤ)) (partner c) (l c)
      fun x hx => ?_, hψ, one_mul]
    rw [hIl x hx c]
    congr 1
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · rw [h, hpartner]
    · rw [← h, hpartner]
  obtain ⟨ψ₁, hψ₁⟩ := h1 _ fun x hx => by
    rw [hm₂, if_pos hx, ← zpow_mul, ← zpow_one_add, neg_mul, Int.units_coe_mul_self,
      add_neg_cancel, zpow_zero]
  have hψ₁' : ∀ g, ψ₁ (π₁ g) =
      (ψ * ∏ x ∈ N, (zpowersHom A (ψ (m x) ^ (-(σ x : ℤ)))).comp (I x)) g := fun g => by
    rw [← hψ₁]
    rfl
  obtain ⟨φ, hφ⟩ := h2 ψ₁ fun y hy => h4 ψ₁ y hy (by rw [hψ₁', hl₂, hpartner, if_neg hy])
  have hψ₂ : ∀ g, (ψ * ∏ x ∈ N, (zpowersHom A (ψ (m x) ^ (-(σ x : ℤ)))).comp (I x)) g = 1 :=
    fun g => by
      rw [← hψ₁', ← hφ, h3 φ]
      rfl
  -- hence `ψ` kills the meridians of the components in `N`, and `ψ = ψ₂`
  have hmx : ∀ x ∈ N, ψ (m x) = 1 := fun x hx => by
    have h := hψ₂ (l (partner x))
    rw [hl₂, hpartner, if_pos hx] at h
    exact eq_one_of_zpow_units_eq_one (u := -σ x)
      (by rw [Units.val_neg]; exact eq_one_of_zpow_units_eq_one h)
  ext g
  have h := hψ₂ g
  rw [mul_prod_zpowersHom_comp_apply, Finset.prod_eq_one fun x hx => by
    rw [hmx x hx, one_zpow, one_zpow], mul_one] at h
  exact h

/-- **From the surgered manifold to the manifold.**  Suppose that `π : G →* Q` is onto and kills
all meridians and the parallels of the components in `N`, and that every homomorphism of `G` to
`A` that kills all parallels is trivial.  Then every homomorphism of `Q` to `A` is trivial. -/
theorem eq_one_of_forall_meridian (N : Finset ι) (partner : ι → ι) (m l : ι → G)
    (I : ι → G →* Multiplicative ℤ) (σ τ : ι → ℤˣ) (π : G →* Q)
    (hpartner : ∀ c, partner (partner c) = c) (hN : ∀ y, y ∉ N → partner y ∈ N)
    (hIm : ∀ x ∈ N, ∀ c, I x (m c) = Multiplicative.ofAdd (if c = x then (σ x : ℤ) else 0))
    (hIl : ∀ x ∈ N, ∀ c,
      I x (l c) = Multiplicative.ofAdd (if c = partner x then (τ x : ℤ) else 0))
    (hπ : Function.Surjective π) (hm : ∀ c, π (m c) = 1) (hl : ∀ x ∈ N, π (l x) = 1)
    (h5 : ∀ ψ : G →* A, (∀ c, ψ (l c) = 1) → ψ = 1) (φ : Q →* A) : φ = 1 := by
  have hψm : ∀ c, (φ.comp π) (m c) = 1 := fun c => by
    rw [MonoidHom.comp_apply, hm, map_one]
  have hψl : ∀ x ∈ N, (φ.comp π) (l x) = 1 := fun x hx => by
    rw [MonoidHom.comp_apply, hl x hx, map_one]
  have hS : ∀ x, x ∈ N.filter (fun x => partner x ∉ N) ↔ x ∈ N ∧ partner x ∉ N := fun x =>
    Finset.mem_filter
  -- the homomorphism `ψ'` that agrees with `φ ∘ π` up to powers of its values on the parallels
  -- of the components outside `N` and kills all parallels
  have hm' : ∀ c, (φ.comp π * ∏ x ∈ N.filter fun x => partner x ∉ N,
      (zpowersHom A ((φ.comp π) (l (partner x)) ^ (-(τ x : ℤ)))).comp (I x)) (m c) =
      if c ∈ N.filter (fun x => partner x ∉ N) then
        ((φ.comp π) (l (partner c)) ^ (-(τ c : ℤ))) ^ (σ c : ℤ) else 1 := fun c => by
    rw [mul_prod_zpowersHom_comp_apply_of_ite (φ.comp π) _ _ I (fun x => (σ x : ℤ)) c (m c)
      fun x hx => hIm x ((hS x).1 hx).1 c, hψm, one_mul]
  have hl' : ∀ c, (φ.comp π * ∏ x ∈ N.filter fun x => partner x ∉ N,
      (zpowersHom A ((φ.comp π) (l (partner x)) ^ (-(τ x : ℤ)))).comp (I x)) (l c) = 1 :=
    fun c => by
      rw [mul_prod_zpowersHom_comp_apply_of_ite (φ.comp π) _ _ I (fun x => (τ x : ℤ))
        (partner c) (l c) fun x hx => ?_]
      · by_cases hc : c ∈ N
        · rw [if_neg fun h => ((hS _).1 h).2 (by rw [hpartner]; exact hc), hψl c hc, one_mul]
        · rw [if_pos ((hS _).2 ⟨hN c hc, by rw [hpartner]; exact hc⟩), hpartner, ← zpow_mul,
            ← zpow_one_add, neg_mul, Int.units_coe_mul_self, add_neg_cancel, zpow_zero]
      · rw [hIl x ((hS x).1 hx).1 c]
        congr 1
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
        · rw [h, hpartner]
        · rw [← h, hpartner]
  have hψ' := h5 _ hl'
  -- hence `φ ∘ π` kills the parallels of the components outside `N` too
  have hall : ∀ c, (φ.comp π) (l c) = 1 := fun c => by
    by_cases hc : c ∈ N
    · exact hψl c hc
    · have h := hm' (partner c)
      rw [hψ', if_pos ((hS _).2 ⟨hN c hc, by rw [hpartner]; exact hc⟩), hpartner] at h
      exact eq_one_of_zpow_units_eq_one (u := -τ (partner c))
        (by rw [Units.val_neg]; exact eq_one_of_zpow_units_eq_one h.symm)
  have hψ := h5 _ hall
  ext q
  obtain ⟨g, rfl⟩ := hπ q
  exact DFunLike.congr_fun hψ g

end Clasper.SurgeryAlgebra
