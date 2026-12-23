import Canon.AlgebraicTopology.RelativeCohomology
import Canon.Lemmas.AlgebraicTopology.CupI.Values
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Cup-`i` products of singular cochains modulo 2

The coboundary formula for Steenrod's cup-`i` products, for the singular cochains modulo 2 of a
space, and what it gives for the relative cochains of a pair `(X, S)`:

* `cochainCupI_self_mem_relativeCocycles`: `u ⌣ᵢ u` is a relative cocycle when `u` is;
* `cochainCupI_add_swap_mem_relativeCoboundaries`: `u ⌣ᵢ v + v ⌣ᵢ u` is a relative coboundary
  when `u` and `v` are relative cocycles;
* `cochainCupI_coboundary_self_mem_relativeCoboundaries`: `d w ⌣ᵢ d w` is a relative coboundary
  when `w` is a relative cochain;
* `cochainCupI_succ_coboundary_self`: `d a ⌣ᵢ₊₁ d a = d (a ⌣ᵢ a + d a ⌣ᵢ₊₁ a)` for every
  cochain `a`, the identity behind the stability of the Steenrod squares.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The coboundary of a singular cochain modulo 2 is the sum over the faces: the signs
disappear. -/
theorem singularCoboundary_zmod_two (n : ℕ) (φ : singularCochain X (ZMod 2) n) :
    singularCoboundary (ZMod 2) X (ZMod 2) n φ =
      fun σ => ∑ j : Fin (n + 2), φ ((TopCat.toSSet.obj (TopCat.of X)).δ j σ) := by
  funext σ
  rw [singularCoboundary_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases neg_one_pow_eq_or ℤ (j : ℕ) with h | h
  · rw [h, one_smul]
  · rw [h, neg_smul, one_smul, CharTwo.neg_eq]

/-- The coboundary formula for the cup-`0` product of singular cochains modulo 2. -/
theorem singularCoboundary_cochainCupI_zero (p q n : ℕ) (u : singularCochain X (ZMod 2) p)
    (v : singularCochain X (ZMod 2) q) :
    singularCoboundary (ZMod 2) X (ZMod 2) n (cochainCupI 0 p q n u v) =
      cochainCupI 0 (p + 1) q (n + 1) (singularCoboundary (ZMod 2) X (ZMod 2) p u) v +
        cochainCupI 0 p (q + 1) (n + 1) u (singularCoboundary (ZMod 2) X (ZMod 2) q v) := by
  rw [singularCoboundary_zmod_two, singularCoboundary_zmod_two, singularCoboundary_zmod_two]
  funext σ
  exact cochainCupI_zero_coboundary p q n u v σ

/-- The coboundary formula for the cup-`(i + 1)` product of singular cochains modulo 2. -/
theorem singularCoboundary_cochainCupI_succ (i p q n : ℕ) (u : singularCochain X (ZMod 2) p)
    (v : singularCochain X (ZMod 2) q) :
    singularCoboundary (ZMod 2) X (ZMod 2) n (cochainCupI (i + 1) p q n u v) =
      cochainCupI (i + 1) (p + 1) q (n + 1) (singularCoboundary (ZMod 2) X (ZMod 2) p u) v +
        cochainCupI (i + 1) p (q + 1) (n + 1) u (singularCoboundary (ZMod 2) X (ZMod 2) q v) +
        cochainCupI i p q (n + 1) u v + cochainCupI i q p (n + 1) v u := by
  rw [singularCoboundary_zmod_two, singularCoboundary_zmod_two, singularCoboundary_zmod_two]
  funext σ
  exact cochainCupI_succ_coboundary i p q n u v σ

/-- The coboundary of a cup-`i` square modulo 2: the two lower terms cancel. -/
theorem singularCoboundary_cochainCupI_self (i p n : ℕ) (a : singularCochain X (ZMod 2) p) :
    singularCoboundary (ZMod 2) X (ZMod 2) n (cochainCupI i p p n a a) =
      cochainCupI i (p + 1) p (n + 1) (singularCoboundary (ZMod 2) X (ZMod 2) p a) a +
        cochainCupI i p (p + 1) (n + 1) a (singularCoboundary (ZMod 2) X (ZMod 2) p a) := by
  cases i with
  | zero => exact singularCoboundary_cochainCupI_zero p p n a a
  | succ i =>
    rw [singularCoboundary_cochainCupI_succ, add_assoc]
    have h : cochainCupI i p p (n + 1) a a + cochainCupI i p p (n + 1) a a = 0 := by
      funext σ
      exact CharTwo.add_self_eq_zero _
    rw [h, add_zero]

/-- The cup-`i` products of singular cochains commute with the pull-back along a continuous
map. -/
theorem singularCochainMap_cochainCupI {Y : Type u} [TopologicalSpace Y] (f : C(X, Y))
    (i p q n : ℕ) (u : singularCochain Y (ZMod 2) p) (v : singularCochain Y (ZMod 2) q) :
    singularCochainMap (ZMod 2) (ZMod 2) n f (cochainCupI i p q n u v) =
      cochainCupI i p q n (singularCochainMap (ZMod 2) (ZMod 2) p f u)
        (singularCochainMap (ZMod 2) (ZMod 2) q f v) := by
  funext σ
  rw [singularCochainMap_apply]
  exact (cochainCupI_naturality (TopCat.toSSet.map (TopCat.ofHom f)) i p q n u v σ).symm

/-- A cup-`i` product whose first factor is a relative cochain of `(X, S)` is a relative
cochain. -/
theorem cochainCupI_mem_relativeCochains_left {S : Set X} (i : ℕ) {p : ℕ} (q n : ℕ)
    {u : singularCochain X (ZMod 2) p} (hu : u ∈ relativeCochains (ZMod 2) X (ZMod 2) S p)
    (v : singularCochain X (ZMod 2) q) :
    cochainCupI i p q n u v ∈ relativeCochains (ZMod 2) X (ZMod 2) S n := by
  rw [relativeCochains, LinearMap.mem_ker] at hu ⊢
  rw [singularCochainMap_cochainCupI, hu, map_zero, LinearMap.zero_apply]

/-- A cup-`i` product whose second factor is a relative cochain of `(X, S)` is a relative
cochain. -/
theorem cochainCupI_mem_relativeCochains_right {S : Set X} (i p : ℕ) {q : ℕ} (n : ℕ)
    (u : singularCochain X (ZMod 2) p) {v : singularCochain X (ZMod 2) q}
    (hv : v ∈ relativeCochains (ZMod 2) X (ZMod 2) S q) :
    cochainCupI i p q n u v ∈ relativeCochains (ZMod 2) X (ZMod 2) S n := by
  rw [relativeCochains, LinearMap.mem_ker] at hv ⊢
  rw [singularCochainMap_cochainCupI, hv, map_zero]

/-- The cup-`i` square of a relative cocycle modulo 2 is a relative cocycle, in every degree. -/
theorem cochainCupI_self_mem_relativeCocycles {S : Set X} (i : ℕ) {n : ℕ} (m : ℕ)
    {u : singularCochain X (ZMod 2) n} (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    cochainCupI i n n m u u ∈ relativeCocycles (ZMod 2) X (ZMod 2) S m := by
  refine ⟨cochainCupI_mem_relativeCochains_left i n m hu.1 u, ?_⟩
  have hd : singularCoboundary (ZMod 2) X (ZMod 2) n u = 0 := hu.2
  show singularCoboundary (ZMod 2) X (ZMod 2) m (cochainCupI i n n m u u) = 0
  rw [singularCoboundary_cochainCupI_self, hd, map_zero, LinearMap.zero_apply, map_zero,
    add_zero]

/-- For relative cocycles `u`, `v` modulo 2 the cochain `u ⌣ᵢ v + v ⌣ᵢ u` is a relative
coboundary: it is the coboundary of `u ⌣ᵢ₊₁ v`, and it vanishes in degree `0`. -/
theorem cochainCupI_add_swap_mem_relativeCoboundaries {S : Set X} (i : ℕ) {n : ℕ} (m : ℕ)
    {u v : singularCochain X (ZMod 2) n} (hu : u ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n)
    (hv : v ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n) :
    cochainCupI i n n m u v + cochainCupI i n n m v u ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S m := by
  have hdu : singularCoboundary (ZMod 2) X (ZMod 2) n u = 0 := hu.2
  have hdv : singularCoboundary (ZMod 2) X (ZMod 2) n v = 0 := hv.2
  cases m with
  | zero =>
    have h : cochainCupI i n n 0 u v + cochainCupI i n n 0 v u = 0 := by
      rw [cochainCupI_degree_zero_comm i n n v u]
      funext σ
      exact CharTwo.add_self_eq_zero _
    rw [h]
    exact Submodule.zero_mem _
  | succ m =>
    refine ⟨cochainCupI (i + 1) n n m u v, cochainCupI_mem_relativeCochains_left _ _ _ hu.1 v, ?_⟩
    rw [singularCoboundary_cochainCupI_succ, hdu, hdv, map_zero, LinearMap.zero_apply, map_zero,
      zero_add, zero_add]

/-- The cup-`i` square of the coboundary of a relative cochain `w` modulo 2 is a relative
coboundary: that of `w ⌣ᵢ d w + w ⌣ᵢ₋₁ w`. -/
theorem cochainCupI_coboundary_self_mem_relativeCoboundaries {S : Set X} (i : ℕ) {n : ℕ}
    (m : ℕ) {w : singularCochain X (ZMod 2) n}
    (hw : w ∈ relativeCochains (ZMod 2) X (ZMod 2) S n) :
    cochainCupI i (n + 1) (n + 1) m (singularCoboundary (ZMod 2) X (ZMod 2) n w)
        (singularCoboundary (ZMod 2) X (ZMod 2) n w) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S m := by
  have hdd : singularCoboundary (ZMod 2) X (ZMod 2) (n + 1)
      (singularCoboundary (ZMod 2) X (ZMod 2) n w) = 0 := singularCoboundary_singularCoboundary n w
  cases m with
  | zero =>
    have h : cochainCupI i (n + 1) (n + 1) 0 (singularCoboundary (ZMod 2) X (ZMod 2) n w)
        (singularCoboundary (ZMod 2) X (ZMod 2) n w) = 0 :=
      cochainCupI_eq_zero_of_lt_left (Nat.succ_pos n) _ _
    rw [h]
    exact Submodule.zero_mem _
  | succ m =>
    cases i with
    | zero =>
      refine ⟨cochainCupI 0 n (n + 1) m w (singularCoboundary (ZMod 2) X (ZMod 2) n w),
        cochainCupI_mem_relativeCochains_left _ _ _ hw _, ?_⟩
      rw [singularCoboundary_cochainCupI_zero, hdd, map_zero, add_zero]
    | succ i =>
      refine ⟨cochainCupI (i + 1) n (n + 1) m w (singularCoboundary (ZMod 2) X (ZMod 2) n w) +
        cochainCupI i n n m w w, Submodule.add_mem _
          (cochainCupI_mem_relativeCochains_left _ _ _ hw _)
          (cochainCupI_mem_relativeCochains_left _ _ _ hw _), ?_⟩
      rw [map_add, singularCoboundary_cochainCupI_succ, hdd, map_zero, add_zero,
        singularCoboundary_cochainCupI_self]
      have h : ∀ a b c : singularCochain X (ZMod 2) (m + 1), a + b + c + (c + b) = a := by
        intro a b c
        funext σ
        simp only [Pi.add_apply]
        have hb := CharTwo.add_self_eq_zero (b σ)
        have hc := CharTwo.add_self_eq_zero (c σ)
        calc a σ + b σ + c σ + (c σ + b σ) = a σ + (b σ + b σ) + (c σ + c σ) := by abel
          _ = a σ := by rw [hb, hc, add_zero, add_zero]
      exact h _ _ _

/-- The cup-`i` square of a relative coboundary modulo 2 is a relative coboundary, in every
degree. -/
theorem cochainCupI_self_mem_relativeCoboundaries {S : Set X} (i : ℕ) {n : ℕ} (m : ℕ)
    {φ : singularCochain X (ZMod 2) n} (hφ : φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S n) :
    cochainCupI i n n m φ φ ∈ relativeCoboundaries (ZMod 2) X (ZMod 2) S m := by
  cases n with
  | zero =>
    have h0 : φ = 0 := hφ
    rw [h0, map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨w, hw, rfl⟩ := hφ
    exact cochainCupI_coboundary_self_mem_relativeCoboundaries i m hw

/-- For every singular cochain `a` modulo 2, with `b = d a`:
`b ⌣ᵢ₊₁ b = d (a ⌣ᵢ a + b ⌣ᵢ₊₁ a)`.  This is the cochain identity behind the stability of the
Steenrod squares: the square of the image of a class under a connecting homomorphism is the
image of its square. -/
theorem cochainCupI_succ_coboundary_self (i n m : ℕ) (a : singularCochain X (ZMod 2) n) :
    cochainCupI (i + 1) (n + 1) (n + 1) (m + 1) (singularCoboundary (ZMod 2) X (ZMod 2) n a)
        (singularCoboundary (ZMod 2) X (ZMod 2) n a) =
      singularCoboundary (ZMod 2) X (ZMod 2) m (cochainCupI i n n m a a +
        cochainCupI (i + 1) (n + 1) n m (singularCoboundary (ZMod 2) X (ZMod 2) n a) a) := by
  have hdd : singularCoboundary (ZMod 2) X (ZMod 2) (n + 1)
      (singularCoboundary (ZMod 2) X (ZMod 2) n a) = 0 := singularCoboundary_singularCoboundary n a
  rw [map_add, singularCoboundary_cochainCupI_self, singularCoboundary_cochainCupI_succ, hdd,
    map_zero, LinearMap.zero_apply, zero_add]
  have h : ∀ x y z : singularCochain X (ZMod 2) (m + 1), z = x + y + (z + x + y) := by
    intro x y z
    funext σ
    simp only [Pi.add_apply]
    have hx := CharTwo.add_self_eq_zero (x σ)
    have hy := CharTwo.add_self_eq_zero (y σ)
    calc z σ = z σ + (x σ + x σ) + (y σ + y σ) := by rw [hx, hy, add_zero, add_zero]
      _ = x σ + y σ + (z σ + x σ + y σ) := by abel
  exact h _ _ _

end AlgebraicTopology
