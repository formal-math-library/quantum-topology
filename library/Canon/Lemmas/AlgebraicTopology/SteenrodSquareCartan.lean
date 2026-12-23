/-
The Cartan formula for the Steenrod squares.
-/
import Canon.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.AlgebraicTopology.CupI.Cartan
import Canon.Lemmas.AlgebraicTopology.RelativeCup
import Canon.Lemmas.AlgebraicTopology.SteenrodSquare
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.GradedMonoid

/-!
# The Cartan formula for the Steenrod squares

For classes `x` and `y` modulo 2 of a pair of spaces, `Sqᵏ (x ⌣ y)` is the sum of the products
`Sqⁱ x ⌣ Sqʲ y` with `i + j = k`.  The products lie in cohomology groups whose degrees are equal but
are written differently, so the formula is stated in the direct sum of the cohomology groups.

## Main results

* `AlgebraicTopology.steenrodSq_relativeCupProduct`: the Cartan formula.
-/

universe u

open Finset

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {S : Set X}

/-- The cup-`i` square of a `p`-cochain vanishes for `i > p`. -/
theorem cochainCupI_self_eq_zero_of_lt {i p : ℕ} (h : p < i) (a : singularCochain X (ZMod 2) p) :
    cochainCupI i p p (p + p - i) a a = 0 := by
  by_cases h' : p + p < i
  · exact cochainCupI_eq_zero_of_ne (by omega) a a
  · exact cochainCupI_eq_zero_of_lt_left (by omega) a a

/-- The Cartan formula on relative cocycles, indexed by the degrees of the squares. -/
theorem cochainCupI_add_sum_mem_relativeCoboundaries (k : ℕ) {p q : ℕ}
    {a : singularCochain X (ZMod 2) p} (ha : a ∈ relativeCocycles (ZMod 2) X (ZMod 2) S p)
    {b : singularCochain X (ZMod 2) q} (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) S q) :
    cochainCupI (p + q - k) (p + q) (p + q) (p + q + k) (cochainCupI 0 p q (p + q) a b)
          (cochainCupI 0 p q (p + q) a b) +
        ∑ x ∈ antidiagonal k, cochainCupI 0 (p + x.1) (q + x.2) (p + q + k)
          (cochainCupI (p - x.1) p p (p + x.1) a a) (cochainCupI (q - x.2) q q (q + x.2) b b) ∈
      relativeCoboundaries (ZMod 2) X (ZMod 2) S (p + q + k) := by
  let G : ℕ → ℕ → ℕ → ℕ → singularCochain X (ZMod 2) (p + q + k) := fun i j m m' =>
    cochainCupI 0 m m' (p + q + k) (cochainCupI i p p m a a) (cochainCupI j q q m' b b)
  have hU : ∀ i j, p < i ∨ q < j → G (p - i) (q - j) (p + i) (q + j) = 0 := by
    rintro i j (h | h)
    · simp only [G]
      rw [cochainCupI_eq_zero_of_ne (i := p - i) (by omega), map_zero, LinearMap.zero_apply]
    · simp only [G]
      rw [cochainCupI_eq_zero_of_ne (i := q - j) (by omega), map_zero]
  by_cases hk : k ≤ p + q
  · have h := cartan_mem_relativeCoboundaries (p + q - k) (p + q + k) ha.2 hb
    have hT : ∀ i j, p < i ∨ q < j → G i j (p + p - i) (q + q - j) = 0 := by
      rintro i j (h | h)
      · simp only [G]
        rw [cochainCupI_self_eq_zero_of_lt h, map_zero, LinearMap.zero_apply]
      · simp only [G]
        rw [cochainCupI_self_eq_zero_of_lt h, map_zero]
    have hsum : ∑ x ∈ antidiagonal k, G (p - x.1) (q - x.2) (p + x.1) (q + x.2) =
        ∑ x ∈ antidiagonal (p + q - k), G x.1 x.2 (p + p - x.1) (q + q - x.2) := by
      refine sum_bij_ne_zero (fun x _ _ => (p - x.1, q - x.2)) ?_ ?_ ?_ ?_
      · intro x hx h0
        have := mt (hU x.1 x.2) h0
        rw [mem_antidiagonal] at hx ⊢
        omega
      · intro x hx h0 y hy h1 hxy
        have := mt (hU x.1 x.2) h0
        have := mt (hU y.1 y.2) h1
        rw [Prod.mk.injEq] at hxy
        exact Prod.ext (by omega) (by omega)
      · intro y hy h0
        have := mt (hT y.1 y.2) h0
        rw [mem_antidiagonal] at hy
        refine ⟨(p - y.1, q - y.2), mem_antidiagonal.2 (by simp only; omega), ?_,
          Prod.ext (by simp only; omega) (by simp only; omega)⟩
        simp only
        rwa [show p - (p - y.1) = y.1 by omega, show q - (q - y.2) = y.2 by omega,
          show p + (p - y.1) = p + p - y.1 by omega, show q + (q - y.2) = q + q - y.2 by omega]
      · intro x hx h0
        have := mt (hU x.1 x.2) h0
        simp only
        rw [show p + p - (p - x.1) = p + x.1 by omega, show q + q - (q - x.2) = q + x.2 by omega]
    simp only [G] at hsum
    rwa [hsum]
  · have h0 : ∑ x ∈ antidiagonal k, G (p - x.1) (q - x.2) (p + x.1) (q + x.2) = 0 :=
      sum_eq_zero fun x hx => hU x.1 x.2 (by rw [mem_antidiagonal] at hx; omega)
    simp only [G] at h0
    rw [h0, cochainCupI_eq_zero_of_ne (i := p + q - k) (by omega), zero_add]
    exact Submodule.zero_mem _

/-- The cup product of two relative cocycles, written in a degree that is only equal to the sum of
the degrees. -/
theorem cochainCupI_zero_mem_relativeCocycles {p q n : ℕ} (h : p + q = n)
    {a : singularCochain X (ZMod 2) p} (ha : a ∈ relativeCocycles (ZMod 2) X (ZMod 2) S p)
    {b : singularCochain X (ZMod 2) q} (hb : b ∈ relativeCocycles (ZMod 2) X (ZMod 2) S q) :
    cochainCupI 0 p q n a b ∈ relativeCocycles (ZMod 2) X (ZMod 2) S n := by
  subst h
  rw [cochainCupI_zero_eq_cochainCup]
  exact cochainCup_mem_relativeCocycles _ ha hb

/-- A product of classes as a homogeneous element of another degree that is equal to its own. -/
theorem of_relativeCupProduct_eq {p q n : ℕ} (h : p + q = n)
    (a : relativeCocycles (ZMod 2) X (ZMod 2) S p) (b : relativeCocycles (ZMod 2) X (ZMod 2) S q) :
    DirectSum.of (fun n => relativeCohomology (ZMod 2) X (ZMod 2) S n) (p + q)
        (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (Submodule.Quotient.mk a)
          (Submodule.Quotient.mk b)) =
      DirectSum.of (fun n => relativeCohomology (ZMod 2) X (ZMod 2) S n) n
        (Submodule.Quotient.mk
          ⟨cochainCupI 0 p q n a.1 b.1, cochainCupI_zero_mem_relativeCocycles h a.2 b.2⟩) := by
  subst h
  rw [relativeCupProduct_mk_mk]
  congr 3
  exact (cochainCupI_zero_eq_cochainCup p q a.1 b.1).symm

/-- **The Cartan formula** for the Steenrod squares: `Sqᵏ (x ⌣ y) = ∑ Sqⁱ x ⌣ Sqʲ y`, the sum over
`i + j = k`, in the direct sum of the cohomology groups modulo 2 of a pair of spaces. -/
theorem steenrodSq_relativeCupProduct (k : ℕ) {p q : ℕ}
    (x : relativeCohomology (ZMod 2) X (ZMod 2) S p)
    (y : relativeCohomology (ZMod 2) X (ZMod 2) S q) :
    DirectSum.of (fun n => relativeCohomology (ZMod 2) X (ZMod 2) S n) (p + q + k)
        (steenrodSq k S rfl (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) x y)) =
      ∑ i ∈ antidiagonal k,
        DirectSum.of (fun n => relativeCohomology (ZMod 2) X (ZMod 2) S n) (p + i.1 + (q + i.2))
          (relativeCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (steenrodSq i.1 S rfl x)
            (steenrodSq i.2 S rfl y)) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h1 : ∀ i ∈ antidiagonal k, p + i.1 + (q + i.2) = p + q + k := fun i hi => by
    rw [mem_antidiagonal] at hi
    omega
  simp only [steenrodSq_mk]
  rw [relativeCupProduct_mk_mk, steenrodSq_mk,
    ← sum_attach, sum_congr rfl fun i _ => of_relativeCupProduct_eq (h1 i.1 i.2) _ _, ← map_sum]
  congr 1
  change Submodule.mkQ _ _ = ∑ i ∈ (antidiagonal k).attach, Submodule.mkQ _ _
  have h2 := cochainCupI_add_sum_mem_relativeCoboundaries k a.2 b.2
  have h3 : ∀ u v : singularCochain X (ZMod 2) (p + q + k), u - v = u + v := fun u v =>
    funext fun σ => CharTwo.sub_eq_add _ _
  rw [cochainCupI_zero_eq_cochainCup] at h2
  rw [← map_sum, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.submoduleOf, Submodule.mem_comap, map_sub, map_sum]
  simp only [Submodule.subtype_apply]
  rw [sum_attach (antidiagonal k) fun i => cochainCupI 0 (p + i.1) (q + i.2) (p + q + k)
    (cochainCupI (p - i.1) p p (p + i.1) a.1 a.1) (cochainCupI (q - i.2) q q (q + i.2) b.1 b.1), h3]
  exact h2

end AlgebraicTopology
