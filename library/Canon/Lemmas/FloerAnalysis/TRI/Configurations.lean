/-
The identities of triangle and rectangle counts from even numbers of broken configurations.
-/
import Canon.Lemmas.FloerAnalysis.HAT.BrokenCount
import Canon.Lemmas.FloerAnalysis.TRI.TriangleAlgebra

/-!
# Broken configurations of triangles and rectangles

An entry of a differential, of a triangle map or of a homotopy is the number modulo two of a
finite set of points of moduli spaces.  The ends of the one-dimensional moduli space of a class
are the broken configurations that glue to it.  So the chain map, homotopy and associativity
equations hold as soon as, for every such class, these configurations are even in number
(Ozsváth and Szabó, Theorem 8.12, Proposition 8.13 and Theorem 8.16).

## Main results

* `FloerAnalysis.chainMap_of_configurations`: a strip broken off at one of three vertices.
* `FloerAnalysis.homotopy_of_configurations`: two ends of a family and three kinds of breaking.
* `FloerAnalysis.associativity_of_configurations`: two degenerations and four kinds of breaking.
* `FloerAnalysis.level_le_of_natCard_ne_zero`: positivity gives the bound on levels.
-/

open scoped TensorProduct
open Finsupp (single)

namespace FloerAnalysis

/-- A sum over an intermediate generator of products of two counts is the number of the broken
configurations through any of the intermediate generators. -/
theorem sum_mul_eq_natCard {I : Type*} [Fintype I] {M N : I → Type*} [∀ i, Finite (M i)]
    [∀ i, Finite (N i)] {a b : I → ZMod 2} (ha : ∀ i, a i = (Nat.card (M i) : ZMod 2))
    (hb : ∀ i, b i = (Nat.card (N i) : ZMod 2)) :
    ∑ i, a i * b i = (Nat.card (Σ i, M i × N i) : ZMod 2) := by
  rw [Nat.card_sigma, Nat.cast_sum]
  simp [ha, hb, Nat.card_prod]

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
  {dA : (A →₀ ZMod 2) →ₗ[ZMod 2] (A →₀ ZMod 2)} {dB : (B →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)}
  {dC : (C →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)}
  {DA : A → A → Type*} {DB : B → B → Type*} {DC : C → C → Type*}
  [∀ x x', Finite (DA x x')] [∀ y y', Finite (DB y y')] [∀ w w', Finite (DC w w')]

/-- A map is a chain map when the strips broken off at a vertex of a triangle, sorted by the
class that they glue to, come in even numbers. -/
theorem chainMap_of_configurations
    (hA : ∀ x x', dA (single x 1) x' = (Nat.card (DA x x') : ZMod 2))
    (hB : ∀ y y', dB (single y 1) y' = (Nat.card (DB y y') : ZMod 2))
    (hC : ∀ w w', dC (single w 1) w' = (Nat.card (DC w w') : ZMod 2))
    {N : A → B → C → Type*} [∀ x y w, Finite (N x y w)]
    {f : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)}
    (hf : ∀ x y w, f (single x 1 ⊗ₜ single y 1) w = (Nat.card (N x y w) : ZMod 2))
    {K : A → B → C → Type*}
    (glue : ∀ x y w, ((Σ x', DA x x' × N x' y w) ⊕ (Σ y', DB y y' × N x y' w)) ⊕
      (Σ w', N x y w' × DC w' w) → K x y w)
    (h : ∀ x y w k, (Nat.card {t // glue x y w t = k} : ZMod 2) = 0) :
    dC.comp f = f.comp (dA.rTensor _ + dB.lTensor _) := by
  refine chainMap_of_entries dA dB dC f fun x y w => ?_
  rw [sum_mul_eq_natCard (hA x) (fun x' => hf x' y w),
    sum_mul_eq_natCard (hB y) (fun y' => hf x y' w),
    sum_mul_eq_natCard (hf x y) (fun w' => hC w' w)]
  simpa [Nat.card_sum] using BrokenCount.natCard_eq_zero_of_fibers (glue x y w) (h x y w)

/-- Two maps are homotopic when the ends of a family of triangles, sorted by class, come in even
numbers: the triangles of the two end structures and the strips broken off at a vertex of a
triangle of the homotopy. -/
theorem homotopy_of_configurations
    (hA : ∀ x x', dA (single x 1) x' = (Nat.card (DA x x') : ZMod 2))
    (hB : ∀ y y', dB (single y 1) y' = (Nat.card (DB y y') : ZMod 2))
    (hC : ∀ w w', dC (single w 1) w' = (Nat.card (DC w w') : ZMod 2))
    {N₀ N₁ M : A → B → C → Type*} [∀ x y w, Finite (N₀ x y w)] [∀ x y w, Finite (N₁ x y w)]
    [∀ x y w, Finite (M x y w)]
    {f₀ f₁ H : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)}
    (h₀ : ∀ x y w, f₀ (single x 1 ⊗ₜ single y 1) w = (Nat.card (N₀ x y w) : ZMod 2))
    (h₁ : ∀ x y w, f₁ (single x 1 ⊗ₜ single y 1) w = (Nat.card (N₁ x y w) : ZMod 2))
    (hH : ∀ x y w, H (single x 1 ⊗ₜ single y 1) w = (Nat.card (M x y w) : ZMod 2))
    {K : A → B → C → Type*}
    (glue : ∀ x y w, (((N₀ x y w ⊕ N₁ x y w) ⊕ (Σ x', DA x x' × M x' y w)) ⊕
      (Σ y', DB y y' × M x y' w)) ⊕ (Σ w', M x y w' × DC w' w) → K x y w)
    (h : ∀ x y w k, (Nat.card {t // glue x y w t = k} : ZMod 2) = 0) :
    f₀ + f₁ = dC.comp H + H.comp (dA.rTensor _ + dB.lTensor _) := by
  refine homotopy_of_entries dA dB dC f₀ f₁ H fun x y w => ?_
  rw [h₀, h₁, sum_mul_eq_natCard (hA x) (fun x' => hH x' y w),
    sum_mul_eq_natCard (hB y) (fun y' => hH x y' w),
    sum_mul_eq_natCard (hH x y) (fun w' => hC w' w)]
  simpa [Nat.card_sum] using BrokenCount.natCard_eq_zero_of_fibers (glue x y w) (h x y w)

section Rectangles

variable {P U W : Type*} [Fintype P] [Fintype U] [Fintype W]
  {dP : (P →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)} {DP : P → P → Type*} [∀ p p', Finite (DP p p')]

/-- The two composites of triangle maps are homotopic when the ends of the spaces of rectangles,
sorted by class, come in even numbers: the two kinds of pairs of triangles and the strips broken
off at one of the four vertices. -/
theorem associativity_of_configurations
    (hA : ∀ x x', dA (single x 1) x' = (Nat.card (DA x x') : ZMod 2))
    (hB : ∀ y y', dB (single y 1) y' = (Nat.card (DB y y') : ZMod 2))
    (hC : ∀ w w', dC (single w 1) w' = (Nat.card (DC w w') : ZMod 2))
    (hP : ∀ p p', dP (single p 1) p' = (Nat.card (DP p p') : ZMod 2))
    {F : A → B → W → Type*} {G : W → C → P → Type*} {L : B → C → U → Type*}
    {Q : A → U → P → Type*} {M : A → B → C → P → Type*}
    [∀ x y w, Finite (F x y w)] [∀ w z p, Finite (G w z p)] [∀ y z u, Finite (L y z u)]
    [∀ x u p, Finite (Q x u p)] [∀ x y z p, Finite (M x y z p)]
    {f : (A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2) →ₗ[ZMod 2] (W →₀ ZMod 2)}
    {g : (W →₀ ZMod 2) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)}
    {k : (B →₀ ZMod 2) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2] (U →₀ ZMod 2)}
    {l : (A →₀ ZMod 2) ⊗[ZMod 2] (U →₀ ZMod 2) →ₗ[ZMod 2] (P →₀ ZMod 2)}
    {R : ((A →₀ ZMod 2) ⊗[ZMod 2] (B →₀ ZMod 2)) ⊗[ZMod 2] (C →₀ ZMod 2) →ₗ[ZMod 2]
      (P →₀ ZMod 2)}
    (hf : ∀ x y w, f (single x 1 ⊗ₜ single y 1) w = (Nat.card (F x y w) : ZMod 2))
    (hg : ∀ w z p, g (single w 1 ⊗ₜ single z 1) p = (Nat.card (G w z p) : ZMod 2))
    (hk : ∀ y z u, k (single y 1 ⊗ₜ single z 1) u = (Nat.card (L y z u) : ZMod 2))
    (hl : ∀ x u p, l (single x 1 ⊗ₜ single u 1) p = (Nat.card (Q x u p) : ZMod 2))
    (hR : ∀ x y z p,
      R ((single x 1 ⊗ₜ single y 1) ⊗ₜ single z 1) p = (Nat.card (M x y z p) : ZMod 2))
    {K : A → B → C → P → Type*}
    (glue : ∀ x y z p, (((((Σ w, F x y w × G w z p) ⊕ (Σ u, L y z u × Q x u p)) ⊕
      (Σ x', DA x x' × M x' y z p)) ⊕ (Σ y', DB y y' × M x y' z p)) ⊕
      (Σ z', DC z z' × M x y z' p)) ⊕ (Σ p', M x y z p' × DP p' p) → K x y z p)
    (h : ∀ x y z p j, (Nat.card {t // glue x y z p t = j} : ZMod 2) = 0) :
    g.comp (f.rTensor _) + (l.comp (k.lTensor _)).comp
        (TensorProduct.assoc (ZMod 2) (A →₀ ZMod 2) (B →₀ ZMod 2) (C →₀ ZMod 2)).toLinearMap =
      dP.comp R + R.comp ((dA.rTensor _ + dB.lTensor _).rTensor _ + dC.lTensor _) := by
  refine associativity_of_entries dA dB dC dP f g k l R fun x y z p => ?_
  rw [sum_mul_eq_natCard (hf x y) (fun w => hg w z p),
    sum_mul_eq_natCard (hk y z) (fun u => hl x u p),
    sum_mul_eq_natCard (hA x) (fun x' => hR x' y z p),
    sum_mul_eq_natCard (hB y) (fun y' => hR x y' z p),
    sum_mul_eq_natCard (hC z) (fun z' => hR x y z' p),
    sum_mul_eq_natCard (hR x y z) (fun p' => hP p' p)]
  simpa [Nat.card_sum] using BrokenCount.natCard_eq_zero_of_fibers (glue x y z p) (h x y z p)

end Rectangles

/-- A non-zero count bounds the level of the output: some point has a class, whose multiplicity
at `z` is non-negative by positivity and equal to the difference of the levels. -/
theorem level_le_of_natCard_ne_zero {T : Type*} (n : T → ℤ) {lin lout : ℚ}
    (hpos : ∀ t, 0 ≤ n t) (hlevel : ∀ t, (n t : ℚ) = lin - lout)
    (h : (Nat.card T : ZMod 2) ≠ 0) : lout ≤ lin := by
  have : Nonempty T := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    exact h (by simp)
  obtain ⟨t⟩ := this
  exact sub_nonneg.1 (hlevel t ▸ Int.cast_nonneg (hpos t))

end FloerAnalysis
