/-
The staircase of a knot complex over a field of any characteristic.
-/
import Canon.KnotFloer.MappingCone
import Canon.Lemmas.FloerApplications.LensSpace.Integral.BlockRank
import Canon.Lemmas.FloerAnalysis.ALG.Staircase
import Canon.Lemmas.Homology.DifferentialModule

/-!
# Staircases over a field

Let `D` be a differential on the span over a field of the basis elements `[x, a]`, placed at
`(a, a + A x)`, that raises neither coordinate and commutes with the translation in `a`.  When all
the subquotient complexes `C{max(i, j - s) = 0}` have one-dimensional homology, so have the
points `C{(0, m)}` homology of dimension at most one.  Beyond the levels of the generators a hook
is one of the axes.  The field is arbitrary, so this bounds knot Floer homology over every prime
field.

## Main results

* `FarFloer.LensSpace.regionDim_point_le_one`: the points.
* `FarFloer.LensSpace.regionDim_hook_of_levels`: the hooks beyond the levels.
* `FarFloer.LensSpace.regionDim_eq_regionRank`: over the field with two elements these are the
  dimensions of `FloerAnalysis.regionRank`.
-/

noncomputable section

namespace FarFloer.LensSpace

open Finsupp Module KnotFloer

variable {G k : Type*} [Field k] (D : (G × ℤ →₀ k) →ₗ[k] (G × ℤ →₀ k)) (A : G → ℤ)

/-- The dimension of the homology of the block of a differential on the basis elements over a
region: their number less twice the rank of the block. -/
def regionDim (S : Set (ℤ × ℤ)) : ℕ :=
  Nat.card (regionBasis A S : Set (G × ℤ)) - 2 * blockRank D (regionBasis A S)

variable {D A} [Finite G]

/-- A region that meets each column of basis elements at most once has finitely many of them. -/
theorem finite_regionBasis {S : Set (ℤ × ℤ)}
    (hS : ∀ x a b, (a, a + A x) ∈ S → (b, b + A x) ∈ S → a = b) :
    Finite (regionBasis A S : Set (G × ℤ)) :=
  Finite.of_injective (fun p : (regionBasis A S : Set (G × ℤ)) => (p : G × ℤ).1)
    fun p q h => Subtype.ext (Prod.ext h (hS (p : G × ℤ).1 _ _ p.2 (by
      have h' : (p : G × ℤ).1 = (q : G × ℤ).1 := h
      rw [h']
      exact q.2)))

variable (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))

omit [Finite G] in
include hU in
/-- A region and its translate by `(-1, -1)` have homologies of one dimension. -/
theorem regionDim_translate (S : Set (ℤ × ℤ)) :
    regionDim D A {p | (p.1 + 1, p.2 + 1) ∈ S} = regionDim D A S := by
  let τ : G × ℤ ≃ G × ℤ := (Equiv.refl G).prodCongr (Equiv.addRight (-1))
  have h : regionBasis A {p : ℤ × ℤ | (p.1 + 1, p.2 + 1) ∈ S} = τ '' regionBasis A S := by
    rw [Equiv.image_eq_preimage_symm]
    ext ⟨x, a⟩
    show (a + 1, a + A x + 1) ∈ S ↔ (a - -1, a - -1 + A x) ∈ S
    rw [sub_neg_eq_add, add_right_comm]
  rw [regionDim, regionDim, h, Nat.card_image_of_injective τ.injective,
    blockRank_image τ fun p q => ?_]
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  have h1 := hU x y (a + -1) (b + -1)
  simp only [neg_add_cancel_right] at h1
  exact h1.symm

/-- A region is convex when with two points it contains every point between them. -/
def IsConvexRegion (S : Set (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ r ∈ S, ∀ t : ℤ × ℤ, r.1 ≤ t.1 → r.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 → t ∈ S

omit [Finite G] in
include hD hfil in
/-- The block on a convex region squares to zero. -/
theorem blockMap_regionBasis_comp_self {S : Set (ℤ × ℤ)} (hS : IsConvexRegion S) :
    blockMap D (regionBasis A S) ∘ₗ blockMap D (regionBasis A S) = 0 :=
  blockMap_comp_self hD fun _ hp _ hr y h1 h2 =>
    hS _ hp _ hr (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2 (hfil _ _ h1).1
      (hfil _ _ h1).2

omit [Finite G] in
include hD hfil in
/-- The homologies of a convex region split into a lower and an upper part: the dimensions differ
by twice the rank `c` of the connecting map, which is bounded by both. -/
theorem regionDim_union {U S Q : Set (ℤ × ℤ)} (hUSQ : U = S ∪ Q) (hU' : IsConvexRegion U)
    (hS : IsConvexRegion S) (hQ : IsConvexRegion Q)
    [Finite (regionBasis A S : Set (G × ℤ))] [Finite (regionBasis A Q : Set (G × ℤ))]
    (hdis : Disjoint S Q) (hlow : ∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2)) :
    ∃ c, blockRank D (regionBasis A S ∪ regionBasis A Q) =
        blockRank D (regionBasis A S) + blockRank D (regionBasis A Q) + c ∧
      regionDim D A U + 2 * c = regionDim D A S + regionDim D A Q ∧
      c ≤ regionDim D A S ∧ c ≤ regionDim D A Q := by
  have hd : Disjoint (regionBasis A S : Set (G × ℤ)) (regionBasis A Q) :=
    Set.disjoint_left.2 fun p h1 h2 => Set.disjoint_left.1 hdis h1 h2
  have hl : ∀ s ∈ regionBasis A S, ∀ q ∈ regionBasis A Q, D (single s 1) q = 0 :=
    fun s hs q hq => by
      by_contra hne
      exact hlow _ hs _ hq (hfil _ _ hne)
  have hreg : regionBasis A U = (regionBasis A S ∪ regionBasis A Q : Set (G × ℤ)) := by
    rw [hUSQ]; rfl
  have hUU := blockMap_regionBasis_comp_self hD hfil hU'
  rw [hreg] at hUU
  have h1 := blockRank_add_le_union hd hl
  have h2 := blockRank_union_le_left hd hl hUU
  have h3 := blockRank_union_le_right hd hl hUU
  have h4 := two_mul_blockRank_le (blockMap_regionBasis_comp_self hD hfil hS)
  have h5 := two_mul_blockRank_le (blockMap_regionBasis_comp_self hD hfil hQ)
  have h6 := two_mul_blockRank_le hUU
  have hc : Nat.card ↥(regionBasis A S ∪ regionBasis A Q : Set (G × ℤ)) =
      Nat.card (regionBasis A S : Set (G × ℤ)) + Nat.card (regionBasis A Q : Set (G × ℤ)) := by
    classical
    rw [Nat.card_congr (Equiv.Set.union hd), Nat.card_sum]
  obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le h1
  refine ⟨c, hc', ?_⟩
  simp only [regionDim, hreg]
  omega

/-- The row `j = m` left of the axis `i = 0`. -/
theorem finite_regionBasis_row (m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} : Set (G × ℤ)) :=
  finite_regionBasis fun x a b (h1 : a < 0 ∧ a + A x = m) (h2 : b < 0 ∧ b + A x = m) => by omega

/-- The row `j = m` up to the axis. -/
theorem finite_regionBasis_closedRow (m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} : Set (G × ℤ)) :=
  finite_regionBasis fun x a b (h1 : a ≤ 0 ∧ a + A x = m) (h2 : b ≤ 0 ∧ b + A x = m) => by omega

/-- The part of a column strictly below a height. -/
theorem finite_regionBasis_column (c m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 = c ∧ p.2 < m} : Set (G × ℤ)) :=
  finite_regionBasis fun _ _ _ h1 h2 => h1.1.trans h2.1.symm

/-- A point. -/
theorem finite_regionBasis_point (c m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 = c ∧ p.2 = m} : Set (G × ℤ)) :=
  finite_regionBasis fun _ _ _ h1 h2 => h1.1.trans h2.1.symm

include hD hfil hU in
/-- When `C{max(i, j - m) = 0}` and `C{max(i, j - m + 1) = 0}` have one-dimensional homology, the
dimensions of the homologies of `C{i < 0, j = m - 1}` and `C{i = 0, j < m}` add up to one. -/
theorem regionDim_row_add_column (m : ℤ)
    (hm : regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} = 1)
    (hm' : regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0} = 1) :
    regionDim D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} +
      regionDim D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} = 1 := by
  have := finite_regionBasis_closedRow (A := A) (G := G) m
  have := finite_regionBasis_row (A := A) (G := G) (m - 1)
  have := finite_regionBasis_column (A := A) (G := G) 0 m
  have := finite_regionBasis_column (A := A) (G := G) (-1) (m - 1)
  have hx : regionDim D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionDim D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionDim_translate hU {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have hy : regionDim D A {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1} =
      regionDim D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} := by
    rw [← regionDim_translate hU {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have hA' : regionDim D A {p : ℤ × ℤ | max (p.1 + 1) (p.2 + 1 - m) = 0} = 1 :=
    (regionDim_translate hU {p : ℤ × ℤ | max p.1 (p.2 - m) = 0}).trans hm
  have hconv : ∀ S : Set (ℤ × ℤ), (∀ p r t : ℤ × ℤ, p ∈ S → r ∈ S → r.1 ≤ t.1 → r.2 ≤ t.2 →
      t.1 ≤ p.1 → t.2 ≤ p.2 → t ∈ S) → IsConvexRegion S :=
    fun S h p hp r hr t h1 h2 h3 h4 => h p r t hp hr h1 h2 h3 h4
  obtain ⟨c₁, r₁, e₁, -, -⟩ := regionDim_union hD hfil
    (U := {p : ℤ × ℤ | max p.1 (p.2 - m) = 0}) (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (Q := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
  obtain ⟨c₂, r₂, e₂, -, -⟩ := regionDim_union hD hfil
    (U := {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0})
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
  obtain ⟨c₃, r₃, e₃, -, -⟩ := regionDim_union hD hfil
    (U := {p : ℤ × ℤ | max (p.1 + 1) (p.2 + 1 - m) = 0})
    (S := {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1}) (Q := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (hconv _ fun p r t => by simp only [Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
  have hdis : ∀ {S Q : Set (ℤ × ℤ)}, (∀ p ∈ S, p ∉ Q) →
      Disjoint (regionBasis A S : Set (G × ℤ)) (regionBasis A Q) :=
    fun h => Set.disjoint_left.2 fun p h1 h2 => h _ h1 h2
  have hl : ∀ {S Q : Set (ℤ × ℤ)}, (∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2)) →
      ∀ s ∈ regionBasis A S, ∀ q ∈ regionBasis A Q, D (single s 1) q = 0 :=
    fun h s hs q hq => by
      by_contra hne
      exact h _ hs _ hq (hfil _ _ hne)
  have l₁ := blockRank_union_add_union_le
    (S := regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1})
    (Q := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (R := regionBasis A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hl fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hl fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (blockMap_comp_self hD fun r hr s hs y h1 h2 => by
      have := hfil _ _ h1
      have := hfil _ _ h2
      simp only [regionBasis, Set.mem_union, Set.mem_ofPred_eq] at hr hs ⊢
      omega)
  have l₂ := blockRank_union_add_union_le
    (S := regionBasis A {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1})
    (Q := regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1})
    (R := regionBasis A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hl fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hl fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (blockMap_comp_self hD fun r hr s hs y h1 h2 => by
      have := hfil _ _ h1
      have := hfil _ _ h2
      simp only [regionBasis, Set.mem_union, Set.mem_ofPred_eq] at hr hs ⊢
      omega)
  simp only [regionDim] at *
  omega

variable (hA : ∀ s, regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)

include hD hfil hU hA in
/-- The homology of `C{(0, m)}` has dimension at most one. -/
theorem regionDim_point_le_one (m : ℤ) :
    regionDim D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} ≤ 1 := by
  have := finite_regionBasis_row (A := A) (G := G) m
  have := finite_regionBasis_column (A := A) (G := G) 0 m
  have := finite_regionBasis_point (A := A) (G := G) 0 m
  have k₁ := regionDim_row_add_column hD hfil hU (m + 1) (hA _) (hA _)
  have k₂ := regionDim_row_add_column hD hfil hU m (hA _) (hA _)
  rw [add_sub_cancel_right] at k₁
  have hx : regionDim D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionDim D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionDim_translate hU {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  obtain ⟨c₁, -, e₁, u₁, v₁⟩ := regionDim_union hD hfil (U := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (fun p hp r hr t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hr ⊢; omega)
    (fun p hp r hr t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hr ⊢; omega)
    (fun p hp r hr t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hr ⊢; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
  obtain ⟨c₂, -, e₂, u₂, v₂⟩ := regionDim_union hD hfil
    (U := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (fun p hp r hr t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hr ⊢; omega)
    (fun p hp r hr t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hr ⊢; omega)
    (fun p hp r hr t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hr ⊢; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
  omega

omit [Finite G] in
include hU in
/-- When every level is at most `s`, the hook of `s` is `C{i = 0}`; when every level is at least
`s`, it is a translate of `C{j = 0}`. -/
theorem regionDim_hook_of_levels (s : ℤ) :
    ((∀ x, A x ≤ s) → regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
        regionDim D A {p : ℤ × ℤ | p.1 = 0}) ∧
      ((∀ x, s ≤ A x) → regionDim D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
        regionDim D A {p : ℤ × ℤ | p.2 = 0}) := by
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · have : regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
        (regionBasis A {p : ℤ × ℤ | p.1 = 0} : Set (G × ℤ)) := by
      ext ⟨x, a⟩
      simp only [regionBasis, Set.mem_ofPred_eq]
      have := h1 x
      omega
    rw [regionDim, regionDim, this]
  · have hrank : ∀ t : ℤ, regionDim D A {p : ℤ × ℤ | p.2 = t} =
        regionDim D A {p : ℤ × ℤ | p.2 = 0} := fun t => by
      induction t using Int.induction_on with
      | zero => rfl
      | succ n ih =>
        rw [← ih, ← regionDim_translate hU {p : ℤ × ℤ | p.2 = n + 1}]
        congr 1
        ext p
        simp only [Set.mem_ofPred_eq]
        omega
      | pred n ih =>
        rw [← ih, ← regionDim_translate hU {p : ℤ × ℤ | p.2 = -n}]
        congr 1
        ext p
        simp only [Set.mem_ofPred_eq]
        omega
    have : regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} =
        (regionBasis A {p : ℤ × ℤ | p.2 = s} : Set (G × ℤ)) := by
      ext ⟨x, a⟩
      simp only [regionBasis, Set.mem_ofPred_eq]
      have := h2 x
      omega
    rw [regionDim, this, ← regionDim, hrank]

omit [Finite G] in
/-- Over the field with two elements the dimension is that of the homology of the subquotient
complex. -/
theorem regionDim_eq_regionRank {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
    (hD : D ∘ₗ D = 0)
    (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    {S : Set (ℤ × ℤ)} (hS : IsConvexRegion S) [Finite (regionBasis A S : Set (G × ℤ))] :
    regionDim D A S = FloerAnalysis.regionRank D A S := by
  classical
  have := Fintype.ofFinite (regionBasis A S : Set (G × ℤ))
  have hsq : projection D (regionBasis A S) (regionBasis A S) ∘ₗ
      projection D (regionBasis A S) (regionBasis A S) = 0 :=
    FloerAnalysis.projection_comp_self hD fun p hp r hr y h1 h2 =>
      hS _ hp _ hr (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2 (hfil _ _ h1).1
        (hfil _ _ h1).2
  have hrange := DifferentialModule.finrank_homology_add _ hsq
  rw [finrank_finsupp_self, ← Nat.card_eq_fintype_card] at hrange
  let incl : (↥(regionBasis A S) →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2) :=
    lmapDomain (ZMod 2) (ZMod 2) Subtype.val
  let restr : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (↥(regionBasis A S) →₀ ZMod 2) :=
    lsubtypeDomain (regionBasis A S)
  have hblock : blockMap D (regionBasis A S) = incl ∘ₗ
      projection D (regionBasis A S) (regionBasis A S) ∘ₗ restr := by
    have hc : ∀ v : G × ℤ →₀ ZMod 2, coordProj (ZMod 2) (regionBasis A S) v =
        incl (restr v) := fun v => Finsupp.ext fun i => by
      rw [coordProj_apply]
      split_ifs with hi
      · exact (mapDomain_apply Subtype.val_injective
          (restr v) ⟨i, hi⟩).symm
      · exact (mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => hi (hj ▸ j.2)).symm
    refine LinearMap.ext fun v => ?_
    simp only [blockMap, LinearMap.comp_apply, hc]
    rfl
  have hrank : blockRank D (regionBasis A S) =
      finrank (ZMod 2) (LinearMap.range (projection D (regionBasis A S) (regionBasis A S))) := by
    have hi : Function.Injective incl := mapDomain_injective Subtype.val_injective
    have hsurj : LinearMap.range restr = ⊤ :=
      LinearMap.range_eq_top.2 fun v => ⟨incl v, Finsupp.ext fun i =>
        mapDomain_apply Subtype.val_injective v i⟩
    rw [blockRank, hblock, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ hsurj]
    exact ((Submodule.equivMapOfInjective incl hi _).finrank_eq).symm
  simp only [regionDim, hrank, FloerAnalysis.regionRank]
  change FloerAnalysis.regionRank D A S + _ = _ at hrange
  simp only [FloerAnalysis.regionRank] at hrange
  omega

end FarFloer.LensSpace

end
