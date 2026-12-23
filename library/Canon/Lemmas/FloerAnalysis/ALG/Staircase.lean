/-
The algebra of the full knot complex of a knot whose large surgeries are L-spaces.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Regions
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Staircases

Let `D` be a differential on the span of the basis elements `[x, a]`, placed at `(a, a + A x)`,
that commutes with the translation in `a`, raises neither coordinate and lowers `M x + 2 a` by
one, and let the homology of every subquotient complex `C{max(i, j - s) = 0}` be one-dimensional.
Then for every `m` exactly one of `C{i < 0, j = m}` and `C{i = 0, j ≤ m}` is acyclic and the other
has one-dimensional homology; hence `C{(0, m)}` has homology of dimension at most one, and the
partial signed counts of generators are `0` or `1`.

## Main results

* `FloerAnalysis.finrank_homology_point_le_one`.
* `FloerAnalysis.regionRank_row_add_column_eq_one`.
-/

namespace FloerAnalysis

open HeegaardFloer KnotFloer Finsupp Module

variable {G : Type*} (D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)) (A : G → ℤ)

/-- The dimension of the homology of the block of `D` on the basis elements over a region. -/
noncomputable def regionRank (S : Set (ℤ × ℤ)) : ℕ :=
  finrank (ZMod 2) (differentialHomology (projection D (regionBasis A S) (regionBasis A S)))

variable {D A} [Finite G]

/-- A region that meets each column of basis elements at most once has finitely many of them. -/
theorem finite_region {S : Set (ℤ × ℤ)}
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
theorem regionRank_translate (S : Set (ℤ × ℤ)) [Finite (regionBasis A S : Set (G × ℤ))] :
    regionRank D A {p | (p.1 + 1, p.2 + 1) ∈ S} = regionRank D A S := by
  let τ : G × ℤ ≃ G × ℤ := (Equiv.refl G).prodCongr (Equiv.addRight (-1))
  have h : regionBasis A {p : ℤ × ℤ | (p.1 + 1, p.2 + 1) ∈ S} = τ '' regionBasis A S := by
    ext ⟨x, a⟩
    constructor
    · intro hx
      exact ⟨(x, a + 1), by
        have hx' : (a + 1, a + A x + 1) ∈ S := hx
        show (a + 1, a + 1 + A x) ∈ S
        rwa [add_right_comm] at hx', by simp [τ]⟩
    · rintro ⟨⟨y, b⟩, hy, hyx⟩
      obtain ⟨rfl, rfl⟩ : y = x ∧ b + -1 = a := by simpa [τ] using hyx
      have hy' : (b, b + A y) ∈ S := hy
      show (b + -1 + 1, b + -1 + A y + 1) ∈ S
      convert hy' using 2 <;> ring
  rw [regionRank, regionRank, h]
  refine finrank_homology_image_eq τ fun p q => ?_
  obtain ⟨x, a⟩ := p
  obtain ⟨y, b⟩ := q
  have h1 := hU x y (a + -1) (b + -1)
  simp only [neg_add_cancel_right] at h1
  exact h1.symm

omit [Finite G] in
include hD hfil in
/-- The homologies of a region split into a lower and an upper part: the dimensions differ by
twice the rank of the connecting map, which is bounded by both. -/
theorem regionRank_union {U S Q : Set (ℤ × ℤ)} (hUSQ : U = S ∪ Q)
    [Finite (regionBasis A S : Set (G × ℤ))] [Finite (regionBasis A Q : Set (G × ℤ))]
    (hdis : Disjoint S Q) (hlow : ∀ s ∈ S, ∀ q ∈ Q, ¬(q.1 ≤ s.1 ∧ q.2 ≤ s.2))
    (hconv : ∀ q ∈ Q, ∀ s ∈ S, ∀ t : ℤ × ℤ, s.1 ≤ t.1 → s.2 ≤ t.2 → t.1 ≤ q.1 → t.2 ≤ q.2 →
      t ∈ S ∪ Q) :
    ∃ h : projection D (regionBasis A Q) (regionBasis A S) ∘ₗ
          projection D (regionBasis A Q) (regionBasis A Q) =
        projection D (regionBasis A S) (regionBasis A S) ∘ₗ
          projection D (regionBasis A Q) (regionBasis A S),
      regionRank D A U + 2 * finrank (ZMod 2) (LinearMap.range
          (homologyMap (projection D (regionBasis A Q) (regionBasis A S)) h)) =
        regionRank D A S + regionRank D A Q := by
  have hd : Disjoint (regionBasis A S : Set (G × ℤ)) (regionBasis A Q) :=
    Set.disjoint_left.2 fun p h1 h2 => Set.disjoint_left.1 hdis h1 h2
  have hP : ∀ q ∈ regionBasis A Q, ∀ s ∈ regionBasis A S, ∀ y, D (single q 1) y ≠ 0 →
      D (single y 1) s ≠ 0 → y ∈ regionBasis A S ∪ regionBasis A Q := fun q hq s hs y h1 h2 =>
    hconv _ hq _ hs (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2 (hfil _ _ h1).1
      (hfil _ _ h1).2
  refine ⟨projection_comm hD hd hP, ?_⟩
  have hreg : regionBasis A U = (regionBasis A S ∪ regionBasis A Q : Set (G × ℤ)) := by
    rw [hUSQ]; rfl
  rw [regionRank, hreg]
  refine finrank_homology_union_add hD hd (fun s hs q hq => ?_) hP
  by_contra hne
  exact hlow _ hs _ hq (hfil _ _ hne)

/-- The row `j = m` left of the axis `i = 0`. -/
theorem finite_row (m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} : Set (G × ℤ)) :=
  finite_region fun x a b h1 h2 => by
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    change a + A x = m at h1
    change b + A x = m at h2
    omega

/-- The row `j = m` up to the axis. -/
theorem finite_closedRow (m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} : Set (G × ℤ)) :=
  finite_region fun x a b h1 h2 => by
    obtain ⟨-, h1⟩ := h1
    obtain ⟨-, h2⟩ := h2
    change a + A x = m at h1
    change b + A x = m at h2
    omega

/-- The part of a column strictly below a height. -/
theorem finite_column (c m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 = c ∧ p.2 < m} : Set (G × ℤ)) :=
  finite_region fun _ _ _ h1 h2 => h1.1.trans h2.1.symm

/-- A point. -/
theorem finite_point (c m : ℤ) :
    Finite (regionBasis A {p : ℤ × ℤ | p.1 = c ∧ p.2 = m} : Set (G × ℤ)) :=
  finite_region fun _ _ _ h1 h2 => h1.1.trans h2.1.symm

include hD hfil hU in
/-- When `C{max(i, j - m) = 0}` and `C{max(i, j - m + 1) = 0}` have one-dimensional homology, the
dimensions of the homologies of `C{i < 0, j = m - 1}` and `C{i = 0, j < m}` add up to one. -/
theorem regionRank_row_add_column (m : ℤ)
    (hm : regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} = 1)
    (hm' : regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0} = 1) :
    regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} +
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} = 1 := by
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) (m - 1)
  have := finite_column (A := A) (G := G) 0 m
  have := finite_column (A := A) (G := G) (-1) (m - 1)
  have hx : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionRank_translate hU {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have hy : regionRank D A {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m} := by
    rw [← regionRank_translate hU {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  have hA' : regionRank D A {p : ℤ × ℤ | max (p.1 + 1) (p.2 + 1 - m) = 0} = 1 := by
    have : Finite (regionBasis A {p : ℤ × ℤ | max p.1 (p.2 - m) = 0} : Set (G × ℤ)) :=
      finite_region fun x a b (h1 : max a (a + A x - m) = 0) (h2 : max b (b + A x - m) = 0) => by
        omega
    rwa [← regionRank_translate hU {p : ℤ × ℤ | max p.1 (p.2 - m) = 0}] at hm
  obtain ⟨c₁, e₁⟩ := regionRank_union hD hfil
    (U := {p : ℤ × ℤ | max p.1 (p.2 - m) = 0}) (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (Q := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢; omega)
  obtain ⟨c₂, e₂⟩ := regionRank_union hD hfil
    (U := {p : ℤ × ℤ | max p.1 (p.2 - (m - 1)) = 0})
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢; omega)
  obtain ⟨c₃, e₃⟩ := regionRank_union hD hfil
    (U := {p : ℤ × ℤ | max (p.1 + 1) (p.2 + 1 - m) = 0})
    (S := {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1}) (Q := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢; omega)
  have hdis : ∀ {S Q : Set (ℤ × ℤ)}, (∀ p ∈ S, p ∉ Q) →
      Disjoint (regionBasis A S : Set (G × ℤ)) (regionBasis A Q) :=
    fun h => Set.disjoint_left.2 fun p h1 h2 => h _ h1 h2
  have l₁ := finrank_range_add_le hD
    (S := regionBasis A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1})
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega) c₁ c₂
    (fun r hr s hs y h1 h2 => by
      have := hfil _ _ h1
      have := hfil _ _ h2
      simp only [regionBasis, Set.mem_union, Set.mem_ofPred_eq] at hr hs ⊢
      omega)
  have l₂ := finrank_range_add_le hD
    (S := regionBasis A {p : ℤ × ℤ | p.1 = -1 ∧ p.2 < m - 1})
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (hdis fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega) c₂ c₃
    (fun r hr s hs y h1 h2 => by
      have := hfil _ _ h1
      have := hfil _ _ h2
      simp only [regionBasis, Set.mem_union, Set.mem_ofPred_eq] at hr hs ⊢
      omega)
  simp only [regionRank] at *
  omega

variable (hA : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)

include hD hfil hU hA in
/-- For every `m` one of `C{i < 0, j = m}` and `C{i = 0, j ≤ m}` is acyclic and the other has
one-dimensional homology. -/
theorem regionRank_row_add_column_eq_one (m : ℤ) :
    regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} +
      regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} = 1 := by
  simpa using regionRank_row_add_column hD hfil hU (m + 1) (hA _) (hA _)

include hD hfil hU hA in
/-- The homology of `C{(0, m)}` has dimension at most one. -/
theorem finrank_homology_point_le_one (m : ℤ) :
    regionRank D A {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m} ≤ 1 := by
  have := finite_closedRow (A := A) (G := G) m
  have := finite_row (A := A) (G := G) m
  have := finite_column (A := A) (G := G) 0 m
  have := finite_point (A := A) (G := G) 0 m
  have k₁ := regionRank_row_add_column_eq_one hD hfil hU hA m
  have k₂ := regionRank_row_add_column hD hfil hU m (hA _) (hA _)
  have hx : regionRank D A {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m - 1} =
      regionRank D A {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m} := by
    rw [← regionRank_translate hU {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m}]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq]
    omega
  obtain ⟨c₁, e₁⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | p.1 ≤ 0 ∧ p.2 = m})
    (S := {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢; omega)
  obtain ⟨c₂, e₂⟩ := regionRank_union hD hfil (U := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1})
    (S := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m}) (Q := {p : ℤ × ℤ | p.1 = 0 ∧ p.2 = m})
    (by ext p; simp only [Set.mem_union, Set.mem_ofPred_eq]; omega)
    (Set.disjoint_left.2 fun p h1 h2 => by simp only [Set.mem_ofPred_eq] at h1 h2; omega)
    (fun s hs q hq => by simp only [Set.mem_ofPred_eq] at hs hq; omega)
    (fun q hq s hs t _ _ _ _ => by
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hs hq ⊢; omega)
  have hle : ∀ {S Q : Set (G × ℤ)} [Finite S] (f : (Q →₀ ZMod 2) →ₗ[ZMod 2] (S →₀ ZMod 2))
      (hf : f ∘ₗ projection D Q Q = projection D S S ∘ₗ f),
      finrank (ZMod 2) (LinearMap.range (homologyMap f hf)) ≤
        finrank (ZMod 2) (differentialHomology (projection D S S)) := by
    intro S Q _ f hf
    have := finite_differentialHomology (projection D S S)
    exact Submodule.finrank_le _
  have := hle _ c₁
  have := hle _ c₂
  simp only [regionRank] at *
  omega

end FloerAnalysis
