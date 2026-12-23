/-
Balls of moves and of pillows with exponents that keep the weights of the edges.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Pillow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.PlanBall
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.Value

/-!
# Balls with weights

In a move the exponents of the two sides are balanced when every edge on the boundary of the
ball keeps its total and an edge inside one side has total `2` there.  A pattern has weighted
balls when any exponents on its first side extend to balanced ones with drawings of one value; a
tetrahedron has weighted pillows when two opposite tetrahedra with `ψ²` on the three new edges
have the value `φ⁻²`.

## Main definitions

* `FieldTheoryResults.Orbifold.IsBalanced P m`: balanced exponents.
* `FieldTheoryResults.Orbifold.HasWeightedBall D hθ σ P`: balls of a pattern for all exponents.
* `FieldTheoryResults.Orbifold.HasWeightedPillow D hθ σ`: pillows with weights.

## Main results

* `FieldTheoryResults.Orbifold.sum_edgeShare_star`: the shares of an edge in a star.
-/

open Function Finset
open CategoryTheory MonoidalCategory DefectTQFT TensorCat

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold

/-- The exponent at the pair of places `x < y` in the cell that misses `l`. -/
def cellShare (e : Fin 4 → Fin 4 → ℕ) (l x y : Fin 5) : ℕ :=
  ∑ c : Fin 4 × Fin 4,
    if c.1 < c.2 ∧ l.succAbove c.1 = x ∧ l.succAbove c.2 = y then e c.1 c.2 else 0

/-- The sum of the exponents at the pair `x < y` over the cells that miss the places in `R`. -/
def sideShare (m : Fin 5 → Fin 4 → Fin 4 → ℕ) (R : Finset (Fin 5)) (x y : Fin 5) : ℕ :=
  ∑ l ∈ R, cellShare (m l) l x y

/-- An edge that contains all places in `R` is inside the cells that miss the others, of weight
`2`. -/
def innerWeight (R : Finset (Fin 5)) (x y : Fin 5) : ℕ :=
  if R ⊆ {x, y} then 2 else 0

/-- **Balanced exponents**: every edge has the same total on both sides, an edge inside one side
the total `2`. -/
def IsBalanced (P : Finset (Fin 5)) (m : Fin 5 → Fin 4 → Fin 4 → ℕ) : Prop :=
  ∀ x y, x < y →
    sideShare m Pᶜ x y + innerWeight Pᶜ x y = sideShare m P x y + innerWeight P x y

/-- A cell has no share at a pair that contains the place it misses. -/
theorem cellShare_eq_zero (e : Fin 4 → Fin 4 → ℕ) {l x y : Fin 5} (h : l = x ∨ l = y) :
    cellShare e l x y = 0 :=
  Finset.sum_eq_zero fun c _ => if_neg fun hc => h.elim
    (fun h => Fin.succAbove_ne l c.1 (hc.2.1.trans h.symm))
    fun h => Fin.succAbove_ne l c.2 (hc.2.2.trans h.symm)

/-- The cells that miss places of an edge give it nothing. -/
theorem sideShare_eq_zero (m : Fin 5 → Fin 4 → Fin 4 → ℕ) {R : Finset (Fin 5)} {x y : Fin 5}
    (h : R ⊆ {x, y}) : sideShare m R x y = 0 :=
  Finset.sum_eq_zero fun l hl => cellShare_eq_zero _ (by simpa using h hl)

section Star

variable {W : Type} [TopologicalSpace W] {u : NamedTriangulation W ℕ} {v : Fin 5 ↪ ℕ}
  {w : u.T.Simplex 3 → Fin 4 → Fin 4 → ℕ} {E : Finset (Fin u.T.numVertices)}

/-- The share of an edge of a simplex on five places is that of its two places. -/
theorem edgeShare_eq_cellShare {s : u.T.Simplex 3} {l : Fin 5}
    (hs : u.name ∘ s.vertex = v ∘ l.succAbove) {x y : Fin 5} (hxy : x < y)
    (hE : E.image u.name = {v x, v y}) : edgeShare u.T w E s = cellShare (w s) l x y := by
  classical
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.1 < c.2
  swap
  · simp only [hc, false_and, if_false]
  have h1 : u.name (s.vertex c.1) = v (l.succAbove c.1) := congrFun hs c.1
  have h2 : u.name (s.vertex c.2) = v (l.succAbove c.2) := congrFun hs c.2
  have key : ({s.vertex c.1, s.vertex c.2} : Finset (Fin u.T.numVertices)) = E ↔
      l.succAbove c.1 = x ∧ l.succAbove c.2 = y := by
    rw [← (Finset.image_injective u.name.injective).eq_iff, hE, Finset.image_insert,
      Finset.image_singleton, h1, h2]
    refine ⟨fun h => ?_, fun ⟨e1, e2⟩ => by rw [e1, e2]⟩
    have hlt : l.succAbove c.1 < l.succAbove c.2 := Fin.strictMono_succAbove l hc
    have hsame : ({l.succAbove c.1, l.succAbove c.2} : Finset (Fin 5)) = {x, y} :=
      Finset.map_injective v (by simpa using h)
    have m1 : l.succAbove c.1 ∈ ({x, y} : Finset (Fin 5)) := hsame ▸ Finset.mem_insert_self _ _
    have m2 : l.succAbove c.2 ∈ ({x, y} : Finset (Fin 5)) :=
      hsame ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at m1 m2
    rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
    · exact absurd (m1.trans m2.symm) hlt.ne
    · exact ⟨m1, m2⟩
    · exact absurd (m1 ▸ m2 ▸ hlt : y < x) hxy.not_gt
    · exact absurd (m1.trans m2.symm) hlt.ne
  simp only [hc, true_and, key]

/-- **The shares of an edge in a star on five places.** -/
theorem sum_edgeShare_star {c : ℕ} {miss : Fin c ↪ Fin 5} {R : Finset (Fin 5)}
    (hR : Set.range miss = (R : Set (Fin 5))) {s : Fin c → u.T.Simplex 3}
    (hs : ∀ t, u.name ∘ (s t).vertex = v ∘ (miss t).succAbove)
    {m : Fin 5 → Fin 4 → Fin 4 → ℕ} (hw : ∀ t, w (s t) = m (miss t)) {x y : Fin 5} (hxy : x < y)
    (hE : E.image u.name = {v x, v y}) :
    ∑ t, edgeShare u.T w E (s t) = sideShare m R x y := by
  have hmap : Finset.univ.map miss = R := Finset.coe_injective (by simpa using hR)
  rw [sideShare, ← hmap, Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ => by rw [edgeShare_eq_cellShare (hs t) hxy hE, hw t]

/-- An edge that leaves five places has no share in a simplex on them. -/
theorem edgeShare_eq_zero_of_star {s : u.T.Simplex 3} {l : Fin 5}
    (hs : u.name ∘ s.vertex = v ∘ l.succAbove) (hE : ¬E.image u.name ⊆ Finset.univ.map v) :
    edgeShare u.T w E s = 0 :=
  edgeShare_eq_zero w fun h => hE <| (Finset.image_subset_image h).trans <| by
    rw [← u.image_name_vertex, hs]
    exact fun a ha => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact Finset.mem_map_of_mem v (Finset.mem_univ _)

end Star

section Balls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
  (D : SpecialOrbifoldDatum k θ) (hθ : TensorCat.IsRibbon θ)

/-- The sign of the cell that misses `l` in the ball of a pattern. -/
def cellPositive (σ : Bool) (P : Finset (Fin 5)) (l : Fin 5) : Bool :=
  xor σ (if l ∈ P then decide (Even (l : ℕ)) else decide (Odd (l : ℕ)))

/-- **A pattern has weighted balls**: any exponents on the first side extend to balanced ones
with drawings of one value. -/
def HasWeightedBall (σ : Bool) (P : Finset (Fin 5)) : Prop :=
  ∀ m₀ : Fin 5 → Fin 4 → Fin 4 → ℕ, ∃ m, (∀ l ∈ P, m l = m₀ l) ∧ IsBalanced P m ∧
    HasColouredBall hθ D.T σ P (fun l => datumCoupon D (cellPositive σ P l) (m l)) (1 : k) 1

/-- **A tetrahedron has weighted pillows**: whatever its coupon, two new tetrahedra of opposite
signs with `ψ²` in all on each of the three edges at the new vertex, their last, have the value
`φ⁻²`. -/
def HasWeightedPillow (σ : Bool) : Prop :=
  ∀ g₀ : D.T ⊗ D.T ⟶ D.T ⊗ D.T, ∃ m₁ m₂ : Fin 4 → Fin 4 → ℕ,
    (∀ x y, x < y → m₁ x y + m₂ x y = if y = 3 then 2 else 0) ∧
    HasColouredPillow hθ D.T σ ![g₀, datumCoupon D (!σ) m₁, datumCoupon D σ m₂]
      (((D.phi ^ 2)⁻¹ : kˣ) : k)

end Balls

end FieldTheoryResults.Orbifold

end
