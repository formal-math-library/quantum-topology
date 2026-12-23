import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.Box
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# The box as a vertex of the `Γ`-object of bordisms

The open box spanned by intervals is a bordism embedded in `ℝ^0 × ℝ^d`; as a `1`-tuple it is a
vertex of the value at `⟨1⟩` of the `Γ`-object of `d`-dimensional bordisms cut along `d`
directions. For `d = 1` it is an open segment: with one interval it is the point, regarded as an
object, and with two intervals it is the segment between two points, regarded as a morphism.

## Main definitions

* `HigherBord.PBordGamma.boxVertex I`: the box spanned by the intervals `I`, as a vertex.
* `HigherBord.IntSimplex.pair a₀ b₀ a₁ b₁`: the constant family of the two intervals
  `[a₀, b₀]` and `[a₁, b₁]`.
-/

open CategoryTheory Opposite Simplicial

namespace HigherBord

variable {n d m : ℕ} {K : (Fin d → SimplexCategory)ᵒᵖ}

/-- The total space of an entry of a vertex of the space of tuples of disjoint bordisms lies
over the family of open boxes spanned by its intervals. -/
theorem PBordGamma.total_subset_box {L : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) :
    ∀ y ∈ PBordGamma.total p β, y.2 ∈ boxFamily (PBordGamma.intervals p) := by
  intro y hy
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, hI, hM⟩ := hr β
  have hy' : y ∈ Total.toInf '' σ.M := hM ▸ hy
  obtain ⟨x, hx, rfl⟩ := hy'
  have h := σ.subset_box x hx
  rw [hI] at h
  exact h

/-- The box spanned by the intervals `I`, as a vertex of the value at `⟨1⟩` of the `Γ`-object of
`d`-dimensional bordisms cut along `d` directions: the `1`-tuple whose entry is the whole open
box, embedded in `ℝ^0 × ℝ^d`. -/
def PBordGamma.boxVertex (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0) :
    (((PBordGamma d d).obj (1 : ℕ)).obj K) _⦋0⦌ :=
  ⟨(I, fun _ => Total.toInf '' (PBordSimplex.box I).M),
    ⟨0, fun _ => ⟨PBordSimplex.box I, rfl, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim β β') h⟩

/-- The points of the box vertex are the points over the origin of `ℝ^∞` whose box coordinates
lie in the open box. -/
theorem PBordGamma.mem_total_boxVertex (I : ∀ i : Fin d, IntSimplex (K.unop i).len 0)
    (y : TotalInf d 0) :
    y ∈ PBordGamma.total (PBordGamma.boxVertex I) 0 ↔ y.1 = 0 ∧ y.2 ∈ boxFamily I := by
  change y ∈ Total.toInf '' (Prod.snd ⁻¹' boxFamily I) ↔ _
  rw [Total.toInf_image_zero]
  rfl

/-- The constant family of two intervals `[a₀, b₀]` and `[a₁, b₁]` with `a₀ ≤ a₁` and
`b₀ ≤ b₁`. -/
def IntSimplex.pair (l : ℕ) (a₀ b₀ a₁ b₁ : ℝ) (h₀ : a₀ < b₀) (h₁ : a₁ < b₁) (ha : a₀ ≤ a₁)
    (hb : b₀ ≤ b₁) : IntSimplex 1 l where
  a j _ := ![a₀, a₁] j
  b j _ := ![b₀, b₁] j
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by
    fin_cases j
    · exact h₀
    · exact h₁
  a_mono i j hij _ := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact ha
    · exact absurd hij (by decide)
    · exact le_rfl
  b_mono i j hij _ := by
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hb
    · exact absurd hij (by decide)
    · exact le_rfl

/-- For one box direction, the family of boxes spanned by a family of intervals consists of the
points whose coordinate lies strictly between the left end of the first interval and the right
end of the last. -/
theorem mem_boxFamily_one {k₀ l : ℕ} (I : IntSimplex k₀ l) (y : (Fin (1 + 0) → ℝ) × ExtSimplex l) :
    y ∈ boxFamily (k := fun _ => k₀) (fun _ => I) ↔
      I.a 0 y.2 < y.1 (Fin.addNat 0 0) ∧ y.1 (Fin.addNat 0 0) < I.b (Fin.last k₀) y.2 := by
  refine ⟨fun h => h (Fin.addNat 0 0), fun h i => ?_⟩
  rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
  exact h

end HigherBord
