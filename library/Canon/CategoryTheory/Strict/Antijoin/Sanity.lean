import Canon.CategoryTheory.Strict.Antijoin

open CategoryTheory

namespace AugmentedDirectedComplex.Sanity

/-- The edge `e₀₁` of `Δ¹`, the cone of the vertex `v₀` of `Δ⁰`. -/
def edge01 : (PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ) := (0, (0, 1))

/-- The 2-cell `e₀₁ ⋆ v₂` of `Δ²`. -/
def cell012 : ((PUnit.{1} × PUnit.{1}) × (PUnit.{1} × PUnit.{1})) ×
    ((PUnit.{1} × PUnit.{1}) × (PUnit.{1} × ℤ)) := (0, edge01)

/-- The degenerate case `(Δ⁰)^co = λD⁰`: one vertex, with augmentation 1, in `B_0`, whose
negative is not in `B_0`; nothing in positive degrees.
Catalogue: ht-def-the-n-th-antioriental. -/
theorem antioriental_zero :
    (antioriental 0).augmentation.hom ((0 : PUnit.{1}), (1 : ℤ)) = 1 ∧
      ((0 : PUnit.{1}), (1 : ℤ)) ∈ (antioriental 0).submonoid 0 ∧
      ((0 : PUnit.{1}), (-1 : ℤ)) ∉ (antioriental 0).submonoid 0 ∧
      ∀ n, ∀ x y : (antioriental 0).complex.X (n + 1), x = y :=
  ⟨rfl, show (0 : PUnit.{1}) ∈ (⊥ : AddSubmonoid PUnit.{1}) ∧ (0 : ℤ) ≤ 1 from
      ⟨zero_mem _, zero_le_one⟩,
    fun h => absurd (show (0 : PUnit.{1}) ∈ (⊥ : AddSubmonoid PUnit.{1}) ∧ (0 : ℤ) ≤ -1 from h).2
      (by decide),
    fun _ x y => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
      (Subsingleton.elim (α := PUnit.{1}) _ _)⟩

/-- `co` keeps the 1-cell of `Δ¹`: in `(Δ¹)^co` the edge still runs from `v₀` to `v₁`,
`∂e₀₁ = v₁ - v₀`.
Catalogue: ht-def-the-n-th-antioriental. -/
theorem antioriental_one_d_one :
    ((antioriental 1).complex.d 1 0).hom edge01 = (((0 : PUnit.{1}), (-1 : ℤ)), (1 : ℤ)) :=
  rfl

/-- The 2-cell of `(Δ²)^co` is reversed: its boundary is `02 - 01 - 12`, so it runs from the
composite `01 · 12` to `02` (in Street's oriental `Δ²` the boundary is `01 + 12 - 02`).
Catalogue: ht-def-the-n-th-antioriental. -/
theorem antioriental_two_d_two :
    ((antioriental 2).complex.d 2 1).hom cell012 =
      ((((0 : PUnit.{1}), (0 : PUnit.{1})), ((0 : PUnit.{1}), (-1 : ℤ))),
        (((0 : PUnit.{1}), (1 : ℤ)), (-1 : ℤ))) :=
  rfl

/-- The basis monoid of `Δ¹` in degree 1 contains the edge `e₀₁` but not its negative.
Catalogue: ht-def-the-n-th-antioriental. -/
theorem oriental_one_submonoid_one :
    edge01 ∈ (oriental 1).submonoid 1 ∧ -edge01 ∉ (oriental 1).submonoid 1 :=
  ⟨show (0 : PUnit.{1} × PUnit.{1}) ∈ (oriental 0).submonoid 1 ∧
      ((0 : PUnit.{1}) ∈ (⊥ : AddSubmonoid PUnit.{1}) ∧ (0 : ℤ) ≤ 1) from
      ⟨zero_mem _, zero_mem _, zero_le_one⟩,
    fun h => absurd (show (0 : PUnit.{1} × PUnit.{1}) ∈ (oriental 0).submonoid 1 ∧
      ((0 : PUnit.{1}) ∈ (⊥ : AddSubmonoid PUnit.{1}) ∧ (0 : ℤ) ≤ -1) from h).2.2 (by decide)⟩

/-- Street's orientation of `Δ²`: the boundary of the 2-cell is `01 + 12 - 02`, so it runs from
the edge `02` to the composite `01 · 12`.
Catalogue: ht-def-oriental. -/
theorem oriental_two_d_two :
    ((oriental 2).complex.d 2 1).hom cell012 =
      ((((0 : PUnit.{1}), (0 : PUnit.{1})), ((0 : PUnit.{1}), (1 : ℤ))),
        (((0 : PUnit.{1}), (-1 : ℤ)), (1 : ℤ))) :=
  rfl

/-- The degenerate case `Δ⁰ = ∅ ⋆ D⁰`: one vertex, with augmentation 1, in `B_0`, whose negative
is not in `B_0`; nothing in positive degrees.
Catalogue: ht-def-oriental. -/
theorem oriental_zero :
    (oriental 0).augmentation.hom ((0 : PUnit.{1}), (1 : ℤ)) = 1 ∧
      ((0 : PUnit.{1}), (1 : ℤ)) ∈ (oriental 0).submonoid 0 ∧
      ((0 : PUnit.{1}), (-1 : ℤ)) ∉ (oriental 0).submonoid 0 ∧
      ∀ n, ∀ x y : (oriental 0).complex.X (n + 1), x = y :=
  ⟨rfl, show (0 : PUnit.{1}) ∈ (⊥ : AddSubmonoid PUnit.{1}) ∧ (0 : ℤ) ≤ 1 from
      ⟨zero_mem _, zero_le_one⟩,
    fun h => absurd (show (0 : PUnit.{1}) ∈ (⊥ : AddSubmonoid PUnit.{1}) ∧ (0 : ℤ) ≤ -1 from h).2
      (by decide),
    fun _ x y => Prod.ext (Subsingleton.elim (α := PUnit.{1}) _ _)
      (Subsingleton.elim (α := PUnit.{1}) _ _)⟩

end AugmentedDirectedComplex.Sanity
