import Mathlib.CategoryTheory.Triangulated.Triangulated

namespace CategoryTheory

open Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C]

namespace Pretriangulated

/-- An object `Z` is *a cone* of a morphism `f : X ⟶ Y` in a pretriangulated category if `Z` is
the third vertex of some distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` whose first map is `f`. Such
a `Z` exists by TR1 and is unique up to (in general non-unique) isomorphism; no choice is made,
so this is a predicate on objects rather than a function of `f`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, §1.1, p. 18, unnumbered (following 1.1.1).
Catalogue: rt-def-mapping-cone. -/
def IsCone {X Y : C} (f : X ⟶ Y) (Z : C) : Prop :=
  ∃ (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C

end Pretriangulated

namespace Triangulated

namespace Octahedron

variable {X₁ X₂ X₃ Z₁₂ Z₂₃ Z₁₃ : C}
  {u₁₂ : X₁ ⟶ X₂} {u₂₃ : X₂ ⟶ X₃} {u₁₃ : X₁ ⟶ X₃} {comm : u₁₂ ≫ u₂₃ = u₁₃}
  {v₁₂ : X₂ ⟶ Z₁₂} {w₁₂ : Z₁₂ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₂ : Triangle.mk u₁₂ v₁₂ w₁₂ ∈ distTriang C}
  {v₂₃ : X₃ ⟶ Z₂₃} {w₂₃ : Z₂₃ ⟶ X₂⟦(1 : ℤ)⟧} {h₂₃ : Triangle.mk u₂₃ v₂₃ w₂₃ ∈ distTriang C}
  {v₁₃ : X₃ ⟶ Z₁₃} {w₁₃ : Z₁₃ ⟶ X₁⟦(1 : ℤ)⟧} {h₁₃ : Triangle.mk u₁₃ v₁₃ w₁₃ ∈ distTriang C}

/-- The third morphism of distinguished triangles of the hexagonal presentation of an octahedron:
with BBD's names `X = X₁`, `Y = X₂`, `Z = X₃`, `Z' = Z₁₂`, `X' = Z₂₃`, `Y' = Z₁₃`, it is the
morphism `(Y, Z, X') ⟶ (Z', Y', X')` with components `Y ⟶ Z'`, `Z ⟶ Y'` and the identity of
`X'`. Together with `triangleMorphism₁ : (X,Y,Z') ⟶ (X,Z,Y')` and
`triangleMorphism₂ : (X,Z,Y') ⟶ (Y,Z,X')` it forms the chain of the hexagon (1.1.7.1).
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, (1.1.7.1).
Catalogue: rt-not-hexagonal-rewriting-octahedron-diagram. -/
@[simps]
def triangleMorphism₃ (h : Octahedron comm h₁₂ h₂₃ h₁₃) :
    Triangle.mk u₂₃ v₂₃ w₂₃ ⟶ h.triangle where
  hom₁ := v₁₂
  hom₂ := v₁₃
  hom₃ := 𝟙 Z₂₃
  comm₁ := h.comm₁.symm
  comm₂ := (Category.comp_id _).trans h.comm₃.symm
  comm₃ := (Category.id_comp _).symm

end Octahedron

namespace IntervalDiagram

/-- The integer intervals `[a,b[` with `0 < #[a,b[ < N`, recorded as pairs `(a, b)` with
`a < b < a + N`. The order `[a,b[ ≤ [c,d[` iff `a ≤ c` and `b ≤ d` is the product order on
`ℤ × ℤ`, applied to the underlying pairs.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.1.14 (Remarque).
Catalogue: rt-def-n-term-generalization-triangle-octahedron-diagrams. -/
abbrev Index (N : ℕ) : Type := {p : ℤ × ℤ // p.1 < p.2 ∧ p.2 < p.1 + N}

/-- The interval `[a,b[* = [b, a + N[`, the index of the shift `K([a,b[)[1]`.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.1.14 (Remarque).
Catalogue: rt-def-n-term-generalization-triangle-octahedron-diagrams. -/
def Index.star {N : ℕ} (I : Index N) : Index N :=
  ⟨(I.1.2, I.1.1 + N), I.2.2, by have := I.2.1; omega⟩

end IntervalDiagram

open IntervalDiagram in
variable (C) in
/-- An *N-term diagram* in a pretriangulated category (BBD 1.1.14), generalising distinguished
triangles (`N = 3`) and octahedra (`N = 4`). It consists of
(a) an object `K(I)` for every integer interval `I = [a,b[` with `0 < b - a < N`;
(b) for `I ≤ J` (i.e. `a ≤ c` and `b ≤ d` for `J = [c,d[`) a map `φ_{JI} : K(I) ⟶ K(J)`, with
  `φ_{II} = 𝟙`, `φ_{KJ} ∘ φ_{JI} = φ_{KI}`, and `φ_{JI} = 0` when `b ≤ c`;
(c) isomorphisms `K([b, a+N[) ≅ K([a,b[)[1]` intertwining `φ_{J*I*}` with `φ_{JI}[1]`;
(d) for `a < b < c < a + N`, the triangle
  `K([a,b[) ⟶ K([a,c[) ⟶ K([b,c[) ⟶ K([b,a+N[) ≅ K([a,b[)[1]` of `φ`-maps is distinguished.
For `N ≤ 1` there are no intervals and the diagram is empty; `N ≥ 2` is the source's range.
See more: Beilinson–Bernstein–Deligne, *Faisceaux pervers*, 1.1.14 (Remarque).
Catalogue: rt-def-n-term-generalization-triangle-octahedron-diagrams. -/
structure IntervalDiagram (N : ℕ) where
  /-- The object `K(I)`. -/
  obj : Index N → C
  /-- The map `φ_{JI} : K(I) ⟶ K(J)` for `I ≤ J`. -/
  map : ∀ I J : Index N, I.1 ≤ J.1 → (obj I ⟶ obj J)
  map_id : ∀ I : Index N, map I I le_rfl = 𝟙 (obj I)
  map_comp : ∀ (I J K : Index N) (hIJ : I.1 ≤ J.1) (hJK : J.1 ≤ K.1),
    map I J hIJ ≫ map J K hJK = map I K (hIJ.trans hJK)
  map_eq_zero : ∀ (I J : Index N) (hIJ : I.1 ≤ J.1), I.1.2 ≤ J.1.1 → map I J hIJ = 0
  /-- The isomorphism `K(I*) ≅ K(I)[1]`. -/
  shiftIso : ∀ I : Index N, obj I.star ≅ (obj I)⟦(1 : ℤ)⟧
  shiftIso_comm : ∀ (I J : Index N) (hIJ : I.1 ≤ J.1),
    map I.star J.star ⟨hIJ.2, Int.add_le_add_right hIJ.1 _⟩ ≫ (shiftIso J).hom =
      (shiftIso I).hom ≫ (map I J hIJ)⟦(1 : ℤ)⟧'
  distinguished : ∀ (a b c : ℤ) (hab : a < b) (hbc : b < c) (hca : c < a + N),
    Triangle.mk (map ⟨(a, b), hab, by omega⟩ ⟨(a, c), by omega, hca⟩ ⟨le_rfl, hbc.le⟩)
      (map ⟨(a, c), by omega, hca⟩ ⟨(b, c), hbc, by omega⟩ ⟨hab.le, le_rfl⟩)
      (map ⟨(b, c), hbc, by omega⟩ (Index.star ⟨(a, b), hab, by omega⟩) ⟨le_rfl, hca.le⟩ ≫
        (shiftIso ⟨(a, b), hab, by omega⟩).hom) ∈ distTriang C

end Triangulated

end CategoryTheory
