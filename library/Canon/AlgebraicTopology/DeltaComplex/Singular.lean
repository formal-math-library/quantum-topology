import Canon.AlgebraicTopology.DeltaComplex.Basic
import Canon.Topology.CWComplex.Classical.Skeleton
import Mathlib.Topology.CWComplex.Classical.Finite

universe u v

open Set Topology CategoryTheory

namespace Topology

/-- An *sΔ-complex structure* (singular Δ-complex) on `X`. As for a Δ-complex structure, there
are characteristic maps `σ_α : Δⁿ → X` that are injective on the open simplex, the open simplices
partition `X`, and `X` carries the weak topology. However, the restriction of `σ_α` to the `i`-th
face of `Δⁿ⁺¹` need only be a composite `σ_β ∘ q : Δⁿ → Δᵏ → X`, with `q` a linear surjection
taking vertices to vertices in order (`k ≤ n`). Faces may thus collapse to lower-dimensional
simplices, as in `Sⁿ` with one `0`-cell and one `n`-cell.

Original citation: Hatcher, Algebraic Topology, p. 535.
See more: Frigerio and Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307.
Catalogue: ht-def-singular-complex-s-complex. -/
structure SDeltaComplexStructure (X : Type u) [TopologicalSpace X] where
  /-- The set of `n`-simplices. -/
  simplex : ℕ → Type u
  /-- The characteristic map `σ_α : Δⁿ → X` of an `n`-simplex `α`. -/
  charMap : ∀ n, simplex n → C(stdSimplex ℝ (Fin (n + 1)), X)
  injOn_charMap : ∀ n (α : simplex n), InjOn (charMap n α) {t | ∀ i, 0 < t i}
  existsUnique_mem : ∀ x : X,
    ∃! p : Σ n, simplex n, x ∈ charMap p.1 p.2 '' {t | ∀ i, 0 < t i}
  face_eq : ∀ n (α : simplex (n + 1)) (i : Fin (n + 2)),
    ∃ (k : ℕ) (β : simplex k) (q : Fin (n + 1) → Fin (k + 1)), Monotone q ∧
      Function.Surjective q ∧
      ∀ t, charMap (n + 1) α (stdSimplex.map (Fin.succAbove i) t) = charMap k β (stdSimplex.map q t)
  isOpen_iff : ∀ A : Set X, IsOpen A ↔ ∀ n (α : simplex n), IsOpen (charMap n α ⁻¹' A)

/-- A Δ-complex structure is an sΔ-complex structure with the same simplices and characteristic
maps: each face is `σ_β ∘ q` with `q` the identity.

Original citation: Hatcher, Algebraic Topology, p. 535.
See more: Frigerio and Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307.
Catalogue: ht-def-singular-complex-s-complex. -/
def DeltaComplexStructure.toSDeltaComplexStructure {X : Type u} [TopologicalSpace X]
    (K : DeltaComplexStructure X) : SDeltaComplexStructure X where
  simplex := K.simplex
  charMap := K.charMap
  injOn_charMap := K.injOn_charMap
  existsUnique_mem := K.existsUnique_mem
  face_eq n α i :=
    let ⟨β, h⟩ := K.face_eq n α i
    ⟨n, β, id, monotone_id, Function.surjective_id, fun t ↦ by rw [h, stdSimplex.map_id_apply]⟩
  isOpen_iff := K.isOpen_iff

/-- A *simplicial map* `f : A → Y` of sΔ-complexes (in particular of Δ-complexes, through
`toSDeltaComplexStructure`, with `A` for instance a subcomplex of a Δ-complex `X`): a map sending
each `n`-simplex `α` of `A` onto some `k`-simplex `β` of `Y` so that `f ∘ σ_α = σ_β ∘ q` as maps
`Δⁿ → Y`, where `q : Δⁿ → Δᵏ` is a linear surjection taking vertices to vertices in order. The
dimension may drop (`k ≤ n`).

Original citation: Hatcher, Algebraic Topology, p. 535.
See more: Frigerio and Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307.
Catalogue: ht-def-simplicial-map-between-complexes-allowing-dimension-reducing. -/
def SDeltaComplexStructure.IsSimplicialMap {A : Type u} {Y : Type v} [TopologicalSpace A]
    [TopologicalSpace Y] (K : SDeltaComplexStructure A) (L : SDeltaComplexStructure Y)
    (f : C(A, Y)) : Prop :=
  ∀ n (α : K.simplex n), ∃ (k : ℕ) (β : L.simplex k) (q : Fin (n + 1) → Fin (k + 1)),
    Monotone q ∧ Function.Surjective q ∧
      ∀ t, f (K.charMap n α t) = L.charMap k β (stdSimplex.map q t)

/-- A *Δ map* of Δ-complexes: a map `f : X → Y` that takes distinguished characteristic maps to
distinguished characteristic maps. That is, `f ∘ σ_α = σ_β` for each `n`-simplex `α` of `X` and
some `n`-simplex `β` of `Y`. The map `S(X) → S(Y)` of singular complexes induced by a map of
spaces is a Δ map.

Original citation: Hatcher, Algebraic Topology, §2.3.
See more: Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221, §2.4,
'Delta maps' (after Def. 2.10).
Catalogue: ht-def-map-category-of-complexes. -/
def DeltaComplexStructure.IsDeltaMap {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (K : DeltaComplexStructure X) (L : DeltaComplexStructure Y)
    (f : C(X, Y)) : Prop :=
  ∀ n (α : K.simplex n), ∃ β : L.simplex n, ∀ t, f (K.charMap n α t) = L.charMap n β t

/-- A space `X` is *of finite type* if it is approximated by a CW complex of finite type, one
with finitely many `n`-cells for each `n` (Mathlib's `CWComplex.FiniteType`). That is, there is a
CW complex `Z` of finite type and a weak homotopy equivalence `Z → X` (a CW approximation). A CW
complex of finite type is of finite type.

Original citation: May, Ponto, More Concise Algebraic Topology, §4.5.
See more: Miller, Lectures on Algebraic Topology, Definition 14.7.
Catalogue: ht-def-space-of-finite-type. -/
def IsOfFiniteType (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (Z : Type u) (_ : TopologicalSpace Z) (_ : CWSpace Z), CWComplex.FiniteType (univ : Set Z) ∧
    ∃ f : C(Z, X), f.IsCWApproximation

end Topology

/-- The *category of Δ-complexes*: an object is a space with a Δ-complex structure, and the
morphisms are Δ maps (`DeltaComplexStructure.IsDeltaMap`).

Original citation: Hatcher, Algebraic Topology, §2.3.
See more: Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221, §2.4,
'Delta maps' (after Def. 2.10).
Catalogue: ht-def-map-category-of-complexes. -/
structure DeltaComplexCat : Type (u + 1) where
  /-- The underlying space. -/
  carrier : Type u
  /-- The topology of the underlying space. -/
  [str : TopologicalSpace carrier]
  /-- The Δ-complex structure. -/
  complex : DeltaComplexStructure carrier

attribute [instance] DeltaComplexCat.str

namespace DeltaComplexCat

/-- The category of Δ-complexes and Δ maps: the identity is a Δ map and composites of Δ maps
are Δ maps.

Original citation: Hatcher, Algebraic Topology, §2.3.
See more: Friedman, An elementary illustrated introduction to simplicial sets, arXiv:0809.4221, §2.4,
'Delta maps' (after Def. 2.10).
Catalogue: ht-def-map-category-of-complexes. -/
instance : Category DeltaComplexCat.{u} where
  Hom X Y := {f : C(X.carrier, Y.carrier) // X.complex.IsDeltaMap Y.complex f}
  id X := ⟨ContinuousMap.id X.carrier, fun n α ↦ ⟨α, fun _ ↦ rfl⟩⟩
  comp f g := ⟨g.1.comp f.1, fun n α ↦
    let ⟨β, hβ⟩ := f.2 n α
    let ⟨γ, hγ⟩ := g.2 n β
    ⟨γ, fun t ↦ by rw [ContinuousMap.comp_apply, hβ, hγ]⟩⟩
  id_comp _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  comp_id _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)
  assoc _ _ _ := Subtype.ext (ContinuousMap.ext fun _ ↦ rfl)

end DeltaComplexCat
