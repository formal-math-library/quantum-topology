import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.CellData

/-!
# The conditions on a diagram of strings in its first two directions

What is asked of a diagram of categories of strings, besides the conditions on its columns, for
the classified spaces to be Segal in the first direction and over finite pointed sets: up to
isomorphism, strings of length `0` and `1` over one point on `[a + 1]` are those on `[a]` and on
`[1]` with one middle, equivalences and isomorphisms of the ends of an edge lift, and on `m`
points strings are families of those on one point. Over no point there is a single diagram.

See more: Lurie, On the classification of topological field theories, arXiv:0905.0465, Definition
2.1.37; Barwick, Schommer-Pries, On the unicity of the theory of higher categories, arXiv:1112.0040,
Definition 14.1; Bergner, Rezk, Comparison of models for (∞,n)-categories, I, arXiv:1204.2013,
Definition 3.1 (after Segal, 1974); Rezk, A model for the homotopy theory of homotopy theory,
Section 4.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram)

/-- Restriction to a point of a family. -/
abbrev restrPoint {m : ℕ} (i : Fin m) (a b : ℕ) : P.cat m a b ⥤ P.cat 1 a b :=
  P.restrGamma (SegalGamma.proj m i) a b

/-- Restriction to the first `a` edges in the first direction. -/
abbrev restrFront (m a b : ℕ) : P.cat m (a + 1) b ⥤ P.cat m a b :=
  P.restrA m (SimplicialSpace.frontIncl a 1) b

/-- Restriction to the last edge in the first direction. -/
abbrev restrBack (m a b : ℕ) : P.cat m (a + 1) b ⥤ P.cat m 1 b :=
  P.restrA m (SimplicialSpace.backIncl a 1) b

/-- The last vertex in the first direction. -/
abbrev restrLast (m a b : ℕ) : P.cat m a b ⥤ P.cat m 0 b :=
  P.restrA m (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) b

/-- The first vertex of an edge in the first direction. -/
abbrev restrFirst (m b : ℕ) : P.cat m 1 b ⥤ P.cat m 0 b :=
  P.restrA m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) b

/-- Two strings of length `1` have isomorphic ends. -/
def SameEnds {m a : ℕ} (f g : P.cat m a 1) : Prop :=
  ∀ i : Fin 2, Nonempty ((P.restrB m a (SimplexCategory.δ i)).obj f ≅
    (P.restrB m a (SimplexCategory.δ i)).obj g)

/-- The hypotheses on a diagram of strings in the first simplicial direction and over finite
pointed sets. -/
structure IsSegalDiagram : Prop where
  /-- Over no point there is at most one diagram up to isomorphism. -/
  nonempty_iso_zero : ∀ {a : ℕ} (x y : P.cat 0 a 0), Nonempty (x ≅ y)
  /-- Isomorphisms of the vertices of an edge lift. -/
  exists_lift : ∀ {b : ℕ} (x : P.cat 1 1 b) (w : Fin 2 → P.cat 1 0 b)
    (e : ∀ i : Fin 2, (P.restrA 1 (SimplexCategory.δ i) b).obj x ≅ w i),
    ∃ (x' : P.cat 1 1 b) (u : x ≅ x'), ∀ i : Fin 2,
      (P.restrA 1 (SimplexCategory.δ i) b).obj x' = w i ∧
        HEq ((P.restrA 1 (SimplexCategory.δ i) b).map u.hom) (e i).hom
  /-- Isomorphisms of the ends of a string of length `1` on an edge with the same vertices lift to
  one which fixes its vertices. -/
  exists_lift_vertices : ∀ (x : P.cat 1 1 1) (z : Fin 2 → P.cat 1 1 0),
    (∀ i j : Fin 2, (P.restrA 1 (SimplexCategory.δ j) 0).obj (z i) =
      (P.restrB 1 0 (SimplexCategory.δ i)).obj ((P.restrA 1 (SimplexCategory.δ j) 1).obj x)) →
    (∀ i, Nonempty ((P.restrB 1 1 (SimplexCategory.δ i)).obj x ≅ z i)) →
    ∃ (x' : P.cat 1 1 1) (u : x ≅ x'),
      (∀ i, (P.restrB 1 1 (SimplexCategory.δ i)).obj x' = z i) ∧
        ∀ j, (P.restrA 1 (SimplexCategory.δ j) 1).obj x' =
            (P.restrA 1 (SimplexCategory.δ j) 1).obj x ∧
          HEq ((P.restrA 1 (SimplexCategory.δ j) 1).map u.hom)
            (𝟙 ((P.restrA 1 (SimplexCategory.δ j) 1).obj x))
  /-- Equivalences starting at the vertices of an edge lift to an equivalence starting at it. -/
  exists_lift_invertible : ∀ (x : P.cat 1 1 0) (e : Fin 2 → P.cat 1 0 1),
    (∀ i, Nonempty ((P.restrB 1 0 (SimplexCategory.δ 1)).obj (e i) ≅
      (P.restrA 1 (SimplexCategory.δ i) 0).obj x)) →
    ∃ f : P.cat 1 1 1, IsInvertibleString (P.column (SegalGamma.mk 1) (op ⦋1⦌)) f ∧
      Nonempty ((P.restrB 1 1 (SimplexCategory.δ 1)).obj f ≅ x) ∧
      ∀ i, Nonempty ((P.restrA 1 (SimplexCategory.δ i) 1).obj f ≅ e i)
  /-- A diagram and an edge starting where it ends glue. -/
  exists_glue : ∀ {a : ℕ} (x : P.cat 1 a 0) (y : P.cat 1 1 0),
    Nonempty ((P.restrLast 1 a 0).obj x ≅ (P.restrFirst 1 0).obj y) →
      ∃ z, Nonempty ((P.restrFront 1 a 0).obj z ≅ x) ∧ Nonempty ((P.restrBack 1 a 0).obj z ≅ y)
  /-- A morphism of strings of length `1` is known by its front and its last edge. -/
  glue_hom_ext : ∀ {a : ℕ} {f g : P.cat 1 (a + 1) 1} (u v : f ⟶ g),
    (P.restrFront 1 a 1).map u = (P.restrFront 1 a 1).map v →
      (P.restrBack 1 a 1).map u = (P.restrBack 1 a 1).map v → u = v
  /-- Morphisms of the front and of the last edge with one middle combine. -/
  exists_glue_hom : ∀ {a : ℕ} {f g : P.cat 1 (a + 1) 1}, P.SameEnds f g →
    ∀ (u : (P.restrFront 1 a 1).obj f ⟶ (P.restrFront 1 a 1).obj g)
      (v : (P.restrBack 1 a 1).obj f ⟶ (P.restrBack 1 a 1).obj g),
      HEq ((P.restrLast 1 a 1).map u) ((P.restrFirst 1 1).map v) →
        ∃ w : f ⟶ g, (P.restrFront 1 a 1).map w = u ∧ (P.restrBack 1 a 1).map w = v
  /-- Strings of length `1` of the front and of the last edge with one middle combine between any
  ends with the ends as restrictions. -/
  exists_glue_edge : ∀ {a : ℕ} (z : Fin 2 → P.cat 1 (a + 1) 0) (s : P.cat 1 a 1)
    (t : P.cat 1 1 1), (P.restrLast 1 a 1).obj s = (P.restrFirst 1 1).obj t →
    (∀ i : Fin 2,
      Nonempty ((P.restrB 1 a (SimplexCategory.δ i)).obj s ≅ (P.restrFront 1 a 0).obj (z i)) ∧
      Nonempty ((P.restrB 1 1 (SimplexCategory.δ i)).obj t ≅ (P.restrBack 1 a 0).obj (z i))) →
    ∃ (f : P.cat 1 (a + 1) 1) (u : (P.restrFront 1 a 1).obj f ≅ s)
      (v : (P.restrBack 1 a 1).obj f ≅ t),
      (∀ i : Fin 2, Nonempty ((P.restrB 1 (a + 1) (SimplexCategory.δ i)).obj f ≅ z i)) ∧
        HEq ((P.restrLast 1 a 1).map u.hom) ((P.restrFirst 1 1).map v.hom)
  /-- Every family of diagrams on one point comes from one on all of them. -/
  exists_tuple : ∀ {m a : ℕ} (x : Fin m → P.cat 1 a 0),
    ∃ z : P.cat m a 0, ∀ i, Nonempty ((P.restrPoint i a 0).obj z ≅ x i)
  /-- Morphisms of strings of length `1` on all points are families of those on each. -/
  tuple_hom_bijective : ∀ {m a : ℕ} {f g : P.cat m a 1}, P.SameEnds f g →
    Function.Bijective fun (u : f ⟶ g) (i : Fin m) ↦ (P.restrPoint i a 1).map u
  /-- Families of strings of length `1` come from strings on all points between any ends with the
  ends as restrictions. -/
  exists_tuple_edge : ∀ {m a : ℕ} (z : Fin 2 → P.cat m a 0)
    (s : Fin m → P.cat 1 a 1),
    (∀ i j,
      Nonempty ((P.restrB 1 a (SimplexCategory.δ j)).obj (s i) ≅ (P.restrPoint i a 0).obj (z j))) →
    ∃ f : P.cat m a 1,
      (∀ j : Fin 2, Nonempty ((P.restrB m a (SimplexCategory.δ j)).obj f ≅ z j)) ∧
      ∀ i, Nonempty ((P.restrPoint i a 1).obj f ≅ s i)

end TensorMoritaDiagram

end Canon
