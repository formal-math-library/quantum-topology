/-
Filtered spaces that look like books.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone

/-!
# Books

A book is a Euclidean space with its standard filtration, with a hyperplane, or with finitely many
half spaces that meet in their common boundary of codimension two; in the last case there may be no
half space at all.  The strata of codimension at most two of decorated manifolds have books as
neighbourhoods, and products of books with the half line at the ends.

## Main definitions

* `CutOpen.IsBook G`: the filtration `G` of Euclidean space is a book.
* `CutOpen.IsBookAt n E F x`: near `x` the space with the filtration `F` and the ends `E` is a book,
  or the product of a book with the half line.
-/

open Set Topology OrientedStratified OrientedStratified.Stratification

noncomputable section

namespace CutOpen

/-- The books: a point, products of books with a line, the line with its origin, and the plane with
finitely many rays from its origin. -/
inductive IsBook : {n : ℕ} → (ℕ → Set (Euc n)) → Prop
  | point : IsBook (n := 0) fun _ => univ
  | line {n : ℕ} {G : ℕ → Set (Euc n)} (h : IsBook G) :
      IsBook fun i => eucProdHomeomorph n ⁻¹' prodSkeleton G univ i
  | wall : IsBook (n := 1) (coneSkeleton fun _ => univ)
  | pages {P : Set (UnitSphere 1)} (hP : P.Finite) :
      IsBook (n := 2) (coneSkeleton fun i => {p | i = 0 → p ∈ P})

/-- Near `x` the space with the steps `F` and the ends `E` is a book of dimension `n`, or at its
ends the product of a book with the half line. -/
inductive IsBookAt {X : Type*} [TopologicalSpace X] (E : Set X) (F : ℕ → Set X) : ℕ → X → Prop
  | inner {n : ℕ} {G : ℕ → Set (Euc n)} (hG : IsBook G) {f : Euc n → X} (hf : IsOpenEmbedding f)
      (hE : ∀ y, f y ∉ E) (hF : ∀ i y, f y ∈ F i ↔ y ∈ G i) : IsBookAt E F n (f 0)
  | outer {n : ℕ} {G : ℕ → Set (Euc n)} (hG : IsBook G) {f : Euc n × (Ici 0 : Set ℝ) → X}
      (hf : IsOpenEmbedding f) (hE : ∀ p, f p ∈ E ↔ p.2.1 = 0)
      (hF : ∀ i p, f p ∈ F i ↔ p ∈ prodSkeleton G (Ici 0) i) :
      IsBookAt E F (n + 1) (f (0, ⟨0, self_mem_Ici⟩))

end CutOpen
