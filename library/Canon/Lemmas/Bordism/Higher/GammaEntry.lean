import Canon.Bordism.Higher.Gamma
import Canon.Lemmas.Bordism.Higher.EmptyComponent
import Canon.Lemmas.Tangle.Higher.PointBoundary

/-!
# The entries of a tuple of disjoint bordisms

At every level, the entry `β` of an `m`-tuple of disjoint bordisms is a map of simplicial sets
from the space of `m`-tuples to the space of bordisms, and a bordism is a `1`-tuple. For
bordisms of dimension zero this carries the path components of the empty bordisms over to
tuples: the `1`-tuple of an empty bordism and the `1`-tuple of a bordism with a point lie in
different path components. When the number of directions exceeds the dimension of the bordisms,
the entries of a tuple are empty at the level of objects, as Calaque and Scheimbauer remark: a
manifold of dimension `n` with a point has no submersion onto `ℝ^d` for `n < d`.

## Main definitions

* `HigherBord.PBordGamma.entry β K`: the entry `β`, from the level `K` of the space of
  `m`-tuples of disjoint bordisms to the level `K` of the space of bordisms.
* `HigherBord.PBordGamma.single K`: a bordism as a `1`-tuple.

## Main results

* `HigherBord.PBordGamma.mk_single_ne_mk_single`: in dimension zero, the `1`-tuples of an empty
  bordism and of a bordism with a point lie in different path components.
* `HigherBord.PBordGamma.total_eq_empty_of_lt`: the entries of a tuple of disjoint bordisms of
  dimension `n` are empty at every level with a single interval in a direction `i` that has
  more than `n` box directions from `i` on.
-/

open CategoryTheory Opposite Simplicial

namespace HigherBord

namespace PBordGamma

variable {n d m : ℕ}

/-- The entry `β` of a tuple of disjoint bordisms, with the intervals of the tuple: a map from
the level `K` of the space of `m`-tuples to the level `K` of the space of bordisms. -/
def entry (β : Fin m) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ((PBordGamma n d).obj m).obj K ⟶ (PBord n d).obj K where
  app L := TypeCat.ofHom fun p => ⟨(p.1.1, p.1.2 β), by
    obtain ⟨⟨r, h⟩, -⟩ := p.2
    obtain ⟨σ, hI, hM⟩ := h β
    exact ⟨r, σ, hI, hM⟩⟩
  naturality L L' f := by
    ext p : 3
    rfl

/-- The total space of the entry `β` of a tuple. -/
theorem total_entry (β : Fin m) (K : (Fin d → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ}
    (p : (((PBordGamma n d).obj m).obj K).obj L) :
    PBord.total ((entry β K).app L p) = PBordGamma.total p β :=
  rfl

/-- A bordism as a `1`-tuple: a map from the level `K` of the space of bordisms to the level `K`
of the space of `1`-tuples. -/
def single (K : (Fin d → SimplexCategory)ᵒᵖ) :
    (PBord n d).obj K ⟶ ((PBordGamma n d).obj (1 : ℕ)).obj K where
  app L := TypeCat.ofHom fun q => ⟨(q.1.1, fun _ => q.1.2), by
    obtain ⟨r, σ, hI, hM⟩ := q.2
    exact ⟨⟨r, fun _ => ⟨σ, hI, hM⟩⟩, fun β β' h => absurd (Subsingleton.elim β β') h⟩⟩
  naturality L L' f := by
    ext q : 3
    rfl

/-- The only entry of the `1`-tuple of a bordism is that bordism. -/
theorem single_entry (K : (Fin d → SimplexCategory)ᵒᵖ) :
    single (n := n) K ≫ entry 0 K = 𝟙 _ :=
  rfl

/-- In every level of the space of `1`-tuples of bordisms of dimension zero, the `1`-tuple of an
empty bordism and the `1`-tuple of a bordism with a point lie in different path components. -/
theorem mk_single_ne_mk_single {K : (Fin d → SimplexCategory)ᵒᵖ}
    {x y : ((PBord 0 d).obj K) _⦋0⦌} (hx : PBord.total x = ∅) (hy : (PBord.total y).Nonempty) :
    SSet.π₀.mk ((single K).app (op ⦋0⦌) x) ≠ SSet.π₀.mk ((single K).app (op ⦋0⦌) y) := fun h =>
  PBord.mk_ne_mk_of_total_eq_empty hx hy (congrArg (SSet.mapπ₀ (entry 0 K)) h)

/-- The entries of a tuple of disjoint `n`-dimensional bordisms are empty at every level with a
single interval in a direction `i` that has more than `n` box directions from `i` on; for
`n < d` and `i` the first direction this holds at the level of objects. -/
theorem total_eq_empty_of_lt {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (i : Fin d) (hi : n + (i : ℕ) < d) (hK : (K.unop i).len = 0)
    (p : (((PBordGamma n d).obj m).obj K).obj L) (β : Fin m) : PBordGamma.total p β = ∅ := by
  obtain ⟨⟨r, hσ⟩, -⟩ := p.2
  obtain ⟨σ, -, hM⟩ := hσ β
  change p.1.2 β = ∅
  rw [← hM, σ.M_eq_empty i hi hK, Set.image_empty]

end PBordGamma

end HigherBord
