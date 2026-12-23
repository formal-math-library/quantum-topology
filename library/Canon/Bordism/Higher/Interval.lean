import Canon.Bordism.Higher.IntSimplex
import Canon.Lemmas.Bordism.ExtendedSimplex
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# The simplicial space of closed intervals

The simplicial space `Int` of Calaque and Scheimbauer records where a bordism may be cut. Its
level `k` is the space of ordered `(k+1)`-tuples of closed intervals `I_0 ≤ ⋯ ≤ I_k` in the
real line, and the space structure is given by smooth families of such tuples over extended
simplices.

## Main definitions

* `HigherBord.IntSimplex.spatial f`, `HigherBord.IntSimplex.reindex g`: restriction of the
  parameter along a map of extended simplices, and selection of the intervals with indices
  in the image of `g`.
* `HigherBord.Int`: the simplicial space of closed intervals.
* `HigherBord.IntN n`: its `n`-fold product, an `n`-uple simplicial space.
-/

open CategoryTheory Opposite

namespace HigherBord

namespace IntSimplex

variable {k k' l m : ℕ}

/-- Restriction of a family of intervals along the map of extended simplices induced by a map
`f` of vertex sets. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (I : IntSimplex k l) : IntSimplex k m where
  a j s := I.a j (ExtSimplex.map f s)
  b j s := I.b j (ExtSimplex.map f s)
  smooth_a j := (I.smooth_a j).comp_map f
  smooth_b j := (I.smooth_b j).comp_map f
  lt j s := I.lt j (ExtSimplex.map f s)
  a_mono i j h s := I.a_mono i j h (ExtSimplex.map f s)
  b_mono i j h s := I.b_mono i j h (ExtSimplex.map f s)

/-- The family of the intervals `I_{g 0} ≤ ⋯ ≤ I_{g k'}` selected by a monotone map `g`. -/
def reindex (g : Fin (k' + 1) →o Fin (k + 1)) (I : IntSimplex k l) : IntSimplex k' l where
  a j s := I.a (g j) s
  b j s := I.b (g j) s
  smooth_a j := I.smooth_a (g j)
  smooth_b j := I.smooth_b (g j)
  lt j s := I.lt (g j) s
  a_mono i j h s := I.a_mono (g i) (g j) (g.monotone h) s
  b_mono i j h s := I.b_mono (g i) (g j) (g.monotone h) s

/-- Restriction along the identity map of vertex sets does nothing. -/
theorem spatial_id (I : IntSimplex k l) : I.spatial id = I :=
  IntSimplex.ext
    (funext fun j => funext fun s => congrArg (I.a j) (ExtSimplex.map_id s))
    (funext fun j => funext fun s => congrArg (I.b j) (ExtSimplex.map_id s))

/-- Restriction along a composite is the composite of the restrictions. -/
theorem spatial_comp {n : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (g : Fin (l + 1) → Fin (n + 1))
    (I : IntSimplex k n) : I.spatial (g ∘ f) = (I.spatial g).spatial f :=
  IntSimplex.ext
    (funext fun j => funext fun s => congrArg (I.a j) (ExtSimplex.map_comp f g s))
    (funext fun j => funext fun s => congrArg (I.b j) (ExtSimplex.map_comp f g s))

end IntSimplex

/-- The simplicial space `Int` of closed intervals, which the source writes `Int^c`. Its level `k`
is the simplicial set whose `l`-simplices are the smooth families over `|Δ^l|_e` of ordered tuples
of closed intervals `I_0 ≤ ⋯ ≤ I_k`, with `I_j = [a_j, b_j]`; a map of `Δ` acts on the parameter by
precomposition with the induced map of extended simplices. A map `g : [k'] → [k]` of `Δ` acts
on the levels by sending `I_0 ≤ ⋯ ≤ I_k` to `I_{g 0} ≤ ⋯ ≤ I_{g k'}`, so that degeneracies
repeat an interval and faces delete one.

The level `0` is a Kan complex. The levels `k ≥ 1` are weakly contractible but not Kan complexes,
against Lemma 4.5 of the source (p. 31): smooth functions with `a_0 ≤ a_1` on the faces of a horn
need not extend to smooth functions with `a_0 ≤ a_1` on the simplex. So `Int` is a complete Segal
space, as Proposition 4.7 (p. 32) has it, only after its levels are replaced by weakly equivalent
Kan complexes, for example by the continuous families of ordered tuples, which contain the smooth
ones.

See more: calaque-scheimbauer-infinity-n-cobordisms p.31
See more: calaque-scheimbauer-infinity-n-cobordisms p.32
Convention: spaces are simplicial sets up to weak equivalence: with the printed simplices, smooth and ordered at every parameter, the levels k ≥ 1 are weakly contractible but no Kan complexes (against Lemma 4.5); the complete Segal space of Proposition 4.7 is any levelwise replacement of Int by Kan complexes. -/
def Int : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => IntSimplex K.unop.len L.unop.len
      map := fun f => TypeCat.ofHom (IntSimplex.spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext I : 3
        exact IntSimplex.spatial_id I
      map_comp := fun f g => by
        ext I : 3
        exact IntSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom I }
  map g :=
    { app := fun L => TypeCat.ofHom (IntSimplex.reindex g.unop.toOrderHom)
      naturality := fun L L' f => rfl }
  map_id K := rfl
  map_comp g h := rfl

/-- The `n`-uple simplicial space `Int^n`, the `n`-fold product of the simplicial space `Int`
of closed intervals: an `l`-simplex of its level `(k_1, …, k_n)` is a tuple of `l`-simplices of
the levels `k_1, …, k_n` of `Int`, and maps of `Δ` act factor by factor.

See more: calaque-scheimbauer-infinity-n-cobordisms p.32 -/
def IntN (n : ℕ) : (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => ∀ i : Fin n, (Int.obj (op (K.unop i))).obj L
      map := fun f => TypeCat.ofHom fun I i => (Int.obj (op (K.unop i))).map f (I i)
      map_id := fun L => by
        ext I : 3
        funext i
        exact (Int.obj (op (K.unop i))).map_id_apply L (I i)
      map_comp := fun f g => by
        ext I : 3
        funext i
        exact (Int.obj (op (K.unop i))).map_comp_apply f g (I i) }
  map g :=
    { app := fun L => TypeCat.ofHom fun I i => (Int.map (g.unop i).op).app L (I i)
      naturality := fun L L' f => by
        ext I : 3
        funext i
        exact (Int.map (g.unop i).op).naturality_apply f (I i) }
  map_id K := by
    ext L I : 4
    funext i
    exact congrArg (fun φ => φ.app L (I i)) (Int.map_id (op (K.unop i)))
  map_comp g h := by
    ext L I : 4
    funext i
    exact congrArg (fun φ => φ.app L (I i)) (Int.map_comp (g.unop i).op (h.unop i).op)

end HigherBord
