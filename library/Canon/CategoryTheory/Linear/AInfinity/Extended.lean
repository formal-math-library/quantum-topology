import Canon.ChainFactorization.CalabiYau.Extended

/-!
# Extended A∞ categories

For a set `Λ` of objects, discs with labelled intervals on their boundary, exactly one of them
outgoing, generate a differential graded category.  Its objects are the finite sequences of labelled
intervals, its morphisms are spanned by the disjoint unions of discs glued at nodes.  An extended A∞
category is an h-split symmetric monoidal functor from this category to complexes.  It has a complex
for every sequence of intervals where an A∞ category has one for every interval.

## Main definitions

* `ComplementaryLemmas.OperationDisc`: the generating discs, the operations `mₙ` and the units.
* `CategoryTheory.ExtendedAInfinityCategory`: unital extended A∞ categories.
* `ComplementaryLemmas.underlyingExtendedAInfinityCategory`: the one beneath an extended Calabi–Yau
  A∞ category.
-/

universe w u v

open CategoryTheory ChainFactorization
open scoped TensorProduct

namespace ComplementaryLemmas

variable {Λ : Type u}

variable (Λ) in
/-- The generating discs with one outgoing interval: the operation on a path of at least two
composable intervals and the unit at an object.  The disc with one incoming and one outgoing
interval is an identity, so it is no generator.

See more: costello-tcft-calabi-yau p.36 -/
inductive OperationDisc : Type u
  /-- The operation on the intervals between consecutive members of `L`. -/
  | mult (L : List Λ) (h : 3 ≤ L.length) : OperationDisc
  /-- The unit at `a`. -/
  | unit (a : Λ) : OperationDisc

namespace OperationDisc

/-- The disc among those that may have any number of outgoing intervals. -/
def toDisc : OperationDisc Λ → Disc Λ
  | mult L h => .mult L h
  | unit a => .unit a

/-- An action of the discs with one outgoing interval, extended by zero to the pairings and the
copairings. -/
def extend {K : Type w} [CommRing K] {Φ : IntervalFunctor.{w, u, v} K Λ}
    (act : ∀ (g : OperationDisc Λ) (α : List (Λ × Λ)),
      Φ.obj (α ++ g.toDisc.source) →ₗ[K] Φ.obj (α ++ g.toDisc.target)) :
    ∀ (g : Disc Λ) (α : List (Λ × Λ)), Φ.obj (α ++ g.source) →ₗ[K] Φ.obj (α ++ g.target)
  | .mult L h => act (.mult L h)
  | .unit a => act (.unit a)
  | .pairing _ _ => 0
  | .copairing _ _ => 0

end OperationDisc

end ComplementaryLemmas

namespace CategoryTheory

open ComplementaryLemmas

/-- A unital extended A∞ category with set of objects `Λ`: an h-split symmetric monoidal functor to
complexes on the dg category that the discs with one outgoing interval generate.  There is a complex
at each finite sequence of intervals, with an action of permutations and with associative and
symmetric comparison maps that are quasi-isomorphisms, and, acting beside any intervals and
commuting with each other and with the comparison maps by the Koszul rule,

* operations `mₙ` of degree `n - 2` on composable intervals, `n ≥ 2`, with
  `[∂, mₙ] = -∑ (-1)^(r + s t) m_(r+1+t) (1^r ⊗ mₛ ⊗ 1^t)`;
* closed units of degree `0`, neutral for `m₂` and killed by the higher operations.

See more: costello-tcft-calabi-yau p.43
See more: costello-tcft-calabi-yau p.36
See more: costello-tcft-calabi-yau p.21
Convention: the functor is given on the generators and relations of the disc category, with the signs of Stasheff and Keller where the source leaves them open; as on p. 21 nothing is asked at the empty sequence; the functor is symmetric, as p. 43 asks of those that it compares with A∞ categories; any commutative ring is allowed, the source's being a field of characteristic zero. -/
structure ExtendedAInfinityCategory (K : Type w) [CommRing K] (Λ : Type u)
    extends IntervalFunctor.{w, u, v} K Λ where
  /-- A disc acts beside the intervals `α`. -/
  act : ∀ (g : OperationDisc Λ) (α : List (Λ × Λ)),
    obj (α ++ g.toDisc.source) →ₗ[K] obj (α ++ g.toDisc.target)
  act_mem : ∀ (g : OperationDisc Λ) (α) {p : ℤ} {x : obj (α ++ g.toDisc.source)},
    x ∈ deg (α ++ g.toDisc.source) p →
      act g α x ∈ deg (α ++ g.toDisc.target) (p + g.toDisc.deg 0)
  d_act : ∀ (g : OperationDisc Λ) (α) (x : obj (α ++ g.toDisc.source)),
    d (α ++ g.toDisc.target) (act g α x) =
      (g.toDisc.deg 0).negOnePow • act g α (d (α ++ g.toDisc.source) x) +
        toIntervalFunctor.discBoundary (OperationDisc.extend act) g.toDisc α x
  act_perm : ∀ (g : OperationDisc Λ) {α β} (σ : IntervalPerm α β) (x : obj (α ++ g.toDisc.source)),
    perm (σ.append (IntervalPerm.refl g.toDisc.target)) (act g α x) =
      act g β (perm (σ.append (IntervalPerm.refl g.toDisc.source)) x)
  act_comparison : ∀ (g : OperationDisc Λ) (γ α) {p : ℤ} {x : obj γ}
    (y : obj (α ++ g.toDisc.source)), x ∈ deg γ p →
      comparison γ (α ++ g.toDisc.target) (x ⊗ₜ act g α y) =
        (p * g.toDisc.deg 0).negOnePow •
          perm (IntervalPerm.ofEq (List.append_assoc γ α g.toDisc.target))
            (act g (γ ++ α) (perm (IntervalPerm.ofEq (List.append_assoc γ α g.toDisc.source).symm)
              (comparison γ (α ++ g.toDisc.source) (x ⊗ₜ y))))
  act_act : ∀ (g h : OperationDisc Λ) (α) (x : obj ((α ++ g.toDisc.source) ++ h.toDisc.source)),
    act h (α ++ g.toDisc.target)
        (toIntervalFunctor.actBetween (OperationDisc.extend act) g.toDisc α h.toDisc.source x) =
      (g.toDisc.deg 0 * h.toDisc.deg 0).negOnePow •
        toIntervalFunctor.actBetween (OperationDisc.extend act) g.toDisc α h.toDisc.target
          (act h (α ++ g.toDisc.source) x)
  mult_unit_right : ∀ (a b : Λ) (α) (x : obj (α ++ [(a, b)])),
    act (.mult [a, b, b] (by simp)) α
        (perm (IntervalPerm.ofEq (List.append_assoc α [(a, b)] [(b, b)]))
          (toIntervalFunctor.unitAfter (OperationDisc.extend act) b (α ++ [(a, b)]) x)) = x
  mult_unit_left : ∀ (a b : Λ) (α) (x : obj (α ++ [(a, b)])),
    act (.mult [a, a, b] (by simp)) α
        (perm (IntervalPerm.ofEq (List.append_assoc α [(a, a)] [(a, b)]))
          (perm (IntervalPerm.swapLast α [(a, b)] [(a, a)])
            (toIntervalFunctor.unitAfter (OperationDisc.extend act) a (α ++ [(a, b)]) x))) = x
  mult_unit_higher : ∀ (L : List Λ) (_ : 4 ≤ L.length) (i : ℕ)
    (hi : i + 1 < L.length) (e : L[i] = L[i + 1]) (α)
    (x : obj ((α ++ arcs (L.take (i + 1))) ++ arcs (L.drop (i + 1)))),
    act (.mult L (by omega)) α
      (perm (IntervalPerm.ofEq (show ((α ++ arcs (L.take (i + 1))) ++ [(L[i], L[i])]) ++
          arcs (L.drop (i + 1)) = α ++ arcs L by
        rw [← nil_append_arcs_unit L i hi e]; simp only [List.append_assoc]))
        (perm (IntervalPerm.swapLast (α ++ arcs (L.take (i + 1))) (arcs (L.drop (i + 1)))
            [(L[i], L[i])])
          (toIntervalFunctor.unitAfter (OperationDisc.extend act) L[i]
            ((α ++ arcs (L.take (i + 1))) ++ arcs (L.drop (i + 1))) x))) = 0

end CategoryTheory

namespace ComplementaryLemmas

variable {K : Type w} [CommRing K] {Λ : Type u} {dim : ℤ}

/-- The extended A∞ category beneath an extended Calabi–Yau A∞ category: the functor restricted to
the discs with one outgoing interval, without its pairings and copairings.

See more: costello-tcft-calabi-yau p.36 -/
def underlyingExtendedAInfinityCategory (Φ : UnitalExtendedCalabiYau.{w, u, v} K Λ dim) :
    ExtendedAInfinityCategory.{w, u, v} K Λ where
  toIntervalFunctor := Φ.toIntervalFunctor
  act g := Φ.act g.toDisc
  act_mem g := match g with
    | .mult L h => Φ.act_mem (.mult L h)
    | .unit a => Φ.act_mem (.unit a)
  d_act g := match g with
    | .mult L h => Φ.d_act (.mult L h)
    | .unit a => Φ.d_act (.unit a)
  act_perm g := Φ.act_perm g.toDisc
  act_comparison g := match g with
    | .mult L h => Φ.act_comparison (.mult L h)
    | .unit a => Φ.act_comparison (.unit a)
  act_act g h := match g, h with
    | .mult L h, .mult M h' => Φ.act_act (.mult L h) (.mult M h')
    | .mult L h, .unit a => Φ.act_act (.mult L h) (.unit a)
    | .unit a, .mult M h' => Φ.act_act (.unit a) (.mult M h')
    | .unit a, .unit b => Φ.act_act (.unit a) (.unit b)
  mult_unit_right := Φ.mult_unit_right
  mult_unit_left := Φ.mult_unit_left
  mult_unit_higher := Φ.mult_unit_higher

end ComplementaryLemmas
