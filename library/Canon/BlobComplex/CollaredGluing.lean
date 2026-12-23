/-
Manifolds glued along a part of the boundary with a collar between them.
-/
import Canon.BlobComplex.CylinderBoundary

/-!
# Gluing with an explicit collar

A compact manifold `Y` sits in the boundary of `M` as a part of codimension zero; the closure of
the complement is the rest.  A collared gluing of `M` and `M'` along `Y` is a manifold made of
`M`, a collar `Y × [0, 1]` and `M'`.

## Main definitions

* `BlobComplex.BoundaryPart M Y`: `Y` as a codimension zero submanifold of `∂M`.
* `BlobComplex.BoundaryPart.Restricts`: a field on the rest restricts to `d` on `∂Y`.
* `BlobComplex.BoundaryPart.GluedAlong p p'`: a manifold `M ∪_Y M'`.
* `BlobComplex.CollaredGluing p p'`: a manifold `M ∪ (Y × [0, 1]) ∪ M'`.
-/

open Set Topology

noncomputable section

namespace BlobComplex

variable {k : ℕ}

/-- A **codimension zero submanifold** `Y` of the boundary of `M`: an embedded copy of `Y`, with
the closure of its complement in `∂M` an embedded manifold, the rest, and the two meeting exactly
in the boundary of each.

See more: morrison-walker-blob-complex p.16
Convention: the closure of the complement is asked to be a manifold with the same boundary as `Y`, as when `∂Y` is locally flat in `∂M`. -/
structure BoundaryPart (M : Manifold (k + 1)) (Y : Manifold k) : Type 1 where
  /-- The inclusion of `Y`. -/
  incl : C(Y, M.boundary)
  incl_injective : Function.Injective incl
  /-- The closure of the complement of `Y`. -/
  rest : Manifold k
  /-- The inclusion of the rest. -/
  restIncl : C(rest, M.boundary)
  restIncl_injective : Function.Injective restIncl
  mem_range_or : ∀ x, x ∈ range incl ∨ x ∈ range restIncl
  incl_mem_range_restIncl_iff : ∀ y, incl y ∈ range restIncl ↔ y ∈ Y.rim
  restIncl_mem_range_incl_iff : ∀ a, restIncl a ∈ range incl ↔ a ∈ rest.rim

namespace BoundaryPart

variable {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)

theorem range_incl_rim :
    range (fun y : Y.rim => p.incl y.1) = range (fun a : p.rest.rim => p.restIncl a.1) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨a, ha⟩ := (p.incl_mem_range_restIncl_iff y.1).2 y.2
    exact ⟨⟨a, (p.restIncl_mem_range_incl_iff a).1 ⟨y.1, ha.symm⟩⟩, ha⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨y, hy⟩ := (p.restIncl_mem_range_incl_iff a.1).2 a.2
    exact ⟨⟨y, (p.incl_mem_range_restIncl_iff y).1 ⟨a.1, hy.symm⟩⟩, hy⟩

theorem isEmbedding_incl_rim : IsEmbedding fun y : Y.rim => p.incl y.1 :=
  ((p.incl.continuous.isClosedEmbedding p.incl_injective).isEmbedding).comp .subtypeVal

theorem isEmbedding_restIncl_rim : IsEmbedding fun a : p.rest.rim => p.restIncl a.1 :=
  ((p.restIncl.continuous.isClosedEmbedding p.restIncl_injective).isEmbedding).comp .subtypeVal

/-- The identification of `∂Y` with the boundary of the rest, inside `∂M`. -/
def seamHomeo : ↥Y.rim ≃ₜ ↥p.rest.rim :=
  p.isEmbedding_incl_rim.toHomeomorph.trans
    ((Homeomorph.setCongr p.range_incl_rim).trans p.isEmbedding_restIncl_rim.toHomeomorph.symm)

/-- The field `c` on the rest **restricts to** `d` on `∂Y`: carried along the identification of
`∂Y` with the boundary of the rest inside `∂M`, `d` is the boundary value of `c`.

See more: morrison-walker-blob-complex p.14
See more: morrison-walker-blob-complex p.26
Convention: in dimension `0`, where `∂Y` is empty, there is no condition. -/
def Restricts {N : ℕ} {S : SystemOfFields N} :
    ∀ {k : ℕ} {M : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y),
      S.BoundaryValue Y → S.Field p.rest → Prop
  | 0, _, _, _, _, _ => True
  | _ + 1, _, Y, p, d, c => S.map (p.seamHomeo : Y.boundary ≃ₜ p.rest.boundary) d = S.bd c

end BoundaryPart

/-- The manifold `M ∪_Y M'`: `M` and `M'` **glued along `Y`**, that is, along the two copies of
`Y` in their boundaries and nowhere else.

See more: morrison-walker-blob-complex p.22
See more: morrison-walker-blob-complex p.98 -/
structure BoundaryPart.GluedAlong {M M' : Manifold (k + 1)} {Y : Manifold k}
    (p : BoundaryPart M Y) (p' : BoundaryPart M' Y) : Type 1 where
  /-- The glued manifold. -/
  total : Manifold (k + 1)
  /-- The gluing. -/
  gluing : Gluing (M.sum M') total
  /-- Its seam is `Y`. -/
  seamEquiv : Y ≃ₜ gluing.seam
  fst_eq : ∀ y, (gluing.fst (seamEquiv y)).1 = Sum.inl (p.incl y).1
  snd_eq : ∀ y, (gluing.snd (seamEquiv y)).1 = Sum.inr (p'.incl y).1

/-- The reflection of the cylinder `Y × [0, 1]`. -/
def Manifold.reflection (Y : Manifold k) :
    Y.cylinder zero_lt_one ≃ₜ Y.cylinder zero_lt_one :=
  (Homeomorph.refl Y).prodCongr unitInterval.symmHomeomorph

/-- A **collared gluing** of `M` and `M'` along `Y`: a manifold made of `M`, an explicit collar
`Y × [0, 1]` and `M'`, the end `0` of the collar attached to `M` and the end `1` to `M'`.  Its
boundary consists of the two rests and the side `∂Y × [0, 1]`.

See more: morrison-walker-blob-complex p.98
Convention: the collar is `Y × I`, `I` the closed unit interval; the two manifolds may have boundary outside `Y`, so the collar may have a side. -/
structure CollaredGluing {M M' : Manifold (k + 1)} {Y : Manifold k} (p : BoundaryPart M Y)
    (p' : BoundaryPart M' Y) : Type 1 where
  /-- The manifold `M ∪ (Y × [0, 1]) ∪ M'`. -/
  total : Manifold (k + 1)
  /-- The inclusion of `M`. -/
  left : C(M, total)
  /-- The inclusion of the collar. -/
  collar : C(Y.cylinder (zero_lt_one' ℝ), total)
  /-- The inclusion of `M'`. -/
  right : C(M', total)
  left_injective : Function.Injective left
  collar_injective : Function.Injective collar
  right_injective : Function.Injective right
  mem_range_or : ∀ x, x ∈ range left ∨ x ∈ range collar ∨ x ∈ range right
  left_eq_collar_iff : ∀ m q, left m = collar q ↔ (p.incl q.1).1 = m ∧ (q.2 : ℝ) = 0
  right_eq_collar_iff : ∀ m q, right m = collar q ↔ (p'.incl q.1).1 = m ∧ (q.2 : ℝ) = 1
  left_ne_right : ∀ m m', left m ≠ right m'
  boundarySet_eq : total.boundarySet = range (fun a => left (p.restIncl a).1) ∪
    range (fun a => right (p'.restIncl a).1) ∪ collar '' {q | q.1 ∈ Y.rim}

namespace CollaredGluing

variable {M M' : Manifold (k + 1)} {Y : Manifold k} {p : BoundaryPart M Y}
  {p' : BoundaryPart M' Y}

/-- The collared gluing read from the other side. -/
def symm (X : CollaredGluing p p') : CollaredGluing p' p where
  total := X.total
  left := X.right
  collar := X.collar.comp ⟨Y.reflection, Y.reflection.continuous⟩
  right := X.left
  left_injective := X.right_injective
  collar_injective := X.collar_injective.comp Y.reflection.injective
  right_injective := X.left_injective
  mem_range_or x := by
    rcases X.mem_range_or x with h | ⟨q, rfl⟩ | h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨Y.reflection.symm q,
        congrArg X.collar (Y.reflection.apply_symm_apply q)⟩)
    · exact Or.inl h
  left_eq_collar_iff m q := (X.right_eq_collar_iff m (Y.reflection q)).trans
    (and_congr Iff.rfl (show (1 - (q.2 : ℝ) = 1) ↔ _ by constructor <;> intro <;> linarith))
  right_eq_collar_iff m q := (X.left_eq_collar_iff m (Y.reflection q)).trans
    (and_congr Iff.rfl (show (1 - (q.2 : ℝ) = 0) ↔ _ by constructor <;> intro <;> linarith))
  left_ne_right m m' h := X.left_ne_right m' m h.symm
  boundarySet_eq := by
    have key : X.collar '' {q | q.1 ∈ Y.rim} =
        (X.collar.comp ⟨Y.reflection, Y.reflection.continuous⟩) '' {q | q.1 ∈ Y.rim} := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨Y.reflection.symm q, hq, congrArg X.collar (Y.reflection.apply_symm_apply q)⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨Y.reflection q, hq, rfl⟩
    rw [X.boundarySet_eq, key,
      union_comm (range fun a => X.left (p.restIncl a).1)]

/-- The part `M ∪ (Y × [0, t])` of a collared gluing, as a set. -/
def lowerSet (X : CollaredGluing p p') (t : ℝ) : Set X.total :=
  range X.left ∪ X.collar '' {q | (q.2 : ℝ) ≤ t}

end CollaredGluing

end BlobComplex

end
