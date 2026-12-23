import Canon.Bordism.Higher.Submanifold
import Canon.Bordism.Higher.Interval

/-!
# Simplices of the spaces of embedded bordisms

For natural numbers `r`, `n`, `d` and a multi-index `k : Fin d → ℕ`, an `l`-simplex of the level
`k` of the `d`-uple simplicial space of `n`-dimensional bordisms embedded in `ℝ^r × ℝ^d` is a
smooth family, over the extended simplex, of closed `n`-dimensional submanifolds of `ℝ^r` times
an open box, together with `k i + 1` ordered closed intervals in each of the `d` box directions;
the family is cut transversally over the intervals.  This file defines these simplices
(`HigherBord.PBordSimplex`); their simplicial structure is in `Canon.Bordism.Higher.PBord`.

## Main definitions

* `HigherBord.Total r d l`: the space `ℝ^r × ℝ^d × |Δ^l|_e`, and `HigherBord.Ambient r d l`:
  the vector space `ℝ^r × ℝ^d × ℝ^(l+1)` containing it.
* `HigherBord.boxFamily I`: the family of open boxes spanned by intervals `I`.
* `HigherBord.cutProj r d l i`: the projection `p_{i,…,d}` to the box coordinates with index at
  least `i` and the simplex coordinates.
* `HigherBord.PBordSimplex r n d k l`: the `l`-simplices of the level `k`.
-/

namespace HigherBord

/-- The space containing the total space of a family over the extended `l`-simplex:
`ℝ^r × ℝ^d × |Δ^l|_e`. -/
abbrev Total (r d l : ℕ) : Type := (Fin r → ℝ) × (Fin d → ℝ) × ExtSimplex l

/-- The real vector space `ℝ^r × ℝ^d × ℝ^(l+1)`, in which `Total r d l` is the affine subspace of
points whose last component has coordinate sum one. -/
abbrev Ambient (r d l : ℕ) : Type := (Fin r → ℝ) × (Fin d → ℝ) × (Fin (l + 1) → ℝ)

/-- The inclusion of `ℝ^r × ℝ^d × |Δ^l|_e` into the vector space `ℝ^r × ℝ^d × ℝ^(l+1)`. -/
def Total.toAmbient {r d l : ℕ} (x : Total r d l) : Ambient r d l := (x.1, x.2.1, x.2.2.1)

/-- The map `ℝ^r × ℝ^d × |Δ^m|_e → ℝ^r × ℝ^d × |Δ^l|_e` induced by a map `f` of vertex sets: the
identity on `ℝ^r × ℝ^d` and the induced affine map on the extended simplices. -/
def Total.map {r d l m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) (x : Total r d m) : Total r d l :=
  (x.1, x.2.1, ExtSimplex.map f x.2.2)

/-- The directions of the extended simplex: the vectors of `ℝ^(l+1)` with coordinate sum zero. -/
def simplexDirection (l : ℕ) : Submodule ℝ (Fin (l + 1) → ℝ) :=
  LinearMap.ker (∑ i : Fin (l + 1), (LinearMap.proj i : (Fin (l + 1) → ℝ) →ₗ[ℝ] ℝ))

/-- The projection of `ℝ^r × ℝ^d × ℝ^(l+1)` to its last factor, the simplex coordinates. -/
def simplexProj (r d l : ℕ) : Ambient r d l →ₗ[ℝ] (Fin (l + 1) → ℝ) where
  toFun e := e.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The projection `p_{i,…,d}` of `ℝ^r × ℝ^d × ℝ^(l+1)`: it keeps the box coordinates with index
at least `i` and the simplex coordinates. -/
def cutProj (r d l : ℕ) (i : Fin d) :
    Ambient r d l →ₗ[ℝ] ({j : Fin d // i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) where
  toFun e := (fun j => e.2.1 j.1, e.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The total space of the family of open boxes `B(I(s))` over the extended simplex: the pairs
`(t, s)` such that, in every direction `i`, the coordinate `t i` lies strictly between the left
end point of the first interval and the right end point of the last interval at `s`. -/
def boxFamily {d l : ℕ} {k : Fin d → ℕ} (I : ∀ i : Fin d, IntSimplex (k i) l) :
    Set ((Fin d → ℝ) × ExtSimplex l) :=
  {q | ∀ i : Fin d, (I i).a 0 q.2 < q.1 i ∧ q.1 i < (I i).b (Fin.last (k i)) q.2}

/-- An `l`-simplex of the level `k = (k_1, …, k_d)` of the `d`-uple simplicial space of
`n`-dimensional bordisms embedded in `V × ℝ^d`, `V = ℝ^r`.  It consists of an `l`-simplex `I i`
of the space of `k i + 1` ordered closed intervals for each direction `i`, and a family
`M ⊆ V × ℝ^d × |Δ^l|_e` of manifolds over the extended simplex, such that:

* `subset_box`: `M` lies in `V` times the family of open boxes `B(I(s))`;
* `isBounded`: the image of `M` in `V` is bounded;
* `isClosed`: `M` is closed in `V` times the family of boxes;
* `proper`: `M` is compact over each compact subset of the family of boxes;
* `submersion`: `M` is a submanifold of dimension `n + l` that submerses onto the extended
  simplex;
* `cut_submersive`: at every point of `M` whose `i`-th box coordinate lies in an interval
  `I i j`, the projection `p_{i,…,d}` of `M` to the box coordinates `i, …, d` and the extended
  simplex is submersive.

Definition 5.6 of the source (`d = n`) also asks in (2b) that the submersion be trivial
outside the standard simplex.  This is no field: by Remark 5.9 every simplex is a trivial family
over all of the extended simplex, so the condition adds nothing.

See more: calaque-scheimbauer-infinity-n-cobordisms p.46
Convention: an l-simplex is a smooth family of such tuples over the extended l-simplex, as in Definition 5.6; trivial in its (2b) is read as trivial as a family, which follows from the other conditions (Remark 5.9: a trivial bundle over all of the simplex), so it is no field; bounded: the image of M in V. -/
@[ext]
structure PBordSimplex (r n d : ℕ) (k : Fin d → ℕ) (l : ℕ) where
  I (i : Fin d) : IntSimplex (k i) l
  M : Set (Total r d l)
  subset_box : ∀ x ∈ M, x.2 ∈ boxFamily I
  isBounded : Bornology.IsBounded (Prod.fst '' M)
  isClosed : ∀ x ∈ closure M, x.2 ∈ boxFamily I → x ∈ M
  proper : ∀ K : Set ((Fin d → ℝ) × ExtSimplex l), K ⊆ boxFamily I → IsCompact K →
    IsCompact (M ∩ Prod.snd ⁻¹' K)
  submersion : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r d l)
    (simplexDirection l) x.toAmbient
  cut_submersive : ∀ i j, ∀ x ∈ M, (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (cutProj r d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

end HigherBord
