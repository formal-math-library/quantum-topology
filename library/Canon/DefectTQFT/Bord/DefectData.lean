/-
Defect data in every dimension.
-/
import Canon.DefectTQFT.Bord.Complex

/-!
# Defect data

Defect data of dimension `n` consist of a set of labels for each index `i ≤ n` and, for `i < n`,
of adjacency maps giving the class of the decorated sphere transverse to a stratum with a given
label, one value for each sign.  A complex is modelled on such data at a vertex when the link of
the vertex is the join of a sphere of the stratum with a representative of the prescribed class.
The spheres of the data are themselves modelled on them, with the indices above theirs, which
replaces the recursion on the dimension.

## Main definitions

* `DefectTQFT.StratifiedComplex.IsModelledAt`: the local condition at a vertex.
* `DefectTQFT.StratifiedComplex.IsDefectSphere`: decorated spheres.
* `DefectTQFT.DefectData n`: defect data.
* `DefectTQFT.DefectData.closed n`: the data of plain manifolds.
-/

noncomputable section

namespace DefectTQFT

universe u

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

theorem isTop_reverse {P : StratifiedComplex L c} {s : Finset ℕ} :
    P.reverse.IsTop s ↔ P.IsTop s :=
  Iff.rfl

theorem orient_reverse {P : StratifiedComplex L c} {s : Finset ℕ} (h : P.IsTop s) :
    P.reverse.orient s = -P.orient s :=
  if_pos h

/-- An isomorphism is one between the complexes with reversed orientations. -/
def Iso.reverse {P Q : StratifiedComplex L c} (e : Iso P Q) : Iso P.reverse Q.reverse where
  toHomeomorph := e.toHomeomorph
  isPL := e.isPL
  isPL_symm := e.isPL_symm
  labelAt_eq := e.labelAt_eq
  orientation_eq s t k hs ht p hPs hQt hp hq ha h0 h0' := by
    have h := e.orientation_eq s t k hs ht p (isTop_reverse.1 hPs) (isTop_reverse.1 hQt) hp hq ha
      h0 h0'
    rw [orient_reverse (isTop_reverse.1 hPs), orient_reverse (isTop_reverse.1 hQt)]
    push_cast
    refine lt_of_lt_of_eq h ?_
    simp only [neg_mul, mul_neg, neg_neg]
    rfl

/-- Reversal of all orientations, on classes. -/
def Class.reverse : Class L c → Class L c :=
  Quot.map StratifiedComplex.reverse fun _ _ h => h.map Iso.reverse

/-- The complex `P` is modelled at its vertex `v` on the adjacency maps `adj`: if `v` lies in a
stratum of index `i` and label `y`, the link of `v` is piecewise linearly homeomorphic, with
labels and orientations, to the join of a sphere of that stratum with a representative of
`adj i y ε`, or to that sphere alone for `i = n`.  The sign `ε` is the sign of a stratum of index
`0` and `1` otherwise; a stratum of dimension `0` and positive index puts its sign on the
transverse sphere. -/
def IsModelledAt (adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1))
    (P : StratifiedComplex L c) (v : ℕ) : Prop :=
  ∃ (x : Σ i, L i) (o : ℤˣ), P.label {v} = some x ∧ c ≤ x.1 ∧
    ((x.1 = Fin.last n ∧ ((x.1 : ℕ) = c → o = P.orient {v}) ∧
        Equivalent (P.link v) (joinSphere (c + 1) x o (empty L (x.1 + 1)))) ∨
      ∃ (i : Fin n) (y : L i.castSucc) (ε : ℤˣ) (S : StratifiedComplex L (i + 1)),
        x = ⟨i.castSucc, y⟩ ∧ Class.mk S = adj i y ε ∧ ((i : ℕ) = c → o * ε = P.orient {v}) ∧
        (0 < (i : ℕ) → ε = 1) ∧ ((i : ℕ) = 0 → o = 1) ∧
        Equivalent (P.link v) (joinSphere (c + 1) ⟨i.castSucc, y⟩ o S))

/-- A decorated sphere transverse to a stratum of index `i`: it is modelled on `adj` at every
vertex and its underlying oriented manifold is a piecewise linear sphere of dimension
`n - i - 1`. -/
def IsDefectSphere (adj : ∀ i : Fin n, L i.castSucc → ℤˣ → Class L (i + 1)) {i : Fin n}
    (S : StratifiedComplex L (i + 1)) : Prop :=
  (∀ v ∈ S.vertices, IsModelledAt adj S v) ∧
    ∃ o : ℤˣ, Equivalent S.underlying
      (joinSphere (i + 1) ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ o (empty (bulkLabels.{u} n) (n + 1)))

end StratifiedComplex

open StratifiedComplex

/-- Defect data of dimension `n`: sets of labels for strata of each dimension `i ≤ n` and, for
`i < n`, adjacency maps taking a label and a sign to the class of the decorated sphere of dimension
`n - i - 1` around such a stratum. Up to dimension four those with a label of dimension `n` are the
source's data, whose spheres are topological manifolds with smooth strata: exactly one bijection
keeps the labels and is given by triangulating the spheres
(`DefectTQFT.existsUnique_equiv_manifoldDefectData`).  In every dimension the generalised orbifold
construction is proved over the source's data themselves: a theory on topological manifolds with
decorated smooth strata has an orbifold theory for all labels that are compatible with the adjacency
maps and invariant under Pachner moves (`DefectTQFT.ManifoldDefectData.exists_orbifoldTheory`).
The negative sign gives the sphere with the orientations of all its strata reversed, and every
sphere is decorated consistently with the labels of higher index. It is the same as data in the
recursive form of the source, each exactly once (`DefectTQFT.DefectDataSanity.restrict_bijective`).

Convention: the setting is the piecewise linear (PL) category, in every dimension n (combinatorial defects, p.10); its classes are those of smooth strata for n ≤ 3 (sphere dim ≤ 2: Radó), maybe coarser for n ≥ 4; spheres are modelled on higher labels directly, unfolding the recursion; label sets may be empty. 

The setting is the piecewise linear (PL) category in every dimension `n`, as for the bordisms over
these data.  For `n = 4` too its classes are those of smooth strata
(`DefectTQFT.spheresAgreeBelow`). In every dimension `n` both kinds of data are the same as soon as
complexes and manifolds with smooth strata have the same decorated spheres of all dimensions below
`n` (`DefectTQFT.existsUnique_equiv_of_spheresAgree`). It contains that all smooth structures on the
sphere of dimension `n - 1` are diffeomorphic (`DefectTQFT.nonempty_diffeomorph_of_equiv`), which is
an open problem for `n = 5` and false for `n = 8`. The bordisms are the same in any case: whether a
complex is modelled on the data depends on one sphere of each class alone.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.13
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.14
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.10 -/
structure DefectData (n : ℕ) where
  /-- The labels of the strata of each dimension. -/
  Label : Fin (n + 1) → Type u
  /-- The decorated sphere around a stratum with a given label and sign. -/
  adjacency : ∀ i : Fin n, Label i.castSucc → ℤˣ → StratifiedComplex.Class Label (i + 1)
  adjacency_neg : ∀ i x, adjacency i x (-1) = (adjacency i x 1).reverse
  exists_isDefectSphere : ∀ (i : Fin n) (x : Label i.castSucc) (ε : ℤˣ),
    ∃ S : StratifiedComplex Label (i + 1),
      StratifiedComplex.Class.mk S = adjacency i x ε ∧ IsDefectSphere adjacency (i := i) S

namespace DefectData

instance (n : ℕ) (i : Fin n) : IsEmpty (bulkLabels.{u} n i.castSucc) :=
  ⟨fun h => (Fin.castSucc_lt_last i).ne h.2⟩

/-- The defect data of plain manifolds: a single label for the strata of top dimension and none
for the others.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.19 -/
def closed (n : ℕ) : DefectData.{u} n where
  Label := bulkLabels n
  adjacency _ x := isEmptyElim x
  adjacency_neg _ x := isEmptyElim x
  exists_isDefectSphere _ x := isEmptyElim x

end DefectData

end DefectTQFT

end
