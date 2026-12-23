import Canon.Lemmas.BarNatan.CubeMatrix
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.EqToHom

/-!
# Chain maps and homotopies between formal complexes of cubes, by their entries

The chain objects of the formal complex of a cube are formal direct sums over the vertices of
a layer, so a morphism between the formal complexes of two cubes, possibly over different sets
of coordinates, is given in every degree by its entries between vertices
(`BarNatan.cubeMatrix`).  This file builds

* a chain map from a family of entries that commutes with the signed edge maps
  (`BarNatan.cubeComplexHom`);
* a homotopy between two chain maps from a family of entries that lower the degree by one
  (`BarNatan.cubeHomotopy`);

and provides the families of entries with a single non-zero entry (`BarNatan.cubeEntry`,
`BarNatan.cubeCol`, `BarNatan.cubeRow`), from which the chain maps and homotopies of the
invariance proofs of the formal Khovanov bracket under the Reidemeister moves are assembled.
-/

open CategoryTheory

namespace BarNatan

universe v u

variable {ι ι' ι'' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype ι''] [DecidableEq ι''] {C : Type u} [Category.{v} C] [Preadditive C]

/-- An edge of the cube raises the height by one: there is no edge from a vertex of one layer
to a vertex outside the next layer. -/
theorem not_isCubeEdge_of_not_mem {s s' : ι → Bool} {shift j : ℤ}
    (hs : s ∈ cubeLayer ι shift j) (hs' : s' ∉ cubeLayer ι shift (j + 1)) :
    ¬ IsCubeEdge s s' := by
  intro h
  rw [mem_cubeLayer_iff] at hs hs'
  apply hs'
  rw [h.2]
  push_cast
  omega

/-- There is no edge into a vertex of one layer from a vertex outside the previous layer. -/
theorem not_isCubeEdge_of_not_mem' {s s' : ι → Bool} {shift j : ℤ}
    (hs : s ∉ cubeLayer ι shift j) (hs' : s' ∈ cubeLayer ι shift (j + 1)) :
    ¬ IsCubeEdge s s' := by
  intro h
  rw [mem_cubeLayer_iff] at hs hs'
  apply hs
  rw [h.2] at hs'
  push_cast at hs'
  omega

/-- A sum of composites with signed edge maps out of a vertex of the layer `j`, over the
vertices of the layer `j + 1`, is the sum over all vertices. -/
theorem sum_cubeLayer_cubeEdge_comp {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo : LinearOrder ι) {shift j : ℤ} {s : ι → Bool} (hs : s ∈ cubeLayer ι shift j) {Z : C}
    (g : ∀ s', X s' ⟶ Z) :
    ∑ s' ∈ cubeLayer ι shift (j + 1), cubeEdge e lo s s' ≫ g s'
      = ∑ s', cubeEdge e lo s s' ≫ g s' := by
  refine Finset.sum_subset (Finset.subset_univ _) fun s' _ hs' => ?_
  rw [cubeEdge_eq_zero e lo (not_isCubeEdge_of_not_mem hs hs'), Limits.zero_comp]

/-- A sum of composites with signed edge maps into a vertex of the layer `j + 1`, over the
vertices of the layer `j`, is the sum over all vertices. -/
theorem sum_cubeLayer_comp_cubeEdge {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (lo : LinearOrder ι) {shift j : ℤ} {s' : ι → Bool} (hs' : s' ∈ cubeLayer ι shift (j + 1))
    {Z : C} (g : ∀ s, Z ⟶ X s) :
    ∑ s ∈ cubeLayer ι shift j, g s ≫ cubeEdge e lo s s' = ∑ s, g s ≫ cubeEdge e lo s s' := by
  refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
  rw [cubeEdge_eq_zero e lo (not_isCubeEdge_of_not_mem' hs hs'), Limits.comp_zero]

section Hom

variable {X : (ι → Bool) → C} {Y : (ι' → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
  {e' : ∀ t t', Y t ⟶ Y t'}

/-- The chain map between the formal complexes of two commutative cubes, possibly over
different sets of coordinates, that has in every degree the matrix with the entry `m s t` from
the vertex `s` of the first cube to the vertex `t` of the second.  The entries are required to
commute with the signed edge maps: for `s` in the layer of degree `j` and `t` in the layer of
degree `j + 1`, the sum over all `t'` of `m s t'` followed by the edge from `t'` to `t` is the
sum over all `s'` of the edge from `s` to `s'` followed by `m s' t`. -/
noncomputable def cubeComplexHom (he : IsCommCube e) (he' : IsCommCube e') (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) (lo' : LinearOrder ι')
    (so' : LinearOrder (ι' → Bool)) (shift' : ℤ) (m : ∀ s t, X s ⟶ Y t)
    (hm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' (j + 1),
      ∑ t', m s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t) :
    cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo' so' shift' where
  f j := cubeMatrix m so shift j so' shift' j
  comm' := by
    rintro i j (rfl : i + 1 = j)
    refine (congrArg (cubeMatrix m so shift i so' shift' i ≫ ·)
      (cubeComplex_d e' he' lo' so' shift' i)).trans (Eq.trans ?_
      (congrArg (· ≫ cubeMatrix m so shift (i + 1) so' shift' (i + 1))
        (cubeComplex_d e he lo so shift i)).symm)
    refine (cubeMatrix_comp m (cubeEdge e' lo') so shift i so' shift' i so' shift' (i + 1)).trans
      (Eq.trans ?_
        (cubeMatrix_comp (cubeEdge e lo) m so shift i so shift (i + 1) so' shift' (i + 1)).symm)
    refine cubeMatrix_congr fun s hs t ht => ?_
    rw [sum_cubeLayer_comp_cubeEdge e' lo' ht (fun t' => m s t'),
      sum_cubeLayer_cubeEdge_comp e lo hs (fun s' => m s' t)]
    exact hm i s hs t ht

/-- The chain map built from a family of entries has, in every degree, the matrix of these
entries. -/
theorem cubeComplexHom_f (he : IsCommCube e) (he' : IsCommCube e') (lo : LinearOrder ι)
    (so : LinearOrder (ι → Bool)) (shift : ℤ) (lo' : LinearOrder ι')
    (so' : LinearOrder (ι' → Bool)) (shift' : ℤ) (m : ∀ s t, X s ⟶ Y t)
    (hm : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' (j + 1),
      ∑ t', m s t' ≫ cubeEdge e' lo' t' t = ∑ s', cubeEdge e lo s s' ≫ m s' t) (j : ℤ) :
    (cubeComplexHom he he' lo so shift lo' so' shift' m hm).f j
      = cubeMatrix m so shift j so' shift' j :=
  rfl

/-- A homotopy between two chain maps `φ` and `ψ` between the formal complexes of two
commutative cubes, from a family of entries `k s t`, used from the layer of degree `j` of the
first cube to the layer of degree `j - 1` of the second.  If `φ` and `ψ` have the matrices of
entries `m` and `m'` in every degree, the entries are required to satisfy
`m s t = ∑ s', d s s' ≫ k s' t + ∑ t', k s t' ≫ d t' t + m' s t` for `s` and `t` in the
layers of the same degree, where `d` denotes the signed edge maps of the two cubes. -/
noncomputable def cubeHomotopy {he : IsCommCube e} {he' : IsCommCube e'} {lo : LinearOrder ι}
    {so : LinearOrder (ι → Bool)} {shift : ℤ} {lo' : LinearOrder ι'}
    {so' : LinearOrder (ι' → Bool)} {shift' : ℤ}
    {φ ψ : cubeComplex e he lo so shift ⟶ cubeComplex e' he' lo' so' shift'}
    (m m' k : ∀ s t, X s ⟶ Y t)
    (hφ : ∀ j, φ.f j = cubeMatrix m so shift j so' shift' j)
    (hψ : ∀ j, ψ.f j = cubeMatrix m' so shift j so' shift' j)
    (hk : ∀ j : ℤ, ∀ s ∈ cubeLayer ι shift j, ∀ t ∈ cubeLayer ι' shift' j,
      m s t = ∑ s', cubeEdge e lo s s' ≫ k s' t + ∑ t', k s t' ≫ cubeEdge e' lo' t' t
        + m' s t) :
    Homotopy φ ψ where
  hom i j := if j + 1 = i then cubeMatrix k so shift i so' shift' j else 0
  zero i j hij := if_neg hij
  comm i := by
    have h1 : (ComplexShape.up ℤ).Rel i (i + 1) := rfl
    have h2 : (ComplexShape.up ℤ).Rel (i - 1) i := by simp
    have ht' : ∀ t, t ∈ cubeLayer ι' shift' i → t ∈ cubeLayer ι' shift' (i - 1 + 1) := by
      intro t ht
      rwa [sub_add_cancel]
    rw [dNext_eq _ h1, prevD_eq _ h2]
    simp only [↓reduceIte, sub_add_cancel]
    refine (hφ i).trans (Eq.trans (?_ : _ = cubeMatrix (fun s t =>
        ∑ s' ∈ cubeLayer ι shift (i + 1), cubeEdge e lo s s' ≫ k s' t
          + ∑ t' ∈ cubeLayer ι' shift' (i - 1), k s t' ≫ cubeEdge e' lo' t' t + m' s t)
        so shift i so' shift' i) ?_)
    · refine cubeMatrix_congr fun s hs t ht => ?_
      rw [sum_cubeLayer_cubeEdge_comp e lo hs (fun s' => k s' t),
        sum_cubeLayer_comp_cubeEdge e' lo' (ht' t ht) (fun t' => k s t')]
      exact hk i s hs t ht
    · exact (congrArg₂ (fun a b : cubeObj X so shift i ⟶ cubeObj Y so' shift' i => a + b)
        (congrArg₂ (fun a b : cubeObj X so shift i ⟶ cubeObj Y so' shift' i => a + b)
          ((congrArg (· ≫ cubeMatrix k so shift (i + 1) so' shift' i)
              (cubeComplex_d_eq_cubeMatrix e he lo so shift (rfl : i + 1 = i + 1))).trans
            (cubeMatrix_comp (cubeEdge e lo) k so shift i so shift (i + 1) so' shift' i))
          ((congrArg (cubeMatrix k so shift i so' shift' (i - 1) ≫ ·)
              (cubeComplex_d_eq_cubeMatrix e' he' lo' so' shift' (sub_add_cancel i 1))).trans
            (cubeMatrix_comp k (cubeEdge e' lo') so shift i so' shift' (i - 1) so' shift' i)))
        (hψ i)).symm

end Hom

section Diagonal

variable {X : (ι → Bool) → C} {Y Y' : (ι' → Bool) → C}

/-- Composing a matrix given by its entries between vertices with the diagonal matrix of a
family of morphisms at the vertices of the target multiplies the entries by that family. -/
theorem cubeMatrix_comp_cubeObjMap (m : ∀ s t, X s ⟶ Y t) (α : ∀ t, Y t ⟶ Y' t)
    (so : LinearOrder (ι → Bool)) (shift j : ℤ) (so' : LinearOrder (ι' → Bool))
    (shift' j' : ℤ) :
    cubeMatrix m so shift j so' shift' j' ≫ cubeObjMap α so' shift' j'
      = cubeMatrix (fun s t => m s t ≫ α t) so shift j so' shift' j' := by
  rw [cubeObjMap_eq_cubeMatrix, cubeMatrix_comp]
  refine cubeMatrix_congr fun s _ t ht => ?_
  have h := sum_comp_cubeDelta Y' ht (fun t' => m s t' ≫ α t')
  simp only [Category.assoc] at h
  exact h

/-- Composing the diagonal matrix of a family of morphisms at the vertices of the source with
a matrix given by its entries between vertices multiplies the entries by that family. -/
theorem cubeObjMap_comp_cubeMatrix {X' : (ι → Bool) → C} (α : ∀ s, X s ⟶ X' s)
    (m : ∀ s t, X' s ⟶ Y t) (so : LinearOrder (ι → Bool)) (shift j : ℤ)
    (so' : LinearOrder (ι' → Bool)) (shift' j' : ℤ) :
    cubeObjMap α so shift j ≫ cubeMatrix m so shift j so' shift' j'
      = cubeMatrix (fun s t => α s ≫ m s t) so shift j so' shift' j' := by
  rw [cubeObjMap_eq_cubeMatrix, cubeMatrix_comp]
  refine cubeMatrix_congr fun s hs t _ => ?_
  simp only [Category.assoc]
  rw [← Preadditive.comp_sum, sum_cubeDelta_comp X' hs (fun s' => m s' t)]

end Diagonal

section Entry

/-- The family of entries between the vertices of two cubes whose only non-zero entry is `f`,
from the vertex `v` to the vertex `w`. -/
def cubeEntry (X : (ι → Bool) → C) (Y : (ι' → Bool) → C) (v : ι → Bool) (w : ι' → Bool)
    (f : X v ⟶ Y w) (s : ι → Bool) (t : ι' → Bool) : X s ⟶ Y t :=
  if h : s = v ∧ t = w then eqToHom (congrArg X h.1) ≫ f ≫ eqToHom (congrArg Y h.2.symm) else 0

omit [DecidableEq ι] [DecidableEq ι'] in
/-- The non-zero entry of a family with a single non-zero entry. -/
theorem cubeEntry_self (X : (ι → Bool) → C) (Y : (ι' → Bool) → C) (v : ι → Bool)
    (w : ι' → Bool) (f : X v ⟶ Y w) : cubeEntry X Y v w f v w = f := by
  simp [cubeEntry]

omit [DecidableEq ι] [DecidableEq ι'] in
/-- A family with a single non-zero entry vanishes at the other vertices of the source. -/
theorem cubeEntry_of_ne_left (X : (ι → Bool) → C) (Y : (ι' → Bool) → C) {v s : ι → Bool}
    (h : s ≠ v) (w : ι' → Bool) (f : X v ⟶ Y w) (t : ι' → Bool) :
    cubeEntry X Y v w f s t = 0 :=
  dif_neg fun h' => h h'.1

omit [DecidableEq ι] [DecidableEq ι'] in
/-- A family with a single non-zero entry vanishes at the other vertices of the target. -/
theorem cubeEntry_of_ne_right (X : (ι → Bool) → C) (Y : (ι' → Bool) → C) (v : ι → Bool)
    {w t : ι' → Bool} (h : t ≠ w) (f : X v ⟶ Y w) (s : ι → Bool) :
    cubeEntry X Y v w f s t = 0 :=
  dif_neg fun h' => h h'.2

variable {W : C}

/-- The family of morphisms from an object `W` to the vertices of a cube whose only non-zero
member is `f`, at the vertex `w`. -/
def cubeCol (X : (ι → Bool) → C) (w : ι → Bool) (f : W ⟶ X w) (t : ι → Bool) : W ⟶ X t :=
  if h : t = w then f ≫ eqToHom (congrArg X h.symm) else 0

/-- The family of morphisms from the vertices of a cube to an object `W` whose only non-zero
member is `g`, at the vertex `v`. -/
def cubeRow (X : (ι → Bool) → C) (v : ι → Bool) (g : X v ⟶ W) (s : ι → Bool) : X s ⟶ W :=
  if h : s = v then eqToHom (congrArg X h) ≫ g else 0

omit [DecidableEq ι] in
/-- The non-zero member of a family of morphisms into a cube with a single non-zero member. -/
theorem cubeCol_self (X : (ι → Bool) → C) (w : ι → Bool) (f : W ⟶ X w) :
    cubeCol X w f w = f := by
  simp [cubeCol]

omit [DecidableEq ι] in
/-- A family of morphisms into a cube with a single non-zero member vanishes at the other
vertices. -/
theorem cubeCol_of_ne (X : (ι → Bool) → C) {w t : ι → Bool} (h : t ≠ w) (f : W ⟶ X w) :
    cubeCol X w f t = 0 :=
  dif_neg h

omit [DecidableEq ι] in
/-- The non-zero member of a family of morphisms out of a cube with a single non-zero
member. -/
theorem cubeRow_self (X : (ι → Bool) → C) (v : ι → Bool) (g : X v ⟶ W) :
    cubeRow X v g v = g := by
  simp [cubeRow]

omit [DecidableEq ι] in
/-- A family of morphisms out of a cube with a single non-zero member vanishes at the other
vertices. -/
theorem cubeRow_of_ne (X : (ι → Bool) → C) {v s : ι → Bool} (h : s ≠ v) (g : X v ⟶ W) :
    cubeRow X v g s = 0 :=
  dif_neg h

end Entry

end BarNatan
