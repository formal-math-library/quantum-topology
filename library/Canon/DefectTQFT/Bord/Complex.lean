/-
Labelled simplicial complexes with signs, and their piecewise linear isomorphisms.
-/
import Canon.PL.Groupoid
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Powerset

/-!
# Labelled complexes

A labelled complex is a finite simplicial complex in which each open simplex carries an index
`i : Fin (n + 1)` and a label in `L i` and, if it has dimension `i - c` for the shift `c` of the
complex, a sign; no simplex of index `i` has larger dimension.  The labels cut the realisation
into pieces that links, cylinders and boundaries carry along with the same index and label.

Any such labelling is a complex here, so by itself it is no stratified polyhedron: a face may have
a larger index than a simplex containing it, and the signs of neighbouring simplices may disagree.
Where every vertex is modelled on defect data the pieces of bounded index are closed and the signs
orient each piece coherently.

## Main definitions

* `DefectTQFT.StratifiedComplex L c`: such labelled complexes, with vertices in `ℕ`.
* `StratifiedComplex.Iso`: isomorphisms, piecewise linear on the realisations.
* `StratifiedComplex.Equivalent`, `StratifiedComplex.EquivalentRel`: stratified piecewise linear
  homeomorphism, also relative to marked simplices.
* `StratifiedComplex.joinSphere`, `StratifiedComplex.endCone`: the two local models at a vertex.
-/

noncomputable section

open Finset

namespace DefectTQFT

universe u

/-- The sign of the permutation that sorts the listing of `s` followed by that of `t`, for
disjoint sets each listed increasingly. -/
def shuffleSign (s t : Finset ℕ) : ℤˣ :=
  (-1) ^ ((s ×ˢ t).filter fun p => p.2 < p.1).card

/-- The sign of the permutation that sorts the image under `f` of the increasing listing
of `s`. -/
def relabelSign (f : ℕ → ℕ) (s : Finset ℕ) : ℤˣ :=
  (-1) ^ ((s ×ˢ s).filter fun p => p.1 < p.2 ∧ f p.2 < f p.1).card

/-- The labels of the unlabelled bulk in dimension `n`: one in the top index and none below. -/
abbrev bulkLabels (n : ℕ) : Fin (n + 1) → Type u :=
  fun i => {_x : PUnit.{u + 1} // i = Fin.last n}

/-- A finite abstract simplicial complex on vertices in `ℕ` with labelled, signed simplices: the
simplices are the sets on which `label` is defined, each carrying an index `i` and an element of
`L i` and having dimension at most `i - c`, and each simplex of dimension exactly `i - c` carries
a sign, that of the increasing listing of its vertices, so that either orientation can be chosen.
The shift `c` is `0` for a manifold of dimension `n` and grows by one at each passage to a boundary
or a link.  These are the data of a triangulation with labelled, oriented strata, not its laws: a
complex need not satisfy the frontier condition, nor be oriented coherently, nor be a manifold.

See more: standard textbooks
Convention: Data only: frontier, coherence, manifold laws are separate, theorems where the complex is modelled on defect data. A stratum of index i: open simplices of dim ≤ i−c (shift c, +1 per boundary or link), oriented only in dim i−c by a sign for increasing vertices; others get the default 1. -/
@[ext]
structure StratifiedComplex {n : ℕ} (L : Fin (n + 1) → Type u) (c : ℕ) where
  /-- The index and label of the stratum of an open simplex. -/
  label : Finset ℕ → Option (Σ i, L i)
  label_empty : label ∅ = none
  finite_faces : {s | (label s).isSome}.Finite
  isSome_of_subset : ∀ ⦃s t : Finset ℕ⦄, (label s).isSome → t ⊆ s → t.Nonempty → (label t).isSome
  card_le : ∀ ⦃s : Finset ℕ⦄ ⦃x : Σ i, L i⦄, label s = some x → s.card + c ≤ x.1 + 1
  /-- The orientation of a simplex that is top in its stratum. -/
  orient : Finset ℕ → ℤˣ
  orient_eq_one : ∀ s, (∀ x, label s = some x → s.card + c ≠ x.1 + 1) → orient s = 1

namespace StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u}

/-- The simplices. -/
def faces (P : StratifiedComplex L c) : Set (Finset ℕ) := {s | (P.label s).isSome}

/-- The vertices. -/
def vertices (P : StratifiedComplex L c) : Set ℕ := {v | {v} ∈ P.faces}

theorem mem_faces {P : StratifiedComplex L c} {s : Finset ℕ} :
    s ∈ P.faces ↔ (P.label s).isSome :=
  Iff.rfl

theorem nonempty_of_mem_faces {P : StratifiedComplex L c} {s : Finset ℕ} (hs : s ∈ P.faces) :
    s.Nonempty := by
  rcases s.eq_empty_or_nonempty with rfl | h
  · simp [mem_faces, P.label_empty] at hs
  · exact h

theorem mem_vertices_of_mem {P : StratifiedComplex L c} {s : Finset ℕ} (hs : s ∈ P.faces)
    {v : ℕ} (hv : v ∈ s) : v ∈ P.vertices :=
  P.isSome_of_subset hs (singleton_subset_iff.2 hv) (singleton_nonempty v)

theorem finite_vertices (P : StratifiedComplex L c) : P.vertices.Finite :=
  P.finite_faces.preimage fun _ _ _ _ h => singleton_injective h

/-- The vertices as a finite set. -/
def vertexFinset (P : StratifiedComplex L c) : Finset ℕ := P.finite_vertices.toFinset

theorem subset_vertexFinset {P : StratifiedComplex L c} {s : Finset ℕ} (hs : s ∈ P.faces) :
    s ⊆ P.vertexFinset :=
  fun _ hv => P.finite_vertices.mem_toFinset.2 (mem_vertices_of_mem hs hv)

/-- The simplex `s` is top in its stratum. -/
def IsTop (P : StratifiedComplex L c) (s : Finset ℕ) : Prop :=
  ∃ x, P.label s = some x ∧ s.card + c = x.1 + 1

open Classical in
/-- The signs `g` on the simplices top in their stratum for the labels `lab`, and `1` elsewhere. -/
def topOrient (lab : Finset ℕ → Option (Σ i, L i)) (c : ℕ) (g : Finset ℕ → ℤˣ)
    (s : Finset ℕ) : ℤˣ :=
  if ∃ x, lab s = some x ∧ s.card + c = x.1 + 1 then g s else 1

theorem topOrient_eq_one (lab : Finset ℕ → Option (Σ i, L i)) (c : ℕ) (g : Finset ℕ → ℤˣ)
    (s : Finset ℕ) (h : ∀ x, lab s = some x → s.card + c ≠ x.1 + 1) :
    topOrient lab c g s = 1 :=
  if_neg fun ⟨x, hx, hc⟩ => h x hx hc

/-- The complex without simplices. -/
def empty (L : Fin (n + 1) → Type u) (c : ℕ) : StratifiedComplex L c where
  label _ := none
  label_empty := rfl
  finite_faces := by simp
  isSome_of_subset _ _ h := by simp at h
  card_le _ _ h := by simp at h
  orient _ := 1
  orient_eq_one _ _ := rfl

/-- The complex with the orientations of all strata reversed. -/
def reverse (P : StratifiedComplex L c) : StratifiedComplex L c where
  label := P.label
  label_empty := P.label_empty
  finite_faces := P.finite_faces
  isSome_of_subset := P.isSome_of_subset
  card_le := P.card_le
  orient := topOrient P.label c fun s => -P.orient s
  orient_eq_one := topOrient_eq_one _ _ _

/-- The image of a complex under a renaming of its vertices, meant to be injective on them. -/
def map (P : StratifiedComplex L c) (f : ℕ → ℕ) : StratifiedComplex L c where
  label s :=
    if (P.vertexFinset.filter (f · ∈ s)).image f = s
      then P.label (P.vertexFinset.filter (f · ∈ s)) else none
  label_empty := by simp [P.label_empty]
  finite_faces := by
    refine ((P.vertexFinset.image f).powerset.finite_toSet).subset fun s hs => ?_
    simp only [Set.mem_ofPred_eq] at hs
    split_ifs at hs with h
    · refine mem_coe.2 (mem_powerset.2 ?_)
      rw [← h]
      exact image_subset_image (filter_subset _ _)
    · simp at hs
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · have ht' : (P.vertexFinset.filter (f · ∈ t)).image f = t := by
        refine subset_antisymm (image_subset_iff.2 fun v hv => (mem_filter.1 hv).2) fun w hw => ?_
        obtain ⟨v, hv, rfl⟩ := mem_image.1 (h.symm ▸ hts hw)
        exact mem_image_of_mem f (mem_filter.2 ⟨(mem_filter.1 hv).1, hw⟩)
      rw [if_pos ht']
      exact P.isSome_of_subset hs (fun v hv => mem_filter.2
        ⟨(mem_filter.1 hv).1, hts (mem_filter.1 hv).2⟩) (image_nonempty.1 (ht'.symm ▸ ht))
    · simp at hs
  card_le s x hx := by
    split_ifs at hx with h
    have h' := card_image_le (f := f) (s := P.vertexFinset.filter (f · ∈ s))
    rw [h] at h'
    exact (Nat.add_le_add_right h' c).trans (P.card_le hx)
  orient := topOrient
    (fun s => if (P.vertexFinset.filter (f · ∈ s)).image f = s
      then P.label (P.vertexFinset.filter (f · ∈ s)) else none) c
    fun s => P.orient (P.vertexFinset.filter (f · ∈ s)) *
      relabelSign f (P.vertexFinset.filter (f · ∈ s))
  orient_eq_one := topOrient_eq_one _ _ _

/-- The simplices of either complex; on a common simplex the data of the first are used. -/
def union (P Q : StratifiedComplex L c) : StratifiedComplex L c where
  label s := (P.label s).or (Q.label s)
  label_empty := by simp [P.label_empty, Q.label_empty]
  finite_faces := (P.finite_faces.union Q.finite_faces).subset fun s hs => by
    simpa using hs
  isSome_of_subset s t hs hts ht := by
    simp only [Option.isSome_or, Bool.or_eq_true] at hs ⊢
    exact hs.imp (P.isSome_of_subset · hts ht) (Q.isSome_of_subset · hts ht)
  card_le s x hx := by
    cases hP : P.label s <;> simp [hP] at hx
    · exact Q.card_le hx
    · exact P.card_le (hx ▸ hP)
  orient s := if (P.label s).isSome then P.orient s else Q.orient s
  orient_eq_one s h := by
    split_ifs with hP
    · exact P.orient_eq_one s fun x hx => h x (by simp [hx])
    · exact Q.orient_eq_one s fun x hx => h x (by simp [Option.not_isSome_iff_eq_none.1 hP, hx])

/-- The link of the vertex `v`: a stratum of the complex meets it in one of the same index, and
the sign of a simplex `u` is that of `u` followed by `v`. -/
def link (P : StratifiedComplex L c) (v : ℕ) : StratifiedComplex L (c + 1) where
  label u := if v ∈ u ∨ u = ∅ then none else P.label (insert v u)
  label_empty := by simp
  finite_faces := by
    refine (P.vertexFinset.powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq] at hu
    split_ifs at hu with h
    · simp at hu
    · simpa using (subset_insert v u).trans (subset_vertexFinset hu)
  isSome_of_subset s t hs hts ht := by
    split_ifs at hs with h
    · simp at hs
    · rw [if_neg fun h' => h'.elim (fun h' => h (.inl (hts h'))) ht.ne_empty]
      exact P.isSome_of_subset hs (insert_subset_insert v hts) (insert_nonempty v t)
  card_le u x hx := by
    split_ifs at hx with h
    have h' := P.card_le hx
    rw [card_insert_of_notMem fun hv => h (.inl hv)] at h'
    omega
  orient := topOrient (fun u => if v ∈ u ∨ u = ∅ then none else P.label (insert v u)) (c + 1)
    fun u => P.orient (insert v u) * shuffleSign u {v}
  orient_eq_one := topOrient_eq_one _ _ _

/-- The underlying manifold as a complex with the bulk label only: top simplices keep their
signs. -/
def underlying (P : StratifiedComplex L c) : StratifiedComplex (bulkLabels.{u} n) c where
  label s := (P.label s).map fun _ => ⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩
  label_empty := by simp [P.label_empty]
  finite_faces := by simpa using P.finite_faces
  isSome_of_subset s t hs hts ht := by simpa using P.isSome_of_subset (by simpa using hs) hts ht
  card_le s x hx := by
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
    have := P.card_le hy
    have := y.1.is_le
    simp only [Fin.val_last]
    omega
  orient := topOrient (fun s => (P.label s).map fun _ =>
    (⟨Fin.last n, ⟨⟨⟩, rfl⟩⟩ : Σ i, bulkLabels.{u} n i)) c P.orient
  orient_eq_one := topOrient_eq_one _ _ _

/-- The vertices `p` with `2 * p` in `u`. -/
def evenPart (u : Finset ℕ) : Finset ℕ := (u.filter fun w => w % 2 = 0).image (· / 2)

/-- The vertices `v` with `2 * v + 1` in `u`. -/
def oddPart (u : Finset ℕ) : Finset ℕ := (u.filter fun w => w % 2 = 1).image (· / 2)

theorem subset_of_parts {u : Finset ℕ} {A B : Finset ℕ} (hA : evenPart u ⊆ A)
    (hB : oddPart u ⊆ B) : u ⊆ A.image (2 * ·) ∪ B.image (2 * · + 1) := by
  intro w hw
  rcases Nat.mod_two_eq_zero_or_one w with h | h
  · exact mem_union_left _ (mem_image.2
      ⟨w / 2, hA (mem_image.2 ⟨w, mem_filter.2 ⟨hw, h⟩, rfl⟩), by omega⟩)
  · exact mem_union_right _ (mem_image.2
      ⟨w / 2, hB (mem_image.2 ⟨w, mem_filter.2 ⟨hw, h⟩, rfl⟩), by omega⟩)

/-- The simplices of the boundary of the simplex on `0, …, a` joined with those of `S`, the first
put at even and the second at odd numbers; here `a + c` is one more than the index of `x`, and
there are none if `c` is larger than that. -/
def joinLabel (c : ℕ) (x : Σ i, L i) (S : StratifiedComplex L (x.1 + 1)) (u : Finset ℕ) :
    Option (Σ i, L i) :=
  if u = ∅ ∨ ¬ evenPart u ⊂ range (x.1 + 1 - c + 1) ∨ (x.1 : ℕ) + 1 < c then none
  else if oddPart u = ∅ then some x else S.label (oddPart u)

/-- The join of a plain sphere of dimension `a - 1` in the stratum of `x` with the sphere `S`,
where `a = i + 1 - c` for the index `i` of `x`: the link, in a complex of shift `c - 1`, of a
vertex in a stratum of label `x` whose transverse sphere is `S`.
With `o` the sign of the plain sphere, `α` a listing of one of its facets and `β` one of a top
simplex of a stratum of `S`, `α` has its sign and `β` followed by `α` the negative of the product
of the two signs: a stratum of the cone on `S` times a stratum is oriented by the stratum of `S`,
then the outward direction, then the stratum. -/
def joinSphere (c : ℕ) (x : Σ i, L i) (o : ℤˣ) (S : StratifiedComplex L (x.1 + 1)) :
    StratifiedComplex L c where
  label := joinLabel c x S
  label_empty := by simp [joinLabel]
  finite_faces := by
    refine ((((range (x.1 + 1 - c + 1)).image (2 * ·)) ∪
      S.vertexFinset.image (2 * · + 1)).powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq, joinLabel] at hu
    split_ifs at hu with h h'
    · simp at hu
    all_goals simp only [not_or, not_not] at h
    all_goals refine mem_powerset.2 (subset_of_parts h.2.1.1 ?_)
    · simp [h']
    · exact subset_vertexFinset hu
  isSome_of_subset s t hs hts ht := by
    simp only [joinLabel] at hs ⊢
    have hE : evenPart t ⊆ evenPart s := image_subset_image (filter_subset_filter _ hts)
    have hO : oddPart t ⊆ oddPart s := image_subset_image (filter_subset_filter _ hts)
    split_ifs at hs with h h'
    · simp at hs
    all_goals simp only [not_or, not_not] at h
    all_goals rw [if_neg (not_or.2
      ⟨ht.ne_empty, not_or.2 ⟨not_not.2 (lt_of_le_of_lt hE h.2.1), h.2.2⟩⟩)]
    · rw [if_pos (subset_empty.1 (h' ▸ hO))]; simp
    · split_ifs with h''
      · simp
      · exact S.isSome_of_subset hs hO (nonempty_iff_ne_empty.2 h'')
  card_le u y hy := by
    simp only [joinLabel] at hy
    have h2 : u.card ≤ (evenPart u).card + (oddPart u).card :=
      (card_le_card (subset_of_parts subset_rfl subset_rfl)).trans
        ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    split_ifs at hy with h h'
    all_goals simp only [not_or, not_not] at h
    all_goals obtain ⟨-, hlt, hc⟩ := h
    all_goals have h1 := card_lt_card hlt
    · obtain rfl := Option.some_inj.1 hy
      rw [h', card_empty] at h2
      rw [card_range] at h1
      omega
    · have h3 := S.card_le hy
      rw [card_range] at h1
      omega
  orient := topOrient (joinLabel c x S) c fun u =>
    o * (-1) ^ ((range (x.1 + 1 - c + 1) \ evenPart u).sum id) *
      (if oddPart u = ∅ then 1 else -(S.orient (oddPart u))) *
      shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·))
  orient_eq_one := topOrient_eq_one _ _ _

/-- The cone on the link of the vertex `v` of `M`, with apex `0` and the vertex `w` of the link
at `w + 1`, in the strata of the product of `M` with an interval.  A top simplex of a stratum
followed by the apex has `κ` times the sign of the same simplex followed by `v` in `M`: this is
the link of an end vertex of a bordism, `κ` being `-1` at an incoming and `1` at an outgoing
end. -/
def endCone (M : StratifiedComplex L (c + 1)) (v : ℕ) (κ : ℤˣ) : StratifiedComplex L (c + 1) where
  label u := if u = ∅ ∨ v ∈ (u.erase 0).image (· - 1) then none
    else M.label (insert v ((u.erase 0).image (· - 1)))
  label_empty := by simp
  finite_faces := by
    refine ((insert 0 (M.vertexFinset.image (· + 1))).powerset.finite_toSet).subset fun u hu => ?_
    simp only [Set.mem_ofPred_eq] at hu
    split_ifs at hu with h
    · simp at hu
    · refine mem_powerset.2 fun w hw => ?_
      by_cases hw0 : w = 0
      · simp [hw0]
      · exact mem_insert_of_mem (mem_image.2 ⟨w - 1, subset_vertexFinset hu
          (mem_insert_of_mem (mem_image.2 ⟨w, mem_erase.2 ⟨hw0, hw⟩, rfl⟩)), by omega⟩)
  isSome_of_subset s t hs hts ht := by
    have hsub := image_subset_image (f := fun w => w - 1) (erase_subset_erase 0 hts)
    split_ifs at hs with h
    · simp at hs
    · rw [if_neg fun h' => h'.elim ht.ne_empty fun h' => h (.inr (hsub h'))]
      exact M.isSome_of_subset hs (insert_subset_insert v hsub) (insert_nonempty _ _)
  card_le u x hx := by
    split_ifs at hx with h
    have h' := M.card_le hx
    have hinj : Set.InjOn (fun w => w - 1) (u.erase 0 : Set ℕ) :=
        fun a ha b hb hab => by
      have ha0 := (mem_erase.1 (mem_coe.1 ha)).1
      have hb0 := (mem_erase.1 (mem_coe.1 hb)).1
      have hab' : a - 1 = b - 1 := hab
      omega
    rw [card_insert_of_notMem fun hv => h (.inr hv), card_image_of_injOn hinj] at h'
    have := pred_card_le_card_erase (a := 0) (s := u)
    omega
  orient := topOrient (fun u => if u = ∅ ∨ v ∈ (u.erase 0).image (· - 1) then none
      else M.label (insert v ((u.erase 0).image (· - 1)))) (c + 1)
    fun u => κ * M.orient (insert v ((u.erase 0).image (· - 1))) *
      shuffleSign ((u.erase 0).image (· - 1)) {v} * (-1) ^ ((u.erase 0).card)
  orient_eq_one := topOrient_eq_one _ _ _

/-- The vertices of `P` at which the coordinates `w` do not vanish. -/
def support (P : StratifiedComplex L c) (w : ℕ → ℝ) : Finset ℕ :=
  P.vertexFinset.filter fun v => w v ≠ 0

/-- The points of the realisation: non-negative barycentric coordinates of sum one supported on
a simplex. -/
def points (P : StratifiedComplex L c) : Set (ℕ → ℝ) :=
  {w | (∀ v, 0 ≤ w v) ∧ (∀ v, v ∉ P.vertexFinset → w v = 0) ∧ P.support w ∈ P.faces ∧
    ∑ v ∈ P.vertexFinset, w v = 1}

/-- The realisation of a complex. -/
abbrev Space (P : StratifiedComplex L c) : Type := P.points

/-- The index and label of the stratum of a point of the realisation. -/
def labelAt (P : StratifiedComplex L c) (x : P.Space) : Option (Σ i, L i) :=
  P.label (P.support x.1)

/-- The determinant of the barycentric coordinates of `k` points of the simplex `s` with respect
to its `k` vertices listed increasingly. -/
def frameDet {k : ℕ} (s : Finset ℕ) (hs : s.card = k) (p : Fin k → ℕ → ℝ) : ℝ :=
  (Matrix.of fun a b => p a (s.orderEmbOfFin hs b)).det

/-- The map `f` is affine on the convex hull of the points `p`. -/
def IsAffineOnHull {P Q : StratifiedComplex L c} (f : P.Space → Q.Space) {k : ℕ}
    (p : Fin k → P.Space) : Prop :=
  ∀ w ∈ stdSimplex ℝ (Fin k), ∃ x : P.Space,
    x.1 = ∑ a, w a • (p a).1 ∧ (f x).1 = ∑ a, w a • (f (p a)).1

/-- An isomorphism of two complexes that triangulate stratified polyhedra with oriented, labelled
strata (`DefectTQFT.StratifiedComplex`, of one shift): a piecewise linear homeomorphism of the
realisations, which need not map simplices to simplices, that keeps the index and label of every
point and, read on tuples of points on which it is affine, the orientation of every stratum, which
is carried by the simplices top in their stratum.

See more: standard textbooks
Convention: isomorphisms are piecewise linear, standing for stratified diffeomorphism of complexes modelled on defect data; orientations live on, and are compared on, the simplices top in their stratum (dim i − c for index i, shift c) alone; no smoothness on the strata is asked. -/
structure Iso (P Q : StratifiedComplex L c) where
  /-- The homeomorphism of the realisations. -/
  toHomeomorph : P.Space ≃ₜ Q.Space
  isPL : ∀ x, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ toHomeomorph) x
  isPL_symm : ∀ y, PL.IsAffineSelectionAt Subtype.val (Subtype.val ∘ toHomeomorph.symm) y
  labelAt_eq : ∀ x, Q.labelAt (toHomeomorph x) = P.labelAt x
  orientation_eq : ∀ (s t : Finset ℕ) (k : ℕ) (hs : s.card = k) (ht : t.card = k)
    (p : Fin k → P.Space), P.IsTop s → Q.IsTop t → (∀ a, P.support (p a).1 ⊆ s) →
    (∀ a, Q.support (toHomeomorph (p a)).1 ⊆ t) → IsAffineOnHull toHomeomorph p →
    frameDet s hs (fun a => (p a).1) ≠ 0 →
    frameDet t ht (fun a => (toHomeomorph (p a)).1) ≠ 0 →
    0 < ((P.orient s : ℤ) : ℝ) * frameDet s hs (fun a => (p a).1) *
      (((Q.orient t : ℤ) : ℝ) * frameDet t ht fun a => (toHomeomorph (p a)).1)

/-- The coordinates that weights on the vertices in `s` give after the marking `f`. -/
def markPoint (f : ℕ → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (u : ℕ) : ℝ :=
  ∑ v ∈ s.filter (f · = u), w v

/-- The isomorphism `e` is the identity on the simplices of `B`, which lie in the two complexes
through the markings `f` and `f'` of their vertices. -/
def Iso.Fixes {P Q : StratifiedComplex L c} (e : Iso P Q) (B : Set (Finset ℕ)) (f f' : ℕ → ℕ) :
    Prop :=
  ∀ s ∈ B, ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → ∑ v ∈ s, w v = 1 →
    ∃ x : P.Space, x.1 = markPoint f s w ∧ (e.toHomeomorph x).1 = markPoint f' s w

/-- Stratified piecewise linear homeomorphism. -/
def Equivalent (P Q : StratifiedComplex L c) : Prop :=
  Nonempty (Iso P Q)

/-- Stratified piecewise linear homeomorphism that is the identity on the simplices of `B`, seen
in each complex through a marking of their vertices. -/
def EquivalentRel (B : Set (Finset ℕ)) (P Q : StratifiedComplex L c × (ℕ → ℕ)) : Prop :=
  ∃ e : Iso P.1 Q.1, e.Fixes B P.2 Q.2

/-- Classes of stratified complexes under piecewise linear homeomorphism. -/
def Class (L : Fin (n + 1) → Type u) (c : ℕ) : Type u :=
  Quot (Equivalent (L := L) (c := c))

/-- The class of a complex. -/
def Class.mk (P : StratifiedComplex L c) : Class L c := Quot.mk _ P

end StratifiedComplex

end DefectTQFT

end
