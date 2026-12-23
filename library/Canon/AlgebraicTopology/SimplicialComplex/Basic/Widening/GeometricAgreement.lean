import Canon.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Set.Card
import Canon.Models.SimplicialComplex.AffineSimplexVertices
import Canon.Models.SimplicialComplex.FilledTriangle

namespace SimplicialComplexAgreement

open Geometry Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The encoding of a simplex by its vertex set is faithful: two faces of a complex with the same
convex hull (the same simplex as a point set, as the print reads a simplex) are the same face.
So the print's collection `C` of simplices is the image of `K.faces` under `s ↦ convexHull ℝ ↑s`,
one simplex for each face.
See more: Carqueville, Runkel, Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1,
pdf p. 40.
Catalogue: qt-def-simplicial-complex-2. -/
theorem convexHull_injOn_faces (K : SimplicialComplex ℝ E) :
    Set.InjOn (fun s : Finset E => convexHull ℝ (s : Set E)) K.faces := by
  intro s hs t ht h
  simp only at h
  exact Finset.Subset.antisymm ((K.face_subset_face_iff hs ht).1 h.le)
    ((K.face_subset_face_iff ht hs).1 h.ge)

/-- The print's clause (2) in its sharp form, for two faces `s`, `t` of a complex: either the
vertex sets are disjoint and the two simplices do not meet, or `s ∩ t` is a face and the two
simplices meet exactly in the simplex spanned by `s ∩ t`, a face of both.
See more: Carqueville, Runkel, Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1,
pdf p. 40.
Catalogue: qt-def-simplicial-complex-2. -/
theorem inter_eq_empty_or_common_face [DecidableEq E] (K : SimplicialComplex ℝ E)
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    (s ∩ t = ∅ ∧ Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E))) ∨
      (s ∩ t ∈ K.faces ∧
        convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) = convexHull ℝ ((s ∩ t : Finset E) :
          Set E)) := by
  have hi := K.convexHull_inter_convexHull hs ht
  by_cases hn : (s ∩ t).Nonempty
  · refine Or.inr ⟨K.down_closed hs inter_subset_left hn, ?_⟩
    rw [hi, coe_inter]
  · have he : s ∩ t = ∅ := Finset.not_nonempty_iff_eq_empty.1 hn
    refine Or.inl ⟨he, Set.disjoint_iff_inter_eq_empty.2 ?_⟩
    rw [hi, ← coe_inter, he, coe_empty, convexHull_empty]

/-- Agreement with the print: a collection `C` of vertex sets is the face set of a finite Mathlib
complex exactly when `C` is finite, each member spans a simplex (it is nonempty and affinely
independent), (1) every nonempty subset of a member (a face of its simplex) is a member, and
(2) any two simplices of `C` either do not meet or meet in a common face: the simplex spanned by a
nonempty vertex set `u` contained in both vertex sets.
See more: Carqueville, Runkel, Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1,
pdf p. 40.
Catalogue: qt-def-simplicial-complex-2. -/
theorem exists_faces_eq_iff (C : Set (Finset E)) :
    (∃ K : SimplicialComplex ℝ E, K.faces = C ∧ K.faces.Finite) ↔
      C.Finite ∧ (∀ s ∈ C, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E)) ∧
        (∀ s ∈ C, ∀ t ⊆ s, t.Nonempty → t ∈ C) ∧
        (∀ s ∈ C, ∀ t ∈ C,
          Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∨
            ∃ u : Finset E, u.Nonempty ∧ u ⊆ s ∧ u ⊆ t ∧
              convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
                convexHull ℝ (u : Set E)) := by
  classical
  constructor
  · rintro ⟨K, rfl, hK⟩
    refine ⟨hK, fun s hs => ⟨K.nonempty_of_mem_faces hs, K.indep hs⟩,
      fun s hs t hts htn => K.down_closed hs hts htn, fun s hs t ht => ?_⟩
    rcases inter_eq_empty_or_common_face K hs ht with ⟨-, hd⟩ | ⟨hst, he⟩
    · exact Or.inl hd
    · exact Or.inr ⟨s ∩ t, K.nonempty_of_mem_faces hst, inter_subset_left, inter_subset_right,
        he⟩
  · rintro ⟨hC, hind, hdown, hglue⟩
    refine ⟨{ faces := C
              isRelLowerSet_faces := fun s hs => ⟨(hind s hs).1, fun t hts htn => hdown s hs t
                hts htn⟩
              indep := fun hs => (hind _ hs).2
              inter_subset_convexHull := fun {s t} hs ht => ?_ }, rfl, hC⟩
    rcases hglue s hs t ht with hd | ⟨u, -, hus, hut, he⟩
    · rw [Set.disjoint_iff_inter_eq_empty.1 hd]
      exact Set.empty_subset _
    · rw [he]
      exact convexHull_mono (Set.subset_inter (coe_subset.2 hus) (coe_subset.2 hut))

/-- Clause (2) of the source's definition, in the reading formalized here: two simplices `σ`
and `σ′` either have disjoint convex hulls or meet in a common face, where the face of `σ` is
the simplex spanned by a nonempty part `u` of the vertex set of `σ`, and the face of `σ′` the
simplex spanned by a nonempty part `u′` of the vertex set of `σ′`, with no assumption that
`u = u′`. A collection `C` of vertex sets is the face set of a finite Mathlib complex exactly
when it is finite, each member spans a simplex, clause (1) holds, and clause (2) holds in this
reading. (The two faces are then the same: a simplex determines its vertices.)
See more: Carqueville, Runkel, Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1,
pdf p. 40.
Catalogue: qt-def-simplicial-complex-2. -/
theorem exists_faces_eq_iff_face_of_each (C : Set (Finset E)) :
    (∃ K : SimplicialComplex ℝ E, K.faces = C ∧ K.faces.Finite) ↔
      C.Finite ∧ (∀ s ∈ C, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → E)) ∧
        (∀ s ∈ C, ∀ t ⊆ s, t.Nonempty → t ∈ C) ∧
        (∀ s ∈ C, ∀ t ∈ C,
          Disjoint (convexHull ℝ (s : Set E)) (convexHull ℝ (t : Set E)) ∨
            (∃ u : Finset E, u.Nonempty ∧ u ⊆ s ∧
              convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) = convexHull ℝ (u : Set E)) ∧
            (∃ u : Finset E, u.Nonempty ∧ u ⊆ t ∧
              convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) =
                convexHull ℝ (u : Set E))) := by
  rw [exists_faces_eq_iff]
  refine and_congr_right fun _ => and_congr_right fun hind => and_congr_right fun _ => ?_
  refine forall₂_congr fun s hs => forall₂_congr fun t _ => or_congr_right ?_
  constructor
  · rintro ⟨u, hu, hus, hut, he⟩
    exact ⟨⟨u, hu, hus, he⟩, u, hu, hut, he⟩
  · rintro ⟨⟨u, hu, hus, he⟩, u', -, hu't, he'⟩
    have hui : AffineIndependent ℝ ((↑) : u → E) := (hind s hs).2.mono (coe_subset.2 hus)
    exact ⟨u, hu, hus,
      (AffineSimplexVertices.subset_of_convexHull_eq hui (he.symm.trans he')).trans hu't, he⟩

/-- The filled triangle (the standard `2`-simplex `Δ²` with all of its faces) is a finite
complex in the print's sense: its face set is finite and has exactly seven members (three
vertices, three edges, one triangle).
See more: Carqueville, Runkel, Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1,
pdf p. 40.
Catalogue: qt-def-simplicial-complex-2. -/
theorem filledTriangle_faces_finite_and_ncard :
    FilledTriangleModel.filledTriangle.faces.Finite ∧
      FilledTriangleModel.filledTriangle.faces.ncard = 7 := by
  classical
  have hf : FilledTriangleModel.filledTriangle.faces =
      ((FilledTriangleModel.vertexSet.powerset.erase ∅ : Finset (Finset (Fin 3 → ℝ))) :
        Set (Finset (Fin 3 → ℝ))) := by
    rw [FilledTriangleModel.filledTriangle_faces, coe_erase]
  rw [hf, Set.ncard_coe_finset, card_erase_of_mem (empty_mem_powerset _), card_powerset,
    FilledTriangleModel.card_vertexSet]
  exact ⟨Finset.finite_toSet _, rfl⟩

/-- A non-example: the two overlapping segments `[0, 2]` and `[1, 3]` of the real line, with
their end points, are no simplicial complex, since they meet in `[1, 2]`, which is not a face of
either.
See more: Carqueville, Runkel, Schaumann, Orbifolds of n-dimensional defect TQFTs, §3.1,
pdf p. 40.
Catalogue: qt-def-simplicial-complex-2. -/
theorem not_exists_faces_eq_overlapping_segments :
    ¬ ∃ K : SimplicialComplex ℝ ℝ,
      ({0, 2} : Finset ℝ) ∈ K.faces ∧ ({1, 3} : Finset ℝ) ∈ K.faces := by
  classical
  rintro ⟨K, h02, h13⟩
  have hi := K.convexHull_inter_convexHull h02 h13
  have hmem : (3 / 2 : ℝ) ∈ convexHull ℝ ((({0, 2} : Finset ℝ)) : Set ℝ) ∩
      convexHull ℝ ((({1, 3} : Finset ℝ)) : Set ℝ) := by
    rw [coe_pair, coe_pair, convexHull_pair, convexHull_pair, segment_eq_Icc (by norm_num),
      segment_eq_Icc (by norm_num)]
    constructor <;> constructor <;> norm_num
  have hempty : ((({0, 2} : Finset ℝ)) : Set ℝ) ∩ ((({1, 3} : Finset ℝ)) : Set ℝ) = ∅ := by
    ext x
    simp only [coe_pair, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl) <;> norm_num
  rw [hi, hempty, convexHull_empty] at hmem
  exact hmem

end SimplicialComplexAgreement
