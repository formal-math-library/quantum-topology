/-
The space of a disjoint union of two complexes.
-/
import Canon.DefectTQFT.Bord.Monoidal
import Canon.Lemmas.DefectTQFT.Bord.Disjoint
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.CompositeHalves

/-!
# The space of a disjoint union of complexes

With the vertices of the first complex numbered evenly and those of the second oddly, the space of
the union is the disjoint union of the two spaces, the strata and stars those of the summands,
and isomorphisms of the summands give one of the union.

## Main definitions and results

* `FieldTheoryResults.RTDefect.sumComplex`, `FieldTheoryResults.RTDefect.evenPoint`, `FieldTheoryResults.RTDefect.oddPoint`:
  the union and its two summands.
* `FieldTheoryResults.RTDefect.sumSpace`: the homeomorphism.
* `FieldTheoryResults.RTDefect.exists_iso_sum`: isomorphisms of unions.
-/

open Finset Function DefectTQFT DefectTQFT.StratifiedComplex

noncomputable section

universe u

namespace FieldTheoryResults.RTDefect

variable {n c : ℕ} {L : Fin (n + 1) → Type u} (P Q : StratifiedComplex L c)

/-- The union with even numbers for the first complex and odd ones for the second. -/
abbrev sumComplex : StratifiedComplex L c := (P.map (2 * ·)).union (Q.map (2 * · + 1))

/-- The simplices of the first summand. -/
theorem image_even_mem_sumComplex : ∀ s ∈ P.faces, s.image (2 * ·) ∈ (sumComplex P Q).faces :=
  fun s hs => (Sub.union_left _ _).mem_faces ((mem_faces_map (injOn_two_mul _)).2 ⟨s, hs, rfl⟩)

/-- The simplices of the second summand. -/
theorem image_odd_mem_sumComplex :
    ∀ s ∈ Q.faces, s.image (2 * · + 1) ∈ (sumComplex P Q).faces := fun s hs =>
  (Sub.union_right_of_disjoint (disjoint_map_two P Q)).mem_faces
    ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨s, hs, rfl⟩)

/-- The first summand in the union. -/
def evenPoint : P.Space → (sumComplex P Q).Space :=
  markedPoint (injOn_two_mul _) (image_even_mem_sumComplex P Q)

/-- The second summand in the union. -/
def oddPoint : Q.Space → (sumComplex P Q).Space :=
  markedPoint (injOn_two_mul_add_one _) (image_odd_mem_sumComplex P Q)

/-- The strata of the first summand. -/
theorem labelAt_evenPoint (x : P.Space) :
    (sumComplex P Q).labelAt (evenPoint P Q x) = P.labelAt x :=
  ((Sub.union_left _ _).labelAt_point (pushPoint (injOn_two_mul _) x)).trans
    (labelAt_pushPoint _ x)

/-- The strata of the second summand. -/
theorem labelAt_oddPoint (x : Q.Space) :
    (sumComplex P Q).labelAt (oddPoint P Q x) = Q.labelAt x :=
  ((Sub.union_right_of_disjoint (disjoint_map_two P Q)).labelAt_point
    (pushPoint (injOn_two_mul_add_one _) x)).trans (labelAt_pushPoint _ x)

/-- The two summands have no common point. -/
theorem evenPoint_ne_oddPoint (x : P.Space) (y : Q.Space) :
    evenPoint P Q x ≠ oddPoint P Q y := fun h => by
  classical
  obtain ⟨v, hv⟩ := nonempty_of_mem_faces x.2.2.2.1
  have hv' : v ∈ P.vertices := mem_vertices_of_mem x.2.2.2.1 hv
  have h1 : (evenPoint P Q x).1 (2 * v) = x.1 v := markedPoint_apply _ _ x hv'
  have h2 : (oddPoint P Q y).1 (2 * v) = 0 :=
    sum_eq_zero fun u hu => absurd (mem_filter.1 hu).2 (fun he => by simp only at he; omega)
  rw [h, h2] at h1
  exact (ne_zero_iff_mem_support x v).2 hv h1.symm

/-- A point of the union is in one of the summands. -/
theorem surjective_elim_points :
    Surjective (Sum.elim (evenPoint P Q) (oddPoint P Q)) := fun z => by
  classical
  rcases (faces_union _ _).subset z.2.2.2.1 with h | h
  · obtain ⟨t, ht, hts⟩ := (mem_faces_map (injOn_two_mul _)).1 h
    obtain ⟨x, hx⟩ := exists_markedPoint_eq (injOn_two_mul _)
      (image_even_mem_sumComplex P Q) z ht hts.ge
    exact ⟨.inl x, hx⟩
  · obtain ⟨t, ht, hts⟩ := (mem_faces_map (injOn_two_mul_add_one _)).1 h
    obtain ⟨x, hx⟩ := exists_markedPoint_eq (injOn_two_mul_add_one _)
      (image_odd_mem_sumComplex P Q) z ht hts.ge
    exact ⟨.inr x, hx⟩

/-- **The space of the union is the disjoint union of the spaces.** -/
def sumSpace : P.Space ⊕ Q.Space ≃ₜ (sumComplex P Q).Space :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (Sum.elim (evenPoint P Q) (oddPoint P Q))
    ⟨Injective.sumElim (injective_markedPoint _ _) (injective_markedPoint _ _)
      (evenPoint_ne_oddPoint P Q), surjective_elim_points P Q⟩)
    ((continuous_markedPoint _ _).sumElim (continuous_markedPoint _ _))

variable {P Q}

/-- A vertex of the first summand keeps its star and label. -/
theorem link_even {v : ℕ} (hv : v ∈ P.vertices) :
    (sumComplex P Q).link (2 * v) = (P.link v).map (2 * ·) ∧
      (sumComplex P Q).label {2 * v} = P.label {v} := by
  classical
  have hQ : 2 * v ∉ (Q.map (2 * · + 1)).vertices := fun h => by
    rw [StratifiedComplex.vertices_map (injOn_two_mul_add_one _)] at h
    obtain ⟨w, -, hw⟩ := h
    simp only at hw
    omega
  refine ⟨by rw [link_union_left_of_notMem hQ, link_map (f := (2 * ·)) (injOn_two_mul _) hv], ?_⟩
  have h := label_map_image (P := P) (f := (2 * ·)) (injOn_two_mul _)
    (s := {v}) (singleton_subset_iff.2 (StratifiedComplex.mem_vertexFinset.2 hv))
  rw [image_singleton] at h
  exact ((Sub.union_left _ _).label_eq _ ((mem_faces_map (injOn_two_mul _)).2
    ⟨{v}, hv, image_singleton _ _⟩)).trans h

/-- A vertex of the second summand keeps its star and label. -/
theorem link_odd {v : ℕ} (hv : v ∈ Q.vertices) :
    (sumComplex P Q).link (2 * v + 1) = (Q.link v).map (2 * · + 1) ∧
      (sumComplex P Q).label {2 * v + 1} = Q.label {v} := by
  classical
  have hP : 2 * v + 1 ∉ (P.map (2 * ·)).vertices := fun h => by
    rw [StratifiedComplex.vertices_map (injOn_two_mul _)] at h
    obtain ⟨w, -, hw⟩ := h
    simp only at hw
    omega
  refine ⟨by rw [link_union_right_of_notMem hP,
    link_map (f := (2 * · + 1)) (injOn_two_mul_add_one _) hv], ?_⟩
  have h := label_map_image (P := Q) (f := (2 * · + 1)) (injOn_two_mul_add_one _)
    (s := {v}) (singleton_subset_iff.2 (StratifiedComplex.mem_vertexFinset.2 hv))
  rw [image_singleton] at h
  exact ((Sub.union_right_of_disjoint (disjoint_map_two P Q)).label_eq _
    ((mem_faces_map (injOn_two_mul_add_one _)).2 ⟨{v}, hv, image_singleton _ _⟩)).trans h

/-- Two markings of the first summand of a union that agree on it have one point. -/
theorem markPoint_evenPoint {f g : ℕ → ℕ} (h : ∀ v ∈ P.vertices, f (2 * v) = g v) (x : P.Space) :
    markPoint f (sumComplex P Q).vertexFinset (evenPoint P Q x).1 =
      markPoint g P.vertexFinset x.1 := by
  classical
  refine (markPoint_markPoint fun v _ hne => subset_vertexFinset
    (image_even_mem_sumComplex P Q _ x.2.2.2.1)
    (mem_image_of_mem _ ((ne_zero_iff_mem_support x v).1 hne))).trans ?_
  exact funext fun p => Finset.sum_congr (Finset.filter_congr fun v hv => by
    simp only [comp_apply, h v (StratifiedComplex.mem_vertexFinset.1 hv)]) fun _ _ => rfl

/-- Two markings of the second summand of a union that agree on it have one point. -/
theorem markPoint_oddPoint {f g : ℕ → ℕ} (h : ∀ v ∈ Q.vertices, f (2 * v + 1) = g v)
    (x : Q.Space) :
    markPoint f (sumComplex P Q).vertexFinset (oddPoint P Q x).1 =
      markPoint g Q.vertexFinset x.1 := by
  classical
  refine (markPoint_markPoint fun v _ hne => subset_vertexFinset
    (image_odd_mem_sumComplex P Q _ x.2.2.2.1)
    (mem_image_of_mem _ ((ne_zero_iff_mem_support x v).1 hne))).trans ?_
  exact funext fun p => Finset.sum_congr (Finset.filter_congr fun v hv => by
    simp only [comp_apply, h v (StratifiedComplex.mem_vertexFinset.1 hv)]) fun _ _ => rfl

/-- **Isomorphisms of the summands give one of the union**, point by point. -/
theorem exists_iso_sum {P' Q' : StratifiedComplex L c} (e₁ : Iso P P') (e₂ : Iso Q Q') :
    ∃ a : Iso (sumComplex P Q) (sumComplex P' Q'),
      (∀ x, a.toHomeomorph (evenPoint P Q x) = evenPoint P' Q' (e₁.toHomeomorph x)) ∧
      ∀ y, a.toHomeomorph (oddPoint P Q y) = oddPoint P' Q' (e₂.toHomeomorph y) := by
  classical
  obtain ⟨i, hi⟩ := exists_iso_map P (injOn_two_mul _)
  obtain ⟨i', hi'⟩ := exists_iso_map P' (injOn_two_mul _)
  obtain ⟨j, hj⟩ := exists_iso_map Q (injOn_two_mul_add_one _)
  obtain ⟨j', hj'⟩ := exists_iso_map Q' (injOn_two_mul_add_one _)
  have hne : ∀ (A B : StratifiedComplex L c) (y : (A.map (2 * ·)).Space)
      (z : (B.map (2 * · + 1)).Space), y.1 ≠ z.1 := fun A B y z h => by
    obtain ⟨p, rfl⟩ := pushPoint_surjective (injOn_two_mul _) y
    obtain ⟨q, rfl⟩ := pushPoint_surjective (injOn_two_mul_add_one _) z
    exact evenPoint_ne_oddPoint A B p q (Subtype.ext h)
  obtain ⟨a, ha₁, ha₂⟩ := exists_iso_of_cover (Sub.union_left _ _)
    (Sub.union_right_of_disjoint (disjoint_map_two P Q)) (Sub.union_left _ _)
    (Sub.union_right_of_disjoint (disjoint_map_two P' Q'))
    (i.symm.trans (e₁.trans i')) (j.symm.trans (e₂.trans j'))
    (faces_union _ _).subset (faces_union _ _).subset
    (fun y z h => absurd h (hne P Q y z)) fun y z h => absurd h (hne P' Q' y z)
  refine ⟨a, fun x => ?_, fun y => ?_⟩
  · refine (ha₁ (pushPoint (injOn_two_mul _) x)).trans (Subtype.ext ?_)
    show (i'.toHomeomorph (e₁.toHomeomorph (i.toHomeomorph.symm _))).1 = _
    rw [show pushPoint (injOn_two_mul _) x = i.toHomeomorph x from Subtype.ext (hi x).symm,
      Homeomorph.symm_apply_apply, hi']
    rfl
  · refine (ha₂ (pushPoint (injOn_two_mul_add_one _) y)).trans (Subtype.ext ?_)
    show (j'.toHomeomorph (e₂.toHomeomorph (j.toHomeomorph.symm _))).1 = _
    rw [show pushPoint (injOn_two_mul_add_one _) y = j.toHomeomorph y from
      Subtype.ext (hj y).symm, Homeomorph.symm_apply_apply, hj']
    rfl

end FieldTheoryResults.RTDefect

end
