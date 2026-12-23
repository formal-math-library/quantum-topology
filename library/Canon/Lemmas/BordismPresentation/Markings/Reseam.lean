/-
Changing the seams of a marking, and the pairs of pants with standard seams.
-/
import Canon.Lemmas.BordismPresentation.Markings.Splice
import Canon.Lemmas.BordismPresentation.Markings.Nonstandard

/-!
# Changing seams

Any choice of seams in every pair of pants gives a marking with the same curves and points.  So
the number of pairs of pants with standard seams in a piece can be changed, while splicing keeps
it inside and outside.

## Main results

* `BordismPresentation.Markings.exists_reseam`
* `BordismPresentation.Markings.exists_forall_isStandardPants`,
  `BordismPresentation.Markings.exists_forall_not_isStandardPants`
* `BordismPresentation.Markings.isStandardPants_iff_of_agreeOutside`
* `BordismPresentation.Markings.isStandardPants_splice_iff`
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface

noncomputable section

namespace BordismPresentation.Markings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M M' N : Marking X} {D : Set (Set S)} {U P : Set S}

/-- Any choice of seams for every pair of pants gives a marking. -/
theorem exists_reseam (M : Marking X) (f : Set S → Set (Set ℂ))
    (hf : ∀ P, IsPants M P → Planar.IsPantsSeams (f P)) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧ ∀ P, IsPants M P →
      ∃ φ, IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 Planar.pantsHoles φ ∧
        φ '' Planar.openHoledDisc 2 Planar.pantsHoles = P ∧
        seamsIn N.seams P = (fun s => φ '' s) '' f P := by
  classical
  choose φ T hφ hP hT hs using fun (P : Set S) (h : IsPants M P) => h.exists_chart
  set G : Set (Set S) := ⋃ (P) (h : IsPants M P), (fun s => φ P h '' s) '' f P with hG
  have hkey : ∀ P (h : IsPants M P), seamsIn G P = (fun s => φ P h '' s) '' f P := by
    intro P h
    refine Subset.antisymm ?_ ?_
    · rintro A ⟨hA, x, hxA, hxP⟩
      obtain ⟨Q, hQ, s, hsQ, rfl⟩ := mem_iUnion₂.1 hA
      suffices e : Q = P by
        subst e
        exact mem_image_of_mem _ hsQ
      rcases (chart_seam (hφ Q hQ) (hP Q hQ) (hf Q hQ) hsQ).1 hxA with hxQ | hxV
      · exact (eq_or_disjoint h hQ).resolve_right fun hd => disjoint_left.1 hd hxQ hxP
      · exact absurd (subset_region h hxP) (notMem_region_of_mem_vertices M hxV)
    · rintro A ⟨s, hsP, rfl⟩
      exact ⟨mem_iUnion₂.2 ⟨P, h, mem_image_of_mem _ hsP⟩,
        (chart_seam (hφ P h) (hP P h) (hf P h) hsP).2.2⟩
  refine ⟨{ M with
    seams := G
    exists_pants := fun x hx => ?_
    seam_meets := fun A hA => ?_ }, rfl, rfl,
    fun P h => ⟨φ P h, hφ P h, hP P h, hkey P h⟩⟩
  · obtain ⟨P, h, hxP⟩ := exists_isPants_mem M (show x ∈ region I M.curves from hx)
    exact ⟨φ P h, f P, hφ P h, (hP P h).symm ▸ hxP, hf P h, by rw [hP P h, hkey P h]⟩
  · obtain ⟨P, h, s, hsP, rfl⟩ := mem_iUnion₂.1 hA
    obtain ⟨y, hy, hyP⟩ := (chart_seam (hφ P h) (hP P h) (hf P h) hsP).2.2
    exact ⟨y, hy, subset_region h hyP⟩

/-- All seams may be made standard. -/
theorem exists_forall_isStandardPants (M : Marking X) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧
      ∀ P, IsPants N P → IsStandardPants N P := by
  obtain ⟨N, hc, hp, hN⟩ := exists_reseam M (fun _ => Planar.standardSeams)
    fun _ _ => Planar.isPantsSeams_standardSeams
  refine ⟨N, hc, hp, fun P hP => ?_⟩
  obtain ⟨φ, hφ, hφP, hs⟩ := hN P (show IsCutComponent I M.curves P from hc ▸ hP)
  exact ⟨φ, ⟨hc.symm ▸ hp.symm ▸ hφ, hφP.symm ▸ hs⟩, hφP⟩

/-- All seams may be made not standard. -/
theorem exists_forall_not_isStandardPants (M : Marking X) :
    ∃ N : Marking X, N.curves = M.curves ∧ N.points = M.points ∧
      ∀ P, IsPants N P → ¬ IsStandardPants N P := by
  obtain ⟨N, hc, hp, hN⟩ := exists_reseam M (fun _ => Planar.encirclingSeams)
    fun _ _ => Planar.isPantsSeams_encirclingSeams
  refine ⟨N, hc, hp, fun P hP => ?_⟩
  obtain ⟨φ, hφ, hφP, hs⟩ := hN P (show IsCutComponent I M.curves P from hc ▸ hP)
  exact not_isStandardPants_of_encircling (hc.symm ▸ hp.symm ▸ hφ) hφP hs

/-- A pair of pants of the outer marking off the piece is one of the spliced marking. -/
theorem isPants_splice_outside (h : Compatible D U M N) (hP : IsPants M P)
    (hPU : Disjoint P U) : IsPants (splice h) P :=
  h.isCutComponent_outside hP hPU

/-- A pair of pants of the inner marking inside the piece is one of the spliced marking. -/
theorem isPants_splice_inside (h : Compatible D U M N) (hP : IsPants N P) (hPU : P ⊆ U) :
    IsPants (splice h) P :=
  h.isCutComponent_inside hP hPU

/-- Outside the piece standard seams stay standard. -/
theorem isStandardPants_splice_outside (h : Compatible D U M N) (hP : IsPants M P)
    (hPU : Disjoint P U) (hs : IsStandardPants M P) : IsStandardPants (splice h) P := by
  obtain ⟨φ, ⟨hφ, hφs⟩, hφP⟩ := hs
  refine ⟨φ, ⟨h.isPieceChart_outside hP hPU hφ hφP Planar.isPantsSeams_standardSeams, ?_⟩, hφP⟩
  rw [hφP] at hφs ⊢
  exact (h.seamsIn_outside hP hPU).trans hφs

/-- Inside the piece standard seams stay standard. -/
theorem isStandardPants_splice_inside (h : Compatible D U M N) (hP : IsPants N P) (hPU : P ⊆ U)
    (hs : IsStandardPants N P) : IsStandardPants (splice h) P := by
  obtain ⟨φ, ⟨hφ, hφs⟩, hφP⟩ := hs
  refine ⟨φ, ⟨h.isPieceChart_inside hP hPU hφ hφP Planar.isPantsSeams_standardSeams, ?_⟩, hφP⟩
  rw [hφP] at hφs ⊢
  exact (Compatible.seamsIn_inside hPU).trans hφs

/-- Markings which agree outside a piece have the same pairs of pants off it, and these have
standard seams in both or in neither. -/
theorem isStandardPants_iff_of_agreeOutside (hM : Marking.AgreeOutside U M M')
    (hPU : Disjoint P U) :
    (IsPants M P ↔ IsPants M' P) ∧
      (IsPants M P ∧ IsStandardPants M P ↔ IsPants M' P ∧ IsStandardPants M' P) := by
  have key : ∀ {A B : Marking X}, Marking.AgreeOutside U A B → IsPants A P →
      IsPants B P ∧ (IsStandardPants A P → IsStandardPants B P) := fun {A B} hAB hP => by
    have h := compatible_of_agreeOutside hAB
    have e : splice h = B := splice_eq_of_agreeOutside h hAB rfl rfl rfl
    exact ⟨e ▸ isPants_splice_outside h hP hPU,
      fun hs => e ▸ isStandardPants_splice_outside h hP hPU hs⟩
  have hM' : Marking.AgreeOutside U M' M :=
    ⟨hM.2.1, hM.1, hM.2.2.1.symm, hM.2.2.2.1.symm, hM.2.2.2.2.symm⟩
  exact ⟨⟨fun hP => (key hM hP).1, fun hP => (key hM' hP).1⟩,
    fun ⟨hP, hs⟩ => ⟨(key hM hP).1, (key hM hP).2 hs⟩,
    fun ⟨hP, hs⟩ => ⟨(key hM' hP).1, (key hM' hP).2 hs⟩⟩

/-- Inside the piece the spliced marking has the pairs of pants of the inner one, with standard
seams in both or in neither. -/
theorem isStandardPants_splice_iff (h : Compatible D U M N) (hPU : P ⊆ U) :
    (IsPants (splice h) P ↔ IsPants N P) ∧
      (IsPants (splice h) P ∧ IsStandardPants (splice h) P ↔
        IsPants N P ∧ IsStandardPants N P) := by
  obtain ⟨hc, hp, hs⟩ := splice_inside h
  have h' : Compatible D U N (splice h) := by
    refine ⟨h.cut, h.right, h.subset_curves, fun c hc => ?_⟩
    have hd : Disjoint c U :=
      (curve_subset_or_disjoint h.adapted.1 (h.left hc)).resolve_left (h.not_subset hc)
    rw [← h.points_eq c hc]
    show c ∩ M.points = c ∩ (M.points \ U ∪ N.points ∩ U)
    ext x
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    exact ⟨fun ⟨a, b⟩ => ⟨a, Or.inl ⟨b, disjoint_left.1 hd a⟩⟩, fun ⟨a, b⟩ =>
      ⟨a, b.elim And.left fun e => absurd e.2 (disjoint_left.1 hd a)⟩⟩
  have e : splice h' = N :=
    splice_eq_of_agreeOutside h' ⟨h.adapted.2, h.adapted.2, rfl, rfl, rfl⟩ hc hp hs
  refine ⟨⟨fun hP => e ▸ isPants_splice_inside h' hP hPU,
      fun hP => isPants_splice_inside h hP hPU⟩, ?_, ?_⟩
  · rintro ⟨hP, hst⟩
    exact ⟨e ▸ isPants_splice_inside h' hP hPU,
      e ▸ isStandardPants_splice_inside h' hP hPU hst⟩
  · rintro ⟨hP, hst⟩
    exact ⟨isPants_splice_inside h hP hPU, isStandardPants_splice_inside h hP hPU hst⟩

end BordismPresentation.Markings
