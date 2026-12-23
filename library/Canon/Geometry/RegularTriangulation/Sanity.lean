/-
Tests of regular triangulations.
-/
import Canon.Geometry.RegularTriangulation
import Canon.Lemmas.Geometry.RegularSubdivision
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Tests of regular triangulations

* `isRegularTriangulation_simplex`: a simplex is triangulated by itself, whatever its dimension.
* `isRegularTriangulation_segment_iff`: three points of a line have exactly two regular
  triangulations, the long segment and the two short ones.
* `not_isRegularTriangulation_segment`: the empty set, a part of the segment and the undivided
  configuration are none.
* `IsRegularTriangulation.subdivision`: covering and intersection in common faces.
* `IsRegularTriangulation.subset`, `IsRegularTriangulation.affineIndependent`: the members are
  affinely independent sets of points of the configuration, of its dimension.
* `isRegularTriangulation_line_iff`: two points in the plane, which do not span it, have one
  regular triangulation, their segment; `affineSpan_eq_top_of_mem`: for a spanning configuration
  the members span the space.
-/

noncomputable section

open Set

namespace Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The members are sets of points of the configuration. -/
theorem IsRegularTriangulation.subset {A : Set E} {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) {F : Set E} (hF : F ∈ R) : F ⊆ A := by
  obtain ⟨-, h, -, rfl⟩ := hR
  obtain ⟨f, -, rfl, -⟩ := hF
  exact fun p hp => hp.1

/-- The members are affinely independent and have the affine span of the configuration. -/
theorem IsRegularTriangulation.affineIndependent {A : Set E} {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) {F : Set E} (hF : F ∈ R) :
    AffineIndependent ℝ ((↑) : F → E) ∧ affineSpan ℝ F = affineSpan ℝ A := by
  obtain ⟨-, h, hsimp, rfl⟩ := hR
  exact ⟨hsimp F hF, hF.choose_spec.2.2⟩

/-- For a configuration that spans the space the members span it. -/
theorem IsRegularTriangulation.affineSpan_eq_top_of_mem {A : Set E} {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) (hA : affineSpan ℝ A = ⊤) {F : Set E} (hF : F ∈ R) :
    affineSpan ℝ F = ⊤ :=
  (hR.affineIndependent hF).2.trans hA

/-- A simplex, of whatever dimension, is triangulated by itself. -/
theorem isRegularTriangulation_simplex {A : Set E} (hA : AffineIndependent ℝ ((↑) : A → E))
    (hfin : A.Finite) : IsRegularTriangulation A {A} := by
  have key : ∀ F, IsLowerFacet A 0 F ↔ F = A := by
    intro F
    constructor
    · rintro ⟨f, -, rfl, hF⟩
      ext p
      refine ⟨fun h => h.1, fun hp => ⟨hp, ?_⟩⟩
      by_contra hfp
      have hsub : {q ∈ A | f q = (0 : E → ℝ) q} ⊆ (↑) '' {q : A | q ≠ ⟨p, hp⟩} := by
        rintro q ⟨hq, hfq⟩
        exact ⟨⟨q, hq⟩, fun h => hfp (by
          have e : q = p := congrArg Subtype.val h
          exact e ▸ hfq), rfl⟩
      have hmem := affineSpan_mono ℝ hsub (hF ▸ subset_affineSpan ℝ A hp)
      exact hA.notMem_affineSpan_sdiff ⟨p, hp⟩ univ
        (affineSpan_mono ℝ (by rintro _ ⟨q, hq, rfl⟩; exact ⟨q, ⟨mem_univ q, hq⟩, rfl⟩) hmem)
    · rintro rfl
      exact ⟨AffineMap.const ℝ E 0, fun p _ => le_refl _, by simp, rfl⟩
  refine ⟨hfin, 0, fun F hF => (key F).1 hF ▸ hA, ?_⟩
  ext F
  exact (key F).symm

section Segment

/-- An affine function on the line. -/
private def line (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ :=
  a • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ b

private theorem line_apply (a b x : ℝ) : line a b x = a * x + b := by
  simp [line]

private theorem eq_line (f : ℝ →ᵃ[ℝ] ℝ) (x : ℝ) : f x = f.linear 1 * x + f 0 := by
  have h := f.map_vadd 0 x
  have hl : f.linear x = x * f.linear 1 := by rw [← smul_eq_mul, ← map_smul]; simp
  simp only [vadd_eq_add, add_zero] at h
  rw [h, hl]; ring

private theorem span_top_of_two {F : Set ℝ} {p q : ℝ} (hp : p ∈ F) (hq : q ∈ F) (h : p ≠ q) :
    affineSpan ℝ F = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have := AffineMap.lineMap_mem ((x - p) / (q - p)) (subset_affineSpan ℝ F hp)
    (subset_affineSpan ℝ F hq)
  rwa [show AffineMap.lineMap p q ((x - p) / (q - p)) = x by
    have : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp [AffineMap.lineMap_apply_ring', div_mul_cancel₀ _ this]] at this

private theorem two_of_span_top {F : Set ℝ} (h : affineSpan ℝ F = ⊤) :
    ∃ p ∈ F, ∃ q ∈ F, p ≠ q := by
  by_contra hne
  push Not at hne
  rcases F.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp at h
  have hsub : F ⊆ {p} := fun q hq => (hne p hp q hq).symm
  have h1 := affineSpan_mono ℝ hsub (h ▸ AffineSubspace.mem_top ℝ ℝ (p + 1))
  rw [AffineSubspace.mem_affineSpan_singleton] at h1
  linarith

private theorem independent_pair {p q : ℝ} (h : p ≠ q) :
    AffineIndependent ℝ ((↑) : ({p, q} : Set ℝ) → ℝ) := by
  have := (affineIndependent_of_ne ℝ h).range
  rwa [Matrix.range_cons_cons_empty] at this

private theorem not_independent_three :
    ¬ AffineIndependent ℝ ((↑) : ({0, 1, 2} : Set ℝ) → ℝ) := by
  intro h
  refine h.notMem_affineSpan_sdiff ⟨1, by norm_num⟩ univ ?_
  have hs := span_top_of_two
    (F := (↑) '' (univ \ {(⟨1, by norm_num⟩ : ({0, 1, 2} : Set ℝ))}))
    (p := 0) (q := 2) ⟨⟨0, by norm_num⟩, by simp [Subtype.ext_iff], rfl⟩
    ⟨⟨2, by norm_num⟩, by simp [Subtype.ext_iff], rfl⟩ (by norm_num)
  rw [hs]; trivial

private theorem span_segment : affineSpan ℝ ({0, 1, 2} : Set ℝ) = ⊤ :=
  span_top_of_two (p := 0) (q := 2) (by simp) (by simp) (by norm_num)

private theorem lowerFacets_segment (h : ℝ → ℝ) :
    (h 1 > (h 0 + h 2) / 2 → ∀ F, IsLowerFacet {0, 1, 2} h F ↔ F = {0, 2}) ∧
    (h 1 < (h 0 + h 2) / 2 → ∀ F, IsLowerFacet {0, 1, 2} h F ↔ F = {0, 1} ∨ F = {1, 2}) ∧
    (h 1 = (h 0 + h 2) / 2 → IsLowerFacet {0, 1, 2} h {0, 1, 2}) := by
  have hsplit : ∀ (f : ℝ →ᵃ[ℝ] ℝ) (F : Set ℝ), F = {p ∈ ({0, 1, 2} : Set ℝ) | f p = h p} →
      affineSpan ℝ F = ⊤ → (∀ p ∈ ({0, 1, 2} : Set ℝ), f p ≤ h p) →
      f 0 ≤ h 0 ∧ f 1 ≤ h 1 ∧ f 2 ≤ h 2 ∧ f 1 = (f 0 + f 2) / 2 ∧
        ((f 0 = h 0 ∧ f 1 = h 1) ∨ (f 1 = h 1 ∧ f 2 = h 2) ∨ (f 0 = h 0 ∧ f 2 = h 2)) := by
    rintro f F rfl hs hle
    refine ⟨hle 0 (by simp), hle 1 (by simp), hle 2 (by simp), ?_, ?_⟩
    · rw [eq_line f 1, eq_line f 2]; ring
    · obtain ⟨p, ⟨hp, hfp⟩, q, ⟨hq, hfq⟩, hpq⟩ := two_of_span_top hs
      simp only [mem_insert_iff, mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first
          | exact absurd rfl hpq
          | tauto
  refine ⟨fun hd F => ⟨?_, ?_⟩, fun hd F => ⟨?_, ?_⟩, fun hd => ?_⟩
  · rintro ⟨f, hle, hF, hs⟩
    obtain ⟨h0, h1, h2, hm, hc⟩ := hsplit f F hF (hs.trans span_segment) hle
    subst hF
    have e0 : f 0 = h 0 := by rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    have e2 : f 2 = h 2 := by rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> linarith
    have n1 : f 1 ≠ h 1 := fun e => by linarith
    ext p
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl, hp⟩ <;> simp_all
    · rintro (rfl | rfl) <;> simp_all
  · rintro rfl
    refine ⟨line ((h 2 - h 0) / 2) (h 0), ?_, ?_, (span_top_of_two (p := 0) (q := 2)
      (by simp) (by simp) (by norm_num)).trans span_segment.symm⟩
    · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, line_apply]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · ext p
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, line_apply]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro ⟨rfl | rfl | rfl, hp⟩
        · simp
        · exfalso; linarith
        · simp
  · rintro ⟨f, hle, hF, hs⟩
    obtain ⟨h0, h1, h2, hm, hc⟩ := hsplit f F hF (hs.trans span_segment) hle
    subst hF
    rcases hc with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · refine Or.inl ?_
      have n : f 2 ≠ h 2 := fun e => by linarith
      ext p
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hp⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    · refine Or.inr ?_
      have n : f 0 ≠ h 0 := fun e => by linarith
      ext p
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hp⟩ <;> simp_all
      · rintro (rfl | rfl) <;> simp_all
    · linarith
  · rintro (rfl | rfl)
    · refine ⟨line (h 1 - h 0) (h 0), ?_, ?_, (span_top_of_two (p := 0) (q := 1) (by simp)
        (by simp) (by norm_num)).trans span_segment.symm⟩
      · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, line_apply]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · ext p
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, line_apply]
        constructor
        · rintro (rfl | rfl) <;> simp
        · rintro ⟨rfl | rfl | rfl, hp⟩
          · simp
          · simp
          · exfalso; linarith
    · refine ⟨line (h 2 - h 1) (2 * h 1 - h 2), ?_, ?_, (span_top_of_two (p := 1) (q := 2)
        (by simp) (by simp) (by norm_num)).trans span_segment.symm⟩
      · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, line_apply]
        refine ⟨?_, ?_, ?_⟩ <;> linarith
      · ext p
        simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, line_apply]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨by simp, by ring⟩
          · exact ⟨by simp, by ring⟩
        · rintro ⟨rfl | rfl | rfl, hp⟩
          · exfalso; linarith
          · simp
          · simp
  · refine ⟨line ((h 2 - h 0) / 2) (h 0), ?_, ?_, rfl⟩
    · simp only [mem_insert_iff, mem_singleton_iff, forall_eq_or_imp, forall_eq, line_apply]
      refine ⟨?_, ?_, ?_⟩ <;> linarith
    · ext p
      simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, line_apply]
      constructor
      · rintro (rfl | rfl | rfl)
        · simp
        · exact ⟨by simp, by linarith⟩
        · exact ⟨by simp, by ring⟩
      · exact fun hp => hp.1

/-- **Three points on a line.** Their regular triangulations are the long segment and the two
short segments. -/
theorem isRegularTriangulation_segment_iff (R : Set (Set ℝ)) :
    IsRegularTriangulation {0, 1, 2} R ↔ R = {{0, 2}} ∨ R = {{0, 1}, {1, 2}} := by
  constructor
  · rintro ⟨-, h, hsimp, rfl⟩
    obtain ⟨hgt, hlt, heq⟩ := lowerFacets_segment h
    rcases lt_trichotomy (h 1) ((h 0 + h 2) / 2) with hd | hd | hd
    · exact Or.inr (Set.ext fun F => by simp [hlt hd F])
    · exact absurd (hsimp _ (heq hd)) not_independent_three
    · exact Or.inl (Set.ext fun F => by simp [hgt hd F])
  · rintro (rfl | rfl)
    · have h := (lowerFacets_segment fun x => if x = 1 then 1 else 0).1 (by norm_num)
      refine ⟨Set.toFinite _, fun x => if x = 1 then 1 else 0, fun F hF => ?_, Set.ext fun F => ?_⟩
      rotate_left
      · simpa using (h F).symm
      rw [(h F).1 hF]
      exact independent_pair (by norm_num)
    · have h := (lowerFacets_segment fun x => if x = 1 then -1 else 0).2.1 (by norm_num)
      refine ⟨Set.toFinite _, fun x => if x = 1 then -1 else 0, fun F hF => ?_, Set.ext fun F => ?_⟩
      rotate_left
      · simpa using (h F).symm
      rcases (h F).1 hF with rfl | rfl <;> exact independent_pair (by norm_num)

/-- No segment at all, one short segment alone and the undivided configuration are not regular
triangulations of three points on a line. -/
theorem not_isRegularTriangulation_segment :
    ¬ IsRegularTriangulation ({0, 1, 2} : Set ℝ) ∅ ∧
      ¬ IsRegularTriangulation ({0, 1, 2} : Set ℝ) {{0, 1}} ∧
      ¬ IsRegularTriangulation ({0, 1, 2} : Set ℝ) {{0, 1, 2}} := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [isRegularTriangulation_segment_iff] <;> rintro (h | h)
  · exact (Set.singleton_nonempty _).ne_empty h.symm
  · exact (Set.insert_nonempty _ _).ne_empty h.symm
  · have := Set.ext_iff.1 (Set.singleton_eq_singleton_iff.1 h) 1
    norm_num at this
  · have h12 : ({1, 2} : Set ℝ) ∈ ({{0, 1}} : Set (Set ℝ)) := h.symm ▸ by simp
    have := Set.ext_iff.1 (Set.mem_singleton_iff.1 h12) 0
    norm_num at this
  · have := Set.ext_iff.1 (Set.singleton_eq_singleton_iff.1 h) 1
    norm_num at this
  · have h01 : ({0, 1} : Set ℝ) ∈ ({{0, 1, 2}} : Set (Set ℝ)) := h.symm ▸ by simp
    have := Set.ext_iff.1 (Set.mem_singleton_iff.1 h01) 2
    norm_num at this

/-- Two points in the plane, which do not span it, have exactly one regular triangulation: their
segment. -/
theorem isRegularTriangulation_line_iff (R : Set (Set (Fin 2 → ℝ))) :
    IsRegularTriangulation ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) R ↔
      R = {{![0, 0], ![1, 0]}} := by
  have hne : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := fun h => by simpa using congrFun h 0
  have hind : AffineIndependent ℝ
      ((↑) : ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) → Fin 2 → ℝ) := by
    have := (affineIndependent_of_ne ℝ hne).range
    rwa [Matrix.range_cons_cons_empty] at this
  constructor
  · intro hR
    have hsub : ∀ F ∈ R, F = ({![0, 0], ![1, 0]} : Set (Fin 2 → ℝ)) := fun F hF => by
      refine (hR.subset hF).antisymm fun p hp => ?_
      by_contra hpF
      refine hind.notMem_affineSpan_sdiff ⟨p, hp⟩ univ (affineSpan_mono ℝ ?_
        ((hR.affineIndependent hF).2 ▸ subset_affineSpan ℝ _ hp))
      intro q hq
      exact ⟨⟨q, hR.subset hF hq⟩, ⟨mem_univ _, fun e => hpF (by
        have e' : q = p := congrArg Subtype.val e
        exact e' ▸ hq)⟩, rfl⟩
    obtain ⟨F, hF⟩ := hR.nonempty (insert_nonempty _ _)
    exact Subset.antisymm (fun G hG => hsub G hG) (by rintro G rfl; exact hsub F hF ▸ hF)
  · rintro rfl
    exact isRegularTriangulation_simplex hind (toFinite _)

/-- The integers in the line are an infinite configuration and have no regular triangulation. -/
theorem not_isRegularTriangulation_int (R : Set (Set ℝ)) :
    ¬ IsRegularTriangulation (Set.range fun n : ℤ => (n : ℝ)) R :=
  fun h => (Set.infinite_range_of_injective Int.cast_injective) h.1

end Segment

/-- A regular triangulation is a subdivision into simplices: the hulls cover exactly the hull of
the configuration and two of them meet in their common face. -/
theorem IsRegularTriangulation.subdivision {A : Set E} {R : Set (Set E)}
    (hR : IsRegularTriangulation A R) :
    ⋃ F ∈ R, convexHull ℝ F = convexHull ℝ A ∧
      ∀ F ∈ R, ∀ G ∈ R, convexHull ℝ F ∩ convexHull ℝ G = convexHull ℝ (F ∩ G) :=
  ⟨hR.biUnion_convexHull, fun _ hF _ hG => hR.convexHull_inter hF hG⟩

end Geometry

end
