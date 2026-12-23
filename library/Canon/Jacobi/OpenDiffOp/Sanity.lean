import Canon.Jacobi.OpenDiffOp
import Canon.Jacobi.Wheeling.Sanity
import Canon.Lemmas.Jacobi.GlueStrut
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.VertexFree
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# Tests for the diagrammatic differential operator of a series of open diagrams

* The pieces of the grading by the number of legs: the class of a diagram lies in the piece of
  its number of legs, the unit in the piece `0`, the strut in the piece `2`, the wheel with `n`
  spokes in the piece `n`; the strut is not a combination of diagrams without legs.
* On the class of a diagram the operator of a series is the sum of the operators of its terms
  up to any place that is at least the number of legs: a combination of diagrams with more legs
  than the diagram acts on it by zero, so only finitely many terms matter.
* A series with one term, in place `n`, acts as the operator of that term: for the class of a
  diagram `C` with `n` legs this is the sum over the ways of gluing all legs of `C` to distinct
  legs of the argument, and it vanishes on the diagrams with fewer than `n` legs. The empty
  diagram acts as the identity.
* The operator is additive and homogeneous in the series.
* Values: the strut acts by zero on the strut, where gluing closes a circle, and sends two
  struts to eight struts; the series of the empty diagram and the strut sends two struts to
  themselves plus eight struts.
* The wheeling map is the operator of the wheels element, read as a series graded by legs.
-/

namespace Jacobi

namespace OpenDiffOpSanity

open WheelingSanity

section Grading

variable (k : Type*) [CommRing k]

/-- Property. The class of an open diagram lies in the piece of its number of legs. -/
theorem of_mem_legsPart (D : TangleDiagram Unit) :
    TangleSpace.of k _ D ∈ OpenSpace.legsPart k (Fintype.card D.L) :=
  Submodule.subset_span ⟨D, rfl, rfl⟩

/-- Example. The strut has two legs. -/
theorem of_strut_mem_legsPart :
    TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ∈
      OpenSpace.legsPart k 2 :=
  Submodule.subset_span ⟨SmallDiagram.strut, rfl, rfl⟩

/-- Example. The wheel with `n` spokes has `n` legs. -/
theorem wheel_mem_legsPart (n : ℕ) : wheel k n ∈ OpenSpace.legsPart k n :=
  Submodule.subset_span ⟨wheelDiagram n, Fintype.card_fin n, rfl⟩

/-- Counterexample. Over a non-trivial ring the strut is not a combination of diagrams without
legs: the functional that counts the diagrams with two legs and no trivalent vertices vanishes
on those and takes the value `1` on the strut. -/
theorem of_strut_notMem_legsPart_zero [Nontrivial k] :
    TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut ∉
      OpenSpace.legsPart k 0 := by
  intro h
  have hle : OpenSpace.legsPart k 0 ≤
      LinearMap.ker (TangleSpace.vertexFree k (fun _ : Unit => SiteKind.asterisk) 2) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, TangleSpace.vertexFree_of,
      if_neg (fun h => by omega)]
  have h1 := hle h
  rw [LinearMap.mem_ker, TangleSpace.vertexFree_of, if_pos ⟨rfl, rfl⟩] at h1
  exact one_ne_zero h1

/-- Property. A combination of diagrams with as many trivalent vertices as legs, `d` of each,
lies in the piece `d` of the grading by legs. -/
theorem mem_legsPart_of_mem_span_balanced {d : ℕ} {x : OpenSpace k}
    (hx : x ∈ Submodule.span k {x | ∃ C : TangleDiagram Unit,
      Fintype.card C.V = d ∧ Fintype.card C.L = d ∧ x = TangleSpace.of k _ C}) :
    x ∈ OpenSpace.legsPart k d :=
  Submodule.span_mono (by rintro _ ⟨C, -, hL, hC⟩; exact ⟨C, hL, hC⟩) hx

end Grading

section Operator

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- Example. The empty diagram, the unit of the algebra of open diagrams, has no legs. -/
theorem one_mem_legsPart : (1 : OpenSpace k) ∈ OpenSpace.legsPart k 0 :=
  Submodule.subset_span ⟨TangleDiagram.empty Unit, rfl, OpenSpace.one_def k⟩

/-- Property. A combination of diagrams with `n` legs acts by zero on a diagram with fewer than
`n` legs. -/
theorem diffOp_eq_zero_of_mem_legsPart {n : ℕ} {c : OpenSpace k}
    (hc : c ∈ OpenSpace.legsPart k n) (D : TangleDiagram Unit) (h : D.numLegs () < n) :
    diffOp k () (Or.inl rfl) c
      (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) D) = 0 := by
  have hle : OpenSpace.legsPart k n ≤ LinearMap.ker ((diffOp k () (Or.inl rfl)).flip
      (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) D)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C, hC, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, diffOp_of_of]
    exact TangleDiagram.diffOp_eq_zero_of_numLegs_lt C D k _ () (hC ▸ h)
  exact hle hc

/-- Value. On the class of a diagram the operator of a series is the sum of the operators of
its terms up to any place `N` that is at least the number of legs of the diagram: the later
terms act by zero, so that only finitely many terms of the series matter. -/
theorem openDiffOp_of (C : GradedCompletion.space (OpenSpace.legsPart k))
    (D : TangleDiagram Unit) {N : ℕ} (hN : D.numLegs () ≤ N) :
    openDiffOp k C (TangleSpace.of k _ D) =
      ∑ n ∈ Finset.range (N + 1), diffOp k () (Or.inl rfl) (C.1 n) (TangleSpace.of k _ D) := by
  rw [openDiffOp, TangleSpace.lift_of, openDiffOpUpTo, LinearMap.sum_apply]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
  exact diffOp_eq_zero_of_mem_legsPart k (C.2 n) D (by simpa using hn)

/-- Value. A series with one term, in place `n`, acts as the operator of that term: this is the
operator of a diagram, or of a combination of diagrams, with `n` legs. -/
theorem openDiffOp_of_single {n : ℕ} (C : GradedCompletion.space (OpenSpace.legsPart k))
    (hC : ∀ m, m ≠ n → C.1 m = 0) : openDiffOp k C = diffOp k () (Or.inl rfl) (C.1 n) := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [openDiffOp_of k C D (le_max_left (D.numLegs ()) n), Finset.sum_eq_single n]
  · intro m _ hm
    rw [hC m hm, map_zero, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_max_right _ _))) h

/-- Example. For every combination `c` of diagrams with `n` legs there is the series with the
one term `c`, in place `n`. -/
theorem exists_single {n : ℕ} {c : OpenSpace k} (hc : c ∈ OpenSpace.legsPart k n) :
    ∃ C : GradedCompletion.space (OpenSpace.legsPart k), C.1 n = c ∧ ∀ m, m ≠ n → C.1 m = 0 := by
  refine ⟨⟨fun m => if m = n then c else 0, fun d => ?_⟩, if_pos rfl, fun m hm => if_neg hm⟩
  show (if d = n then c else 0) ∈ OpenSpace.legsPart k d
  by_cases h : d = n
  · subst h
    rw [if_pos rfl]
    exact hc
  · rw [if_neg h]
    exact Submodule.zero_mem _

/-- Value. The operator of the class of a diagram `C₀` on the class of a diagram `D` is the sum,
over the ways of gluing all the legs of `C₀` to distinct legs of `D`, of the classes of the
diagrams obtained, those with a connected component without legs left out. -/
theorem openDiffOp_of_of (C₀ D : TangleDiagram Unit)
    (C : GradedCompletion.space (OpenSpace.legsPart k))
    (hC₀ : C.1 (Fintype.card C₀.L) = TangleSpace.of k _ C₀)
    (hC : ∀ m, m ≠ Fintype.card C₀.L → C.1 m = 0) :
    openDiffOp k C (TangleSpace.of k _ D) =
      ∑ φ : C₀.L ↪ D.L,
        if h : C₀.GlueAdmissible D φ then
          TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) (C₀.glueInto D φ h)
        else 0 := by
  rw [openDiffOp_of_single k C hC, hC₀]
  exact diffOp_of_of_open k C₀ D

/-- Value. The operator of a diagram with `n` legs vanishes on the diagrams with fewer than `n`
legs. -/
theorem openDiffOp_of_eq_zero_of_numLegs_lt {n : ℕ}
    (C : GradedCompletion.space (OpenSpace.legsPart k)) (hC : ∀ m, m ≠ n → C.1 m = 0)
    (D : TangleDiagram Unit) (h : D.numLegs () < n) :
    openDiffOp k C (TangleSpace.of k _ D) = 0 := by
  rw [openDiffOp_of_single k C hC]
  exact diffOp_eq_zero_of_mem_legsPart k (C.2 n) D h

/-- Value. The empty diagram acts as the identity, also on the empty diagram. -/
theorem openDiffOp_eq_id (C : GradedCompletion.space (OpenSpace.legsPart k))
    (hC₀ : C.1 0 = 1) (hC : ∀ m, m ≠ 0 → C.1 m = 0) : openDiffOp k C = LinearMap.id := by
  rw [openDiffOp_of_single k C hC, hC₀]
  exact diffOp_one_eq_id k () (Or.inl rfl)

/-- Property. The operator is additive in the series. -/
theorem openDiffOp_add (C C' : GradedCompletion.space (OpenSpace.legsPart k)) :
    openDiffOp k (C + C') = openDiffOp k C + openDiffOp k C' := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [LinearMap.add_apply, openDiffOp_of k _ D le_rfl, openDiffOp_of k C D le_rfl,
    openDiffOp_of k C' D le_rfl, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Submodule.coe_add, Pi.add_apply, map_add, LinearMap.add_apply]

/-- Property. The operator is homogeneous in the series. -/
theorem openDiffOp_smul (r : k) (C : GradedCompletion.space (OpenSpace.legsPart k)) :
    openDiffOp k (r • C) = r • openDiffOp k C := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [LinearMap.smul_apply, openDiffOp_of k _ D le_rfl, openDiffOp_of k C D le_rfl,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Submodule.coe_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply]

/-- Value. For `n > 0` the operator of a combination of diagrams with `n` legs vanishes on
every diagram with at most `n` legs, not only on those with fewer: if all the legs were glued, a
circle would close or no leg would remain. So the operator vanishes on the diagrams with no
more legs than its own, except for the empty diagram, which acts as the identity. -/
theorem openDiffOp_of_eq_zero_of_card_le {n : ℕ} (hn : 0 < n)
    (C : GradedCompletion.space (OpenSpace.legsPart k)) (hC : ∀ m, m ≠ n → C.1 m = 0)
    (D : TangleDiagram Unit) (h : Fintype.card D.L ≤ n) :
    openDiffOp k C (TangleSpace.of k _ D) = 0 := by
  rw [openDiffOp_of_single k C hC]
  have hle : OpenSpace.legsPart k n ≤ LinearMap.ker ((diffOp k () (Or.inl rfl)).flip
      (TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) D)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨C₀, hC₀, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, diffOp_of_of]
    exact GlueSanity.diffOp_eq_zero_of_card_le k _ () C₀ D
      (Fintype.card_pos_iff.mp (hC₀ ▸ hn)) (hC₀ ▸ h)
  exact hle (C.2 n)

/-- Value. A strut glued onto a strut closes a circle: the operator of the strut vanishes on
the strut, although the strut has as many legs as the strut. -/
theorem openDiffOp_strut_strut (C : GradedCompletion.space (OpenSpace.legsPart k))
    (hC : ∀ m, m ≠ 2 → C.1 m = 0) :
    openDiffOp k C (TangleSpace.of k _ SmallDiagram.strut) = 0 :=
  openDiffOp_of_eq_zero_of_card_le k (by norm_num) C hC SmallDiagram.strut (le_refl 2)

/-- Value. The operator of the strut sends two struts to eight struts: of the twelve ways of
gluing the two legs of the strut to two of the four legs, the eight that use both struts count,
and each gives a strut. -/
theorem openDiffOp_strut_parallelChords (C : GradedCompletion.space (OpenSpace.legsPart k))
    (hC₂ : C.1 2 = TangleSpace.of k _ SmallDiagram.strut) (hC : ∀ m, m ≠ 2 → C.1 m = 0) :
    openDiffOp k C (TangleSpace.of k _ SmallDiagram.parallelChords) =
      8 • TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut := by
  rw [openDiffOp_of_single k C hC, hC₂, diffOp_of_of]
  exact SmallDiagram.diffOp_strut_parallelChords k _

/-- Example. The strut, a diagram with two legs, is the only term of a series, in place `2`, and
the operator of this series sends two struts to eight struts. -/
theorem exists_openDiffOp_strut_parallelChords :
    ∃ C : GradedCompletion.space (OpenSpace.legsPart k),
      C.1 2 = TangleSpace.of k _ SmallDiagram.strut ∧
        openDiffOp k C (TangleSpace.of k _ SmallDiagram.parallelChords) =
          8 • TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut := by
  obtain ⟨C, hC₂, hC⟩ := exists_single k (of_strut_mem_legsPart k)
  exact ⟨C, hC₂, openDiffOp_strut_parallelChords k C hC₂ hC⟩

/-- Value. A series with two terms: the empty diagram plus the strut sends two struts to
themselves plus eight struts. -/
theorem openDiffOp_one_add_strut_parallelChords
    (C : GradedCompletion.space (OpenSpace.legsPart k)) (hC₀ : C.1 0 = 1)
    (hC₂ : C.1 2 = TangleSpace.of k _ SmallDiagram.strut)
    (hC : ∀ m, m ≠ 0 → m ≠ 2 → C.1 m = 0) :
    openDiffOp k C (TangleSpace.of k _ SmallDiagram.parallelChords) =
      TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.parallelChords +
        8 • TangleSpace.of k (fun _ : Unit => SiteKind.asterisk) SmallDiagram.strut := by
  have h4 : SmallDiagram.parallelChords.numLegs () ≤ 4 := le_refl 4
  rw [openDiffOp_of k C _ h4]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hC₀, hC 1 (by norm_num) (by norm_num), hC₂, hC 3 (by norm_num) (by norm_num),
    hC 4 (by norm_num) (by norm_num), map_zero, LinearMap.zero_apply, add_zero, add_zero,
    add_zero, diffOp_one_eq_id, LinearMap.id_apply, diffOp_of_of,
    SmallDiagram.diffOp_strut_parallelChords k _]

end Operator

section Wheeling

variable (k : Type*) [Field k] [CharZero k]

/-- Example. The wheels element is a series graded by legs: its term of degree `d` is a
combination of diagrams with `d` legs. -/
theorem exists_series_wheelsElement :
    ∃ C : GradedCompletion.space (OpenSpace.legsPart k),
      ∀ d, C.1 d = GradedCompletion.component _ d (wheelsElement k) :=
  ⟨⟨fun d => GradedCompletion.component _ d (wheelsElement k), fun d =>
    mem_legsPart_of_mem_span_balanced k (component_wheelsElement_mem_balancedPart k d)⟩,
    fun _ => rfl⟩

/-- Example. The wheeling map of the space of open diagrams is the operator of the wheels
element, a series with infinitely many terms. -/
theorem wheelingMap_eq_openDiffOp (C : GradedCompletion.space (OpenSpace.legsPart k))
    (hC : ∀ d, C.1 d = GradedCompletion.component _ d (wheelsElement k)) :
    wheelingMap k () (Or.inl rfl) = openDiffOp k C := by
  refine TangleSpace.hom_ext fun D => ?_
  rw [wheelingMap_of k () (Or.inl rfl) D le_rfl, openDiffOp_of k C D le_rfl]
  exact Finset.sum_congr rfl fun d _ => by rw [hC d]

end Wheeling

end OpenDiffOpSanity

end Jacobi
