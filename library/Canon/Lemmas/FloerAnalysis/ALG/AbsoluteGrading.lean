/-
Relatively graded equivalence and equivalence of absolutely graded filtered complexes.
-/
import Canon.Lemmas.FloerAnalysis.ALG.FilteredEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.RelativeGradingLaws
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Mirror.WPower

/-!
# Complexes with an absolute grading

When every relative degree is a difference of values of an integer grading, filtered chain
homotopy equivalence with the relative gradings kept is equivalence of
`GridConcordance.FilteredComplex`es up to one shift of the grading.

## Main results

* `FloerAnalysis.isRelativelyGradedComplex_filteredComplex`: a filtered complex with the relative
  degree `M x - M y` is a relatively graded filtered complex.
* `FloerAnalysis.areFilteredHomotopyEquivalent_of_equivalent`: equivalent filtered complexes are
  equivalent relatively graded ones.
* `FloerAnalysis.exists_equivalent_shiftComplex`: the converse, up to a shift of the grading.
-/

namespace FloerAnalysis

open GridConcordance

/-- A filtered complex with the differences of its Maslov grading as relative degrees is a
relatively graded filtered complex. -/
theorem isRelativelyGradedComplex_filteredComplex (C : FilteredComplex) :
    IsRelativelyGradedComplex C.d (fun x y m => C.maslov x - C.maslov y = m) C.level where
  d_comp_d := C.d_comp_d
  exists_grading := exists_grading_of_laws (fun x => sub_self _) (fun x y m h => by omega)
    fun x y z m n h h' => by omega
  deg_of_mem_support x y hy := by
    have := C.maslov_of_mem_support x y hy
    omega
  level_le_of_mem_support := C.level_le_of_mem_support
  exists_level_le := (Set.finite_range C.level).bddAbove.imp fun _ hs x => hs ⟨x, rfl⟩

/-- Equivalent filtered complexes are equivalent with their relative gradings. -/
theorem areFilteredHomotopyEquivalent_of_equivalent {C C' : FilteredComplex}
    (e : C.Equivalent C') :
    AreFilteredHomotopyEquivalent C.d (fun x y m => C.maslov x - C.maslov y = m) C.level
      C'.d (fun x y m => C'.maslov x - C'.maslov y = m) C'.level := by
  obtain ⟨-, -, f, g, h, h', f1, g1, u1, u1', f2, g2, u2, u2', fd, gd, r, r'⟩ := e
  refine ⟨isRelativelyGradedComplex_filteredComplex C, isRelativelyGradedComplex_filteredComplex C',
    f, g, h, h', fun x x' => C.maslov x = C'.maslov x', fun x x' hx => ⟨?_, ?_⟩,
    fun x' x hx => ⟨?_, ?_⟩, fun x x' y y' m hx hy => by simp only; omega,
    fun x y hy => ⟨?_, ?_⟩, fun x y hy => ⟨?_, ?_⟩, fd, gd, r, r'⟩
  · have := FilteredComplex.maslov_eq_of_mem_support (a := 0) (by simpa using f1) hx
    omega
  · exact FilteredComplex.level_le_of_map_mem f2 hx
  · have := FilteredComplex.maslov_eq_of_mem_support (a := 0) (by simpa using g1) hx
    omega
  · exact FilteredComplex.level_le_of_map_mem g2 hx
  · have := FilteredComplex.maslov_eq_of_mem_support (a := 1) u1 hy
    omega
  · exact FilteredComplex.level_le_of_map_mem u2 hy
  · have := FilteredComplex.maslov_eq_of_mem_support (a := 1) u1' hy
    omega
  · exact FilteredComplex.level_le_of_map_mem u2' hy

/-- Filtered complexes that are equivalent with their relative gradings are equivalent after one
shift of the Maslov grading. -/
theorem exists_equivalent_shiftComplex {C C' : FilteredComplex}
    (e : AreFilteredHomotopyEquivalent C.d (fun x y m => C.maslov x - C.maslov y = m) C.level
      C'.d (fun x y m => C'.maslov x - C'.maslov y = m) C'.level) :
    ∃ c : ℤ, C.Equivalent (shiftComplex C' c 0) := by
  obtain ⟨-, -, f, g, h, h', R, hf, hg, hR, hh, hh', fd, gd, r, r'⟩ := e
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ x x', R x x' → C.maslov x = C'.maslov x' + c := by
    by_cases hne : ∃ x x', R x x'
    · obtain ⟨y, y', hy⟩ := hne
      refine ⟨C.maslov y - C'.maslov y', fun x x' hx => ?_⟩
      have := (hR x x' y y' (C.maslov x - C.maslov y) hx hy).1 rfl
      omega
    · exact ⟨0, fun x x' hx => absurd ⟨x, x', hx⟩ hne⟩
  refine ⟨c, C.isComplex, (shiftComplex C' c 0).isComplex, f, g, h, h', fun j v hv => ?_, fun j v hv => ?_,
    FilteredComplex.mem_grading_of_forall C C h fun x y hy => ?_,
    FilteredComplex.mem_grading_of_forall (shiftComplex C' c 0) (shiftComplex C' c 0) h'
      fun x y hy => ?_,
    FilteredComplex.mem_filtration_of_forall C (shiftComplex C' c 0) f fun x y hy => ?_,
    FilteredComplex.mem_filtration_of_forall (shiftComplex C' c 0) C g fun x y hy => ?_,
    FilteredComplex.mem_filtration_of_forall C C h fun x y hy => (hh x y hy).2,
    FilteredComplex.mem_filtration_of_forall (shiftComplex C' c 0) (shiftComplex C' c 0) h'
      fun x y hy => ?_, fd, gd, r, r'⟩
  · refine add_zero j ▸ FilteredComplex.mem_grading_of_forall C (shiftComplex C' c 0) f
      (fun x y hy => ?_) j v hv
    have := hc x y (hf x y hy).1
    change C'.maslov y + c = C.maslov x + 0
    omega
  · refine add_zero j ▸ FilteredComplex.mem_grading_of_forall (shiftComplex C' c 0) C g
      (fun x y hy => ?_) j v hv
    have := hc y x (hg x y hy).1
    change C.maslov y = C'.maslov x + c + 0
    omega
  · have := (hh x y hy).1
    omega
  · have := (hh' x y hy).1
    change C'.maslov y + c = C'.maslov x + c + 1
    omega
  · have := (hf x y hy).2
    change C'.level y + 0 ≤ C.level x
    omega
  · have := (hg x y hy).2
    change C.level y ≤ C'.level x + 0
    omega
  · exact add_le_add (hh' x y hy).2 le_rfl

end FloerAnalysis
