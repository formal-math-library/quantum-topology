import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.SemifreeModule

/-!
# Free modules over the ground ring

A free semifree module over the ground ring, with generators in prescribed degrees, has zero
differential: its homology in degree `n` is free on the generators of degree `n`.

## Main results

* `DerivedGeometry.DGExamples.groundFree_homologyVanishes_iff`: it vanishes in degree `n` exactly
  when no generator has degree `n`;
* `DerivedGeometry.DGExamples.groundFree_hasFiniteHomology_iff`: it is finitely generated exactly
  when finitely many generators have degree `n`;
* `DerivedGeometry.DGExamples.groundFree_isCoherent_iff`: it is coherent exactly when there are
  finitely many generators.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DGExamples

variable (k : Type u) [CommRing k] {ι : Type u} (deg : ι → ℤ)

/-- The free module over the ground ring on generators of the given degrees. -/
noncomputable abbrev groundFree : SemifreeModule (groundAlgebra k).obj :=
  SemifreeModule.free (groundAlgebra k).obj deg

/-- Its differential is zero. -/
theorem groundFree_d (x : (groundFree k deg).toDGModule.carrier) :
    (groundFree k deg).toDGModule.d x = 0 := by
  change ι →₀ (groundAlgebra k).obj.carrier at x
  change SemifreeModule.extendD (groundAlgebra k).obj (fun _ : ι => 0) x = 0
  induction x using Finsupp.induction_linear with
  | zero => exact map_zero _
  | add p q hp hq => rw [map_add, hp, hq, add_zero]
  | single i c =>
    refine (SemifreeModule.extendD_single _ i c).trans ?_
    rw [smul_zero, add_zero, show (groundAlgebra k).obj.d c = 0 from rfl, Finsupp.single_zero]

/-- The cycles of degree `n` are the combinations of generators of that degree. -/
theorem groundFree_mem_cycles_iff {n : ℤ} {x : ι →₀ k} :
    x ∈ (groundFree k deg).toDGModule.cycles n ↔ ∀ i, deg i ≠ n → x i = 0 := by
  constructor
  · intro hx i hi
    exact eq_zero_of_mem_groundDeg k (n := n - deg i) (by omega) (hx.1 i)
  · intro h
    refine ⟨fun i => ?_, groundFree_d k deg x⟩
    change x i ∈ groundDeg k (n - deg i)
    by_cases hi : deg i = n
    · simp [groundDeg, hi]
    · rw [h i hi]
      exact zero_mem _

/-- There are no boundaries but zero. -/
theorem groundFree_boundaries (n : ℤ) : (groundFree k deg).toDGModule.boundaries n = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, -, rfl⟩
  exact groundFree_d k deg x

/-- The homology vanishes in the degrees without generators, and in those alone. -/
theorem groundFree_homologyVanishes_iff [Nontrivial k] (n : ℤ) :
    (groundFree k deg).toDGModule.HomologyVanishes n ↔ ∀ i, deg i ≠ n := by
  classical
  rw [DGModule.HomologyVanishes, groundFree_boundaries, le_bot_iff, AddSubgroup.eq_bot_iff_forall]
  constructor
  · intro h i hi
    have hx : (Finsupp.single i (1 : k)) ∈ (groundFree k deg).toDGModule.cycles n :=
      (groundFree_mem_cycles_iff k deg).2 fun j hj =>
        Finsupp.single_eq_of_ne (by rintro rfl; exact hj hi)
    exact one_ne_zero (α := k)
      (Finsupp.single_eq_same.symm.trans
        (DFunLike.congr_fun (show Finsupp.single i (1 : k) = 0 from h _ hx) i))
  · intro h x hx
    change ι →₀ k at x
    exact Finsupp.ext fun i => (groundFree_mem_cycles_iff k deg).1 hx i (h i)

/-- The homology is finitely generated exactly when finitely many generators have that degree. -/
theorem groundFree_hasFiniteHomology_iff [Nontrivial k] (n : ℤ) :
    (groundFree k deg).toDGModule.HasFiniteHomology n ↔ {i | deg i = n}.Finite := by
  classical
  constructor
  · rintro ⟨s, -, hs⟩
    by_contra hinf
    obtain ⟨i, hi, hi'⟩ := (Set.not_finite.1 hinf).exists_notMem_finset
      (s.biUnion fun y => (show ι →₀ k from y).support)
    have hx : (Finsupp.single i (1 : k)) ∈ (groundFree k deg).toDGModule.cycles n :=
      (groundFree_mem_cycles_iff k deg).2 fun j hj =>
        Finsupp.single_eq_of_ne (by rintro rfl; exact hj hi)
    let K : AddSubgroup (ι →₀ k) := (Finsupp.applyAddHom (M := k) i).ker
    have hle : ∀ z ∈ (groundFree k deg).toDGModule.cycles n, (show ι →₀ k from z) ∈ K := by
      intro z hz
      have hz' := hs hz
      rw [groundFree_boundaries, sup_bot_eq] at hz'
      refine (AddSubgroup.closure_le (K := (show AddSubgroup
        (groundFree k deg).toDGModule.carrier from K))).2 ?_ hz'
      rintro _ ⟨a, -, -, w, hw, rfl⟩
      have h0 : (show ι →₀ k from w) i = 0 := Finsupp.notMem_support_iff.1 fun h =>
        hi' (Finset.mem_biUnion.2 ⟨w, hw, h⟩)
      show (show k from a) * (show ι →₀ k from w) i = 0
      rw [h0, mul_zero]
    exact one_ne_zero (α := k) (Finsupp.single_eq_same.symm.trans (hle _ hx))
  · intro h
    refine ⟨h.toFinset.image fun i => (Finsupp.single i (1 : k) :), ?_, fun x hx => ?_⟩
    · intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hy
      exact (groundFree_mem_cycles_iff k deg).2 fun j hj =>
        Finsupp.single_eq_of_ne (by rintro rfl; exact hj (h.mem_toFinset.1 hi))
    · change ι →₀ k at x
      refine AddSubgroup.mem_sup_left ?_
      rw [← x.sum_single]
      refine sum_mem fun i hi => AddSubgroup.subset_closure ⟨x i, by simp [groundDeg], rfl,
        _, Finset.mem_image.2 ⟨i, h.mem_toFinset.2 ?_, rfl⟩, ?_⟩
      · by_contra hne
        exact Finsupp.mem_support_iff.1 hi ((groundFree_mem_cycles_iff k deg).1 hx i hne)
      · exact Finsupp.ext fun j => by
          change x i * (Finsupp.single i (1 : k)) j = Finsupp.single i (x i) j
          rcases eq_or_ne i j with rfl | hij
          · simp
          · simp [Finsupp.single_eq_of_ne hij.symm]

/-- A free module over the ground ring is coherent exactly when it has finitely many
generators. -/
theorem groundFree_isCoherent_iff [Nontrivial k] :
    (groundFree k deg).toDGModule.IsCoherent ↔ Finite ι := by
  simp only [DGModule.IsCoherent, groundFree_homologyVanishes_iff,
    groundFree_hasFiniteHomology_iff]
  constructor
  · rintro ⟨⟨a, b, hab⟩, hfin⟩
    refine Set.finite_univ_iff.1 (((Set.finite_Icc a b).biUnion fun n _ => hfin n).subset
      fun i _ => ?_)
    refine Set.mem_biUnion (x := deg i) ?_ rfl
    by_contra h
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    exact hab (deg i) h i rfl
  · intro _
    obtain ⟨a, ha⟩ := (Set.finite_range deg).bddBelow
    obtain ⟨b, hb⟩ := (Set.finite_range deg).bddAbove
    refine ⟨⟨a, b, fun n hn i hi => ?_⟩, fun n => Set.toFinite _⟩
    have := ha ⟨i, rfl⟩
    have := hb ⟨i, rfl⟩
    omega

end DerivedGeometry.DGExamples
