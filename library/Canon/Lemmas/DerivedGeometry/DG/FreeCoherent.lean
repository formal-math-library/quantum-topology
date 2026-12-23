import Canon.Lemmas.DerivedGeometry.FreeFamilySheaf

/-!
# Coherent free modules have finitely many generators

Over an algebra whose unit is no boundary, a free module on generators of given degrees has homology
in each of these degrees, and that of one degree is finitely generated only when finitely many
generators have this degree.

## Main results

* `DerivedGeometry.finite_of_isCoherent_free`
-/

universe u

open CategoryTheory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {ι : Type u} {deg : ι → ℤ}

/-- A generator of a free module is a cycle. -/
theorem single_mem_cycles_free (i : ι) :
    (Finsupp.single i (1 : A.carrier) : ι →₀ A.carrier) ∈
      (SemifreeModule.free A deg).toDGModule.cycles (deg i) := by
  refine ⟨single_mem_deg_free deg ?_, ?_⟩
  · rw [sub_self]
    exact SetLike.one_mem_graded A.deg
  · exact (free_d_single deg i 1).trans
      ((congrArg _ (DGAlgCat.d_unit A)).trans (Finsupp.single_zero _))

/-- **A coherent free module has finitely many generators**, if the algebra is not zero in
homology. -/
theorem finite_of_isCoherent_free (hA : ∀ b ∈ A.deg 1, A.d b ≠ 1)
    (h : (SemifreeModule.free A deg).toDGModule.IsCoherent) : Finite ι := by
  classical
  have hb (i : ι) {z : ι →₀ A.carrier}
      (hz : z ∈ (SemifreeModule.free A deg).toDGModule.boundaries (deg i)) : z i ≠ 1 := by
    obtain ⟨w, hw, rfl⟩ := hz
    change ι →₀ A.carrier at w
    refine fun e => hA (w i) ?_ ((free_d_apply deg w i).symm.trans e)
    have := hw i
    rwa [show deg i + 1 - (SemifreeModule.free A deg).degree i = 1 from by
      change deg i + 1 - deg i = 1
      ring] at this
  obtain ⟨⟨a, b, hab⟩, hfin⟩ := h
  have hfin (n : ℤ) : {i | deg i = n}.Finite := by
    obtain ⟨s, -, hs⟩ := hfin n
    by_contra hinf
    obtain ⟨i, rfl, hi⟩ := (Set.not_finite.1 hinf).exists_notMem_finset
      (s.biUnion fun y => (show ι →₀ A.carrier from y).support)
    obtain ⟨y, hy, z, hz, e⟩ := AddSubgroup.mem_sup.1 (hs (single_mem_cycles_free i))
    change ι →₀ A.carrier at y z
    have hy : y i = 0 := by
      refine (AddSubgroup.closure_le (K := (show AddSubgroup
        (SemifreeModule.free A deg).toDGModule.carrier from
          (Finsupp.applyAddHom (M := A.carrier) i).ker))).2 ?_ hy
      rintro _ ⟨a, -, -, w, hw, rfl⟩
      have h0 : (show ι →₀ A.carrier from w) i = 0 := Finsupp.notMem_support_iff.1 fun h =>
        hi (Finset.mem_biUnion.2 ⟨w, hw, h⟩)
      show a * (show ι →₀ A.carrier from w) i = 0
      rw [h0, mul_zero]
    refine hb i hz ?_
    have e' : y i + z i = 1 :=
      (congrArg (fun x : ι →₀ A.carrier => x i) e).trans Finsupp.single_eq_same
    rwa [hy, zero_add] at e'
  refine Set.finite_univ_iff.1 (((Set.finite_Icc a b).biUnion fun n _ => hfin n).subset
    fun i _ => Set.mem_biUnion (x := deg i) ?_ rfl)
  by_contra h
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  exact hb i (hab (deg i) h (single_mem_cycles_free i)) Finsupp.single_eq_same

end DerivedGeometry
