import Canon.Lemmas.DerivedGeometry.DGModule.PerfectAmplitude
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Differentials.HomotopyInverse
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClosure

/-!
# Every perfect dg module has a Tor amplitude

A retract up to homotopy of a semifree module has the Tor amplitudes of that module.  So a perfect
module has some Tor amplitude, and over a connective algebra the lower end of it is no condition:
only the vanishing above the upper end is.

## Main results

* `DerivedGeometry.SemifreeModule.HasTorAmplitude.of_retract`: retracts;
* `DerivedGeometry.DGModule.IsPerfect.exists_isPerfectOfTorAmplitude`: every perfect module has an
  amplitude;
* `DerivedGeometry.DGModule.exists_isPerfectOfTorAmplitude_iff`: the upper end of the amplitude.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {a b : ℤ}

namespace SemifreeModule

variable {P Q : SemifreeModule R.obj}

/-- A retract up to homotopy of a semifree module has the Tor amplitudes of that module. -/
theorem HasTorAmplitude.of_retract (hP : P.HasTorAmplitude a b)
    {i : Q.toDGModule.carrier →+ P.toDGModule.carrier}
    (hi : i ∈ homCycles Q.toDGModule P.toDGModule 0)
    {r : P.toDGModule.carrier →+ Q.toDGModule.carrier}
    (hr : r ∈ homCycles P.toDGModule Q.toDGModule 0)
    (h : AddMonoidHom.id _ - r.comp i ∈ homBoundaries Q.toDGModule Q.toDGModule 0) :
    Q.HasTorAmplitude a b := by
  intro B φ hB n hn
  obtain ⟨s, hs, hd⟩ := AddSubgroup.mem_map.1 (neg_sub (AddMonoidHom.id _) (r.comp i) ▸ neg_mem h)
  rw [zero_add] at hs hd
  refine HomologyVanishes.of_retract (add_zero 0) ⟨_, homBaseChange_mem_homCycles φ.hom hi⟩
    ⟨_, homBaseChange_mem_homCycles φ.hom hr⟩ ?_ ((add_zero n).symm ▸ hP B φ hB n hn)
  refine QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_addSubgroupOf.2
    (AddSubgroup.mem_map.2 ⟨homBaseChange (F := Q) (G := Q) φ.hom 1 s, ?_, ?_⟩))
  · rw [zero_add]
    exact homBaseChange_mem hs
  · rw [zero_add]
    exact AddMonoidHom.ext fun x => (homBaseChange_comp_sub_id φ.hom hr hs hd x).symm

/-- A retract of a semifree module on finitely many generators has some Tor amplitude. -/
theorem IsRetractOfFinite.exists_hasTorAmplitude (hQ : Q.IsRetractOfFinite) :
    ∃ a b, Q.HasTorAmplitude a b := by
  obtain ⟨P, hP, i, hi, r, hr, h⟩ := hQ
  obtain ⟨a, ha⟩ := (Set.finite_range P.degree).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range P.degree).bddAbove
  refine ⟨a, b, HasTorAmplitude.of_retract (fun B φ hB n hn x hx => ?_) hi hr h⟩
  change P.basis →₀ B.obj.carrier at x
  have h0 : x = 0 := Finsupp.ext fun j => by
    have hj : x j ∈ B.obj.deg (n - P.degree j) := hx.1 j
    have := ha ⟨j, rfl⟩
    have := hb ⟨j, rfl⟩
    rwa [hB _ (by simp only [Set.mem_Icc] at hn; omega), Submodule.mem_bot] at hj
  exact h0 ▸ zero_mem _

end SemifreeModule

namespace DGModule

variable {M : DGModule R.obj} {Q : SemifreeModule R.obj}

/-- Every perfect module has some Tor amplitude. -/
theorem IsPerfect.exists_isPerfectOfTorAmplitude (hM : M.IsPerfect) :
    ∃ a b, M.IsPerfectOfTorAmplitude a b := by
  obtain ⟨Q, hQ, h⟩ := hM
  obtain ⟨a, b, hab⟩ := h.exists_hasTorAmplitude
  exact ⟨a, b, Q, hQ, h, hab⟩

/-- **The upper end of the amplitude.** Over a connective algebra a perfect module has some Tor
amplitude that ends at `b` if and only if its tensor products with the discrete modules have no
homology above `b`. -/
theorem exists_isPerfectOfTorAmplitude_iff (hR : ∀ n : ℤ, n < 0 → ∀ x ∈ R.obj.deg n, x = 0)
    (hQ : IsSemifreeResolution Q M) :
    (∃ a, M.IsPerfectOfTorAmplitude a b) ↔ M.IsPerfect ∧
      ∀ N : DGModule R.obj, (∀ n ≠ 0, N.deg n = ⊥) → ∀ n, b < n →
        (N.tensorSemifree Q).HomologyVanishes n := by
  obtain ⟨p, hp⟩ := isSemifreeResolution_iff.1 hQ
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨h, hT⟩ := (isPerfectOfTorAmplitude_iff_of_resolution hp).1 ha
    exact ⟨h, fun N hN n hn => (SemifreeModule.hasTorAmplitude_iff_discrete hR Q a b).1 hT N hN n
      fun h => by have := h.2; omega⟩
  · rintro ⟨h, hT⟩
    obtain ⟨a, c, hac⟩ := h.exists_isPerfectOfTorAmplitude
    have hQ' := ((isPerfectOfTorAmplitude_iff_of_resolution hp).1 hac).2
    refine ⟨a, (isPerfectOfTorAmplitude_iff_of_resolution hp).2 ⟨h,
      (SemifreeModule.hasTorAmplitude_iff_discrete hR Q a b).2 fun N hN n hn => ?_⟩⟩
    by_cases hb : b < n
    · exact hT N hN n hb
    · exact (SemifreeModule.hasTorAmplitude_iff_discrete hR Q a c).1 hQ' N hN n fun h =>
        hn ⟨h.1, not_lt.1 hb⟩

end DGModule

end DerivedGeometry
