import Canon.Lemmas.DerivedGeometry.DGModule.RetractAmplitude
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeShift

/-!
# Retracts, shifts and cones of perfect modules with a Tor amplitude

A retract of a module that is perfect of Tor amplitude `[a, b]` is so too.  The shift by `n` has
amplitude `[a + n, b + n]`, and the cone of a map that of the target if the source has the
amplitude one degree lower.

## Main results

* `DerivedGeometry.DGModule.IsPerfectOfTorAmplitude.of_retract`: retracts;
* `DerivedGeometry.DGModule.IsPerfectOfTorAmplitude.shift`: shifts;
* `DerivedGeometry.DGModule.IsPerfectOfTorAmplitude.cone`: cones.
-/

universe u

open CategoryTheory

namespace DerivedGeometry

open DGModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {a b : ℤ}

namespace SemifreeModule

/-- The shift of a retract of a finite module is one. -/
theorem IsRetractOfFinite.shift {A : DGAlgCat.{u} k} {Q : SemifreeModule A}
    (hQ : Q.IsRetractOfFinite) (n : ℤ) : (Q.shift n).IsRetractOfFinite := by
  obtain ⟨P, hP, i, hi, r, hr, h⟩ := hQ
  have hn := add_neg_cancel n
  refine ⟨P.shift n, hP, _, comp_mem_homCycles (l := 0) (by omega) (P.toShift n).2
    (comp_mem_homCycles (l := -n) (by omega) hi (Q.ofShift hn).2), _,
    comp_mem_homCycles (l := 0) (by omega) (Q.toShift n).2
      (comp_mem_homCycles (l := -n) (by omega) hr (P.ofShift hn).2), ?_⟩
  refine (congrArg (· ∈ homBoundaries _ _ 0) (AddMonoidHom.ext fun x => ?_)).mpr
    (comp_boundary_right (l := 0) (by omega) (Q.toShift n).2
      (comp_boundary_left (l := -n) (by omega) h (Q.ofShift hn).2))
  refine Eq.trans ?_ (map_sub (Q.suspend n) (Q.suspend n x) (r (i (Q.suspend n x)))).symm
  exact congrArg₂ (· - ·) (Q.suspend_suspend n x).symm
    (congrArg (fun y => Q.suspend n (r y)) (P.suspend_suspend n (i (Q.suspend n x))))

/-- The shift of a module by `n` has the amplitude shifted by `n`. -/
theorem HasTorAmplitude.shift {Q : SemifreeModule R.obj} (hQ : Q.HasTorAmplitude a b) (n : ℤ) :
    (Q.shift n).HasTorAmplitude (a + n) (b + n) := by
  intro B φ hB m hm
  rw [← shift_baseChange]
  intro y hy
  have h := apply_mem_boundaries ((Q.baseChange φ.hom).toShift n) (hQ B φ hB (m + -n)
    (fun h => hm ⟨by have := h.1; omega, by have := h.2; omega⟩)
    (apply_mem_cycles ((Q.baseChange φ.hom).ofShift (add_neg_cancel n)) hy))
  rw [neg_add_cancel_right] at h
  exact ((Q.baseChange φ.hom).suspend_suspend n y).symm ▸ h

end SemifreeModule

namespace DGModule

variable {M N : DGModule R.obj}

/-- A retract up to homotopy of a module that is perfect of Tor amplitude `[a, b]` is so too. -/
theorem IsPerfectOfTorAmplitude.of_retract (hN : N.IsPerfectOfTorAmplitude a b) {i : M ⟶ N}
    {r : N ⟶ M} (h : IsHomotopicTo (i ≫ r) (𝟙 M)) : M.IsPerfectOfTorAmplitude a b := by
  obtain ⟨F, p, hp⟩ := exists_resolution M
  obtain ⟨Q, q, hq⟩ := exists_resolution N
  obtain ⟨i', hi⟩ := exists_comp_isHomotopicTo hq (p ≫ i)
  obtain ⟨r', hr⟩ := exists_comp_isHomotopicTo hp (q ≫ r)
  have h' : IsHomotopicTo (i' ≫ r') (𝟙 _) := isHomotopicTo_of_comp hp <| by
    simpa using (hr.precomp i').trans
      (by simpa using (hi.comp r).trans (by simpa using h.precomp p))
  obtain ⟨hN₁, hN₂⟩ := (isPerfectOfTorAmplitude_iff_of_resolution hq).1 hN
  refine (isPerfectOfTorAmplitude_iff_of_resolution hp).2 ⟨hN₁.of_retract h,
    hN₂.of_retract (toHomCycle i').2 (toHomCycle r').2 ?_⟩
  exact h'.symm

/-- A semifree module is its own resolution. -/
theorem isPerfectOfTorAmplitude_toDGModule_iff {Q : SemifreeModule R.obj} :
    Q.toDGModule.IsPerfectOfTorAmplitude a b ↔ Q.IsRetractOfFinite ∧ Q.HasTorAmplitude a b := by
  have h1 : quasiIsomorphisms R.obj (𝟙 Q.toDGModule) := fun n =>
    ⟨fun y hy => ⟨y, hy, by simp [zero_mem]⟩, fun _ _ h => h⟩
  rw [isPerfectOfTorAmplitude_iff_of_resolution h1, isPerfect_iff_of_resolution h1]

/-- The shift by `n` of a module that is perfect of Tor amplitude `[a, b]` is perfect of amplitude
`[a + n, b + n]`. -/
theorem IsPerfectOfTorAmplitude.shift {Q : SemifreeModule R.obj}
    (hQ : Q.toDGModule.IsPerfectOfTorAmplitude a b) (n : ℤ) :
    (Q.shift n).toDGModule.IsPerfectOfTorAmplitude (a + n) (b + n) :=
  have h := isPerfectOfTorAmplitude_toDGModule_iff.1 hQ
  isPerfectOfTorAmplitude_toDGModule_iff.2 ⟨h.1.shift n, h.2.shift n⟩

/-- The cone of a map from a module that is perfect of Tor amplitude `[a - 1, b - 1]` to one that is
perfect of amplitude `[a, b]` is perfect of amplitude `[a, b]`. -/
theorem IsPerfectOfTorAmplitude.cone {P Q : SemifreeModule R.obj}
    (hP : P.toDGModule.IsPerfectOfTorAmplitude (a - 1) (b - 1))
    (hQ : Q.toDGModule.IsPerfectOfTorAmplitude a b) (f : P.toDGModule ⟶ Q.toDGModule) :
    (SemifreeModule.cone f).toDGModule.IsPerfectOfTorAmplitude a b :=
  have hP := isPerfectOfTorAmplitude_toDGModule_iff.1 hP
  have hQ := isPerfectOfTorAmplitude_toDGModule_iff.1 hQ
  isPerfectOfTorAmplitude_toDGModule_iff.2 ⟨hP.1.cone hQ.1 f, hP.2.cone f hQ.2⟩

end DGModule

end DerivedGeometry
