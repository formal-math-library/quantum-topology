import Canon.Lemmas.DerivedGeometry.PerfectStacks.ChartSystem
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Finite covers by charts of a given kind

The spectrum of a chart is quasi-compact, so when finitely many charts cover the points with
values in fields and each such point lies in a chart of a given kind, finitely many charts of that
kind cover them too.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.ChartSystem.exists_finset_cover`: the refinement.
-/

universe r w

namespace DerivedGeometry.PerfectStacks.ChartSystem

variable (X : ChartSystem.{r, w})

/-- The field points of a chart lie in a finite family out of any charts that contain them. -/
theorem exists_finset_cover_chart (P : X.Chart → Prop) (a : X.Chart)
    (hP : ∀ y ∈ X.fieldPoints, y ∈ X.points a → ∃ b, P b ∧ y ∈ X.points b) :
    ∃ t : Finset X.Chart, (∀ b ∈ t, P b) ∧
      ∀ y ∈ X.fieldPoints, y ∈ X.points a → ∃ b ∈ t, y ∈ X.points b := by
  classical
  choose W hW using fun b => X.exists_open a b
  let U : {b // P b} → Set (PrimeSpectrum (X.ring (X.pt a))) := fun b => W b.1
  have hcov : (Set.univ : Set (PrimeSpectrum (X.ring (X.pt a)))) ⊆ ⋃ b, U b := by
    intro p _
    obtain ⟨y, hy, e, hcl, he⟩ := X.exists_point a p.asIdeal.ResidueField
      (algebraMap _ p.asIdeal.ResidueField)
    have hF : IsField (X.ring y) :=
      e.toMulEquiv.isField (Field.toIsField p.asIdeal.ResidueField)
    obtain ⟨b, hb, hyb⟩ := hP y ⟨hcl, hF⟩ hy
    let q : PrimeSpectrum (X.ring y) := PrimeSpectrum.comap e.toRingHom ⊥
    have hq : PrimeSpectrum.comap (X.res a y hy) q = p := by
      rw [← PrimeSpectrum.comap_comp_apply, he]
      exact PrimeSpectrum.ext p.asIdeal.ker_algebraMap_residueField
    exact Set.mem_iUnion.2 ⟨⟨b, hb⟩, hq ▸ (hW b y hy).1 hyb ⟨q, rfl⟩⟩
  obtain ⟨t, ht⟩ := CompactSpace.isCompact_univ.elim_finite_subcover U
    (fun b => (W b.1).isOpen) hcov
  refine ⟨t.image Subtype.val, fun b hb => ?_, fun y hy hya => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hb
    exact c.2
  · let _ := hy.2.toField
    obtain ⟨c, hc, hcy⟩ :=
      Set.mem_iUnion₂.1 (ht (Set.mem_univ (PrimeSpectrum.comap (X.res a y hya) ⊥)))
    refine ⟨c.1, Finset.mem_image_of_mem _ hc, (hW c.1 y hya).2 ?_⟩
    rintro _ ⟨q, rfl⟩
    rwa [Subsingleton.elim q ⊥]

/-- If finitely many charts cover the field points and each of these lies in a chart of a given
kind, finitely many charts of that kind cover them. -/
theorem exists_finset_cover (P : X.Chart → Prop) (s : Finset X.Chart)
    (hs : ∀ y ∈ X.fieldPoints, ∃ a ∈ s, y ∈ X.points a)
    (hP : ∀ y ∈ X.fieldPoints, ∃ b, P b ∧ y ∈ X.points b) :
    ∃ t : Finset X.Chart, (∀ b ∈ t, P b) ∧ ∀ y ∈ X.fieldPoints, ∃ b ∈ t, y ∈ X.points b := by
  classical
  choose t ht₁ ht₂ using fun a => X.exists_finset_cover_chart P a fun y hy _ => hP y hy
  refine ⟨s.biUnion t, fun b hb => ?_, fun y hy => ?_⟩
  · obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hb
    exact ht₁ a b ha
  · obtain ⟨a, ha, hya⟩ := hs y hy
    obtain ⟨b, hb, hyb⟩ := ht₂ a y hy hya
    exact ⟨b, Finset.mem_biUnion.2 ⟨a, ha, hb⟩, hyb⟩

end DerivedGeometry.PerfectStacks.ChartSystem
