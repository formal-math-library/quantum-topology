import Canon.Lemmas.DerivedGeometry.PerfectStacks.ChartSystem

/-!
# Basic opens inside the part of a chart in another

When the points with values in fields of a chart at which `f` is invertible lie in another chart,
so do all points of the chart at which `f` is invertible.

See more: Ben-Zvi–Francis–Nadler, Proposition 3.19.

## Main results

* `DerivedGeometry.PerfectStacks.ChartSystem.mem_of_isUnit_res`.
-/

universe r w

namespace DerivedGeometry.PerfectStacks.ChartSystem

variable (X : ChartSystem.{r, w})

/-- A condition on points with values in fields puts the whole locus of `f` in a chart. -/
theorem mem_of_isUnit_res {a b : X.Chart} {f : X.ring (X.pt a)}
    (h : ∀ y ∈ X.fieldPoints, ∀ hy : y ∈ X.points a, IsUnit (X.res a y hy f) → y ∈ X.points b)
    {y : X.Point} (hy : y ∈ X.points a) (hf : IsUnit (X.res a y hy f)) : y ∈ X.points b := by
  obtain ⟨W, hW⟩ := X.exists_open a b
  refine (hW y hy).2 ?_
  rintro _ ⟨Q, rfl⟩
  let q := PrimeSpectrum.comap (X.res a y hy) Q
  obtain ⟨p, hp, ε, hpc, hε⟩ := X.exists_point a q.asIdeal.ResidueField (algebraMap _ _)
  have hpf : IsField (X.ring p) :=
    MulEquiv.isField (Semifield.toIsField q.asIdeal.ResidueField) ε.toMulEquiv
  have hunit : IsUnit (X.res a p hp f) := by
    rw [← isUnit_map_iff ε]
    change IsUnit (ε.toRingHom.comp (X.res a p hp) f)
    rw [hε, isUnit_iff_ne_zero, ne_eq, Ideal.algebraMap_residueField_eq_zero]
    exact fun hfq => Q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hfq hf)
  refine (hW p hp).1 (h p ⟨hpc, hpf⟩ hp hunit) ⟨PrimeSpectrum.comap ε.toRingHom ⊥, ?_⟩
  rw [← PrimeSpectrum.comap_comp_apply, hε]
  exact PrimeSpectrum.ext ((RingHom.ker_eq_comap_bot _).symm.trans
    (Ideal.ker_algebraMap_residueField _))

end DerivedGeometry.PerfectStacks.ChartSystem
