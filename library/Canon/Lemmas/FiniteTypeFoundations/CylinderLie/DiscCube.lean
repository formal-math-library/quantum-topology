/-
The product over the disc is the cube.
-/
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Identity
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism

/-!
# The product over the disc

## Main results

* `FiniteTypeFoundations.identity_zero_equivalent_cube`: `F_0 × [-1, 1]` is the cube.
-/

open Set

noncomputable section

namespace FiniteTypeFoundations

/-- A point of the disc has height zero. -/
theorem standardSurface_zero_height {q : Space} (hq : q ∈ standardSurface 0) : q 2 = 0 := by
  obtain ⟨-, -, -, ⟨h, -⟩ | ⟨i, -⟩⟩ := hq
  · exact h
  · exact i.elim0

/-- The product `F_0 × [-1, 1]` is the cube, compatibly with the parametrisations. -/
theorem identity_zero_equivalent_cube : (Cobordism.identity 0).Equivalent cubeCobordism := by
  have hv : ∀ j : Fin 3, (vertical : Space) j = if j = 2 then 1 else 0 := fun j => by
    fin_cases j <;> simp [vertical]
  let f : standardSurface 0 × Icc (-1 : ℝ) 1 → standardCube := fun p =>
    ⟨(p.1 : Space) + (p.2 : ℝ) • vertical, by
      obtain ⟨h0, h1, -⟩ := p.1.2
      refine ⟨by simpa [hv] using h0, by simpa [hv] using h1, ?_⟩
      simpa [hv, standardSurface_zero_height p.1.2] using abs_le.2 ⟨p.2.2.1, p.2.2.2⟩⟩
  have hinj : Function.Injective f := fun a b h => by
    have h2 := congrArg (fun x : standardCube => (x : Space) 2) h
    simp [f, hv, standardSurface_zero_height a.1.2, standardSurface_zero_height b.1.2] at h2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext h2)
    have h3 := congrArg (fun x : standardCube => (x : Space)) h
    simp only [f, h2] at h3
    exact add_right_cancel h3
  have hsurj : Function.Surjective f := fun x => by
    refine ⟨(⟨(x : Space) - (x : Space) 2 • vertical, ?_⟩, ⟨(x : Space) 2, abs_le.1 x.2.2.2⟩),
      Subtype.ext (sub_add_cancel _ _)⟩
    exact ⟨by simpa [hv] using x.2.1, by simpa [hv] using x.2.2.1, by simp [hv],
      Or.inl ⟨by simp [hv], fun i => i.elim0⟩⟩
  have hf : Continuous f := by fun_prop
  have := (Cobordism.identity 0).compactSpace
  have : T2Space cubeCobordism.carrier := cubeCobordism.isTopologicalManifold.2.1
  refine Cobordism.equivalent_of_homeomorph (M := Cobordism.identity 0) (N := cubeCobordism)
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf) fun p =>
      Subtype.ext ?_
  show ((productParam 0 p).1 : Space) + ((productParam 0 p).2 : ℝ) • vertical = p
  rw [productParam_apply_fst, productParam_apply_snd, sub_add_cancel]

end FiniteTypeFoundations
