/-
The pillowcase criterion for the representations of small surgeries on a knot of the 3-sphere.
-/
import Canon.DehnSurgery.PropertyP.Proofs.Group
import Canon.Knot.PeripheralPair
import Canon.Lemmas.LowDimensionalTopology.PropertyP.Pillowcase
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TubeLoops
import Canon.Lemmas.Manifold3.SurgeryGroup
import Canon.Lemmas.Knot.MeridianHomology

/-!
# Small surgeries through the pillowcase

The part of Kronheimer and Mrowka's proof that is topology and elementary geometry: if every
smooth odd periodic curve `β = π + g α` of the pillowcase meets the representations of the group
of a knot, then every surgery of slope `p / q` with `0 < |p / q| ≤ 2` has a representation in
`SU(2)` with non-commutative image.

## Main results

* `LowDimensionalTopology.normalClosure_meridianClass`: the meridian normally generates the knot group.
* `LowDimensionalTopology.exists_su2_nonabelian_of_forall_curve`: the criterion.
* `LowDimensionalTopology.exists_su2_nonabelian_unit_of_forall_curve`: the criterion at the slopes `±1`.
-/

open scoped Manifold ContDiff
open Metric Gauge

noncomputable section

namespace LowDimensionalTopology

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable (T) in
/-- The meridian of a tube normally generates the group of a knot of the 3-sphere. -/
theorem normalClosure_meridianClass :
    Subgroup.normalClosure {T.meridianClass 0} = ⊤ := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  let G := FundamentalGroup K.complement (T.basePoint 0)
  let N : Subgroup G := Subgroup.normalClosure {T.meridianClass 0}
  let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
      Homeomorph.setCongr (Knot.Tube.coe_complement_knot K)
  let E : G ≃* FundamentalGroup ↥(Set.range (K 0))ᶜ (h (T.basePoint 0)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) _)
      (FundamentalGroup.map_homeomorph_bijective h _)
  obtain ⟨ψ, hψ⟩ := T.exists_monoidHom_comp_map_eq 0 (T.isPathConnected_compl_range 0)
    ((T.torusLoop 0 1 0).map h.continuous) (fun s => T.coe_torusLoop_one_zero 0 s)
    ((QuotientGroup.mk' N).comp E.symm.toMonoidHom) (by
      have hE : E.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((T.torusLoop 0 1 0).map h.continuous))) = T.meridianClass 0 :=
        E.symm_apply_eq.2 rfl
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hE, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.subset_normalClosure (Set.mem_singleton _))
  refine eq_top_iff.2 fun g _ => ?_
  have hg := DFunLike.congr_fun hψ (E g)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply, Subsingleton.elim (FundamentalGroup.map _ _ (E g)) 1, map_one,
    QuotientGroup.mk'_apply] at hg
  exact (QuotientGroup.eq_one_iff g).1 hg.symm

/-- **Kronheimer and Mrowka's criterion.**  Suppose that for every smooth, odd and
`2π`-periodic `g` some representation in `SU(2)` of the group of the knot carries the meridian
and the parallel, after conjugation, to diagonal elements of angles `α` and `π + g α`.  Then a
filling of slope `p / q`, with `p ≠ 0`, `q > 0` and `|p / q| ≤ 2`, has a homomorphism from its
fundamental group to `SU(2)` with non-commutative image.

The slope `0` is excepted: its line is the line of the reducible representations. -/
theorem exists_su2_nonabelian_of_forall_curve (hM : DehnSurgery.IsKnotFilling T p q M)
    (hp : p ≠ 0) (hq : 0 < q) (hr : |(p : ℚ) / q| ≤ 2)
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Odd g → Function.Periodic g (2 * Real.pi) →
      ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
        u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α)))
    (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  have := K.pathConnectedSpace_complement_knot
  have : Group.FG (FundamentalGroup K.complement (T.basePoint 0)) :=
    K.fg_fundamentalGroup_complement _
  have hlam : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)) := by
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    exact (T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1)
      (T.coe_torusLoop_zero_one 0)).1 hM.1
  obtain ⟨σ, hnc, hkill⟩ := exists_noncommutative_of_forall_curve
    (normalClosure_meridianClass T) hlam H hq hp hr
  exact (exists_nonabelian_hom_filling_iff hM (T.torusLoop 0 1 0) (T.torusLoop 0 0 1)
    (T.coe_torusLoop_one_zero 0) (T.coe_torusLoop_zero_one 0) _ x).2 ⟨σ, hkill, hnc⟩

/-- If every smooth odd periodic graph in the pillowcase meets the representations of the knot
group, the surgeries of slopes `1` and `-1` have representations in `SU(2)` with non-commutative
image. -/
theorem exists_su2_nonabelian_unit_of_forall_curve {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hM : DehnSurgery.IsKnotFilling T 1 ε M)
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Odd g → Function.Periodic g (2 * Real.pi) →
      ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
        u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α)))
    (x : M) :
    ∃ ρ : FundamentalGroup M x →* Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ a b, ρ a * ρ b ≠ ρ b * ρ a := by
  obtain ⟨p', q', hq', hr, hM'⟩ := exists_isKnotFilling_pos hM
    (by rcases hε with rfl | rfl <;> simp)
  have hval : |(p' : ℚ) / q'| = 1 := by
    rw [hr]
    rcases hε with rfl | rfl <;> simp
  have hp' : p' ≠ 0 := by
    rintro rfl
    simp at hval
  exact exists_su2_nonabelian_of_forall_curve hM' hp' hq' (hval.le.trans (by norm_num)) H x

end LowDimensionalTopology
