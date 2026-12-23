import Canon.AlgebraicTopology.StableHomotopy.StableMadsenTillmann.Statements
import Canon.Bridge.Proofs.StableHomotopy.AndersonDual
import Canon.Bridge.Proofs.StableHomotopy.AndersonTarget
import Canon.Bridge.Proofs.StableHomotopy.FixedFibreRestriction
import Canon.Bridge.Proofs.StableHomotopy.SphereSourceLow
import Canon.Bridge.Proofs.StableHomotopy.StabilizationExists
import Canon.Bridge.Proofs.StableHomotopy.StableFibre
import Canon.Bridge.Proofs.StableHomotopy.TypePOfRestriction
import Canon.Bridge.Proofs.StableHomotopy.TypePVanishing

/-!
# Stable invertible theories with reflection structure: proof

The proof of Freed–Hopkins, Corollary 7.33: the stabilization exists for `n ≥ 3`, the spectrum
`Iℤ(1)` exists, and restriction to the stage `0` is a bijection onto the classes of Type P on the
sphere.

## Main results

* `SymmetryType.Stabilization.bijOn_equivariantStabilization_comp_proved`
-/

open CategoryTheory

namespace SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- For a target without homotopy above `n + 1`, where the involution inverts a torsion free
group, restriction from `MTH^β` to `Σⁿ MTH_n^β` is a bijection onto the classes killed on the
universal family of spheres: restriction to the stage `1` is bijective, and the fibre of the
stabilisation map of the stage `0` is the source of the family. -/
theorem bijOn_equivariantRestriction_sphereFamily {Y : GSpectrum.{0} ℤˣ}
    [IsMulTorsionFree (Y.toSequentialSpectrum.homotopyGroup ((n + 1 : ℕ) : ℤ))]
    (hY : ∀ k > ((n + 1 : ℕ) : ℤ), Subsingleton (Y.toSequentialSpectrum.homotopyGroup k))
    (hneg : ∀ x,
      SequentialSpectrum.Hom.homotopyGroupMap (Y.actMap (-1)) ((n + 1 : ℕ) : ℤ) x = x⁻¹) :
    Set.BijOn (T.equivariantRestriction 0 Y) Set.univ
      {F | (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily 0) ≫ F = 0} := by
  have h₁ := GSpectrum.bijective_map_comp_of_subsingleton hY hneg
    (T.toEquivariantMadsenTillmann 1)
    (fun k hk => T.subsingleton_homotopyGroup_fiber_toEquivariantMadsenTillmann_of_lt 1
      (by push_cast; omega))
    (T.homotopyGroupMap_actMap_fiber_toEquivariantMadsenTillmann 1)
  have h₀ := GSpectrum.bijOn_map_comp_of_weakEquivalence hY hneg (T.equivariantSuspensionMap 0)
    (T.sphereFiberLift 0) (T.weakEquivalences_sphereFiberLift 0)
    (fun k hk => T.subsingleton_homotopyGroup_fiber_equivariantSuspensionMap 0 hk)
    (T.homotopyGroupMap_actMap_fiber_equivariantSuspensionMap 0)
  rw [T.sphereFiberLift_comp_fiberProjection 0] at h₀
  refine (h₀.comp h₁.bijOn_univ).congr fun u _ => ?_
  show _ ≫ _ ≫ u = _ ≫ u
  rw [← Category.assoc, ← Functor.map_comp,
    show T.equivariantSuspensionMap 0 ≫ T.toEquivariantMadsenTillmann 1 =
        T.toEquivariantMadsenTillmann 0 from
      GSpectrum.Hom.ext ((T.equivariantSuspensionMap_hom_comp_toEquivariantMadsenTillmann 0).trans
        (Category.id_comp _))]

/-- The proof of Freed–Hopkins, Corollary 7.33.

Route: Theorem 2.19 is `SymmetryType.nonempty_stabilization`, with a departure: the complement of
the Lie algebra of the kernel is taken for the trace form of a faithful representation, not for the
Killing form of the semisimple part. It is invariant under the whole group, so that Lemma 2.14, with
its Lorentzian real form, is not needed. The spectrum `Iℤ(1)` is
`SequentialSpectrum.exists_isAndersonDual_zero`. The cofibration sequence of Proposition 7.12, in
the equivariant form of (7.23), is `weakEquivalences_sphereFiberLift`: the source of the universal
family of spheres is the fibre of the stabilisation map. The passage from the next stage to `MTH`,
the equivariant form of (7.25), is `GSpectrum.bijective_map_comp_of_subsingleton`. Theorem 7.30 is
`hasTypePOnSphere_restriction` and
`map_sphereFamily_comp_eq_zero_of_hasTypePOnSphere_andersonTarget` for the Type P condition, and
`bijOn_equivariantRestriction_sphereFamily` for the obstruction argument, with a departure: the
fibrations (7.24), (7.32) of mapping spaces are replaced by the vanishing of the classes of maps on
the cones in the homotopy category of Borel spectra, where the obstruction (7.31) is the
homomorphism from a group with fixed generator to `ℤ(1)` with the inversion. -/
theorem bijOn_equivariantStabilization_comp_proved {n : ℕ} [NeZero n] {H : Type} [Group H]
    [TopologicalSpace H] (S : SymmetryType n H) :
    (3 ≤ n → Nonempty S.Stabilization) ∧
      (∃ J : SequentialSpectrum.{0}, J.IsAndersonDual 0) ∧
      ∀ (T : S.Stabilization) (J : SequentialSpectrum.{0}), J.IsAndersonDual 0 →
        Set.BijOn
          (T.equivariantRestriction 0
            (GSpectrum.suspension^[n + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J))))
          Set.univ {F | T.HasTypePOnSphere 0 F} := by
  refine ⟨S.nonempty_stabilization, SequentialSpectrum.exists_isAndersonDual_zero,
    fun T J hJ => ?_⟩
  obtain ⟨κ, hκ, -⟩ := GSpectrum.exists_injective_range_eq_andersonTarget hJ (n + 1)
  have := hκ.isMulTorsionFree κ
  have h := T.bijOn_equivariantRestriction_sphereFamily
    (fun k hk => GSpectrum.subsingleton_homotopyGroup_andersonTarget hJ (n + 1) k hk)
    (GSpectrum.homotopyGroupMap_actMap_andersonTarget J (n + 1) _)
  refine ⟨fun u _ => T.hasTypePOnSphere_restriction hJ 0 u, h.injOn, fun F hF => h.surjOn ?_⟩
  exact T.map_sphereFamily_comp_eq_zero_of_hasTypePOnSphere_andersonTarget hJ 0 F
    (fun j hj => T.subsingleton_homotopyGroup_sphereSource 0 hj) (T.mem_zpowers_sphereClass 0) hF

end SymmetryType.Stabilization
