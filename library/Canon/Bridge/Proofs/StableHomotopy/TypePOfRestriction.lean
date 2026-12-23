import Canon.AlgebraicTopology.StableHomotopy.TypeP
import Canon.Bridge.Proofs.StableHomotopy.AndersonTarget
import Canon.Bridge.Proofs.StableHomotopy.TypePValues
import Canon.Lemmas.StableHomotopy.EquivariantPreadditive
import Canon.Lemmas.StableHomotopy.Roofs
import Canon.Lemmas.StableHomotopy.SphereClass
import Canon.Lemmas.StableHomotopy.SphereFamilyNull
import Canon.Lemmas.StableHomotopy.StabilisationColimit
import Canon.Lemmas.SymmetryType.ExtendedGroup

/-!
# Stable classes have Type P on the sphere

Freed–Hopkins, Theorem 7.30, that stable classes have Type P: a class restricted from `MTH^β`
vanishes on the universal family of spheres, which bounds the family of discs, and a class into
`Σᵐ⁺¹ Iℤ(1)^γ` that vanishes there has Type P on the sphere.

## Main results

* `SymmetryType.Stabilization.map_sphereFamily_comp_restriction`.
* `SymmetryType.Stabilization.hasTypePOnSphere_of_map_sphereFamily_comp`.
* `SymmetryType.Stabilization.hasTypePOnSphere_restriction`.
-/

open Matrix CategoryTheory StiefelThom

namespace SymmetryType.Stabilization

variable {n : ℕ} [NeZero n] {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H}
  (T : S.Stabilization)

/-- A class restricted from `MTH^β` vanishes on the universal family of spheres. -/
theorem map_sphereFamily_comp_restriction (k : ℕ) (Y : GSpectrum.{0} ℤˣ)
    (φ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann Y) :
    (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫
        T.equivariantRestriction k Y φ = 0 := by
  have := T.compactSpace_extendedGroup (k + 1)
  have h0 : (GSpectrum.toBorelHomotopyCategory ℤˣ).map
      (T.sphereFamily k ≫ T.equivariantSuspensionMap k) =
        (GSpectrum.toBorelHomotopyCategory ℤˣ).map 0 :=
    GSpectrum.sphereFamily_comp_madsenTillmannStabilization (T.extendedRep k)
      (T.extendedRep (k + 1)) (T.extendedEmbedding k) (T.extendedEmbedding (k + 1))
      (T.isSphereQuotient_extendedIncl k) (fun _ => rfl) (T.surjective_sign_extendedHom_succ k)
  have h1 : T.equivariantSuspensionMap k ≫ T.toEquivariantMadsenTillmann (k + 1) =
      T.toEquivariantMadsenTillmann k :=
    GSpectrum.hom_ext ((T.equivariantSuspensionMap_hom_comp_toEquivariantMadsenTillmann k).trans
      (Category.id_comp _))
  have h2 : (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.equivariantSuspensionMap k) ≫
      T.equivariantRestriction (k + 1) Y φ = T.equivariantRestriction k Y φ := by
    change _ ≫ _ ≫ φ = _ ≫ φ
    rw [← Category.assoc, ← Functor.map_comp, h1]
  rw [← h2, ← Category.assoc, ← Functor.map_comp, h0, Functor.map_zero, Limits.zero_comp]

/-- A class into `Σᵐ⁺¹ Iℤ(1)^γ` that vanishes on the universal family of spheres has Type P on
the sphere. -/
theorem hasTypePOnSphere_of_map_sphereFamily_comp {J : SequentialSpectrum.{0}}
    (hJ : J.IsAndersonDual 0) (k : ℕ)
    (F : GSpectrum.BorelHomotopyClasses (T.equivariantMadsenTillmannSuspension k)
      (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J))))
    (hF : (GSpectrum.toBorelHomotopyCategory ℤˣ).map (T.sphereFamily k) ≫ F = 0) :
    T.HasTypePOnSphere k F := by
  have hA := GSpectrum.exists_injective_range_eq_andersonTarget hJ (n + k + 1)
  rw [Nat.cast_succ] at hA
  obtain ⟨κ, hκ, hκr⟩ := hA
  exact ⟨_, _, 𝟙 _, 0, 𝟙 _, T.sphereClass k, MorphismProperty.id_mem _ _,
    MorphismProperty.id_mem _ _, by
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, hF, Functor.map_zero],
    SequentialSpectrum.Hom.homotopyGroupMap_id _ _,
    GSpectrum.Hom.zero_hasTypePAt_of_periods (n + k : ℕ) (T.sphereClass k) κ hκ hκr
      (fun z => GSpectrum.homotopyGroupMap_actMap_andersonTarget J (n + k + 1) _ z)
      (T.homotopyGroupMap_actMap_sphereClass k)⟩

/-- Freed–Hopkins, Theorem 7.30, stable implies Type P: the restriction to `Σᵐ MTH_m^β` of a
class on `MTH^β` has Type P on the sphere. -/
theorem hasTypePOnSphere_restriction {J : SequentialSpectrum.{0}} (hJ : J.IsAndersonDual 0)
    (k : ℕ) (φ : GSpectrum.BorelHomotopyClasses T.equivariantMadsenTillmann
      (GSpectrum.suspension^[n + k + 1] (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj J)))) :
    T.HasTypePOnSphere k (T.equivariantRestriction k _ φ) :=
  T.hasTypePOnSphere_of_map_sphereFamily_comp hJ k _ (T.map_sphereFamily_comp_restriction k _ φ)

end SymmetryType.Stabilization
