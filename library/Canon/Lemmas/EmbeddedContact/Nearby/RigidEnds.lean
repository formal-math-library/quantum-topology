/-
The ends of currents of index one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.RigidCurrents
import Canon.Lemmas.EmbeddedContact.Regular.ActionDecrease

/-!
# The ends of currents of index one

## Main result

* `EmbeddedContact.RigidCurrent.ne`: they are different.
-/

open FarFloer.Taubes Manifold Manifold3 SeibergWitten.VortexLine Set
open scoped ContDiff Manifold

universe u

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {ι : Type*}
  {d : OrientationData α J} {E : TangentBundle (𝓡 3) M → M} {T : ι → LinearTube e}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {l : List ℝ} {p m : Set M →₀ ℕ}

/-- **The ends of a current of index one** are different. -/
theorem RigidCurrent.ne (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hJ : IsRegularStructure α J)
    (C : RigidCurrent d α' X E T B η l p m) : p ≠ m := by
  rintro rfl
  exact (C.hasECHIndex.action_lt hα hn he hJ).false

end EmbeddedContact
