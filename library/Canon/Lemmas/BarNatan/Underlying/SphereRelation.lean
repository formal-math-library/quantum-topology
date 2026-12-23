/-
The sphere relation on the cobordisms that underlie surfaces in the cylinder.
-/
import Canon.BarNatan.SphereRelation
import Canon.Lemmas.BarNatan.FreeSpan
import Canon.Lemmas.BarNatan.Underlying.ClosedSphere

/-!
# The relation `S` for surfaces in the cylinder

The relation `S` sets the cobordism that underlies a surface in the cylinder to zero if and only if
a component of the surface, off the boundary of the cylinder, is a two-sphere.
-/

open Set CategoryTheory

namespace BarNatan

open CylinderCobordism EmbeddedCob3 Underlying in
/-- **The relation `S` sets the surfaces with a closed sphere to zero**, and no others. -/
theorem sphereRel_zero_iff_hasSphereComponent {k : ℕ} {b : Fin k → ℂ} {S S' : Set ℂ}
    {C : Set (ℂ × ℝ)} {hb : StrictMono fun i => (b i).arg} {hS : IsSmoothing (range b) S}
    {hS' : IsSmoothing (range b) S'} {X : Cobordism (smoothing hb hS) (smoothing hb hS')}
    (hX : IsUnderlying hb hS hS' C X) (hC : IsCobordism (range b) S' S C) :
    BarNatan.sphereRel (Cob3.freeMk X) 0 ↔ HasSphereComponent C := by
  rw [BarNatan.sphereRel, sub_zero, Cob3.mem_closure_freeMk_iff
    fun D : Cobordism (smoothing hb hS) (smoothing hb hS') => 0 ∈ D.closed,
    ← hX.zero_mem_closed_iff hC]
  refine ⟨fun h => ?_, fun h D hD => Cob3.coeff_freeMk_of_ne fun e => hD (e ▸ h)⟩
  by_contra h0
  exact one_ne_zero ((Cob3.coeff_freeMk_self X).symm.trans (h X h0))

end BarNatan
