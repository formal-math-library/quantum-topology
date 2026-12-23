/-
The box read back through the exterior map of a surgery of the sphere on itself.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SphereBox

/-!
# Reading back through an exterior map

## Main results

* `FiniteTypeFoundations.RelativeKirby.eventually_readBack`
-/

open Set Filter Topology Function
open Canon (SphereThree toSphereThree ofSphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point of space off `Z` whose image under `χ` is the point of the coordinates. -/
def readBack (χ : SphereThree → SphereThree) (Z : Set SphereThree) (p : ℝ × ℝ × ℝ) : E :=
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  ofSphereThree (invFunOn χ Zᶜ (boxSphere p))

variable {χ : SphereThree → SphereThree} {Z : Set SphereThree}

/-- The reading back is determined by the image. -/
theorem readBack_eq (hi : InjOn χ Zᶜ) {p : ℝ × ℝ × ℝ} {x : E} (hx : toSphereThree x ∉ Z)
    (h : χ (toSphereThree x) = boxSphere p) : readBack χ Z p = x := by
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  rw [readBack, ← h, hi.leftInvOn_invFunOn (show toSphereThree x ∈ Zᶜ from hx),
    Canon.ofSphereThree_toSphereThree]

/-- Near a point that comes from space off `Z` the reading back is smooth and inverse to `χ`. -/
theorem eventually_readBack (hZ : IsClosed Z)
    (hχ : ∀ q ∉ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ χ q) (hi : InjOn χ Zᶜ) {p : ℝ × ℝ × ℝ}
    {x : E} (hx : toSphereThree x ∉ Z) (h : χ (toSphereThree x) = boxSphere p) :
    ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (readBack χ Z) q ∧ toSphereThree (readBack χ Z q) ∉ Z ∧
      χ (toSphereThree (readBack χ Z q)) = boxSphere q := by
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hsm : ContMDiffOn (𝓡 3) (𝓡 3) ∞ χ Zᶜ := fun q hq =>
    (hχ q hq).contMDiffAt.contMDiffWithinAt
  have hloc : ∀ q ∉ Z, map χ (𝓝 q) = 𝓝 (χ q) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn χ Zᶜ) (χ q) := fun q hq => by
    have hb := Canon.bijective_differential (hχ q hq) (by simp)
    exact Canon.map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hZ.isOpen_compl hsm hi
      hq hb
  have hnhds : χ '' (Zᶜ ∩ {SphereThree.northPole}ᶜ) ∈ 𝓝 (boxSphere p) := by
    rw [← h, ← (hloc _ hx).1]
    exact image_mem_map (inter_mem (hZ.isOpen_compl.mem_nhds hx)
      (isOpen_compl_singleton.mem_nhds (Canon.toSphereThree_ne_northPole x)))
  filter_upwards [(boxSphere_spec p).2.2.1.continuousAt.eventually_mem hnhds] with q hq
  obtain ⟨y, ⟨hy, hyN⟩, hyq⟩ := hq
  have hval : readBack χ Z q = ofSphereThree y := by
    rw [readBack, ← hyq, hi.leftInvOn_invFunOn hy]
  have hto : toSphereThree (readBack χ Z q) = y := by
    rw [hval, Canon.toSphereThree_ofSphereThree hyN]
  refine ⟨?_, hto.symm ▸ hy, hto.symm ▸ hyq⟩
  have hι : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ boxSphere q :=
    Canon.contMDiff_toSphereThree.contMDiffAt.comp q spaceEquiv.contDiff.contMDiff.contMDiffAt
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn χ Zᶜ) (boxSphere q) := hyq ▸ (hloc y hy).2
  have hne : invFunOn χ Zᶜ (boxSphere q) ≠ SphereThree.northPole := by
    rwa [← hyq, hi.leftInvOn_invFunOn hy]
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
      (ofSphereThree ∘ (invFunOn χ Zᶜ ∘ boxSphere)) q :=
    ContMDiffAt.comp (I' := 𝓡 3) q
      (Canon.isLocalDiffeomorphAt_ofSphereThree hne).1.contMDiffAt (h1.comp q hι)
  exact contMDiffAt_iff_contDiffAt.1 h3

end FiniteTypeFoundations.RelativeKirby

end
