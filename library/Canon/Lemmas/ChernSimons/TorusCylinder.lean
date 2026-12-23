/-
The cylinders over the two-torus in the three-torus.
-/
import Canon.Lemmas.ChernSimons.LatticeData
import Canon.Lemmas.ChernSimons.TorusSquare
import Canon.Lemmas.Geometry.Manifold.ChainCross

/-!
# Cylinders of the two-torus in the three-torus

The product of the line with the two-torus maps to the three-torus by `(t, x) ↦ (t, x)`.

## Main definitions

* `ChernSimons.ThreeLattice.join`: the point `(t, z₀, z₁)` of space.
* `ChernSimons.ThreeLattice.sweep`: the map `(t, x) ↦ (t, x)` of `ℝ × T²` to `T³`.
-/

open Bundle MulOpposite Manifold
open scoped Manifold ContDiff
open ChernSimons.CircleTorus (area squareChain)

noncomputable section

namespace ChernSimons.ThreeLattice

/-- The point `(t, z₀, z₁)` of space. -/
def join : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cons (ContinuousLinearMap.fst ℝ ℝ _)
      fun i => (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ _)))

/-- The first coordinate. -/
theorem join_zero (p : ℝ × EuclideanSpace ℝ (Fin 2)) : join p 0 = p.1 := rfl

/-- The other coordinates. -/
theorem join_succ (p : ℝ × EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : join p i.succ = p.2 i := rfl

/-- The map `(t, x) ↦ (t, x)` of `ℝ × T²` to `T³`. -/
def sweep (p : ℝ × FlatTorus 2) : FlatTorus 3 := Fin.cons (p.1 : AddCircle (1 : ℝ)) p.2

/-- The map is covered by `join`. -/
theorem sweep_proj (t : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    sweep (t, FlatTorus.proj z) = FlatTorus.proj (join (t, z)) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rfl

/-- The map is smooth. -/
theorem contMDiff_sweep : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ sweep := by
  rintro ⟨t, x⟩
  obtain ⟨z, rfl⟩ := FlatTorus.proj_surjective x
  obtain ⟨Φ, hΦ, heq⟩ := FlatTorus.isLocalDiffeomorph_proj ∞ z
  have hy : FlatTorus.proj z ∈ Φ.target := heq hΦ ▸ Φ.map_source hΦ
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞
      (fun p : ℝ × FlatTorus 2 => (p.1, Φ.symm p.2)) (t, FlatTorus.proj z) :=
    contMDiffAt_fst.prodMk_space (ContMDiffAt.comp (g := Φ.symm) (t, FlatTorus.proj z)
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy)) contMDiffAt_snd)
  refine (((FlatTorus.contMDiff_proj ∞).comp join.contDiff.contMDiff).contMDiffAt.comp _
    h2).congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.continuousAt (x := (t, FlatTorus.proj z))).preimage_mem_nhds
    (Φ.open_target.mem_nhds hy)] with p hp
  show sweep p = FlatTorus.proj (join (p.1, Φ.symm p.2))
  rw [← sweep_proj, heq (Φ.symm.map_source hp)]
  exact congrArg (fun q => sweep (p.1, q)) (Φ.right_inv hp).symm

end ChernSimons.ThreeLattice
