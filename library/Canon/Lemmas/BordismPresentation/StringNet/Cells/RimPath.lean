/-
The rim of the standard square as a piecewise-linear path.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Rim

/-!
# The rim of the square as a path

The rim of the unit square runs piecewise linearly from the corner `0` back to it and misses the
centre of the square.

## Main results

* `BordismPresentation.StringNet.RimLoop.isPLMap_plane`: in the plane a continuous map that is a
  local affine selection is piecewise linear.
* `BordismPresentation.StringNet.RimLoop.isPLPath_rim`: the rim is a piecewise-linear path.
-/

namespace BordismPresentation.StringNet.RimLoop

open Set Filter Topology BordismPresentation.StringNet
open scoped Manifold

/-- In the plane a continuous map that near every point of its domain is a selection among
finitely many affine maps is piecewise linear. -/
theorem isPLMap_plane {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : Set V}
    {g : P → ℂ} (hg : Continuous g)
    (h : ∀ p : P, PL.IsAffineSelectionAt (Subtype.val : P → V) g p) :
    PL.IsPLMap 𝓘(ℝ, ℂ) g := by
  refine ⟨hg, fun e he p hp => ?_⟩
  have hmem := (PL.plGroupoid 𝓘(ℝ, ℂ)).compatible_of_mem_maximalAtlas
    (PL.plGroupoid 𝓘(ℝ, ℂ)).id_mem_maximalAtlas he
  have h1 := (hmem.1 (g p) (by simpa using hp)).comp (f' := g) (h p) hg.continuousAt
  exact h1.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp)

/-- The centre of the square. -/
noncomputable def centre : ℂ := ⟨1 / 2, 1 / 2⟩

/-- The affine map `t ↦ p + t • v`. -/
noncomputable def lineMap (p v : ℂ) : ℝ →ᵃ[ℝ] ℂ :=
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).toAffineMap + AffineMap.const ℝ ℝ p

/-- The rim is a piecewise-linear path. -/
theorem isPLPath_rim : IsPLPath rim := by
  classical
  refine isPLMap_plane (StringNets.continuous_rim.comp continuous_subtype_val) fun p => ?_
  refine ⟨univ, Filter.univ_mem, {lineMap 0 4, lineMap ⟨1, -1⟩ ⟨0, 4⟩, lineMap ⟨3, 1⟩ ⟨-4, 0⟩,
    lineMap ⟨0, 4⟩ ⟨0, -4⟩}, fun y _ => ?_⟩
  have hy : ((Icc (0 : ℝ) 1).domRestrict rim) y = rim y.1 := rfl
  simp only [hy, rim]
  split_ifs
  · exact ⟨lineMap 0 4, by simp, by apply Complex.ext <;> (simp [lineMap]; try ring)⟩
  · exact ⟨lineMap ⟨1, -1⟩ ⟨0, 4⟩, by simp, by apply Complex.ext <;> (simp [lineMap]; try ring)⟩
  · exact ⟨lineMap ⟨3, 1⟩ ⟨-4, 0⟩, by simp, by apply Complex.ext <;> (simp [lineMap]; try ring)⟩
  · exact ⟨lineMap ⟨0, 4⟩ ⟨0, -4⟩, by simp, by apply Complex.ext <;> (simp [lineMap]; try ring)⟩

/-- The rim starts at the corner `0`. -/
theorem rim_zero : rim 0 = 0 := by
  rw [rim, if_pos (by norm_num)]
  apply Complex.ext <;> simp

/-- The rim ends at the corner `0`. -/
theorem rim_one : rim 1 = 0 := by
  rw [rim, if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  apply Complex.ext <;> simp

/-- The rim lies in the square. -/
theorem rim_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rim t ∈ unitSquare := by
  obtain ⟨t0, t1⟩ := ht
  rw [rim]
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num <;> linarith

/-- The rim misses the centre. -/
theorem rim_ne_centre (t : ℝ) : rim t ≠ centre := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [rim, centre] at hr hi
  split_ifs at hr hi <;> (norm_num at hr; try norm_num at hi)

end BordismPresentation.StringNet.RimLoop
