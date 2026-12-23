/-
Bottom-top tangle presentations of cobordisms, after Cheptea–Habiro–Massuyeau, A functorial LMO
invariant for Lagrangian cobordisms, §2.3.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Loops

/-!
# Bottom-top tangles presenting cobordisms

Digging along the components of a bottom-top tangle `(B, γ)` of type `(g, f)` gives a cobordism
from `F_g` to `F_f`.  Its bottom surface is the bottom face with the sides of the tunnels: each
handle of `F_f` is the side of a tube.  Its top surface is identified with `F_g` by the images of
the based loops `αᵢ`, `βᵢ`: they go to the longitude and to the meridian of the `i`-th top
component, a bottom handle sending them to the meridian and to the longitude.

## Main definitions

* `FiniteTypeFoundations.alphaLoop`, `FiniteTypeFoundations.betaLoop`: the based loops of `F_g`.
* `FiniteTypeFoundations.BottomTopTangle.Presents`: digging along the tangle gives the cobordism.
-/

open Set
open scoped unitInterval

noncomputable section

namespace FiniteTypeFoundations

variable {n : ℕ} (i : Fin n)

/-- The point of handle `i` with the parameter `t` along it, from the right foot to the left one,
and the angle `θ` around it, measured as the disc coordinate `exp (θ I)` of the feet. -/
def handleTubePoint (t θ : ℝ) : Space :=
  handlePoint i ((1 / 4 + Real.sin θ / 12) * Real.cos (Real.pi * t)) (-(Real.cos θ / 12))
    ((1 / 4 + Real.sin θ / 12) * Real.sin (Real.pi * t))

theorem continuous_handleTubePoint : Continuous fun p : ℝ × ℝ => handleTubePoint i p.1 p.2 := by
  unfold handleTubePoint handlePoint; fun_prop

theorem handleTubePoint_mem (t : I) (θ : ℝ) : handleTubePoint i t θ ∈ standardSurface n := by
  have hs := abs_le.1 (Real.abs_sin_le_one θ)
  have hc := abs_le.1 (Real.abs_cos_le_one θ)
  have hs' := Real.sin_le_one (Real.pi * t)
  have hc' := abs_le.1 (Real.abs_cos_le_one (Real.pi * t))
  have hnn : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t.2.1)
      (mul_le_of_le_one_right Real.pi_pos.le t.2.2)
  have hR : 0 ≤ 1 / 4 + Real.sin θ / 12 := by linarith
  refine ⟨abs_handlePoint_zero_le i (abs_le.2 ⟨by nlinarith, by nlinarith⟩) _ _, ?_, ?_,
    Or.inr ⟨i, ?_⟩⟩
  · show |-(Real.cos θ / 12)| ≤ 1
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · show 0 ≤ _
    exact mul_nonneg hR hnn
  · rw [coreDistSq, handleTubePoint, handleCoord_handlePoint, sub_self, add_zero]
    show (√(((1 / 4 + Real.sin θ / 12) * Real.cos (Real.pi * t)) ^ 2 +
        ((1 / 4 + Real.sin θ / 12) * Real.sin (Real.pi * t)) ^ 2) - 1 / 4) ^ 2 +
        (-(Real.cos θ / 12)) ^ 2 = _
    have e : ((1 / 4 + Real.sin θ / 12) * Real.cos (Real.pi * t)) ^ 2 +
        ((1 / 4 + Real.sin θ / 12) * Real.sin (Real.pi * t)) ^ 2 =
          (1 / 4 + Real.sin θ / 12) ^ 2 := by
      linear_combination (1 / 4 + Real.sin θ / 12) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi * t)
    rw [e, Real.sqrt_sq hR]
    linear_combination (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq θ

/-- A point of the square in front of the feet. -/
theorem frontPoint_mem {x y : ℝ} (hx : |x| ≤ 1) (hy : -1 ≤ y) (hy' : y ≤ -(1 / 12)) :
    !₂[x, y, 0] ∈ standardSurface n := by
  refine ⟨hx, abs_le.2 ⟨hy, (le_trans hy' (by norm_num) : y ≤ 1)⟩, le_rfl, Or.inl ⟨rfl, fun j => ?_⟩⟩
  exact le_add_of_nonneg_of_le (sq_nonneg _) (show (1 / 12 : ℝ) ^ 2 ≤ y ^ 2 by nlinarith)

theorem abs_pairPoint_le (right : Bool) : |pairPoint n i right| ≤ 1 := by
  cases right <;> simp only [pairPoint, Bool.false_eq_true, ↓reduceIte] <;>
    · have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
      have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hn, div_le_iff₀ hn]
      constructor <;> linarith

/-- The front of a foot of handle `i`. -/
def footFront (right : Bool) : standardSurface n :=
  ⟨!₂[pairPoint n i right, -(1 / 12), 0],
    frontPoint_mem (abs_pairPoint_le i right) (by norm_num) le_rfl⟩

/-- The straight path in the square from the base point to the front of a foot of handle `i`. -/
def footApproach (right : Bool) : Path (surfaceBasepoint n) (footFront i right) where
  toFun t := ⟨!₂[(t : ℝ) * pairPoint n i right, -1 + (t : ℝ) * (11 / 12), 0],
    frontPoint_mem (by
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact mul_le_one₀ t.2.2 (abs_nonneg _) (abs_pairPoint_le i right))
      (by linarith [t.2.1]) (by linarith [t.2.2])⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp [surfaceBasepoint])
  target' := Subtype.ext (by norm_num [footFront])

theorem handleTubePoint_zero_zero :
    handleTubePoint i 0 0 = !₂[pairPoint n i true, -(1 / 12), 0] := by
  simp [handleTubePoint, handlePoint, pairPoint]

theorem handleTubePoint_one_zero :
    handleTubePoint i 1 0 = !₂[pairPoint n i false, -(1 / 12), 0] := by
  simp [handleTubePoint, handlePoint, pairPoint]

/-- The parallel of handle `i`, along its front from the right foot to the left one. -/
def handleParallel : Path (footFront i true) (footFront i false) where
  toFun t := ⟨handleTubePoint i t 0, handleTubePoint_mem i t 0⟩
  continuous_toFun :=
    ((continuous_handleTubePoint i).comp (Continuous.prodMk continuous_subtype_val
      continuous_const)).subtype_mk _
  source' := Subtype.ext (handleTubePoint_zero_zero i)
  target' := Subtype.ext (handleTubePoint_one_zero i)

/-- The circle around the left foot of handle `i`, clockwise seen from above. -/
def footCircle : Path (footFront i false) (footFront i false) where
  toFun t := ⟨handleTubePoint i (1 : I) (2 * Real.pi * t), handleTubePoint_mem i 1 _⟩
  continuous_toFun :=
    ((continuous_handleTubePoint i).comp (Continuous.prodMk continuous_const
      (continuous_const.mul continuous_subtype_val))).subtype_mk _
  source' := Subtype.ext (by simp [footFront, handleTubePoint_one_zero])
  target' := Subtype.ext (by
    simp [footFront, handleTubePoint, handlePoint, pairPoint])

/-- The loop `αᵢ` of `F_n` based at `*`: the meridian of handle `i`, taken clockwise seen from
above around its left foot.

See more: chm-functorial-lmo-invariant p.8
Convention: with `betaLoop` it gives `αᵢ · βᵢ = +1`; both reach their feet from the base point by straight segments of the square. -/
def alphaLoop : Path (surfaceBasepoint n) (surfaceBasepoint n) :=
  ((footApproach i false).trans (footCircle i)).trans (footApproach i false).symm

/-- The loop `βᵢ` of `F_n` based at `*`: the parallel of handle `i`, run over the handle from the
right foot to the left one.

See more: chm-functorial-lmo-invariant p.8 -/
def betaLoop : Path (surfaceBasepoint n) (surfaceBasepoint n) :=
  ((footApproach i true).trans (handleParallel i)).trans (footApproach i false).symm

/-- The loops `γ₀` and `γ₁` of `X`, based at `x`, are homotopic relative to their ends within the
set `S`. -/
def HomotopicWithin {X : Type} [TopologicalSpace X] (S : Set X) (x : X) (γ₀ γ₁ : I → X) : Prop :=
  ∃ F : C(I × I, X), (∀ s, F (0, s) = γ₀ s) ∧ (∀ s, F (1, s) = γ₁ s) ∧
    (∀ t, F (t, 0) = x ∧ F (t, 1) = x) ∧ ∀ p, F p ∈ S

namespace BottomTopTangle

variable {g f : ℕ}

/-- The bottom-top tangle `T = (B, γ)` of type `(g, f)` **presents** the cobordism `M` from `F_g`
to `F_f`: `M` is obtained from `B` by digging along the components of `γ`.

An embedding `j` of `M` has the exterior of `γ` as image and extends the parametrisation of the
vertical faces.  On the bottom surface it is the evident one: the square goes to the bottom face
and handle `i` to the side of the tube around `γ⁻ᵢ`.  The top surface goes onto the dug top face
so that, in the fundamental group of that surface based at `*`, the loops `αᵢ`, `βᵢ` go to the
longitude and the meridian of `γ⁺ᵢ`.

See more: chm-functorial-lmo-invariant p.11
See more: chm-functorial-lmo-invariant p.12
Convention: the top loops `αᵢ`, `βᵢ` go to the longitude and the meridian, as D(Id) = Id requires (`α` bounds in `C₀¹`, the longitude of a trivial top arc in its exterior); these loops fix the top up to isotopy rel boundary, as in the source's remark; `j` preserves orientations as it extends the side. -/
def Presents (T : BottomTopTangle g f) (M : Cobordism g f) : Prop :=
  ∃ j : C(M.carrier, T.carrier),
    Topology.IsEmbedding j ∧ range j = T.exterior ∧
    (∀ p, j (M.side p) = T.side p) ∧
    (∀ (q : standardSurface f) (q' : standardSurface 0),
      (q' : Space) = q → j (M.bottom q) = T.bottom q') ∧
    (∀ (i : Fin f) (t : I) (θ : ℝ) (q : standardSurface f),
      (q : Space) = handleTubePoint i t θ →
        j (M.bottom q) =
          T.tube (.inr i) (TubeDomain.of t (Circle.exp θ) (by rw [Circle.norm_coe]; norm_num))) ∧
    range (j.comp M.top) = T.dugFace true ∧
    ∀ i : Fin g,
      HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
        (fun s => j (M.top (alphaLoop i s))) (fun s => T.longitude (.inl i) s) ∧
      HomotopicWithin (T.dugFace true) (T.basePoint (.inl i) : T.carrier)
        (fun s => j (M.top (betaLoop i s))) (fun s => T.meridian (.inl i) s)

end BottomTopTangle

end FiniteTypeFoundations
