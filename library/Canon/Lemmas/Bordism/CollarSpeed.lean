/-
The outgoing collar of a bordism run at double speed.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Cut
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# The outgoing collar of a bordism run at double speed

The outgoing collar of a bordism may be run at double speed.  The bordism that results is
equivalent to the first one, by the uniqueness of collars, but the smooth structure in which its
collar fits the incoming collar of another bordism is a different one.

## Main definitions

* `BordismB.fastOut W`: the bordism `W` with its outgoing collar run at double speed.

## Main results

* `BordismB.fastOut_equiv`: it is equivalent to `W`.
* `BordismB.not_isLocalDiffeomorphAt_bicollar_fastOut`: where the two-sided collar made with the
  given collar is a local diffeomorphism, the one made with the fast collar is not.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

open Manifold

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The map `t ↦ 2 t` of the half line preserves orientation. -/
theorem preservesAt_halfLineMap_two_mul (q : EuclideanHalfSpace 1) :
    halfLine.PreservesAt halfLine (halfLineMap (2 * ·)) q := by
  have h0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ 2 * t := fun t ht => by positivity
  have hd : MDifferentiableAt (𝓡∂ 1) (𝓡∂ 1) (halfLineMap (2 * ·)) q :=
    (contMDiff_halfLineMap (contDiff_const.mul contDiff_id) h0).mdifferentiableAt (by simp)
  refine Orientation.PreservesAt.of_comp_left (g := halfLineCoord)
    (preservesAt_halfLineCoord _) ?_ (hasMFDerivAt_halfLineCoord _).mdifferentiableAt hd
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 (halfLineCoord q) := by
    simpa using (hasDerivAt_id (halfLineCoord q)).const_mul 2
  rw [show halfLineCoord ∘ halfLineMap (2 * ·) = (fun t : ℝ => 2 * t) ∘ halfLineCoord from
    funext fun t => halfLineCoord_map (h0 _ (halfLineCoord_nonneg t))]
  exact Orientation.PreservesAt.comp (g := fun t : ℝ => 2 * t) (f := halfLineCoord)
    (Orientation.preservesAt_ofModel_of_hasDerivAt_pos h2 two_pos _)
    (preservesAt_halfLineCoord q) h2.differentiableAt.mdifferentiableAt
    (hasMFDerivAt_halfLineCoord q).mdifferentiableAt

/-- The map `t ↦ 2 t` fixes the end point of the half line. -/
theorem halfLineMap_two_mul_zero : halfLineMap (2 * ·) (halfLineMk 0) = halfLineMk 0 := by
  rw [halfLineMap_mk _ le_rfl, mul_zero]

/-- The bordism `W` with its outgoing collar run at double speed: its point `(t, y)` is the point
`(2 t, y)` of the outgoing collar of `W`. -/
def fastOut (W : BordismB M N) : BordismB M N :=
  have hκ : ContDiff ℝ ∞ fun t : ℝ => 2 * t := contDiff_const.mul contDiff_id
  have hpos (t : ℝ) : 0 < deriv (fun t : ℝ => 2 * t) t :=
    two_pos.trans_eq (((hasDerivAt_id t).const_mul 2).deriv.trans (mul_one 2)).symm
  have hl := isLocalDiffeomorph_prodMap_halfLineMap_of_deriv_pos (J := 𝓡 m) (X := N.carrier) hκ
    hpos (mul_zero 2)
  have hm : MDifferentiable (𝓡∂ 1) (𝓡∂ 1) (halfLineMap (2 * ·)) := fun t =>
    (contMDiff_halfLineMap hκ fun _ ht => mul_nonneg zero_le_two ht).mdifferentiableAt (by simp)
  { W with
    outCollar := W.outCollar ∘ Prod.map (halfLineMap (2 * ·)) id
    isLocalDiffeomorph_outCollar := fun p =>
      IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) W.carrier (hl p) (W.isLocalDiffeomorph_outCollar _)
    injective_outCollar := W.injective_outCollar.comp
      (injective_prodMap_halfLineMap (strictMono_of_deriv_pos hpos) (mul_zero 2))
    reverses_outCollar := fun p =>
      Orientation.PreservesAt.comp (g := W.outCollar) (W.reverses_outCollar _)
        (Orientation.PreservesAt.prodMap (preservesAt_halfLineMap_two_mul p.1)
          (Orientation.preservesAt_id _ _) (hm p.1) mdifferentiableAt_id)
        ((W.isLocalDiffeomorph_outCollar _).mdifferentiableAt (by simp))
        ((hm p.1).prodMap mdifferentiableAt_id)
    disjoint_range := W.disjoint_range.mono_right (range_comp_subset_range _ _)
    boundary_eq := by
      refine W.boundary_eq.trans (congrArg _ ?_)
      rw [W.image_outCollar_zero]
      ext w
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl,
          congrArg (fun t => W.outCollar (t, y)) halfLineMap_two_mul_zero⟩
      · rintro ⟨⟨t, y⟩, ht, rfl⟩
        obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
        exact ⟨y, (congrArg (fun t => W.outCollar (t, y)) halfLineMap_two_mul_zero).symm⟩ }

/-- On the boundary the fast collar is the given one. -/
theorem fastOut_outCollar_zero (W : BordismB M N) (y : N.carrier) :
    W.fastOut.outCollar (halfLineMk 0, y) = W.outCollar (halfLineMk 0, y) :=
  congrArg (fun t => W.outCollar (t, y)) halfLineMap_two_mul_zero

/-- The fast collar has the same end as the given one. -/
theorem image_fastOut_outCollar (W : BordismB M N) :
    W.fastOut.outCollar '' {p | p.1.1 0 = 0} = W.outCollar '' {p | p.1.1 0 = 0} := by
  rw [W.fastOut.image_outCollar_zero, W.image_outCollar_zero]
  exact congrArg range (funext W.fastOut_outCollar_zero)

/-- A bordism with its outgoing collar run at double speed is equivalent to the bordism. -/
theorem fastOut_equiv (W : BordismB M N) : W.fastOut.Equiv W :=
  equiv_of_boundary (Diffeomorph.refl _ W.carrier _) (Orientation.Preserves.id _)
    (fun _ => rfl) W.fastOut_outCollar_zero

/-- The two-sided collar made with the fast collar is the one made with the given collar, run at
double speed on the negative half line. -/
theorem bicollar_fastOut {X : Type*} (W₁ : BordismB M N) (W₂ : BordismB N P)
    (j₁ : W₁.carrier → X) (j₂ : W₂.carrier → X) (s : ℝ) (y : N.carrier) :
    bicollar W₁.fastOut W₂ j₁ j₂ (s, y) =
      bicollar W₁ W₂ j₁ j₂ (3 / 2 * s - |s| / 2, y) := by
  rcases le_or_gt s 0 with hs | hs
  · have h : 3 / 2 * s - |s| / 2 = 2 * s := by rw [abs_of_nonpos hs]; ring
    have h2 : 2 * s ≤ 0 := by linarith
    rw [h]
    unfold bicollar
    rw [if_pos hs, if_pos h2]
    change j₁ (W₁.outCollar (halfLineMap (2 * ·) (halfLineMk (-s)), y)) = _
    rw [halfLineMap_mk _ (neg_nonneg.2 hs), mul_neg]
  · have h : 3 / 2 * s - |s| / 2 = s := by rw [abs_of_pos hs]; ring
    rw [h]
    unfold bicollar
    rw [if_neg hs.not_ge, if_neg hs.not_ge]

/-- Where the two-sided collar made with the given collar is a local diffeomorphism, the one made
with the fast collar is not: at the common boundary it has a kink. -/
theorem not_isLocalDiffeomorphAt_bicollar_fastOut {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] {W₁ : BordismB M N} {W₂ : BordismB N P}
    {j₁ : W₁.carrier → X} {j₂ : W₂.carrier → X} {y : N.carrier}
    (h : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ (bicollar W₁ W₂ j₁ j₂)
      (0, y)) :
    ¬ IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
      (bicollar W₁.fastOut W₂ j₁ j₂) (0, y) := by
  intro h'
  have h0 : bicollar W₁.fastOut W₂ j₁ j₂ (0, y) = bicollar W₁ W₂ j₁ j₂ (0, y) := by
    simp [bicollar_fastOut]
  have hc : Continuous fun s : ℝ => ((3 / 2 * s - |s| / 2, y) : ℝ × N.carrier) := by fun_prop
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
      (fun s : ℝ => (h.localInverse (bicollar W₁.fastOut W₂ j₁ j₂ (s, y))).1) 0 := by
    have hi : MDifferentiableAt (𝓡∂ (m + 1)) (𝓘(ℝ, ℝ).prod (𝓡 m)) h.localInverse
        (bicollar W₁.fastOut W₂ j₁ j₂ (0, y)) :=
      h0 ▸ h.localInverse_mdifferentiableAt (by simp)
    exact mdifferentiableAt_fst.comp (0 : ℝ) (hi.comp (0 : ℝ)
      ((h'.mdifferentiableAt (by simp)).comp (0 : ℝ)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)))
  have he : (fun s : ℝ => (h.localInverse (bicollar W₁.fastOut W₂ j₁ j₂ (s, y))).1) =ᶠ[𝓝 0]
      fun s => 3 / 2 * s - |s| / 2 := by
    have ht : Tendsto (fun s : ℝ => ((3 / 2 * s - |s| / 2, y) : ℝ × N.carrier)) (𝓝 0)
        (𝓝 (0, y)) := by simpa using hc.tendsto 0
    filter_upwards [ht.eventually h.localInverse_eventuallyEq_left] with s hs
    rw [bicollar_fastOut]
    exact congrArg Prod.fst hs
  have hd := he.differentiableAt_iff.1 hf.differentiableAt
  refine not_differentiableAt_abs_zero ?_
  have h3 := ((differentiableAt_id.const_mul (3 / 2 : ℝ)).sub hd).const_mul (2 : ℝ)
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [Pi.sub_apply, id]
  ring

end BordismB
