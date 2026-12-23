/-
Two unit balls and the pants of space make a unit ball.
-/
import Canon.Lemmas.CGP.Pants.Cobordism
import Canon.Lemmas.CGP.SpaceModel
import Canon.Lemmas.CGP.UnionGluing
import Canon.Lemmas.CGP.UnitValue.Shrink
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Two unit balls and the pants make a unit ball

The ball of radius `4` is cut along the two unit spheres around `(-2, 0, 0)` and `(2, 0, 0)`.
The outer part is a model of the pants and two copies of a model of the unit ball, translated to
the two centres, fill the inner part.  The radial shrinking of the ball of radius `4` onto the
unit ball therefore exhibits every model of the unit ball as a gluing of the disjoint union of
two unit balls and the pants.

## Main results

* `CGP.UnitValue.exists_isGluing_pants`: the gluing, read in space on both pieces.
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB BordismB CGP.Pants Set Filter

noncomputable section

namespace CGP.UnitValue

/-- A translate of the closed unit ball to one of the two centres lies in the open ball of
radius `4`. -/
theorem add_center_mem_ball (B : UnitBall.Model) {c : ℝ} (hc : c = -2 ∨ c = 2)
    (w : B.W.carrier) :
    (B.ι w + (c, 0, 0)).1 ^ 2 + (B.ι w + (c, 0, 0)).2.1 ^ 2 + (B.ι w + (c, 0, 0)).2.2 ^ 2 <
      4 ^ 2 := by
  obtain ⟨-, -, hrange, -⟩ := B.isSpaceModel
  have hw : B.ι w ∈ range B.ι := mem_range_self w
  rw [hrange] at hw
  have hw' : (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := hw
  simp only [Prod.fst_add, Prod.snd_add, add_zero]
  rcases hc with rfl | rfl <;>
    nlinarith [sq_nonneg (B.ι w).2.1, sq_nonneg (B.ι w).2.2, sq_nonneg ((B.ι w).1 - 1),
      sq_nonneg ((B.ι w).1 + 1)]

/-- A point of a model of the unit ball off the sphere is an interior point. -/
theorem isInteriorPoint_of_notMem_outEnd (B : UnitBall.Model) {w : B.W.carrier}
    (hw : w ∉ B.W.outCollar '' {p | p.1.1 0 = 0}) : (𝓡∂ (2 + 1)).IsInteriorPoint w := by
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : w ∈ (𝓡∂ (2 + 1)).boundary B.W.carrier := h
  rw [B.W.boundary_eq] at h'
  rcases h' with ⟨z, -, -⟩ | h'
  · exact isEmptyElim z.2
  · exact hw h'

/-- A model of the unit ball, translated to a centre and read in the ball of radius `4`, is a
local diffeomorphism which preserves orientation off the sphere. -/
theorem isLocalDiffeomorphAt_translate (B : UnitBall.Model) (B4 : BallModel 4) {c : ℝ}
    (hc : c = -2 ∨ c = 2) {w : B.W.carrier} (hw : w ∉ B.W.outCollar '' {p | p.1.1 0 = 0}) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (fun v => B4.σ (B.ι v + (c, 0, 0))) w ∧
      B.W.orientation.PreservesAt B4.W.orientation (fun v => B4.σ (B.ι v + (c, 0, 0))) w := by
  obtain ⟨hι, -, -, hor⟩ := B.isSpaceModel
  obtain ⟨L, hL, -⟩ := hor w
  have hbij : Function.Bijective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w) := by
    have e : ⇑L = ⇑(mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) B.ι w) := funext hL
    exact e ▸ L.bijective
  have hmem := add_center_mem_ball B hc w
  let T : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ) :=
    { toEquiv := Equiv.addRight ((c, 0, 0) : ℝ × ℝ × ℝ)
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  have h1 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ B.ι w :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (isInteriorPoint_of_notMem_outEnd B hw) (Eventually.of_forall fun y => hι y) hbij
  have h2 : IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun v => B.ι v + (c, 0, 0)) w :=
    h1.comp _ _ (T.isLocalDiffeomorph (B.ι w))
  have hT : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) T (B.ι w) := by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos spaceOrientation ?_
    have e : fderiv ℝ (⇑T) (B.ι w) = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
      ((hasFDerivAt_id (B.ι w)).add_const ((c, 0, 0) : ℝ × ℝ × ℝ)).fderiv
    rw [e]
    simp [ContinuousLinearMap.det]
  refine ⟨h2.comp _ _ (B4.isLocalDiffeomorphAt_σ hmem), ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (g := B4.σ) (f := fun v => B.ι v + (c, 0, 0))
    (B4.preservesAt_σ _ hmem)
    (Manifold.Orientation.PreservesAt.comp (g := T) (f := B.ι) hT (hor w)
      (T.mdifferentiable (by simp) _) (hι.mdifferentiableAt (by simp)))
    ((B4.isLocalDiffeomorphAt_σ hmem).mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))

/-- The height function is not positive exactly inside the two closed unit balls. -/
theorem pantsg_nonpos_iff (B4 : BallModel 4) (w : B4.W.carrier) :
    pantsg B4 w ≤ 0 ↔ ((B4.ι w).1 + 2) ^ 2 + (B4.ι w).2.1 ^ 2 + (B4.ι w).2.2 ^ 2 ≤ 1 ∨
      ((B4.ι w).1 - 2) ^ 2 + (B4.ι w).2.1 ^ 2 + (B4.ι w).2.2 ^ 2 ≤ 1 := by
  rw [← not_lt, pantsg_pos_iff, pantsDist_pos_iff, not_and_or, not_lt, not_lt]

/-- The shrinking sends the radial collar of the sphere of radius `4` to that of the unit
sphere, with the same depths. -/
theorem shrink_collar {φ : ℝ → ℝ} (h : IsProfile φ) {t : ℝ} (ht : t < 1 / 32)
    (x : (ClosedOrientedManifold.sphere 2).carrier) :
    shrink φ ((4 - t) * x.1 0, (4 - t) * x.1 1, (4 - t) * x.1 2) =
      ((1 - t) * x.1 0, (1 - t) * x.1 1, (1 - t) * x.1 2) := by
  have hy : radius (x.1 0, x.1 1, x.1 2) = 1 := by
    rw [radius, Pants.sphere_sq x, Real.sqrt_one]
  have hs := h.shrink_smul hy (t := 4 - t) (by linarith)
  rw [h.eq_high _ (by linarith), show (4 : ℝ) - t - 3 = 1 - t by ring] at hs
  simpa using hs

/-- **Two unit balls and the pants make a unit ball.**  For models `B` and `B'` of the unit ball
there are a model `P` of the pants and maps into `B'` which exhibit it as a gluing of `B ⊔ B` and
`P`; read in space, they are the shrinking after the translations to `(-2, 0, 0)` and `(2, 0, 0)`,
and the shrinking on the pants. -/
theorem exists_isGluing_pants (B B' : UnitBall.Model)
    (f : ((ClosedOrientedManifold.empty 2).sum (ClosedOrientedManifold.empty 2)).carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.empty 2).carrier)
    (hf : ((ClosedOrientedManifold.empty 2).sum
      (ClosedOrientedManifold.empty 2)).orientation.Preserves
        (ClosedOrientedManifold.empty 2).orientation f)
    {φ : ℝ → ℝ} (h : IsProfile φ) :
    ∃ (P : Pants.Model) (j₁ : B.W.carrier ⊕ B.W.carrier → B'.W.carrier)
      (j₂ : P.W.carrier → B'.W.carrier),
      IsGluing (B.W.sum B.W) P.W (B'.W.relabelIn f hf) j₁ j₂ ∧
      (∀ w, B'.ι (j₁ (Sum.inl w)) = shrink φ (B.ι w + (-2, 0, 0))) ∧
      (∀ w, B'.ι (j₁ (Sum.inr w)) = shrink φ (B.ι w + (2, 0, 0))) ∧
      ∀ w, B'.ι (j₂ w) = shrink φ (P.ι w) := by
  obtain ⟨B4⟩ := nonempty_ballModel 4 (by norm_num)
  obtain ⟨D, hβ, hg, -, ha⟩ := exists_pantsCut B4
  -- the ball of radius `4`, shrunk, is the model `B'`
  have hmodel : IsSpaceModel B4.W (shrink φ ∘ B4.ι)
      {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 1} :=
    ⟨h.contDiff_shrink.contMDiff.comp B4.contMDiff_ι, h.injective_shrink.comp B4.injective_ι,
      by rw [range_comp, B4.range_ι, h.image_shrink],
      fun w => (h.preservesAt_shrink _).comp (B4.preserves_ι w)
        (h.contDiff_shrink.contMDiff.mdifferentiableAt (by simp))
        (B4.contMDiff_ι.mdifferentiableAt (by simp))⟩
  obtain ⟨ψ, hψ, hψι⟩ := exists_isBordismEquiv_of_isSpaceModel hmodel B'.isSpaceModel
    (ε := 1 / 32) (by norm_num) (fun p _ => isEmptyElim p.2) fun p hp => by
      show shrink φ (B4.ι (B4.W.outCollar p)) = B'.ι (B'.W.outCollar p)
      rw [B4.ι_outCollar p.1 hp p.2, shrink_collar h hp,
        B'.ι_outCollar p.1 (hp.trans (by norm_num)) p.2]
  -- the two translated balls fill the part below the cut
  let i₁ : B.W.carrier ⊕ B.W.carrier → B4.W.carrier :=
    Sum.elim (fun w => B4.σ (B.ι w + (-2, 0, 0))) fun w => B4.σ (B.ι w + (2, 0, 0))
  have hleft : ∀ w, B4.ι (i₁ (Sum.inl w)) = B.ι w + (-2, 0, 0) := fun w =>
    B4.ι_σ_of_le (add_center_mem_ball B (Or.inl rfl) w).le
  have hright : ∀ w, B4.ι (i₁ (Sum.inr w)) = B.ι w + (2, 0, 0) := fun w =>
    B4.ι_σ_of_le (add_center_mem_ball B (Or.inr rfl) w).le
  obtain ⟨hι, hιinj, hrange, -⟩ := B.isSpaceModel
  have hball : ∀ w, (B.ι w).1 ^ 2 + (B.ι w).2.1 ^ 2 + (B.ι w).2.2 ^ 2 ≤ 1 := fun w => by
    have h : B.ι w ∈ range B.ι := mem_range_self w
    rw [hrange] at h
    exact h
  have hsep : ∀ a b, B.ι a + ((-2, 0, 0) : ℝ × ℝ × ℝ) ≠ B.ι b + (2, 0, 0) := fun a b h => by
    have h1 := congrArg Prod.fst h
    simp only [Prod.fst_add] at h1
    nlinarith [hball a, hball b, sq_nonneg (B.ι a).2.1, sq_nonneg (B.ι a).2.2,
      sq_nonneg (B.ι b).2.1, sq_nonneg (B.ι b).2.2, sq_nonneg ((B.ι a).1 - 1),
      sq_nonneg ((B.ι b).1 + 1)]
  have hi : Function.Injective i₁ := by
    intro a b h
    have h' := congrArg B4.ι h
    rcases a with a | a <;> rcases b with b | b <;> simp only [hleft, hright] at h'
    · exact congrArg Sum.inl (hιinj (add_right_cancel h'))
    · exact absurd h' (hsep a b)
    · exact absurd h'.symm (hsep b a)
    · exact congrArg Sum.inr (hιinj (add_right_cancel h'))
  have hc : Continuous i₁ :=
    (B4.contMDiffOn_σ.continuousOn.comp_continuous (hι.continuous.add continuous_const)
        (add_center_mem_ball B (Or.inl rfl))).sumElim
      (B4.contMDiffOn_σ.continuousOn.comp_continuous (hι.continuous.add continuous_const)
        (add_center_mem_ball B (Or.inr rfl)))
  have hr : range i₁ = {x | D.g x ≤ 0} := by
    rw [hg]
    ext x
    constructor
    · rintro ⟨w | w, rfl⟩ <;> refine (pantsg_nonpos_iff B4 _).2 ?_
      · exact Or.inl (by rw [hleft]; simpa using hball w)
      · exact Or.inr (by rw [hright]; simpa using hball w)
    · intro hx
      have hget : ∀ c : ℝ, ((B4.ι x).1 - c) ^ 2 + (B4.ι x).2.1 ^ 2 + (B4.ι x).2.2 ^ 2 ≤ 1 →
          ∃ w, B.ι w + ((c, 0, 0) : ℝ × ℝ × ℝ) = B4.ι x := by
        intro c h
        have h' : B4.ι x - ((c, 0, 0) : ℝ × ℝ × ℝ) ∈ range B.ι := by
          rw [hrange]
          simpa using h
        obtain ⟨w, hw⟩ := h'
        exact ⟨w, by rw [hw, sub_add_cancel]⟩
      rcases (pantsg_nonpos_iff B4 x).1 hx with h | h
      · obtain ⟨w, hw⟩ := hget (-2) (by simpa using h)
        exact ⟨Sum.inl w, B4.injective_ι ((hleft w).trans hw)⟩
      · obtain ⟨w, hw⟩ := hget 2 h
        exact ⟨Sum.inr w, B4.injective_ι ((hright w).trans hw)⟩
  have hl : ∀ w, w ∉ (B.W.sum B.W).outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ i₁ w ∧
        (B.W.sum B.W).orientation.PreservesAt B4.W.orientation i₁ w := by
    rintro (w | w) hw
    · have h := isLocalDiffeomorphAt_translate B B4 (Or.inl rfl) (w := w) fun ⟨p, hp, he⟩ =>
        hw ⟨(p.1, Sum.inl p.2), hp, congrArg Sum.inl he⟩
      exact ⟨isLocalDiffeomorphAt_comp_inl_iff.1 h.1,
        (Manifold.Orientation.preservesAt_comp_inl_iff _ _ _ i₁ w).1 h.2⟩
    · have h := isLocalDiffeomorphAt_translate B B4 (Or.inr rfl) (w := w) fun ⟨p, hp, he⟩ =>
        hw ⟨(p.1, Sum.inr p.2), hp, congrArg Sum.inr he⟩
      exact ⟨isLocalDiffeomorphAt_comp_inr_iff.1 h.1,
        (Manifold.Orientation.preservesAt_comp_inr_iff _ _ _ i₁ w).1 h.2⟩
  have hpre : (ClosedOrientedManifold.empty 2).orientation.Preserves
      ((ClosedOrientedManifold.empty 2).sum (ClosedOrientedManifold.empty 2)).orientation
      f.symm := fun x => isEmptyElim x
  have hout : ∀ p : EuclideanHalfSpace 1 ×
      ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2)).carrier,
      p.1.1 0 < 1 / 8 → i₁ ((B.W.sum B.W).outCollar p) = D.β (-(p.1.1 0), p.2) := by
    rintro ⟨u, x | x⟩ hu <;> rw [hβ]
    · show B4.σ (B.ι (B.W.outCollar (u, x)) + (-2, 0, 0)) =
        B4.σ (shellPoint (-2) (-(u.1 0)) x)
      rw [B.ι_outCollar u hu x]
      simp [shellPoint, sub_eq_add_neg, add_comm]
    · show B4.σ (B.ι (B.W.outCollar (u, x)) + (2, 0, 0)) =
        B4.σ (shellPoint 2 (-(u.1 0)) x)
      rw [B.ι_outCollar u hu x]
      simp [shellPoint, sub_eq_add_neg, add_comm]
  have hcut : IsGluing ((B.W.sum B.W).relabelIn f.symm hpre) D.bordism B4.W i₁ D.incl :=
    D.isGluing ((B.W.sum B.W).relabelIn f.symm hpre) i₁ hc hi hr hl
      ⟨1 / 8, by norm_num, hout⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  have hglue := hcut.congr_target hψ
  let P : Pants.Model :=
    { W := D.bordism
      ι := pantsMap D
      σ := pantsInv hg
      isSpaceModel := ⟨contMDiff_pantsMap, injective_pantsMap, range_pantsMap hg,
        preserves_pantsMap⟩
      ι_collar := fun u hu x => ⟨pantsMap_inCollar hβ ha u hu (Sum.inl x),
        pantsMap_inCollar hβ ha u hu (Sum.inr x), pantsMap_outCollar ha u hu x⟩
      σ_ι := pantsInv_pantsMap hg
      contMDiffOn_σ := fun p hp => (contMDiffAt_pantsInv hg hp).contMDiffWithinAt
      preservesAt_σ := fun p h4 h1 h2 => preservesAt_pantsInv hg ⟨h4, h1, h2⟩ }
  refine ⟨P, ψ ∘ i₁, ψ ∘ D.incl, ?_, fun w => ?_, fun w => ?_, fun w => hψι _⟩
  · exact IsGluing.mk hglue.continuous_left hglue.continuous_right hglue.injective_left
      hglue.injective_right hglue.range_union hglue.eq_iff hglue.isLocalDiffeomorphAt_left
      hglue.preservesAt_left hglue.isLocalDiffeomorphAt_right hglue.preservesAt_right
      hglue.isLocalDiffeomorphAt_bicollar ⟨1, one_pos, fun p _ => isEmptyElim (f p.2)⟩
      hglue.exists_outCollar
  · exact (hψι _).trans (congrArg (shrink φ) (hleft w))
  · exact (hψι _).trans (congrArg (shrink φ) (hright w))

end CGP.UnitValue
