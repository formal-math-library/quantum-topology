/-
The legs of the boundary fields of settled networks.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SettledLaws
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Exists

/-!
# Legs of boundary fields

In a settled network every boundary insertion has a leg, which is planar; a straight leg has its
velocity in the slice and along the lines of the collar, with positive rate of the depth.

## Main results

* `DefectTQFT.FRS.mfderivWithin_comp_fst`: functions of the points below a curve in `X × ℝ`.
* `DefectTQFT.FRS.Network.IsSettled.exists_boundaryLeg`: every insertion has a leg.
* `DefectTQFT.FRS.Network.IsSettled.leg_velocity`: the velocity of a straight leg.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

section

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- The rate of a function of the points below a curve in `X × ℝ` is its differential on the first
part of the velocity. -/
theorem mfderivWithin_comp_fst {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace Y] [ChartedSpace H Y]
    {f : ℝ → X × ℝ} (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {g : X → Y} (hg : MDifferentiableAt (𝓡∂ 2) J g (f s).1) :
    (mfderivWithin 𝓘(ℝ, ℝ) J (fun t => g (f t).1) (Icc (0 : ℝ) 1) s (1 : ℝ) : E) =
      mfderiv (𝓡∂ 2) J g (f s).1 (curveVelocity f s).1 := by
  have h1 := (mdifferentiableAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (x := f s)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt s ((hf s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 := (hg.hasMFDerivAt.comp_hasMFDerivWithinAt s h1).mfderivWithin
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc zero_lt_one s hs))
  refine (congrArg (fun L => L (1 : ℝ)) h2).trans ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [mfderiv_fst]
  rfl

/-- A curve in the slice has its velocity in the slice. -/
theorem curveVelocity_snd_eq_zero {f : ℝ → X × ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ f (Icc 0 1))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, (f t).2 = 0) :
    (curveVelocity f s).2 = 0 := by
  have h1 := (mdifferentiableAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (x := f s)).hasMFDerivAt
    |>.comp_hasMFDerivWithinAt s ((hf s hs).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Prod.snd ∘ f) (Icc (0 : ℝ) 1) s 0 :=
    (hasMFDerivWithinAt_const (0 : ℝ) (Icc (0 : ℝ) 1) s).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall h0) (h0 s hs)
  have h3 := (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
    (uniqueDiffOn_Icc zero_lt_one s hs)).eq h1 h2
  rw [mfderiv_snd] at h3
  exact congrArg (fun L => L (1 : ℝ)) h3

end

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier} {depth : X.carrier → ℝ}
  {proj : X.carrier → X.carrier}

namespace Network

namespace IsSettled

variable (hN : N.IsSettled D depth proj W)
include hN

/-- Every boundary insertion has a leg, which carries its object. -/
theorem exists_boundaryLeg (b : X.Bdry) :
    ∃ r, N.IsBoundaryLeg b r := by
  obtain ⟨c, hc, -⟩ := hN.boundaryField b
  obtain ⟨bot, top, hl, hbot, -, -⟩ := (hN.boundary c (Or.inl ⟨b, hc⟩)).1
  rw [hc] at hbot
  match bot, hbot with
  | [m, u], _ => exact ⟨u, c, hc, by rw [hl.1]; rfl⟩
  | [], h => simp [CouponKind.bottom] at h
  | [_], h => simp [CouponKind.bottom] at h
  | _ :: _ :: _ :: _, h => simp [CouponKind.bottom] at h

/-- The colour of a leg. -/
theorem leg_colour {b : X.Bdry} {r : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r) :
    N.colouring.ribbon r = X.bdryColour b := by
  obtain ⟨c, hc, hr⟩ := hb
  obtain ⟨bot, top, hl, hbot, -, -⟩ := (hN.boundary c (Or.inl ⟨b, hc⟩)).1
  rw [hc] at hbot
  rw [hl.1] at hr
  match bot, hbot, hr with
  | [m, u], h, hr =>
    simp only [List.map_cons, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq, and_true] at hr
    subst hr
    simpa [CouponKind.bottom] using (List.cons.inj (List.cons.inj h).2).1
  | [], h, _ => simp [CouponKind.bottom] at h
  | [_], h, _ => simp [CouponKind.bottom] at h
  | _ :: _ :: _ :: _, h, _ => simp [CouponKind.bottom] at h

/-- A straight leg has its velocity in the slice and along the lines, towards larger depth. -/
theorem leg_velocity {b : X.Bdry} {r : Fin N.graph.ribbons} (hb : N.IsBoundaryLeg b r)
    (hmono : StrictMonoOn (fun s => depth (N.strand r s).1) (Icc 0 1))
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, depth (N.strand r s).1 ≤ 1 ∧
      proj (N.strand r s).1 = X.bdryPt b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (N.strand r) s).2 = 0 ∧
      mfderiv (𝓡∂ 2) (𝓡∂ 2) proj (N.strand r s).1 (curveVelocity (N.strand r) s).1 = 0 ∧
      (0 : ℝ) < mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.strand r s).1
        (curveVelocity (N.strand r) s).1 := by
  obtain ⟨hdef, hsm, -, hinj, -⟩ := hN.isCollar
  have hf := N.strand_contMDiffOn r
  have h2 := curveVelocity_snd_eq_zero hf hs (hN.slice r hb.isPlanar)
  have hπ : mfderiv (𝓡∂ 2) (𝓡∂ 2) proj (N.strand r s).1 (curveVelocity (N.strand r) s).1 = 0 := by
    rw [← mfderivWithin_comp_fst hf hs ((hsm _ (hline s hs).1).mdifferentiableAt (by simp)),
      mfderivWithin_congr (fun t ht => (hline t ht).2) (hline s hs).2, mfderivWithin_const]
    rfl
  refine ⟨h2, hπ, ?_⟩
  have hd := mfderivWithin_comp_fst hf hs (hdef.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (J := 𝓘(ℝ, ℝ)) (g := depth)
  have hnn : (0 : ℝ) ≤ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.strand r s).1
      (curveVelocity (N.strand r) s).1 := by
    refine le_of_le_of_eq ?_ hd
    rw [mfderivWithin_eq_fderivWithin]
    exact hmono.monotoneOn.derivWithin_nonneg
  refine lt_of_le_of_ne hnn fun h => ?_
  have h1 : (curveVelocity (N.strand r) s).1 = 0 := hinj _ (hline s hs).1 _ h.symm hπ
  exact (N.framing_independent r s hs).ne_zero 0 (Prod.ext h1 h2)

end IsSettled

end Network

end DefectTQFT.FRS

end
