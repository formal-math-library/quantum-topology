/-
The cylinder over a copy of `Y` as a domain of a round model.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.Puncture.ShellTube

/-!
# The cylinder over a copy of `Y` as a domain of a round model

The shell over a diffeomorphism to `Y` embeds the cylinder, reflecting smoothness.  Round tubes in
a piece and in the whole correspond.

## Main results

* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.contMDiffAt_of_cylinderShell`: smoothness is
  reflected.
* `BordismB.HandleCalculus.RoundAlgebra.RoundModel.band_roundTube_eq`, `inside_roundTube_eq`: tubes
  of pieces.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace HandleCalculus.RoundAlgebra

namespace RoundModel

variable {n : ℕ} [NeZero n] {Y : ClosedOrientedManifold 3} {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X] {o : Manifold.Orientation I X}
  (M : RoundModel n Y o) {A B : ClosedOrientedManifold 2} {F : BordismB A B}
  (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ F.carrier)

/-- The shell over a diffeomorphism is smooth. -/
theorem contMDiff_cylinderShell :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 3)) I ∞ (M.cylinderShell (S := F) e.symm) :=
  M.contMDiff_shell e.symm.contMDiff

/-- The shell over an orientation-preserving diffeomorphism preserves orientation. -/
theorem preserves_cylinderShell (he : Y.orientation.Preserves F.orientation e) :
    (TwoBordism.cylinder F).orientation.Preserves o (M.cylinderShell (S := F) e.symm) := fun w =>
  M.preservesAt_shell (p := w) (e.symm.contMDiff.mdifferentiableAt (by simp))
    (he.diffeomorph_symm w.2)

/-- **A map into the cylinder is smooth as soon as it is smooth into the model.** -/
theorem contMDiffAt_of_cylinderShell [T2Space X] {E' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H'] (J : ModelWithCorners ℝ E' H') {A' : Type}
    [TopologicalSpace A'] [ChartedSpace H' A'] {φ : A' → (TwoBordism.cylinder F).carrier} {x : A'}
    (h : ContMDiffAt J I ∞ (M.cylinderShell e.symm ∘ φ) x) :
    ContMDiffAt J ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ φ x := by
  have hce := (M.continuous_cylinderShell e.symm.contMDiff.continuous).isClosedEmbedding
    (M.injective_cylinderShell (a := e.symm) e.symm.injective)
  have hφ : ContinuousAt φ x := hce.isInducing.continuousAt_iff.2 h.continuousAt
  set q : ℝ × Y.carrier := (radius (φ x).1, e.symm (φ x).2)
  have hd := (M.ray_spec (p := q) (radius_pos (φ x).1)).1
  have hg : ContMDiffAt J (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (hd.localInverse ∘ (M.cylinderShell e.symm ∘ φ)) x :=
    hd.localInverse_contMDiffAt.comp x h
  have hc : ContinuousAt (fun z => ((radius (φ z).1, e.symm (φ z).2) : ℝ × Y.carrier)) x := by
    have hfst : Continuous fun w : (TwoBordism.cylinder F).carrier =>
        ((radius w.1, e.symm w.2) : ℝ × Y.carrier) :=
      ((continuous_const.add (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst))).prodMk
          (e.symm.contMDiff.continuous.comp continuous_snd))
    exact hfst.continuousAt.comp hφ
  have hev : ∀ᶠ z in 𝓝 x, hd.localInverse (M.cylinderShell e.symm (φ z)) =
      (radius (φ z).1, e.symm (φ z).2) :=
    hc.eventually hd.localInverse_eventuallyEq_left
  refine ContMDiffAt.prodMk (f := fun z => (φ z).1) (g := fun z => (φ z).2) ?_ ?_
  · refine (Manifold.isRealCoord_Icc (a := (0 : ℝ)) (b := 1)).contMDiffAt_of_coord J
      (fun z => (φ z).1) x (continuous_fst.continuousAt.comp hφ) ?_
    have h1 : ContDiff ℝ ∞ fun r : ℝ => (r - 1 / 4) * (4 / 3) := by fun_prop
    refine (h1.contMDiff.contMDiffAt.comp x hg.fst).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    show ((φ z).1 : ℝ) = ((hd.localInverse (M.cylinderShell e.symm (φ z))).1 - 1 / 4) * (4 / 3)
    rw [hz, radius]
    ring
  · refine (e.contMDiff.contMDiffAt.comp x hg.snd).congr_of_eventuallyEq ?_
    filter_upwards [hev] with z hz
    show (φ z).2 = e (hd.localInverse (M.cylinderShell e.symm (φ z))).2
    rw [hz, e.apply_symm_apply]

omit [NeZero n] in
/-- The shell over a piece is the shell of the whole on the piece. -/
theorem cylinderShell_comp {A₁ B₁ : ClosedOrientedManifold 2} {S : BordismB A₁ B₁}
    {a' : F.carrier → Y.carrier} (j : S.carrier → F.carrier) :
    M.cylinderShell (S := F) a' ∘ Prod.map id j = M.cylinderShell (a' ∘ j) := rfl

variable {y : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {eY : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡∂ 3⟯ y.carrier} {c : EuclideanSpace ℝ (Fin n)} {s : ℝ}
  {A₁ B₁ : ClosedOrientedManifold 2} {S : BordismB A₁ B₁} {a : S.carrier → Y.carrier}
  {a' : F.carrier → Y.carrier} {j : S.carrier → F.carrier} (hj : a' ∘ j = a) (hs : 0 < s)
  (hsub : M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a '' shellInterior S)
  (hsub' : M.proj ⁻¹' closedBall c (2 * s) ⊆ M.cylinderShell a' '' shellInterior F)
  (ha : Continuous a) (hai : Injective a) (ha' : Continuous a') (hai' : Injective a')
  (hloc : ∀ w : S.carrier, (𝓡∂ 3).IsInteriorPoint w →
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a w ∧ S.orientation.PreservesAt Y.orientation a w)
  (hloc' : ∀ w : F.carrier, (𝓡∂ 3).IsInteriorPoint w →
    IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ a' w ∧ F.orientation.PreservesAt Y.orientation a' w)
  (heY : Y.orientation.Preserves y.orientation eY)

include hj in
/-- The band of the tube in the whole is that of the tube in the piece. -/
theorem band_roundTube_eq :
    (M.roundTube ha' hai' hloc' heY hs hsub').band =
      Prod.map id j ∘ (M.roundTube ha hai hloc heY hs hsub).band := by
  funext p
  refine M.injective_cylinderShell hai' ?_
  show M.cylinderShell a' (M.pulledBand hs hsub' p) =
    (M.cylinderShell a' ∘ Prod.map id j) (M.pulledBand hs hsub p)
  rw [M.cylinderShell_comp, hj, (M.pulledBand_spec hs hsub' p).2, (M.pulledBand_spec hs hsub p).2]

include hj in
/-- The removed part of the whole is that of the piece. -/
theorem inside_roundTube_eq :
    (M.roundTube ha' hai' hloc' heY hs hsub').inside =
      Prod.map id j '' (M.roundTube ha hai hloc heY hs hsub).inside := by
  ext w
  show M.proj (M.cylinderShell a' w) ∈ ball c s ↔ _
  constructor
  · intro hw
    obtain ⟨u, -, hu⟩ := hsub (show M.cylinderShell a' w ∈ M.proj ⁻¹' closedBall c (2 * s) from
      mem_closedBall.2 (le_of_lt ((mem_ball.1 hw).trans_le (by linarith))))
    refine ⟨u, show M.proj (M.cylinderShell a u) ∈ ball c s by rwa [hu],
      M.injective_cylinderShell hai' ?_⟩
    show (M.cylinderShell a' ∘ Prod.map id j) u = _
    rw [M.cylinderShell_comp, hj, hu]
  · rintro ⟨u, hu, rfl⟩
    show M.proj ((M.cylinderShell a' ∘ Prod.map id j) u) ∈ ball c s
    rw [M.cylinderShell_comp, hj]
    exact hu

end RoundModel

end HandleCalculus.RoundAlgebra

end BordismB
