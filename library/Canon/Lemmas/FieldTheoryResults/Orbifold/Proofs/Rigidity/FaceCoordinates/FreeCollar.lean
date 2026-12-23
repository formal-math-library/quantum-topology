/-
Coordinates of space in a collar over a chart of its surface.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Collar
import Canon.Lemmas.CGP.EndFlow
import Canon.Other.Proofs.Lemmas.Manifold.InjectiveInverse

/-!
# Coordinates in a collar

A collar over a chart of its surface is a smooth parametrisation of an open piece by a half ball,
with a smooth inverse, and a local diffeomorphism at positive depth.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.exists_collar_coordinates`
-/

open Set Filter Metric Function
open DefectTQFT Manifold
open scoped Topology ContDiff Manifold

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

/-- The points of the half ball lie over the disc. -/
theorem norm_fst_snd_le (p : ℝ × ℝ × ℝ) : ‖((p.1, p.2.1) : ℝ × ℝ)‖ ≤ ‖p‖ := by
  rw [Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le_max le_rfl (le_max_left _ _)

variable {F X : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {c : EuclideanHalfSpace 1 × F → X}

/-- **Coordinates in a collar.** -/
theorem exists_collar_coordinates
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    {g : ℝ × ℝ → F} (Φ : PartialDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ℝ × ℝ) F ∞)
    (hΦ : EqOn g Φ Φ.source) {R : ℝ} (hR : closedBall 0 R ⊆ Φ.source) :
    ∃ coord : X → ℝ × ℝ × ℝ,
      (∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ p.2.2 → coord (collarChart c g p) = p) ∧
      IsOpen (collarChart c g '' (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2})) ∧
      (∀ x ∈ collarChart c g '' (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2}),
        ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ coord x) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (collarChart c g)
        (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2}) ∧
      ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 < p.2.2 →
        IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (collarChart c g) p := by
  have hsrc : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, (p.1, p.2.1) ∈ Φ.source := fun p hp =>
    hR (mem_closedBall_zero_iff.2 ((norm_fst_snd_le p).trans (mem_ball_zero_iff.1 hp).le))
  rcases isEmpty_or_nonempty F with hF | hF
  · exact (hF.false (g 0)).elim
  set ci : X → EuclideanHalfSpace 1 × F := invFunOn c univ
  have hci : ∀ q, ci (c q) = q := fun q => (injOn_univ.2 hinj).leftInvOn_invFunOn (mem_univ q)
  set coord : X → ℝ × ℝ × ℝ := fun x =>
    ((Φ.symm (ci x).2).1, (Φ.symm (ci x).2).2, halfLineCoord (ci x).1)
  have hinvp : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R,
      Φ.symm (g (p.1, p.2.1)) = (p.1, p.2.1) := fun p hp => by
    rw [hΦ (hsrc p hp)]
    exact Φ.toPartialEquiv.left_inv (hsrc p hp)
  have hcoord : ∀ p ∈ ball (0 : ℝ × ℝ × ℝ) R, 0 ≤ p.2.2 → coord (collarChart c g p) = p :=
    fun p hp h0 => by
      simp only [coord, collarChart, hci, hinvp p hp, halfLineCoord_mk_of_nonneg h0]
  refine ⟨coord, hcoord, ?_, ?_, ?_, fun p hp h0 =>
    isLocalDiffeomorphAt_collarChart hc ⟨Φ, hsrc p hp, hΦ⟩ h0⟩
  · set O : Set (EuclideanHalfSpace 1 × F) := {q | q.2 ∈ Φ.target ∧
      ((Φ.symm q.2).1, (Φ.symm q.2).2, halfLineCoord q.1) ∈ ball (0 : ℝ × ℝ × ℝ) R}
    have himg : collarChart c g '' (ball (0 : ℝ × ℝ × ℝ) R ∩ {p | 0 ≤ p.2.2}) = c '' O := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, ⟨hp, h0⟩, rfl⟩
        refine ⟨_, ⟨hΦ (hsrc p hp) ▸ Φ.toPartialEquiv.map_source (hsrc p hp), ?_⟩, rfl⟩
        show ((Φ.symm (g (p.1, p.2.1))).1, _, halfLineCoord (halfLineMk p.2.2)) ∈ _
        rw [hinvp p hp, halfLineCoord_mk_of_nonneg h0]
        exact hp
      · rintro _ ⟨q, ⟨hq, hb⟩, rfl⟩
        refine ⟨_, ⟨hb, halfLineCoord_nonneg q.1⟩, ?_⟩
        show c (halfLineMk (halfLineCoord q.1), g (Φ.symm q.2)) = c q
        rw [halfLineMk_coord]
        exact congrArg c (Prod.ext rfl ((hΦ (Φ.toPartialEquiv.map_target hq)).trans
          (Φ.toPartialEquiv.right_inv hq)))
    rw [himg]
    refine hc.isLocalHomeomorph.isOpenMap _ ?_
    refine isOpen_iff_mem_nhds.2 fun q ⟨hq, hb⟩ => ?_
    have hs : ContinuousAt Φ.symm q.2 :=
      Φ.toOpenPartialHomeomorph.continuousAt_symm hq
    have hc' : ContinuousAt (fun q : EuclideanHalfSpace 1 × F =>
        ((Φ.symm q.2).1, (Φ.symm q.2).2, halfLineCoord q.1)) q :=
      (hs.comp_of_eq continuousAt_snd rfl).fst.prodMk
        ((hs.comp_of_eq continuousAt_snd rfl).snd.prodMk
          (continuous_halfLineCoord.comp continuous_fst).continuousAt)
    exact (continuousAt_snd.eventually_mem (Φ.open_target.mem_nhds hq)).and
      (hc'.eventually_mem (isOpen_ball.mem_nhds hb))
  · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
    have hci' : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ ci (collarChart c g p) :=
      (Canon.contMDiffAt_invFunOn_of_injOn isOpen_univ (injOn_univ.2 hinj) (mem_univ _) (hc _)).1
    have hs : ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun x => Φ.symm (ci x).2)
        (collarChart c g p) := by
      refine ContMDiffAt.comp (g := Φ.symm) (collarChart c g p)
        (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds ?_))
        (contMDiffAt_snd.comp _ hci')
      rw [collarChart, hci, hΦ (hsrc p hp)]
      exact Φ.toPartialEquiv.map_source (hsrc p hp)
    exact (contDiff_fst.contMDiff.contMDiffAt.comp _ hs).prodMk_space
      ((contDiff_snd.contMDiff.contMDiffAt.comp _ hs).prodMk_space
        (contMDiff_halfLineCoord.contMDiffAt.comp _ (contMDiffAt_fst.comp _ hci')))
  · refine hc.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk ?_ ?_)
    · exact CGP.contMDiffOn_halfLineMk_Ici.comp
        (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffOn fun p hp => hp.2
    · exact (Φ.contMDiffOn.congr hΦ).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contMDiff.contMDiffOn
        fun p hp => hsrc p hp.1

end FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates

end
