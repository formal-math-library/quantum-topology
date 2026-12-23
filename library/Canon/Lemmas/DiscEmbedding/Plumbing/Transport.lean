/-
Plumbed discs carried by a diffeomorphism, with coordinates possibly conjugated.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Slide.Crossing

/-!
# Transport of plumbed discs

Plumbed discs followed by a diffeomorphism which keeps the interior, with the coordinate along
the discs and the coordinate across them each possibly conjugated, are plumbed discs.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_transport`: the new discs.
-/

open Set Function Metric Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

/-- Two changes of coordinates at a double point make one. -/
theorem sheetFlip_comp (a b : Bool) (z : ℂ) : sheetFlip a (sheetFlip b z) = sheetFlip (a == b) z := by
  cases a <;> cases b <;> simp [sheetFlip]

/-- A change of coordinates at a double point is additive. -/
theorem sheetFlip_add (b : Bool) (z w : ℂ) : sheetFlip b (z + w) = sheetFlip b z + sheetFlip b w := by
  simp [← flipCLM_apply]

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [CompleteSpace EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold J ∞ M] {ι : Type*}

namespace PlumbedDiscs

/-- **Transport.**  The signs change by the product of the two conjugations. -/
theorem exists_transport (D : PlumbedDiscs J M ι) (Φ : M ≃ₘ⟮J, J⟯ M)
    (hΦ : ∀ x ∈ J.interior M, Φ x ∈ J.interior M) (sa sb : Bool) :
    ∃ D' : PlumbedDiscs J M ι, D'.radius = D.radius ∧
      (∀ i x v, D'.toFun i (x, v) = Φ (D.toFun i (sheetFlip sa x, sheetFlip sb v))) ∧
      (∀ z, z ∈ D'.pairs ↔ ∃ w ∈ D.pairs,
        z = ((w.1.1, sheetFlip sa w.1.2), (w.2.1, sheetFlip sa w.2.2))) ∧
      ∀ w ∈ D.pairs, D'.sign ((w.1.1, sheetFlip sa w.1.2), (w.2.1, sheetFlip sa w.2.2)) =
        ((sa == sb) == D.sign w) := by
  classical
  let g : ι × ℂ → ι × ℂ := fun a => (a.1, sheetFlip sa a.2)
  let L : ℂ × ℂ → ℂ × ℂ := fun p => (sheetFlip sa p.1, sheetFlip sb p.2)
  have hg : Involutive g := fun a => Prod.ext rfl (sheetFlip_sheetFlip _ _)
  have hL : ∀ {c : ℝ} {p : ℂ × ℂ}, p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) c →
      L p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) c := fun hp => by simpa [L, norm_sheetFlip] using hp
  let T : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ ℂ × ℂ :=
    { toFun := L
      invFun := L
      left_inv := fun p => by simp [L, sheetFlip_sheetFlip]
      right_inv := fun p => by simp [L, sheetFlip_sheetFlip]
      contMDiff_toFun := by
        simp only [L, ← flipCLM_apply]
        exact (((flipCLM sa).contDiff.comp contDiff_fst).prodMk
          ((flipCLM sb).contDiff.comp contDiff_snd)).contMDiff
      contMDiff_invFun := by
        simp only [L, ← flipCLM_apply]
        exact (((flipCLM sa).contDiff.comp contDiff_fst).prodMk
          ((flipCLM sb).contDiff.comp contDiff_snd)).contMDiff }
  have hd : ∀ i, ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) J ∞ (fun q => Φ (D.toFun i (L q))) p := fun i p hp =>
    IsLocalDiffeomorphAt.comp J M (IsLocalDiffeomorphAt.comp J M (T.isLocalDiffeomorph p)
      (g := D.toFun i) (D.isLocalDiffeomorphAt_toFun i (hL hp))) (g := Φ) (Φ.isLocalDiffeomorph _)
  refine ⟨{
    toFun := fun i q => Φ (D.toFun i (L q))
    radius := D.radius
    pairs := D.pairs.image (Prod.map g g)
    sign := fun z => (sa == sb) == D.sign (Prod.map g g z)
    radius_pos := D.radius_pos
    contMDiffOn := fun i p hp => (hd i p hp).contMDiffAt.contMDiffWithinAt
    bijective_mfderiv := fun i p hp =>
      ((hd i p hp).mfderivToContinuousLinearEquiv (by simp)).bijective
    mem_interior := fun i p hp => hΦ _ (D.mem_interior i _ (hL hp))
    norm_pairs := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      simpa [g, norm_sheetFlip] using D.norm_pairs w hw
    separated := fun z hz z' hz' => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hz'
      obtain ⟨h1, h2, h3⟩ := D.separated w hw w' hw'
      have hn : ∀ a b : ℂ, ‖sheetFlip sa a - sheetFlip sa b‖ = ‖a - b‖ := fun a b => by
        simp only [← flipCLM_apply, ← map_sub]
        rw [flipCLM_apply, norm_sheetFlip]
      simp only [Prod.map_fst, Prod.map_snd, g, hn]
      exact ⟨fun h h' => h1 h fun he => h' (congrArg (Prod.map g g) he),
        fun h h' => h2 h fun he => h' (congrArg (Prod.map g g) he), h3⟩
    plumbed := fun z hz a b ha hb => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
      have hgg : Prod.map g g (Prod.map g g w) = w := Prod.ext (hg _) (hg _)
      have hp := D.plumbed w hw (sheetFlip sa a) (sheetFlip sb b) (by rwa [norm_sheetFlip])
        (by rwa [norm_sheetFlip])
      simp only [L, g, hgg, Prod.map_fst, Prod.map_snd, sheetFlip_add, sheetFlip_sheetFlip]
      rw [hp]
      simp only [sheetFlip_comp]
      cases sa <;> cases sb <;> cases D.sign w <;> rfl
    eq_imp := fun i j x hx y hy v w hv hw he => by
      have hb : ∀ {x : ℂ}, x ∈ closedBall (0 : ℂ) 1 → sheetFlip sa x ∈ closedBall (0 : ℂ) 1 :=
        fun hx => by simpa [norm_sheetFlip] using hx
      rcases D.eq_imp i j _ (hb hx) _ (hb hy) (sheetFlip sb v) (sheetFlip sb w)
        (by rwa [norm_sheetFlip]) (by rwa [norm_sheetFlip]) (Φ.injective he) with
          ⟨h1, h2, h3⟩ | ⟨z, hz, hcase⟩
      · exact Or.inl ⟨h1, by simpa [sheetFlip_sheetFlip] using congrArg (sheetFlip sa) h2,
          by simpa [sheetFlip_sheetFlip] using congrArg (sheetFlip sb) h3⟩
      · have hn : ∀ a b : ℂ, ‖sheetFlip sa a - b‖ = ‖a - sheetFlip sa b‖ := fun a b => by
          conv_rhs => rw [← norm_sheetFlip sa (a - sheetFlip sa b)]
          rw [sub_eq_add_neg, sub_eq_add_neg, sheetFlip_add, ← flipCLM_apply sa (-_), map_neg,
            flipCLM_apply, sheetFlip_sheetFlip]
        refine Or.inr ⟨_, Finset.mem_image_of_mem _ hz, ?_⟩
        simpa [g, hn] using hcase },
    rfl, fun _ _ _ => rfl, fun z => ?_, fun w _ => ?_⟩
  · simp only [Finset.mem_image]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  · show ((sa == sb) == D.sign (g (g w.1), g (g w.2))) = _
    rw [hg, hg]

end PlumbedDiscs

end DiscEmbedding
