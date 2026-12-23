import Canon.Bridge.Proofs.HigherBord.Smoothing.Intervals

/-!
# Smooth inner end points inside the same box

A roomy family with smooth outer end points, smooth on some faces, deforms to one with all end
points smooth by moving the inner ones alone; here it is recorded that the outer ones stay, so
that conditions over the box are kept.

## Main results

* `CobordismSingularities.Excision.exists_boxInnerEnds`
-/

open Set Filter HigherBord
open scoped ContDiff Topology

namespace CobordismSingularities.Excision

/-- A roomy family smooth on some faces, with smooth outer end points, deforms to one with all
end points smooth inside the same box. -/
theorem exists_boxInnerEnds {n d m l : ℕ} {k : Fin d → ℕ}
    {F : Finset (Fin (l + 1))} {v : ExtSimplex l → FamilyMember d m k} (hv : IsMemberFamily n v)
        (hr : IsRoomyFamily v)
    (hF : IsSmoothOnFaces n F v)
    (hout : ∀ i, ExtSimplex.IsSmooth (fun s ↦ (v s).lo i 0) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).hi i (Fin.last (k i))) :
    ∃ W : ExtSimplex l × unitInterval → FamilyMember d m k, IsMemberFamily n W ∧
      (∀ s, W (s, 0) = v s) ∧ IsRoomyFamily (fun s ↦ W (s, 1)) ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).hi i j) ∧
      (∀ q, (W q).part = (v q.1).part) ∧
      (∀ q i, (W q).lo i 0 = (v q.1).lo i 0 ∧
        (W q).hi i (Fin.last (k i)) = (v q.1).hi i (Fin.last (k i))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s := by
  obtain ⟨G, rfl⟩ := hv
  let X := (∀ i, Fin (k i + 1) → ℝ) × (∀ i, Fin (k i + 1) → ℝ)
  let f : ExtSimplex l → X := fun s ↦ ((G.member s).lo, (G.member s).hi)
  have hlo : ∀ i j, Continuous fun s ↦ (G.member s).lo i j := fun i j ↦
    (G.grid.lo i j).continuous
  have hhi : ∀ i j, Continuous fun s ↦ (G.member s).hi i j := fun i j ↦
    (G.grid.hi i j).continuous
  have hf : Continuous f := (continuous_pi fun i ↦ continuous_pi (hlo i)).prodMk
    (continuous_pi fun i ↦ continuous_pi (hhi i))
  -- proposed end points, with the outer ones kept
  let μ : ExtSimplex l → X → FamilyMember d m k := fun s x ↦
    ⟨fun i j ↦ if j = 0 then (G.member s).lo i j else x.1 i j,
      fun i j ↦ if j = Fin.last (k i) then (G.member s).hi i j else x.2 i j, (G.member s).part⟩
  have hμf : ∀ s, μ s (f s) = G.member s := fun s ↦ by ext <;> simp [μ, f]
  have hμlo : ∀ i j, Continuous fun p : ExtSimplex l × X ↦ (μ p.1 p.2).lo i j := fun i j ↦ by
    by_cases hj : j = 0
    · simp only [μ, hj, if_true]
      exact (hlo i 0).comp continuous_fst
    · simp only [μ, hj, if_false]
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_fst.comp continuous_snd))
  have hμhi : ∀ i j, Continuous fun p : ExtSimplex l × X ↦ (μ p.1 p.2).hi i j := fun i j ↦ by
    by_cases hj : j = Fin.last (k i)
    · simp only [μ, hj, if_true]
      exact (hhi i _).comp continuous_fst
    · simp only [μ, hj, if_false]
      exact (continuous_apply j).comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_snd))
  let Ord : Set (ExtSimplex l × X) := {p | ∀ i j, (μ p.1 p.2).lo i j < (μ p.1 p.2).hi i j ∧
    ∀ j', j < j' → (μ p.1 p.2).lo i j < (μ p.1 p.2).lo i j' ∧
      (μ p.1 p.2).hi i j < (μ p.1 p.2).hi i j'}
  have hOrd : IsOpen Ord := by
    simp only [Ord, Set.ofPred_forall, Set.ofPred_and]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      (isOpen_lt (hμlo i j) (hμhi i j)).inter (isOpen_iInter_of_finite fun j' ↦
        isOpen_iInter_of_finite fun _ ↦
          (isOpen_lt (hμlo i j) (hμlo i j')).inter (isOpen_lt (hμhi i j) (hμhi i j')))
  let Near : Set (ExtSimplex l × X) := {p | ∃ δ > 0,
    (∀ᶠ s in 𝓝 p.1, (G.member s).Cuts (2 * δ)) ∧ dist p.2 (f p.1) < δ}
  have hNear : IsOpen Near := by
    rw [show Near = ⋃ δ ∈ Ioi (0 : ℝ), {p : ExtSimplex l × X |
        ∀ᶠ s in 𝓝 p.1, (G.member s).Cuts (2 * δ)} ∩ {p | dist p.2 (f p.1) < δ} by
      ext p
      simp [Near, and_left_comm]]
    exact isOpen_biUnion fun δ _ ↦ (isOpen_setOfPred_eventually_nhds.preimage continuous_fst).inter
      (isOpen_lt (continuous_snd.dist (hf.comp continuous_fst)) continuous_const)
  have hfmem : ∀ s, (s, f s) ∈ Ord ∩ Near := fun s ↦ by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · rw [hμf]
      exact ⟨G.grid.lo_lt_hi i j s, fun j' h ↦ ⟨(hr.1 s i).1 h, (hr.1 s i).2 h⟩⟩
    · obtain ⟨δ, hδ, hev⟩ := hr.2 s
      exact ⟨δ / 2, half_pos hδ, by simpa [mul_div_cancel₀] using hev, by simp [half_pos hδ]⟩
  obtain ⟨f', hf', heq, hseg⟩ := exists_smooth_approximation_faces F hf (fun j hj γ hγ hγj ↦
    (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun t ↦ (contDiff_endpoint_comp hF hj hγ hγj i t).1).prodMk
      (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun t ↦
        (contDiff_endpoint_comp hF hj hγ hγj i t).2))
    (hOrd.inter hNear) hfmem
  have hf'c : Continuous f' := continuous_of_isSmooth hf'
  let c : ExtSimplex l × unitInterval → ExtSimplex l × X :=
    fun q ↦ (q.1, f q.1 + (q.2 : ℝ) • (f' q.1 - f q.1))
  have hc : Continuous c := continuous_fst.prodMk ((hf.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      ((hf'c.comp continuous_fst).sub (hf.comp continuous_fst))))
  have hcP : ∀ q, c q ∈ Ord ∩ Near := fun q ↦ hseg q.1 (q.2 : ℝ) q.2.2
  let W : ExtSimplex l × unitInterval → FamilyMember d m k := fun q ↦ μ (c q).1 (c q).2
  -- near the old end points the members are cut
  have hclose : ∀ (s : ExtSimplex l) (x : X) (δ : ℝ), dist x (f s) < δ → ∀ i j,
      (G.member s).lo i j - δ ≤ (μ s x).lo i j ∧ (μ s x).hi i j ≤ (G.member s).hi i j + δ := by
    intro s x δ hx i j
    have h1 : dist (x.1 i j) ((G.member s).lo i j) < δ :=
      ((dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (le_max_left _ _))).trans_lt hx
    have h2 : dist (x.2 i j) ((G.member s).hi i j) < δ :=
      ((dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ i).trans (le_max_right _ _))).trans_lt hx
    have hδ : 0 ≤ δ := (dist_nonneg.trans hx.le)
    rw [Real.dist_eq, abs_lt] at h1 h2
    constructor <;> simp only [μ] <;> split_ifs <;> linarith
  have hcuts : ∀ q, ∃ δ > 0, ∀ᶠ q' in 𝓝 q, (W q').Cuts δ := fun q ↦ by
    obtain ⟨-, δ, hδ, hev, hd⟩ := hcP q
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually hev,
      ((hc.snd.dist (hf.comp continuous_fst)).continuousAt).eventually_lt continuousAt_const hd]
      with q' hq' hd'
    intro β e he i j hj
    exact hq' β e he i j ⟨by linarith [(hclose q'.1 _ δ hd' i j).1, hj.1],
      by linarith [(hclose q'.1 _ δ hd' i j).2, hj.2]⟩
  let I : ParamGrid k (ExtSimplex l × unitInterval) :=
    { lo := fun i j ↦ ⟨fun q ↦ (W q).lo i j, (hμlo i j).comp hc⟩
      hi := fun i j ↦ ⟨fun q ↦ (W q).hi i j, (hμhi i j).comp hc⟩
      lo_lt_hi := fun i j q ↦ ((hcP q).1 i j).1
      monotone_lo := fun i q j j' h ↦ h.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
        fun h ↦ (((hcP q).1 i j).2 j' h).1.le
      monotone_hi := fun i q j j' h ↦ h.eq_or_lt.elim (fun h ↦ h ▸ le_rfl)
        fun h ↦ (((hcP q).1 i j).2 j' h).2.le }
  let G₁ := G.pull (⟨Prod.fst, continuous_fst⟩ : C(ExtSimplex l × unitInterval, ExtSimplex l))
  have hbox : I.box = G₁.grid.box := by
    ext q
    simp [ParamGrid.box, I, W, μ, c, G₁, ParamFamily.pull, ParamGrid.pull, ParamFamily.member]
  have hWfam : IsMemberFamily n W := by
    refine ⟨⟨I, G₁.part, fun β ↦ ?_, G₁.disjoint⟩, rfl⟩
    obtain ⟨N, hN⟩ := G₁.isFamily β
    refine ⟨N, { hN with
      mem_box := fun p hp ↦ hbox ▸ hN.mem_box p hp
      isClosed := fun p hp hb ↦ hN.isClosed p hp (hbox ▸ hb)
      submersive := fun p hp i j hj ↦ ?_ }⟩
    obtain ⟨δ, hδ, hev⟩ := hcuts p.2
    exact hev.self_of_nhds β p.1 hp i j
      ⟨(sub_le_self _ hδ.le).trans hj.1, hj.2.trans (le_add_of_nonneg_right hδ.le)⟩
  refine ⟨W, hWfam, fun s ↦ by simp [W, c, hμf], ⟨fun s i ↦ ⟨fun j j' h ↦ ?_, fun j j' h ↦ ?_⟩,
    fun s₀ ↦ ?_⟩, fun i j ↦ ?_, fun q ↦ rfl, fun q i ↦ by simp [W, μ, c],
    fun j hj s t hs ↦ ?_⟩
  · exact (((hcP (s, 1)).1 i j).2 j' h).1
  · exact (((hcP (s, 1)).1 i j).2 j' h).2
  · obtain ⟨δ, hδ, hev⟩ := hcuts (s₀, 1)
    exact ⟨δ, hδ, ((Continuous.prodMk_left (1 : unitInterval)).tendsto s₀).eventually hev⟩
  · obtain ⟨g, hg, hgf⟩ := hf'
    constructor
    · by_cases hj : j = 0
      · subst hj
        simpa [W, μ, c] using (hout i).1
      · simp only [W, μ, c, hj, if_false]
        refine ⟨fun x ↦ (g x).1 i j, contDiff_pi.1 (contDiff_pi.1 hg.fst i) j, fun s ↦ ?_⟩
        simp [hgf]
    · by_cases hj : j = Fin.last (k i)
      · subst hj
        simpa [W, μ, c] using (hout i).2
      · simp only [W, μ, c, hj, if_false]
        refine ⟨fun x ↦ (g x).2 i j, contDiff_pi.1 (contDiff_pi.1 hg.snd i) j, fun s ↦ ?_⟩
        simp [hgf]
  · simp [W, c, heq j hj s hs, hμf]

end CobordismSingularities.Excision
