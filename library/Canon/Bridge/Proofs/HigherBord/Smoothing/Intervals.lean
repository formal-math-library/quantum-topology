import Canon.Bridge.Proofs.HigherBord.Smoothing.AffineTime
import Canon.Bridge.Proofs.HigherBord.Smoothing.FaceSmooth

/-!
# Smoothing the intervals of a family of bordisms

A roomy family over an extended simplex which is smooth on some faces deforms, keeping it over
their hyperplanes, to a roomy family with smooth end points: the outer end points are moved by
affine changes of time to smooth ones, then the inner ones to smooth ones so near that the
members stay cut.

## Main results

* `HigherBord.exists_smoothOuterEnds`, `HigherBord.exists_smoothInnerEnds`
* `HigherBord.hasSmoothing_of_smoothIntervals`
-/

open Set Filter
open scoped ContDiff Topology

namespace HigherBord

variable {n d m l : ℕ} {k : Fin d → ℕ} {F : Finset (Fin (l + 1))}
  {v : ExtSimplex l → FamilyMember d m k}

/-- A roomy family smooth on some faces deforms by affine changes of time, trivial over the
hyperplanes, to one with smooth outer end points. -/
theorem exists_smoothOuterEnds (hv : IsMemberFamily n v) (hr : IsRoomyFamily v)
    (hF : IsSmoothOnFaces n F v) :
    ∃ a b : C(ExtSimplex l × unitInterval, Fin d → ℝ), (∀ q i, 0 < a q i) ∧
      (∀ s, a (s, 0) = 1 ∧ b (s, 0) = 0) ∧
      IsRoomyFamily (fun s ↦ (v s).affineTime (a (s, 1)) (b (s, 1))) ∧
      (∀ i, ExtSimplex.IsSmooth (fun s ↦ ((v s).affineTime (a (s, 1)) (b (s, 1))).lo i 0) ∧
        ExtSimplex.IsSmooth fun s ↦
          ((v s).affineTime (a (s, 1)) (b (s, 1))).hi i (Fin.last (k i))) ∧
      ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 →
        a (s, t) = 1 ∧ b (s, t) = 0 := by
  obtain ⟨G, rfl⟩ := hv
  let f : ExtSimplex l → (Fin d → ℝ) × (Fin d → ℝ) := fun s ↦
    (fun i ↦ G.grid.lo i 0 s, fun i ↦ G.grid.hi i (Fin.last (k i)) s)
  have hf : Continuous f := (continuous_pi fun i ↦ (G.grid.lo i 0).continuous).prodMk
    (continuous_pi fun i ↦ (G.grid.hi i (Fin.last (k i))).continuous)
  let P : Set (ExtSimplex l × ((Fin d → ℝ) × (Fin d → ℝ))) := {p | ∀ i, p.2.1 i < p.2.2 i}
  have hP : IsOpen P := by
    simp only [P, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) (by fun_prop)
  have hlt : ∀ s i, G.grid.lo i 0 s < G.grid.hi i (Fin.last (k i)) s := fun s i ↦
    (G.grid.lo_lt_hi i 0 s).trans_le (G.grid.monotone_hi i s (Fin.zero_le _))
  obtain ⟨f', hf', heq, hseg⟩ := exists_smooth_approximation_faces F hf (fun j hj γ hγ hγj ↦
    (contDiff_pi.2 fun i ↦ (contDiff_endpoint_comp hF hj hγ hγj i 0).1).prodMk
      (contDiff_pi.2 fun i ↦ (contDiff_endpoint_comp hF hj hγ hγj i (Fin.last (k i))).2))
    hP hlt
  have hf'c : Continuous f' := continuous_of_isSmooth hf'
  let c : ExtSimplex l × unitInterval → (Fin d → ℝ) × (Fin d → ℝ) :=
    fun q ↦ f q.1 + (q.2 : ℝ) • (f' q.1 - f q.1)
  have hc : Continuous c := (hf.comp continuous_fst).add
    ((continuous_subtype_val.comp continuous_snd).smul
      ((hf'c.comp continuous_fst).sub (hf.comp continuous_fst)))
  have hden : ∀ s i, (f s).2 i - (f s).1 i ≠ 0 := fun s i ↦ (sub_pos.2 (hlt s i)).ne'
  have hc1 : ∀ i, Continuous fun q ↦ (c q).1 i := fun i ↦ (continuous_apply i).comp hc.fst
  have hc2 : ∀ i, Continuous fun q ↦ (c q).2 i := fun i ↦ (continuous_apply i).comp hc.snd
  have hf1 : ∀ i, Continuous fun q : ExtSimplex l × unitInterval ↦ (f q.1).1 i := fun i ↦
    (continuous_apply i).comp (hf.fst.comp continuous_fst)
  have hf2 : ∀ i, Continuous fun q : ExtSimplex l × unitInterval ↦ (f q.1).2 i := fun i ↦
    (continuous_apply i).comp (hf.snd.comp continuous_fst)
  let a : C(ExtSimplex l × unitInterval, Fin d → ℝ) :=
    ⟨fun q i ↦ ((c q).2 i - (c q).1 i) / ((f q.1).2 i - (f q.1).1 i),
      continuous_pi fun i ↦ ((hc2 i).sub (hc1 i)).div ((hf2 i).sub (hf1 i)) fun q ↦ hden q.1 i⟩
  let b : C(ExtSimplex l × unitInterval, Fin d → ℝ) :=
    ⟨fun q i ↦ (c q).1 i - a q i * (f q.1).1 i, continuous_pi fun i ↦
      (hc1 i).sub (((continuous_apply i).comp a.continuous).mul (hf1 i))⟩
  have ha : ∀ q i, 0 < a q i := fun q i ↦
    div_pos (sub_pos.2 (hseg q.1 (q.2 : ℝ) q.2.2 i)) (sub_pos.2 (hlt q.1 i))
  let W : ExtSimplex l × unitInterval → FamilyMember d m k :=
    fun q ↦ (G.member q.1).affineTime (a q) (b q)
  -- where the end points do not move, nothing moves
  have hfix : ∀ q, c q = f q.1 → a q = 1 ∧ b q = 0 := fun q hq ↦ by
    have h1 : a q = fun _ ↦ 1 := funext fun i ↦ by
      show ((c q).2 i - (c q).1 i) / _ = 1
      rw [hq, div_self (hden q.1 i)]
    have h2 : b q = fun _ ↦ 0 := funext fun i ↦ by
      show (c q).1 i - a q i * (f q.1).1 i = 0
      rw [h1, hq, one_mul, sub_self]
    exact ⟨h1, h2⟩
  have hend : ∀ q i, (W q).lo i 0 = (c q).1 i ∧ (W q).hi i (Fin.last (k i)) = (c q).2 i := by
    intro q i
    refine ⟨?_, ?_⟩
    · show a q i * (f q.1).1 i + ((c q).1 i - a q i * (f q.1).1 i) = _
      ring
    · show a q i * (f q.1).2 i + ((c q).1 i - a q i * (f q.1).1 i) = _
      have : a q i * ((f q.1).2 i - (f q.1).1 i) = (c q).2 i - (c q).1 i :=
        div_mul_cancel₀ _ (hden q.1 i)
      linarith
  have hc1 : ∀ s, c (s, 1) = f' s := fun s ↦ by simp [c]
  refine ⟨a, b, ha, fun s ↦ hfix _ (by simp [c]), ?_, fun i ↦ ?_, fun j hj s t hs ↦ hfix _ ?_⟩
  · exact hr.affineTime (a.comp ⟨fun s ↦ (s, 1), by fun_prop⟩)
      (b.comp ⟨fun s ↦ (s, 1), by fun_prop⟩) fun s i ↦ ha _ i
  · obtain ⟨g, hg, hgf⟩ := hf'
    show ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).lo i 0) ∧
      ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).hi i (Fin.last (k i))
    simp only [(hend _ i).1, (hend _ i).2, hc1]
    exact ⟨⟨fun x ↦ (g x).1 i, (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp hg),
        fun s ↦ congrArg (fun p ↦ p.1 i) (hgf s)⟩,
      ⟨fun x ↦ (g x).2 i, (contDiff_apply ℝ ℝ i).comp (contDiff_snd.comp hg),
        fun s ↦ congrArg (fun p ↦ p.2 i) (hgf s)⟩⟩
  · simp [c, heq j hj s hs]

/-- A roomy family smooth on some faces, with smooth outer end points, deforms to one with all
end points smooth. -/
theorem exists_smoothInnerEnds (hv : IsMemberFamily n v) (hr : IsRoomyFamily v)
    (hF : IsSmoothOnFaces n F v)
    (hout : ∀ i, ExtSimplex.IsSmooth (fun s ↦ (v s).lo i 0) ∧
      ExtSimplex.IsSmooth fun s ↦ (v s).hi i (Fin.last (k i))) :
    ∃ W : ExtSimplex l × unitInterval → FamilyMember d m k, IsMemberFamily n W ∧
      (∀ s, W (s, 0) = v s) ∧ IsRoomyFamily (fun s ↦ W (s, 1)) ∧
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (W (s, 1)).lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (W (s, 1)).hi i j) ∧
      (∀ q, (W q).part = (v q.1).part) ∧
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
    fun s₀ ↦ ?_⟩, fun i j ↦ ?_, fun q ↦ rfl, fun j hj s t hs ↦ ?_⟩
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

/-- Smoothings of families with smooth end points give smoothings of all families. -/
theorem hasSmoothing_of_smoothIntervals
    (h : ∀ {l : ℕ} (F : Finset (Fin (l + 1))) (v : ExtSimplex l → FamilyMember d m k),
      IsMemberFamily n v → IsRoomyFamily v → IsSmoothOnFaces n F v →
      (∀ i j, ExtSimplex.IsSmooth (fun s ↦ (v s).lo i j) ∧
        ExtSimplex.IsSmooth fun s ↦ (v s).hi i j) →
      ∃ W : ExtSimplex l × unitInterval → FamilyMember d m k, IsMemberFamily n W ∧
        (∀ s, W (s, 0) = v s) ∧
        (∃ p : StablePBordTuple n d m k l, p.toFamily.member = fun s ↦ W (s, 1)) ∧
        IsRoomyFamily (fun s ↦ W (s, 1)) ∧
        ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W (s, t) = v s) :
    HasSmoothing n d m k := by
  intro l F v hv hr hF
  obtain ⟨a, b, ha, hab0, h₁r, h₁s, habF⟩ := exists_smoothOuterEnds hv hr hF
  let W₁ : ExtSimplex l × unitInterval → FamilyMember d m k :=
    fun q ↦ (v q.1).affineTime (a q) (b q)
  have hW₁ : IsMemberFamily n W₁ := (hv.comp ⟨Prod.fst, continuous_fst⟩).affineTime a b ha
  have h₁0 : ∀ s, W₁ (s, 0) = v s := fun s ↦ by
    show (v s).affineTime (a (s, 0)) (b (s, 0)) = v s
    rw [(hab0 s).1, (hab0 s).2]
    exact (v s).affineTime_one
  have h₁F : ∀ j ∈ F, ∀ (s : ExtSimplex l) (t : unitInterval), s.1 j = 0 → W₁ (s, t) = v s :=
    fun j hj s t hs ↦ by
      show (v s).affineTime (a (s, t)) (b (s, t)) = v s
      rw [(habF j hj s t hs).1, (habF j hj s t hs).2]
      exact (v s).affineTime_one
  have hF₁ : IsSmoothOnFaces n F fun s ↦ W₁ (s, 1) :=
    IsSmoothOnFaces.congr hF fun j hj s hs ↦ h₁F j hj s 1 hs
  have hv₁ : IsMemberFamily n fun s ↦ W₁ (s, 1) := hW₁.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨W₂, hW₂, h₂0, h₂r, h₂s, -, h₂F⟩ := exists_smoothInnerEnds hv₁ h₁r hF₁ h₁s
  have hF₂ : IsSmoothOnFaces n F fun s ↦ W₂ (s, 1) :=
    IsSmoothOnFaces.congr hF₁ fun j hj s hs ↦ h₂F j hj s 1 hs
  have hv₂ : IsMemberFamily n fun s ↦ W₂ (s, 1) := hW₂.comp ⟨fun s ↦ (s, 1), by fun_prop⟩
  obtain ⟨W₃, hW₃, h₃0, h₃s, h₃r, h₃F⟩ := h F _ hv₂ h₂r hF₂ h₂s
  obtain ⟨W₁₂, hW₁₂, h0, h1, hmem⟩ := hW₁.concat hW₂ h₂0
  obtain ⟨W, hW, hW0, hW1, hWmem⟩ :=
    hW₁₂.concat hW₃ fun s ↦ (h₃0 s).trans (h1 s).symm
  refine ⟨W, hW, fun s ↦ by rw [hW0, h0, h₁0], ?_, ?_, fun j hj s t hs ↦ ?_⟩
  · simpa only [hW1] using h₃s
  · simpa only [hW1] using h₃r
  · have hA : ∀ t, W₁ (s, t) = v s := fun t ↦ h₁F j hj s t hs
    have hB : ∀ t, W₂ (s, t) = v s := fun t ↦ (h₂F j hj s t hs).trans (hA 1)
    obtain ⟨t', ht' | ht'⟩ := hWmem s t
    · obtain ⟨t'', h | h⟩ := hmem s t'
      · rw [ht', h, hA]
      · rw [ht', h, hB]
    · rw [ht', h₃F j hj s t' hs, hB]

end HigherBord
