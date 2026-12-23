import Canon.CobordismSingularities.Structured.Proofs.Smoothing.BandedLiftLocal

/-!
# Banded fields and lifts along a base

A banded family smooth along the base over an open set of parameters has there a banded lifted
field, in bands of a smooth width.  Over boxes on which the width is bounded below such fields
exist; their clauses are affine, so a partition of unity in the parameters glues them, with a
width below those of the fields in use.

## Main results

* `StrataCoords.exists_bandedLift`: banded lifted fields.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing.StrataCoords

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {B : StrataCoords E k}
  [FiniteDimensional ℝ E] {d : Fin (k + 1) → ℕ} {S : Fin (k + 1) → Set (E × X × Y)}
  {D : Set (E × X × Y)} {D₀ : Set (X × Y)} {ε : X × Y → ℝ}

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
/-- A banded family over a smaller open set of parameters. -/
theorem IsBandedStrata.restrict {δ : E × X × Y → ℝ} (h : B.IsBandedStrata d S D δ)
    (hD₀ : IsOpen D₀) :
    B.IsBandedStrata d (fun j ↦ S j ∩ Prod.snd ⁻¹' D₀) (Prod.snd ⁻¹' D₀) δ where
  dom _ _ hq := hq.2
  submanifold j := IsFibrewiseSubmanifold.of_local fun q hq ↦
    ⟨_, _, h.submanifold j, hq.1, hD₀.preimage continuous_snd, hq.2,
      fun z hz ↦ ⟨fun hzS ↦ hzS.1, fun hzS ↦ ⟨hzS, hz⟩⟩⟩
  support j q hq := h.support j q hq.1
  flip_mem i j hij q hq := ⟨h.flip_mem i j hij q hq.1, hq.2⟩
  proj_mem i j hij q hq hr := ⟨h.proj_mem i j hij q hq.1 hr, hq.2⟩
  slide_mem i j hij q hq hr a ha := ⟨h.slide_mem i j hij q hq.1 hr a ha, hq.2⟩
  submersive i j hij q hq hr := by
    rw [tangent_inter_preimage (U := D₀) hq.2,
      tangent_inter_preimage (U := D₀) (q := (B.proj i.succ q.1, q.2)) hq.2]
    exact h.submersive i j hij q hq.1 hr

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- **Banded lifted fields.** A banded family smooth along the base over an open set of parameters
has there a banded lifted field, in bands of a smooth width at most the one given. -/
theorem exists_bandedLift (h : B.IsBandedStrata d S D fun q ↦ ε q.2) (hD₀ : IsOpen D₀)
    (hεc : ContinuousOn ε D₀) (hε0 : ∀ s ∈ D₀, 0 < ε s)
    (hT : ∀ j, IsSmoothAlongFst (d j) (S j ∩ Prod.snd ⁻¹' D₀)) :
    ∃ (w : X × Y → ℝ) (C : Fin (k + 1) → E × X × Y → E →L[ℝ] E)
      (Λ : Fin (k + 1) → E × X × Y → X →L[ℝ] E) (W : Fin (k + 1) → Set (E × X × Y)),
      ContDiffOn ℝ ∞ w D₀ ∧ (∀ s ∈ D₀, 0 < w s ∧ w s ≤ ε s) ∧
        B.IsBandedLift (fun j ↦ S j ∩ Prod.snd ⁻¹' D₀) w C Λ W := by
  classical
  have h₀ := h.restrict hD₀
  set S₀ : Fin (k + 1) → Set (E × X × Y) := fun j ↦ S j ∩ Prod.snd ⁻¹' D₀
  -- over boxes
  have hloc : ∀ s : D₀, ∃ (U : Set (X × Y)) (a : ℝ)
      (C : Fin (k + 1) → E × X × Y → E →L[ℝ] E) (Λ : Fin (k + 1) → E × X × Y → X →L[ℝ] E)
      (W : Fin (k + 1) → Set (E × X × Y)), IsOpen U ∧ (s : X × Y) ∈ U ∧ U ⊆ D₀ ∧ 0 < a ∧
      (∀ v ∈ U, a ≤ ε v) ∧
      B.IsBandedLift (fun j ↦ S₀ j ∩ Prod.snd ⁻¹' U) (fun _ ↦ a) C Λ W := by
    rintro ⟨⟨x, y⟩, hs⟩
    have hO : D₀ ∩ ε ⁻¹' Ioi (ε (x, y) / 2) ∈ 𝓝 (x, y) :=
      inter_mem (hD₀.mem_nhds hs) ((hεc.continuousAt (hD₀.mem_nhds hs))
        (isOpen_Ioi.mem_nhds (half_lt_self (hε0 _ hs))))
    obtain ⟨X₀, hX₀, Y₀, hY₀, hsubO⟩ := mem_nhds_prod_iff.1 hO
    obtain ⟨X₁, hX₁X, hX₁, hxX⟩ := mem_nhds_iff.1 hX₀
    obtain ⟨Y₁, hY₁Y, hY₁, hyY⟩ := mem_nhds_iff.1 hY₀
    have hO' : ∀ v ∈ X₁ ×ˢ Y₁, v ∈ D₀ ∧ ε (x, y) / 2 < ε v := fun v hv ↦
      hsubO ⟨hX₁X hv.1, hY₁Y hv.2⟩
    obtain ⟨a, C, Λ, W, ha, hac, hC⟩ := exists_bandedLift_box h₀ hT hX₁ hY₁
      (half_pos (hε0 _ hs)) fun v hv ↦ (hO' v hv).2.le
    exact ⟨_, a, C, Λ, W, hX₁.prod hY₁, ⟨hxX, hyY⟩, fun v hv ↦ (hO' v hv).1, ha,
      fun v hv ↦ hac.trans (hO' v hv).2.le, hC⟩
  choose U a C Λ W hU hsU hUD ha haε hC using hloc
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition hD₀ U hU
    fun v hv ↦ mem_iUnion.2 ⟨⟨v, hv⟩, hsU ⟨v, hv⟩⟩
  choose t N hN hsN hND hNU hρN using fun s : D₀ ↦ hρ.exists_finset s s.2
  have htne : ∀ s, (t s).Nonempty := fun s ↦ by
    refine (t s).eq_empty_or_nonempty.resolve_left fun he ↦ ?_
    simpa [he] using (hρN s s (hsN s)).2
  -- the width
  obtain ⟨σ, hσ⟩ := exists_smoothPartition hD₀ N hN
    fun v hv ↦ mem_iUnion.2 ⟨⟨v, hv⟩, hsN ⟨v, hv⟩⟩
  let w : X × Y → ℝ := fun v ↦ ∑ᶠ s, σ s v • (t s).inf' (htne s) a
  let act : X × Y → Finset D₀ := fun v ↦
    if hv : v ∈ D₀ then (t ⟨v, hv⟩).filter (fun i ↦ ρ i v ≠ 0) else ∅
  have hact : ∀ v ∈ D₀, ∑ i ∈ act v, ρ i v = 1 ∧ ∀ i ∈ act v, v ∈ U i ∧ w v ≤ a i := by
    intro v hv
    simp only [act, dif_pos hv]
    refine ⟨(Finset.sum_filter_ne_zero _).trans (hρN _ _ (hsN ⟨v, hv⟩)).2, fun i hi ↦ ?_⟩
    obtain ⟨hit, hne⟩ := Finset.mem_filter.1 hi
    refine ⟨hNU _ i hit (hsN ⟨v, hv⟩), hσ.glue_mem_convex
      (fun s _ ↦ ((t s).inf' (htne s) a : ℝ)) hv (convex_Iic (a i)) fun s hs ↦ ?_⟩
    exact Finset.inf'_le a (by_contra fun his ↦ hne ((hρN s v hs).1 i his))
  have hglue : ∀ {A : Type} [AddCommGroup A] [Module ℝ A] (g : D₀ → A) {v : X × Y}, v ∈ D₀ →
      ∑ᶠ i, ρ i v • g i = ∑ i ∈ act v, ρ i v • g i := fun g v hv ↦ by
    simp only [act, dif_pos hv]
    refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
    have hne : ρ i v ≠ 0 := fun h0 ↦ hi (by simp [h0])
    exact Finset.mem_coe.2 (Finset.mem_filter.2
      ⟨by_contra fun hit ↦ hne ((hρN _ v (hsN ⟨v, hv⟩)).1 i hit), hne⟩)
  have hw : ∀ v ∈ D₀, 0 < w v ∧ w v ≤ ε v := fun v hv ↦ by
    refine ⟨hσ.glue_mem_convex (fun s _ ↦ (t s).inf' (htne s) a) hv (convex_Ioi 0) fun s _ ↦
      (Finset.lt_inf'_iff _).2 fun i _ ↦ ha i, ?_⟩
    obtain ⟨i, hi⟩ : (act v).Nonempty := by
      refine (act v).eq_empty_or_nonempty.resolve_left fun he ↦ ?_
      simpa [he] using (hact v hv).1
    obtain ⟨hiU, hiw⟩ := (hact v hv).2 i hi
    exact hiw.trans (haε i v hiU)
  have hwd : ContDiffOn ℝ ∞ w D₀ :=
    (hσ.contDiffOn_glue (g := fun s _ ↦ (t s).inf' (htne s) a) isOpen_univ hN
      fun s ↦ contDiffOn_const).mono fun v hv ↦ ⟨hv, trivial⟩
  -- the glued fields
  let Cg : Fin (k + 1) → E × X × Y → E →L[ℝ] E := fun j q ↦ ∑ᶠ i, ρ i q.2 • C i j q
  let Λg : Fin (k + 1) → E × X × Y → X →L[ℝ] E := fun j q ↦ ∑ᶠ i, ρ i q.2 • Λ i j q
  let Wg : Fin (k + 1) → Set (E × X × Y) := fun j ↦
    ⋃ s, Prod.snd ⁻¹' N s ∩ ⋂ i ∈ t s, W i j
  have hWo : ∀ j, IsOpen (Wg j) := fun j ↦ isOpen_iUnion fun s ↦
    ((hN s).preimage continuous_snd).inter
      (isOpen_biInter_finset fun i _ ↦ ((hC i).banded.field j).isOpen)
  have hSW : ∀ j, S₀ j ⊆ Wg j := fun j q hq ↦ mem_iUnion.2 ⟨⟨q.2, hq.2⟩, hsN ⟨q.2, hq.2⟩,
    mem_iInter₂.2 fun i hi ↦
      ((hC i).banded.field j).subset ⟨hq, hNU _ i hi (hsN ⟨q.2, hq.2⟩)⟩⟩
  have hsmooth : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (g : D₀ → E × X × Y → A) (j : Fin (k + 1)), (∀ i, IsSmoothAlongBase (g i) (W i j)) →
      IsSmoothAlongBase (fun q ↦ ∑ᶠ i, ρ i q.2 • g i q) (Wg j) := fun g j hg ↦ by
    refine IsSmoothAlongFibres.of_local fun q hq ↦ ?_
    obtain ⟨s, hqs⟩ := mem_iUnion.1 hq
    have ho : IsOpen (Prod.snd ⁻¹' N s ∩ ⋂ i ∈ t s, W i j : Set (E × X × Y)) :=
      ((hN s).preimage continuous_snd).inter
        (isOpen_biInter_finset fun i _ ↦ ((hC i).banded.field j).isOpen)
    refine ⟨overSnd _, isOpen_overSnd ho, hqs,
      IsSmoothAlongFibres.congr ?_ (isOpen_overSnd ho)
        (f := fun z ↦ ∑ i ∈ t s, ρ i (z.1.2, z.2) • g i (z.1.1, z.1.2, z.2)) fun z hz ↦ ?_⟩
    · exact isSmoothAlongFibres_sum _ fun i hi ↦ isSmoothAlongFibres_smul (isOpen_overSnd ho)
        (IsSmoothAlongBase.of_param (hN s) ((hρ.contDiffOn i).mono (hND s)) fun z hz ↦ hz.1)
        ((hg i).mono fun z hz ↦ mem_iInter₂.1 hz.2 i hi)
    · refine finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_
      by_contra hit
      exact hi (by simp [(hρN s _ hz.1).1 i hit])
  -- the pointwise clauses
  have hCg : ∀ j, ∀ q ∈ S₀ j, ∀ v, Cg j q v = ∑ i ∈ act q.2, ρ i q.2 • C i j q v :=
    fun j q hq v ↦ by
      simp only [Cg, hglue (fun i ↦ C i j q) hq.2, sum_apply, smul_apply]
  have hΛg : ∀ j, ∀ q ∈ S₀ j, ∀ v, Λg j q v = ∑ i ∈ act q.2, ρ i q.2 • Λ i j q v :=
    fun j q hq v ↦ by
      simp only [Λg, hglue (fun i ↦ Λ i j q) hq.2, sum_apply, smul_apply]
  have hmem : ∀ {j}, ∀ q ∈ S₀ j, ∀ i ∈ act q.2, q ∈ S₀ j ∩ Prod.snd ⁻¹' U i :=
    fun q hq i hi ↦ ⟨hq, ((hact _ hq.2).2 i hi).1⟩
  have hband : ∀ {j}, ∀ q ∈ S₀ j, ∀ {x : ℝ}, |x| < w q.2 → ∀ i ∈ act q.2, |x| < a i :=
    fun q hq _ hx i hi ↦ hx.trans_le ((hact _ hq.2).2 i hi).2
  have hone : ∀ {j}, ∀ q ∈ S₀ j, ∀ (z : E), ∑ i ∈ act q.2, ρ i q.2 • z = z :=
    fun q hq z ↦ by rw [← Finset.sum_smul, (hact _ hq.2).1, one_smul]
  have hproj : ∀ j, ∀ q ∈ S₀ j, IsIdempotentElem (Cg j q) ∧
      LinearMap.ker (Cg j q).toLinearMap = tangent (S₀ j) q := fun j q hq ↦ by
    simp only [Cg, hglue (fun i ↦ C i j q) hq.2]
    refine HigherBord.sum_smul_projection _ _ _ _ (hact _ hq.2).1 fun i hi ↦ ?_
    have hq' := hmem q hq i hi
    exact ⟨((hC i).banded.field j).idem q hq',
      (((hC i).banded.field j).ker_eq q hq').trans (tangent_inter_preimage hq'.2)⟩
  have hfield : ∀ j, IsProjectionField ∅ (S₀ j) (Cg j) (Wg j) := fun j ↦
    ⟨hWo j, hSW j, (hsmooth (fun i ↦ C i j) j fun i ↦ ((hC i).lifted j).smooth_field).isControlled
      (hWo j), fun q hq ↦ (hproj j q hq).1, fun q hq ↦ (hproj j q hq).2⟩
  refine ⟨w, Cg, Λg, Wg, hwd, hw, ⟨hfield, fun j q hq v ↦ ⟨?_, ?_⟩, fun i j hij q hq v ↦ ?_,
      fun i j hij q hq hr v ↦ ?_, fun i j hij q hq hr b hb ↦ ?_, fun i j hij q hq hr v ↦ ?_⟩,
    fun j ↦ ⟨hfield j, hsmooth (fun i ↦ C i j) j fun i ↦ ((hC i).lifted j).smooth_field,
      hsmooth (fun i ↦ Λ i j) j fun i ↦ ((hC i).lifted j).smooth_lift, fun q hq v ↦ ?_⟩,
    fun j q hq v ↦ ?_, fun i j hij q hq v ↦ ?_, fun i j hij q hq hr v ↦ ?_,
    fun i j hij q hq hr b hb ↦ ?_, fun i j hij q hq hr v ↦ ?_⟩
  · rw [hCg j q hq]
    conv_rhs => rw [← hone q hq (v - B.proj j v)]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [((hC l).banded.support j q (hmem q hq l hl) v).1]
  · rw [hCg j q hq, map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [map_smul, ((hC l).banded.support j q (hmem q hq l hl) v).2]
  · rw [hCg j q hq, hCg j (B.flip i q.1, q.2) (h₀.flip_mem i j hij q hq), map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [map_smul, (hC l).banded.flip i j hij q (hmem q hq l hl)]
  · rw [hCg j q hq, map_sum]
    exact Finset.sum_eq_zero fun l hl ↦ by
      rw [map_smul, (hC l).banded.radial_eq_zero i j hij q (hmem q hq l hl) (hband q hq hr l hl),
        smul_zero]
  · show (∑ᶠ l, ρ l q.2 • C l j (B.slide i b q.1, q.2)) = ∑ᶠ l, ρ l q.2 • C l j q
    rw [hglue _ hq.2, hglue _ hq.2]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [(hC l).banded.slide i j hij q (hmem q hq l hl) (hband q hq hr l hl) b
        (hband q hq hb l hl)]
  · rw [hCg j q hq, map_sum, hCg i.succ (B.proj i.succ q.1, q.2)
      (h₀.proj_mem i j hij q hq (hr.trans_le (hw _ hq.2).2))]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [map_smul, (hC l).banded.proj i j hij q (hmem q hq l hl) (hband q hq hr l hl)]
  · obtain ⟨⟨e, x⟩, y⟩ := q
    have hq' : (e, x, y) ∈ S₀ j := hq
    show (Λg j (e, x, y) v, v) ∈ _
    rw [hΛg j _ hq', show ((∑ l ∈ act (x, y), ρ l (x, y) • Λ l j (e, x, y) v : E), v) =
      ∑ l ∈ act (x, y), ρ l (x, y) • ((Λ l j (e, x, y) v : E), v) by
        refine Prod.ext (by simp [Prod.fst_sum]) ?_
        simp [Prod.snd_sum, ← Finset.sum_smul, (hact _ hq'.2).1]]
    refine Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ ?_
    have hl' := hmem _ hq' l hl
    have := ((hC l).lifted j).lift_mem ((e, x), y) hl' v
    rwa [tangent_overSnd_inter_preimage (hU l) (show (x, y) ∈ U l from hl'.2)] at this
  · rw [hΛg j q hq, map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [map_smul, (hC l).support j q (hmem q hq l hl)]
  · rw [hΛg j q hq, hΛg j (B.flip i q.1, q.2) (h₀.flip_mem i j hij q hq), map_sum]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [map_smul, (hC l).flip i j hij q (hmem q hq l hl)]
  · rw [hΛg j q hq, map_sum]
    exact Finset.sum_eq_zero fun l hl ↦ by
      rw [map_smul, (hC l).radial_eq_zero i j hij q (hmem q hq l hl) (hband q hq hr l hl),
        smul_zero]
  · show (∑ᶠ l, ρ l q.2 • Λ l j (B.slide i b q.1, q.2)) = ∑ᶠ l, ρ l q.2 • Λ l j q
    rw [hglue _ hq.2, hglue _ hq.2]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [(hC l).slide i j hij q (hmem q hq l hl) (hband q hq hr l hl) b (hband q hq hb l hl)]
  · rw [hΛg j q hq, map_sum, hΛg i.succ (B.proj i.succ q.1, q.2)
      (h₀.proj_mem i j hij q hq (hr.trans_le (hw _ hq.2).2))]
    exact Finset.sum_congr rfl fun l hl ↦ by
      rw [map_smul, (hC l).proj i j hij q (hmem q hq l hl) (hband q hq hr l hl)]

end CobordismSingularities.StrataSmoothing.StrataCoords
