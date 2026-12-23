/-
Pushing paths off the outer circle of a pair of pants whose holes bound discs in a space.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Capped pairs of pants

A disc with two round holes is embedded in a surface, and the images of the two holes bound discs
in a space to which the surface is mapped.  Then the image of the outer circle bounds a disc
there, and a path on the surface which misses the holes is homotopic in the space, rel ends, to
one which misses the outer circle: it is pushed radially just outside, the discs carrying the
homotopy across the holes.

## Main results

* `FloerAnalysis.BP.exists_cap_of_holes`: the disc and the pushed paths.
-/

noncomputable section

open Set Function Metric Topology

namespace FloerAnalysis.BP

/-- The inverse of an injective continuous map of a compact set into a Hausdorff space is
continuous on the image. -/
theorem continuousOn_invFunOn_of_isCompact {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {f : X → Y} {V : Set X} (hV : IsCompact V)
    (hf : ContinuousOn f V) (hi : InjOn f V) : ContinuousOn (invFunOn f V) (f '' V) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (V ∩ C),
    ((hV.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    refine ⟨⟨x, ⟨hx, ?_⟩, rfl⟩, mem_image_of_mem f hx⟩
    rwa [mem_preimage, hi.leftInvOn_invFunOn hx] at hy
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, hy⟩
    exact ⟨by rwa [mem_preimage, hi.leftInvOn_invFunOn hx], hy⟩

/-- The closed disc of radius `r` about `0` without the two open discs of centres `a` and radii
`ρ`. -/
def holedDisc (a : Fin 2 → ℂ) (ρ : Fin 2 → ℝ) (r : ℝ) : Set ℂ :=
  {w | ‖w‖ ≤ r ∧ ∀ k, ρ k ≤ dist w (a k)}

/-- The open disc of radius `r` about `0` without the two closed discs. -/
def openHoledDisc (a : Fin 2 → ℂ) (ρ : Fin 2 → ℝ) (r : ℝ) : Set ℂ :=
  {w | ‖w‖ < r ∧ ∀ k, ρ k < dist w (a k)}

variable {a : Fin 2 → ℂ} {ρ : Fin 2 → ℝ}

/-- The holed disc is closed. -/
theorem isClosed_holedDisc (r : ℝ) : IsClosed (holedDisc a ρ r) := by
  simp only [holedDisc, ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_norm continuous_const).inter
    (isClosed_iInter fun k => isClosed_le continuous_const (continuous_id.dist continuous_const))

/-- The holed disc is compact. -/
theorem isCompact_holedDisc (r : ℝ) : IsCompact (holedDisc a ρ r) :=
  (isCompact_closedBall 0 r).of_isClosed_subset (isClosed_holedDisc r) fun _ hw =>
    mem_closedBall_zero_iff.2 hw.1

/-- The open holed disc is open. -/
theorem isOpen_openHoledDisc (r : ℝ) : IsOpen (openHoledDisc a ρ r) := by
  simp only [openHoledDisc, ofPred_and, ofPred_forall]
  exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (continuous_id.dist continuous_const))

/-- Points as far out as the outer circle are away from the holes. -/
theorem lt_dist_hole {R : ℝ} {k : Fin 2} (hin : ‖a k‖ + ρ k < R) {w : ℂ} (hw : R ≤ ‖w‖) :
    ρ k < dist w (a k) := by
  have := norm_sub_norm_le w (a k)
  rw [← dist_eq_norm] at this
  linarith

/-- A slightly larger holed disc still avoids the obstacles, and the map on it is extended
across the holes by their discs. -/
theorem exists_cap {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {U : Set ℂ}
    {P : ℂ → S} (hU : IsOpen U) (hc : ContinuousOn P U) {R : ℝ} (hR : 0 < R)
    (hρ : ∀ k, 0 < ρ k) (hin : ∀ k, ‖a k‖ + ρ k < R) (hsep : ρ 0 + ρ 1 < dist (a 0) (a 1))
    (hQ : holedDisc a ρ R ⊆ U) {obs : Set S} (hobs : IsClosed obs)
    (hdisj : ∀ w ∈ holedDisc a ρ R, P w ∉ obs) {e : S → X} (he : Continuous e) {B : Set X}
    (heB : ∀ x ∉ obs, e x ∈ B)
    (hcap : ∀ k, ∃ F : C(closedBall (0 : ℂ) 1, X), range F ⊆ B ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (P (a k + ρ k • (u : ℂ)))) :
    ∃ R' > R, (∀ w ∈ holedDisc a ρ R', w ∈ U ∧ P w ∉ obs) ∧ ∃ cap : ℂ → X,
      ContinuousOn cap (closedBall 0 R') ∧ MapsTo cap (closedBall 0 R') B ∧
      ∀ w ∈ holedDisc a ρ R', cap w = e (P w) := by
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_holedDisc R).exists_cthickening_subset_open
    (hc.isOpen_inter_preimage hU hobs.isOpen_compl) (fun w hw => ⟨hQ hw, hdisj w hw⟩)
  have hV : ∀ w ∈ holedDisc a ρ (R + δ), w ∈ U ∧ P w ∉ obs := by
    rintro w ⟨hw, hwa⟩
    refine hδU ?_
    rcases le_or_gt ‖w‖ R with h | h
    · exact self_subset_cthickening _ ⟨h, hwa⟩
    · have hn : 0 < ‖w‖ := hR.trans h
      have hnorm : ‖(R / ‖w‖) • w‖ = R := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hn.le), div_mul_cancel₀ _ hn.ne']
      refine mem_cthickening_of_dist_le w ((R / ‖w‖) • w) δ _
        ⟨hnorm.le, fun k => (lt_dist_hole (hin k) hnorm.ge).le⟩ ?_
      rw [dist_eq_norm, show w - (R / ‖w‖) • w = (1 - R / ‖w‖) • w by rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ((div_le_one hn).2 h.le)), sub_mul, one_mul,
        div_mul_cancel₀ _ hn.ne']
      linarith
  choose F hFB hF using hcap
  let clamp : ℂ → closedBall (0 : ℂ) 1 := fun w => ⟨(max 1 ‖w‖)⁻¹ • w, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩
  have hclampc : Continuous clamp :=
    (((continuous_const.max continuous_norm).inv₀ fun w => by positivity).smul
      continuous_id).subtype_mk _
  let Fe : Fin 2 → ℂ → X := fun k w => F k (clamp ((ρ k)⁻¹ • (w - a k)))
  have hFec : ∀ k, Continuous (Fe k) := fun k =>
    (F k).continuous.comp
      (hclampc.comp (by fun_prop : Continuous fun w => (ρ k)⁻¹ • (w - a k)))
  have hFesphere : ∀ k w, dist w (a k) = ρ k → Fe k w = e (P w) := by
    intro k w hw
    have hn : ‖(ρ k)⁻¹ • (w - a k)‖ = 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hρ k).le, ← dist_eq_norm, hw,
        inv_mul_cancel₀ (hρ k).ne']
    let u : Circle := ⟨(ρ k)⁻¹ • (w - a k), mem_sphere_zero_iff_norm.2 hn⟩
    have hu : ((clamp ((ρ k)⁻¹ • (w - a k)) : closedBall (0 : ℂ) 1) : ℂ) = u := by
      show (max 1 ‖(ρ k)⁻¹ • (w - a k)‖)⁻¹ • _ = _
      rw [hn, max_self, inv_one, one_smul]
    rw [show Fe k w = F k (clamp ((ρ k)⁻¹ • (w - a k))) from rfl, hF k _ u hu]
    refine congrArg (e ∘ P) ?_
    show a k + ρ k • ((ρ k)⁻¹ • (w - a k)) = w
    rw [smul_inv_smul₀ (hρ k).ne', add_sub_cancel]
  classical
  let cap : ℂ → X := fun w =>
    if dist w (a 0) ≤ ρ 0 then Fe 0 w else if dist w (a 1) ≤ ρ 1 then Fe 1 w else e (P w)
  have hcapP : ∀ w, (∀ k, ρ k ≤ dist w (a k)) → cap w = e (P w) := by
    intro w hw
    simp only [cap]
    split_ifs with h h'
    exacts [hFesphere 0 w (h.antisymm (hw 0)), hFesphere 1 w (h'.antisymm (hw 1)), rfl]
  have hcapF : ∀ k, ∀ w ∈ closedBall (a k) (ρ k), cap w = Fe k w := by
    intro k w hw
    rw [mem_closedBall] at hw
    fin_cases k
    · exact if_pos hw
    · refine (if_neg fun h => ?_).trans (if_pos hw)
      have := dist_triangle_left (a 0) (a 1) w
      simp only [Fin.mk_one] at hw
      linarith
  have hcover : closedBall (0 : ℂ) (R + δ) ⊆
      holedDisc a ρ (R + δ) ∪ ⋃ k, closedBall (a k) (ρ k) := fun w hw => by
    by_cases h : ∃ k, dist w (a k) ≤ ρ k
    · obtain ⟨k, hk⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨k, hk⟩)
    · exact Or.inl ⟨mem_closedBall_zero_iff.1 hw, fun k => (not_le.1 fun h' => h ⟨k, h'⟩).le⟩
  refine ⟨R + δ, by linarith, hV, cap, ?_, fun w hw => ?_, fun w hw => hcapP w hw.2⟩
  · refine ((ContinuousOn.union_of_isClosed ?_ ((LocallyFinite.continuousOn_iUnion
      (locallyFinite_of_finite _) (fun k => isClosed_closedBall) fun k => ?_))
      (isClosed_holedDisc _) (isClosed_iUnion_of_finite fun k => isClosed_closedBall)).mono hcover)
    · exact (he.comp_continuousOn (hc.mono fun w hw => (hV w hw).1)).congr
        fun w hw => hcapP w hw.2
    · exact (hFec k).continuousOn.congr (hcapF k)
  · rcases hcover hw with h | h
    · rw [hcapP w h.2]
      exact heB _ (hV w h).2
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rw [hcapF k w hk]
      exact hFB k (mem_range_self _)

/-- **Capped pants.**  The outer circle of a disc with two holes in a surface, whose holes bound
discs in `B`, bounds a disc in `B`, and paths which miss the holes and start and end on the
obstacles are homotopic to paths which miss the outer circle, inside `B` where they move. -/
theorem exists_cap_of_holes {S X : Type*} [TopologicalSpace S] [T2Space S] [TopologicalSpace X]
    {U : Set ℂ} {P : ℂ → S} (hU : IsOpen U) (hc : ContinuousOn P U) (hi : InjOn P U)
    (ho : ∀ O ⊆ U, IsOpen O → IsOpen (P '' O)) {R : ℝ} (hρ : ∀ k, 0 < ρ k)
    (hin : ∀ k, ‖a k‖ + ρ k < R) (hsep : ρ 0 + ρ 1 < dist (a 0) (a 1))
    (h0 : ∃ k, ‖a k‖ < ρ k) (hQ : holedDisc a ρ R ⊆ U) {obs : Set S} (hobs : IsClosed obs)
    (hdisj : ∀ w ∈ holedDisc a ρ R, P w ∉ obs)
    {e : S → X} (he : Continuous e) {B : Set X} (heB : ∀ x ∉ obs, e x ∈ B)
    (hcap : ∀ k, ∃ F : C(closedBall (0 : ℂ) 1, X), range F ⊆ B ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u →
        F ζ = e (P (a k + ρ k • (u : ℂ)))) :
    (∃ F : C(closedBall (0 : ℂ) 1, X), range F ⊆ B ∧
      ∀ (ζ : closedBall (0 : ℂ) 1) (u : Circle), (ζ : ℂ) = u → F ζ = e (P (R • (u : ℂ)))) ∧
    ∀ σ : ℝ → S, ContinuousOn σ (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ k, σ s ∉ P '' sphere (a k) (ρ k)) → σ 0 ∈ obs → σ 1 ∈ obs →
      ∃ (σ' : ℝ → S) (H : ℝ × ℝ → X), ContinuousOn σ' (Icc 0 1) ∧
        ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, σ' s ∉ P '' sphere 0 R ∧
          (σ' s = σ s ∨ σ' s ∉ obs ∧ ∀ k, σ' s ∉ P '' sphere (a k) (ρ k))) ∧
        (∀ s ∈ Icc (0 : ℝ) 1, H (s, 0) = e (σ' s) ∧ H (s, 1) = e (σ s)) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = e (σ 0) ∧ H (1, t) = e (σ 1)) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, H (s, t) = e (σ s) ∨ H (s, t) ∈ B := by
  classical
  obtain ⟨k₀, hk₀⟩ := h0
  have hR : 0 < R := by linarith [hin k₀, hρ k₀, norm_nonneg (a k₀)]
  obtain ⟨R', hRR', hV, cap, hcapc, hcapB, hcapP⟩ :=
    exists_cap hU hc hR hρ hin hsep hQ hobs hdisj he heB hcap
  set V := holedDisc a ρ R'
  have hsub : ∀ w : ℂ, ‖w‖ = R → w ∈ V := fun w hw =>
    ⟨by linarith, fun k => (lt_dist_hole (hin k) hw.ge).le⟩
  constructor
  · -- the disc of the outer circle
    have hmem : ∀ ζ : closedBall (0 : ℂ) 1, R • (ζ : ℂ) ∈ closedBall (0 : ℂ) R' := fun ζ => by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hR.le]
      nlinarith [mem_closedBall_zero_iff.1 ζ.2]
    refine ⟨⟨fun ζ => cap (R • (ζ : ℂ)), hcapc.comp_continuous (by fun_prop) hmem⟩, ?_,
      fun ζ u hu => ?_⟩
    · rintro _ ⟨ζ, rfl⟩
      exact hcapB (hmem ζ)
    · show cap (R • (ζ : ℂ)) = _
      rw [hu]
      refine hcapP _ (hsub _ ?_)
      rw [norm_smul, Real.norm_of_nonneg hR.le, Circle.norm_coe, mul_one]
  intro σ hσ hσa hσ0 hσ1
  have hzero : ∀ w ∈ V, w ≠ 0 := by
    rintro w ⟨-, hw⟩ rfl
    have := hw k₀
    rw [dist_zero_left] at this
    linarith
  have hViV : openHoledDisc a ρ R' ⊆ V := fun w hw => ⟨hw.1.le, fun k => (hw.2 k).le⟩
  have hViopen : IsOpen (P '' openHoledDisc a ρ R') :=
    ho _ (fun w hw => (hV w (hViV hw)).1) (isOpen_openHoledDisc R')
  have hPV : IsClosed (P '' V) :=
    ((isCompact_holedDisc R').image_of_continuousOn (hc.mono fun w hw => (hV w hw).1)).isClosed
  obtain ⟨g, hgd⟩ : ∃ g : S → ℂ, g = invFunOn P V := ⟨_, rfl⟩
  have hgV : ∀ y ∈ P '' V, g y ∈ V ∧ P (g y) = y := fun y hy =>
    hgd ▸ ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hgc : ContinuousOn g (P '' V) := hgd ▸ continuousOn_invFunOn_of_isCompact
    (isCompact_holedDisc R') (hc.mono fun w hw => (hV w hw).1) (hi.mono fun w hw => (hV w hw).1)
  -- where the path is in the larger pants without being inside, it is on the larger circle
  have hedge : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ P '' V → σ s ∉ P '' openHoledDisc a ρ R' →
      ‖g (σ s)‖ = R' := by
    intro s hs hsV hsVi
    obtain ⟨hgm, hge⟩ := hgV _ hsV
    by_contra hne
    refine hsVi ⟨g (σ s), ⟨lt_of_le_of_ne hgm.1 hne, fun k => lt_of_le_of_ne (hgm.2 k) ?_⟩, hge⟩
    exact fun heq => hσa s hs k ⟨g (σ s), mem_sphere.2 heq.symm, hge⟩
  -- radial pushing
  obtain ⟨r, hrd⟩ : ∃ r : ℝ → ℂ → ℂ, r = fun t w => (((1 - t) * R' + t * ‖w‖) / ‖w‖) • w := ⟨_, rfl⟩
  have hrnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ V, ‖r t w‖ = (1 - t) * R' + t * ‖w‖ := by
    intro t ht w hw
    have hn : 0 < ‖w‖ := norm_pos_iff.2 (hzero w hw)
    have hnn : 0 ≤ (1 - t) * R' + t * ‖w‖ :=
      add_nonneg (mul_nonneg (by linarith [ht.2]) (by linarith)) (mul_nonneg ht.1 hn.le)
    simp only [hrd]
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hnn hn.le), div_mul_cancel₀ _ hn.ne']
  have hrball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ V, r t w ∈ closedBall 0 R' := by
    intro t ht w hw
    rw [mem_closedBall_zero_iff, hrnorm t ht w hw]
    nlinarith [mul_nonneg ht.1 (sub_nonneg.2 hw.1)]
  have hr0 : ∀ w ∈ V, r 0 w ∈ V ∧ ‖r 0 w‖ = R' := fun w hw => by
    have h := hrnorm 0 (left_mem_Icc.2 zero_le_one) w hw
    simp only [sub_zero, one_mul, zero_mul, add_zero] at h
    exact ⟨⟨h.le, fun k => (lt_dist_hole (hin k) (by linarith)).le⟩, h⟩
  have hredge : ∀ t w, ‖w‖ = R' → r t w = w := fun t w hw => by
    have h1 : (1 - t) * R' + t * ‖w‖ = ‖w‖ := by rw [hw]; ring
    simp only [hrd]
    rw [h1, div_self (by linarith), one_smul]
  have hr1 : ∀ w ∈ V, r 1 w = w := fun w hw => by
    simp only [hrd]
    rw [sub_self, zero_mul, zero_add, one_mul, div_self (norm_ne_zero_iff.2 (hzero w hw)), one_smul]
  have hrc : ContinuousOn (fun p : ℝ × ℂ => r p.1 p.2) (univ ×ˢ V) := by
    have hn : Continuous fun p : ℝ × ℂ => ‖p.2‖ := continuous_snd.norm
    have hnum : Continuous fun p : ℝ × ℂ => (1 - p.1) * R' + p.1 * ‖p.2‖ := by fun_prop
    simp only [hrd]
    exact (hnum.continuousOn.div hn.continuousOn
      fun p hp => norm_ne_zero_iff.2 (hzero _ hp.2)).smul continuous_snd.continuousOn
  let σ' : ℝ → S := fun s => if σ s ∈ P '' V then P (r 0 (g (σ s))) else σ s
  let H : ℝ × ℝ → X := fun p =>
    if σ p.1 ∈ P '' V then cap (r p.2 (g (σ p.1))) else e (σ p.1)
  -- the two closed parts of the interval
  set T₁ : Set ℝ := Icc 0 1 ∩ σ ⁻¹' (P '' V)
  set T₂ : Set ℝ := Icc 0 1 ∩ σ ⁻¹' (P '' openHoledDisc a ρ R')ᶜ
  have hT₁c : IsClosed T₁ := hσ.preimage_isClosed_of_isClosed isClosed_Icc hPV
  have hT₂c : IsClosed T₂ := hσ.preimage_isClosed_of_isClosed isClosed_Icc hViopen.isClosed_compl
  have hT : Icc (0 : ℝ) 1 = T₁ ∪ T₂ := by
    refine (subset_antisymm (fun s hs => ?_) (union_subset inter_subset_left inter_subset_left))
    by_cases h : σ s ∈ P '' openHoledDisc a ρ R'
    · exact Or.inl ⟨hs, image_mono hViV h⟩
    · exact Or.inr ⟨hs, h⟩
  have hgσ : ContinuousOn (fun s => g (σ s)) T₁ :=
    hgc.comp (hσ.mono inter_subset_left) fun s hs => hs.2
  have hσ'c : ContinuousOn σ' (Icc 0 1) := by
    rw [hT]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hT₁c hT₂c
    · have h1 : ContinuousOn (fun s => r 0 (g (σ s))) T₁ :=
        hrc.comp (continuousOn_const.prodMk hgσ) fun s hs => ⟨mem_univ _, (hgV _ hs.2).1⟩
      exact ((hc.mono fun w hw => (hV w hw).1).comp h1 fun s hs =>
        (hr0 _ (hgV _ hs.2).1).1).congr fun s hs => if_pos hs.2
    · refine (hσ.mono inter_subset_left).congr fun s hs => ?_
      by_cases h : σ s ∈ P '' V
      · refine (if_pos h).trans ?_
        rw [hredge 0 _ (hedge s hs.1 h hs.2)]
        exact (hgV _ h).2
      · exact if_neg h
  have hHc : ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) := by
    rw [show (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = T₁ ×ˢ Icc (0 : ℝ) 1 ∪ T₂ ×ˢ Icc (0 : ℝ) 1 by
      rw [← union_prod, ← hT]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hT₁c.prod isClosed_Icc) (hT₂c.prod isClosed_Icc)
    · have h1 : ContinuousOn (fun p : ℝ × ℝ => g (σ p.1)) (T₁ ×ˢ Icc (0 : ℝ) 1) :=
        hgσ.comp continuous_fst.continuousOn fun p hp => hp.1
      have h2 : ContinuousOn (fun p : ℝ × ℝ => r p.2 (g (σ p.1))) (T₁ ×ˢ Icc (0 : ℝ) 1) :=
        hrc.comp (continuous_snd.continuousOn.prodMk h1)
          fun p hp => ⟨mem_univ _, (hgV _ hp.1.2).1⟩
      exact (hcapc.comp h2 fun p hp => hrball _ hp.2 _ (hgV _ hp.1.2).1).congr
        fun p hp => if_pos hp.1.2
    · have h1 : ContinuousOn (fun p : ℝ × ℝ => e (σ p.1)) (T₂ ×ˢ Icc (0 : ℝ) 1) :=
        he.comp_continuousOn ((hσ.mono inter_subset_left).comp continuous_fst.continuousOn
          fun p hp => hp.1)
      refine h1.congr fun p hp => ?_
      by_cases h : σ p.1 ∈ P '' V
      · refine (if_pos h).trans ?_
        rw [hredge _ _ (hedge _ hp.1.1 h hp.1.2), hcapP _ (hgV _ h).1, (hgV _ h).2]
      · exact if_neg h
  refine ⟨σ', H, hσ'c, hHc, fun s hs => ?_, fun s hs => ?_, fun t _ => ?_, fun s hs t ht => ?_⟩
  · by_cases h : σ s ∈ P '' V
    · have hval : σ' s = P (r 0 (g (σ s))) := if_pos h
      obtain ⟨hm, hn⟩ := hr0 _ (hgV _ h).1
      rw [hval]
      refine ⟨?_, Or.inr ⟨(hV _ hm).2, fun k => ?_⟩⟩
      · rintro ⟨w, hw, hwe⟩
        rw [mem_sphere_zero_iff_norm] at hw
        have heq := hi (hV w (hsub w hw)).1 (hV _ hm).1 hwe
        rw [heq, hn] at hw
        linarith
      · rintro ⟨w, hw, hwe⟩
        rw [mem_sphere] at hw
        have hwV : w ∈ V := by
          refine ⟨?_, fun l => ?_⟩
          · have := norm_sub_norm_le w (a k)
            rw [← dist_eq_norm] at this
            linarith [hin k]
          · have h' := dist_triangle_left (a 0) (a 1) w
            fin_cases l <;> fin_cases k <;> simp at * <;> linarith
        have heq := hi (hV w hwV).1 (hV _ hm).1 hwe
        have hlt := lt_dist_hole (hin k) (show R ≤ ‖r 0 (g (σ s))‖ by linarith)
        rw [← heq, hw] at hlt
        exact lt_irrefl _ hlt
    · rw [show σ' s = σ s from if_neg h]
      exact ⟨fun ⟨w, hw, hwe⟩ => h ⟨w, hsub w (mem_sphere_zero_iff_norm.1 hw), hwe⟩, Or.inl rfl⟩
  · by_cases h : σ s ∈ P '' V
    · constructor
      · refine (if_pos h).trans ?_
        rw [show σ' s = P (r 0 (g (σ s))) from if_pos h]
        exact hcapP _ (hr0 _ (hgV _ h).1).1
      · refine (if_pos h).trans ?_
        rw [hr1 _ (hgV _ h).1, hcapP _ (hgV _ h).1, (hgV _ h).2]
    · exact ⟨(if_neg h).trans (congrArg e (if_neg h).symm), if_neg h⟩
  · have hend : ∀ x ∈ obs, x ∉ P '' V := fun x hx ⟨w, hw, hwe⟩ => (hV w hw).2 (hwe ▸ hx)
    exact ⟨if_neg (hend _ hσ0), if_neg (hend _ hσ1)⟩
  · by_cases h : σ s ∈ P '' V
    · right
      rw [show H (s, t) = cap (r t (g (σ s))) from if_pos h]
      exact hcapB (hrball t ht _ (hgV _ h).1)
    · exact Or.inl (if_neg h)

end FloerAnalysis.BP
