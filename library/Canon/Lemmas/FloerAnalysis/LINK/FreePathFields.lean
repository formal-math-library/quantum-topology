/-
The properties of the path of a small free pair.
-/
import Canon.Lemmas.FloerAnalysis.LINK.FreeZone
import Canon.Lemmas.FloerAnalysis.Stab.SplitData

/-!
# The path of a small free pair

The split path cut off near the three marks is nearly symmetric for the open set of the split
path; changed on the zone it stays nearly symmetric off the image of the core, is `i` where a
point is in the outer band or, away from the core, not exactly one is inside, and is the split
path where exactly one is inside.

## Main definitions

* `FloerAnalysis.Link.freeOldCore`, `FloerAnalysis.Link.freeNewCore`,
  `FloerAnalysis.Link.freeNearDiagonal`: the open set of the split path and its compact factors.

## Main results

* `FloerAnalysis.Link.exists_freeCutoff`: the cut-off at the marks.
* `FloerAnalysis.Link.IsFreeInput.isNearlySymmetricPathFor_freePath`: the path is nearly
  symmetric.
-/

open Set Metric Topology SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

open FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  (c : BoundaryCoordinates X 1)

/-- The compact set of the old points of the split path: outside `‖ζ‖ < t ^ 5`. -/
def freeOldCore (t : ℝ) : Set X := (coordDisc c (t ^ 5))ᶜ

/-- The compact set of the support of the cut-off: inside `‖ζ‖ ≤ 2 t ^ 26`, off the marks. -/
def freeNewCore (marks : Fin 3 → ℂ) (t : ℝ) : Set X :=
  (c.coord 0).symm '' {ζ : ℂ | ‖ζ‖ ≤ 2 * t ^ 26 ∧
    ∀ m, t ^ 2 ≤ ‖ζ / (t ^ 40 : ℝ) - marks m‖}

/-- The open set of the split path. -/
def freeNearDiagonal (marks : Fin 3 → ℂ) (t : ℝ) {d : ℕ} (V : Set (SymmetricProductSpace X d)) :
    Set (SymmetricProductSpace X (d + 1)) :=
  splitNearDiagonal (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
    (disjoint_coordOuter_coordDisc c (t ^ 6)) (freeOldCore c t) (freeNewCore c marks t) V

variable {c} {marks : Fin 3 → ℂ} {t : ℝ}

omit [RiemannSurface X] [Nonempty X] in
/-- The support is compact, and inside the open disc of radius `t ^ 25`. -/
theorem isCompact_freeNewCore (hc : (c.coord 0).target = ball 0 4) (ht : 0 < t) (ht2 : t < 1 / 2) :
    IsCompact (freeNewCore c marks t) ∧ freeNewCore c marks t ⊆ coordDisc c (t ^ 25) := by
  have h25 := pow_ordering ht ht2 (show 25 < 26 by norm_num)
  have h0 := pow_ordering ht ht2 (show 0 < 25 by norm_num)
  have hsub : closedBall (0 : ℂ) (2 * t ^ 26) ⊆ (c.coord 0).target := hc ▸
    closedBall_subset_ball (by linarith [pow_zero t, pow_pos ht 25])
  refine ⟨IsCompact.image_of_continuousOn ?_ ((c.coord 0).continuousOn_symm.mono fun ζ hζ =>
    hsub (mem_closedBall_zero_iff.2 hζ.1)), ?_⟩
  · refine (isCompact_closedBall (0 : ℂ) (2 * t ^ 26)).of_isClosed_subset ?_
      fun ζ hζ => mem_closedBall_zero_iff.2 hζ.1
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun m =>
      isClosed_le continuous_const (by fun_prop))
  · rintro _ ⟨ζ, ⟨hζ, -⟩, rfl⟩
    have hζt := hsub (mem_closedBall_zero_iff.2 hζ)
    refine ⟨(c.coord 0).map_target hζt, mem_ball_zero_iff.2 ?_⟩
    rw [(c.coord 0).right_inv hζt]
    linarith

omit [RiemannSurface X] [Nonempty X] in
/-- Points strictly inside and off the marks are inside the support. -/
theorem mem_interior_freeNewCore {x : X} (hx : x ∈ (c.coord 0).source)
    (hn : ‖c.coord 0 x‖ < 2 * t ^ 26)
    (hm : ∀ m, t ^ 2 < ‖c.coord 0 x / (t ^ 40 : ℝ) - marks m‖) :
    x ∈ interior (freeNewCore c marks t) := by
  have hopen : IsOpen {ζ : ℂ | ‖ζ‖ < 2 * t ^ 26 ∧
      ∀ m, t ^ 2 < ‖ζ / (t ^ 40 : ℝ) - marks m‖} := by
    simp only [ofPred_and, ofPred_forall]
    exact (isOpen_lt continuous_norm continuous_const).inter (isOpen_iInter_of_finite fun m =>
      isOpen_lt continuous_const (by fun_prop))
  refine interior_maximal (fun z hz => ?_) ((c.coord 0).isOpen_inter_preimage hopen)
    ⟨hx, hn, hm⟩
  exact ⟨c.coord 0 z, ⟨hz.2.1.le, fun m => (hz.2.2 m).le⟩, (c.coord 0).left_inv hz.1⟩

omit [Nonempty X] in
/-- **The cut-off**: one inside `‖ζ‖ ≤ t ^ 26` away from the marks, zero outside the support. -/
theorem exists_freeCutoff [CompactSpace X] (hc : (c.coord 0).target = ball 0 4) (ht : 0 < t)
    (ht2 : t < 1 / 2) (marks : Fin 3 → ℂ) :
    ∃ χ : X → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧
      (∀ e ∉ freeNewCore c marks t, χ e = 0) ∧
      ∀ x ∈ (c.coord 0).source, ‖c.coord 0 x‖ ≤ t ^ 26 →
        (∀ m, t ≤ ‖c.coord 0 x / (t ^ 40 : ℝ) - marks m‖) → χ x = 1 := by
  set A := (c.coord 0).symm '' {ζ : ℂ | ‖ζ‖ ≤ t ^ 26 ∧
    ∀ m, t ≤ ‖ζ / (t ^ 40 : ℝ) - marks m‖} with hA
  have hsub : closedBall (0 : ℂ) (t ^ 26) ⊆ (c.coord 0).target := hc ▸
    closedBall_subset_ball (by
      linarith [pow_ordering ht ht2 (show 0 < 26 by norm_num), pow_zero t, pow_pos ht 26])
  have hAc : IsClosed A := by
    refine (IsCompact.image_of_continuousOn ?_ ((c.coord 0).continuousOn_symm.mono fun ζ hζ =>
      hsub (mem_closedBall_zero_iff.2 hζ.1))).isClosed
    refine (isCompact_closedBall (0 : ℂ) (t ^ 26)).of_isClosed_subset ?_
      fun ζ hζ => mem_closedBall_zero_iff.2 hζ.1
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun m =>
      isClosed_le continuous_const (by fun_prop))
  have hAK : A ⊆ interior (freeNewCore c marks t) := by
    rintro _ ⟨ζ, ⟨hζ, hm⟩, rfl⟩
    have hζt := hsub (mem_closedBall_zero_iff.2 hζ)
    refine mem_interior_freeNewCore ((c.coord 0).map_target hζt) ?_ fun m => ?_ <;>
      rw [(c.coord 0).right_inv hζt]
    · linarith [pow_pos ht 26]
    · exact lt_of_lt_of_le (by nlinarith) (hm m)
  obtain ⟨χ, hs, hI, h0, h1⟩ := exists_cutoff hAc hAK
  exact ⟨χ, hs, hI, h0, fun x hx hn hm => h1.self_of_nhdsSet x
    ⟨c.coord 0 x, ⟨hn, hm⟩, (c.coord 0).left_inv hx⟩⟩

omit [Nonempty X] in
/-- The old core is compact and inside the outer piece of the split path. -/
theorem isCompact_freeOldCore [CompactSpace X] (hc : (c.coord 0).target = ball 0 4) (ht : 0 < t)
    (ht2 : t < 1 / 2) :
    IsCompact (freeOldCore c t) ∧ freeOldCore c t ⊆ (coordOuter c (t ^ 6)).source := by
  refine ⟨(isOpen_coordDisc c _).isClosed_compl.isCompact, fun a ha => ?_⟩
  refine mem_coordOuter hc ?_ fun has => ?_
  · linarith [pow_ordering ht ht2 (show 0 < 6 by norm_num), pow_zero t, pow_pos ht 6]
  · have h5 : t ^ 5 ≤ ‖c.coord 0 a‖ :=
      le_of_not_gt fun h => ha ⟨has, mem_ball_zero_iff.2 h⟩
    linarith [pow_ordering ht ht2 (show 5 < 6 by norm_num), pow_pos ht 6]

omit [RiemannSurface X] in
open Classical in
/-- Unless exactly one point is inside `‖ζ‖ < ρ` a tuple is off the product piece. -/
theorem notMem_target_of_countP_ne_one {d : ℕ} {y : SymmetricProductSpace X (d + 1)} {ρ : ℝ}
    (h2 : (points y).countP (· ∈ coordDisc c ρ) ≠ 1) :
    y ∉ (splitChart (d := d) (coordOuter c ρ) (isOpen_coordDisc c ρ)
      (disjoint_coordOuter_coordDisc c ρ)).target := by
  intro hy
  set Φ := splitChart (d := d) (coordOuter c ρ) (isOpen_coordDisc c ρ)
    (disjoint_coordOuter_coordDisc c ρ)
  obtain ⟨hx, he⟩ := (mem_splitChart_source _ _ _).1 (Φ.map_target hy)
  rw [← Φ.right_inv hy, coe_splitChart, points_gluePoint] at h2
  rw [Multiset.countP_cons_of_pos _ he, Multiset.countP_eq_zero.2] at h2
  · exact h2 rfl
  · intro a ha
    obtain ⟨x, hxp, rfl⟩ := Multiset.mem_map.1 ha
    exact Set.disjoint_left.1 (disjoint_coordOuter_coordDisc c ρ) (hx x hxp)

namespace IsFreeInput

variable {m : ℕ} {χ₃ : SymmetricProductSpace X m → ℝ} {K₃ : Set (SymmetricProductSpace X m)}
  (h : IsFreeInput c t χ₃ K₃) [CompactSpace X]
  {V : Set (SymmetricProductSpace X (m + 1))}
  (hVd : SymmetricProductSpace.mk '' {p : Fin (m + 1) → X | ¬ Function.Injective p} ⊆ V)
  (hVs : ∀ x : SymmetricProductSpace X (m + 1),
    (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ V)
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
  (hg : IsInvariantI g)
  {J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
    TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
  {χ : X → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
  (hχ0 : ∀ e ∉ freeNewCore c marks t, χ e = 0)

omit [RiemannSurface X] [Nonempty X] [CompactSpace X] in
include hVs in
/-- Tuples with a point off the old core are in the old open set. -/
theorem mem_of_notMem_oldCore (x : SymmetricProductSpace X (m + 1))
    (hx : ∃ a ∈ points x, a ∉ freeOldCore c t) : x ∈ V := by
  obtain ⟨a, ha, hak⟩ := hx
  exact hVs x ⟨a, ha, (not_not.1 hak).1⟩

include h hVd hVs hg hJ hχ hχI hχ0 in
/-- The split path is nearly symmetric for its open set. -/
theorem isNearlySymmetricPathFor_freeBase :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (freeNearDiagonal c marks t V) g
      (freeBase c t χ J) := by
  obtain ⟨hK₀, hK₀f⟩ := isCompact_freeOldCore h.target h.pos h.lt_half
  obtain ⟨hK₁, hK₁W⟩ := isCompact_freeNewCore (marks := marks) h.target h.pos h.lt_half
  have hK₁W' : freeNewCore c marks t ⊆ coordDisc c (t ^ 6) := hK₁W.trans fun x hx =>
    ⟨hx.1, ball_subset_ball (by
      linarith [pow_ordering h.pos h.lt_half (show 6 < 25 by norm_num), pow_pos h.pos 25]) hx.2⟩
  exact isNearlySymmetricPathFor_splitPath (coordOuter c (t ^ 6)) (isOpen_coordDisc c _)
    (disjoint_coordOuter_coordDisc c _) (contMDiffOn_coordOuter c _).1
    (contMDiffOn_coordOuter c _).2 hK₀ hK₀f hK₁ hK₁W' hVd (mem_of_notMem_oldCore hVs) hg hJ hχ
    hχI hχ0 hg fun x _ v w => by
      rw [show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coordOuter c (t ^ 6)) x v = v from
          planeDeriv_coordOuter c _ x v,
        show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (coordOuter c (t ^ 6)) x w = w from
          planeDeriv_coordOuter c _ x w]
      rfl

open Classical in
omit [CompactSpace X] in
include h in
/-- A value of the chart of the zone has two points inside `‖ζ‖ < t ^ 6`. -/
theorem two_le_countP {q : SymmetricProductSpace X m × (ℂ × AngleTorus)}
    (hq : q ∈ (freeZoneChart c h.pos h.lt_half).source) :
    2 ≤ (points (freeZoneChart c h.pos h.lt_half q)).countP (· ∈ coordDisc c (t ^ 6)) := by
  obtain ⟨b, hb, a, ha, hbv, hav, hpts⟩ := h.points_eq hq
  obtain ⟨-, hζ, -, hu⟩ := (h.mem_source_iff).1 hq
  have hp := fun a b (hab : a < b) => pow_ordering h.pos h.lt_half (a := a) (b := b) hab
  have hbd : b ∈ coordDisc c (t ^ 6) := ⟨hb, mem_ball_zero_iff.2 (by
    rw [hbv]; linarith [hu.2, hp 6 28 (by norm_num)])⟩
  have had : a ∈ coordDisc c (t ^ 6) := ⟨ha, mem_ball_zero_iff.2 (by
    rw [hav]; linarith [hζ.2, hp 7 10 (by norm_num), hp 6 7 (by norm_num), pow_pos h.pos 10])⟩
  rw [hpts, Multiset.countP_cons_of_pos _ hbd, Multiset.countP_cons_of_pos _ had]
  omega

include h in
/-- The image of the chart of the zone lies in the open set of the split path. -/
theorem mapsTo_freeNearDiagonal :
    MapsTo (freeZoneChart (m := m) c h.pos h.lt_half)
      (freeZoneChart (m := m) c h.pos h.lt_half).source (freeNearDiagonal c marks t V) := by
  classical
  intro q hq
  refine Or.inl ?_
  rintro ⟨p, hp, hpq⟩
  refine notMem_target_of_countP_ne_one (Nat.ne_of_gt (h.two_le_countP hq)) ?_
  rw [← hpq]
  obtain ⟨-, hK₀f⟩ := isCompact_freeOldCore h.target h.pos h.lt_half
  obtain ⟨-, hK₁W⟩ := isCompact_freeNewCore (marks := marks) h.target h.pos h.lt_half
  exact OpenPartialHomeomorph.map_source _ ((mem_splitChart_source _ _ _).2
    ⟨fun a ha => hK₀f (hp.1 a ha), (hK₁W hp.2).1, ball_subset_ball (by
      linarith [pow_ordering h.pos h.lt_half (show 6 < 25 by norm_num), pow_pos h.pos 25])
        (hK₁W hp.2).2⟩)

include h hVd hVs hg hJ hχ hχI hχ0 in
/-- Off the image of the core the path is the split path. -/
theorem freePath_eq_base {B : ℝ} (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10)
    (hhalf : 4 * B * t ^ 18 ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace X (m + 1 + 1)}
    (hy : y ∉ freeZoneChart c h.pos h.lt_half '' freeCore t K₃) (v : Fin (m + 1 + 1) → ℂ) :
    freePath c h.pos h.lt_half χ χ₃ J s y v = freeBase c t χ J s y v := by
  obtain ⟨hφ, hφ'⟩ := contMDiffOn_zoneAnnulus c t
  obtain ⟨hτ, hτ'⟩ := contMDiffOn_zonePoint c t
  exact zonePath_eq _ _ _ _ _ _ _ (contMDiffOn_coordOuter c _).1 (contMDiffOn_coordOuter c _).2
    hφ hφ' hτ hτ' (h.isNearlySymmetricPathFor_freeBase hVd hVs hg hJ hχ hχI hχ0)
    h.mapsTo_freeNearDiagonal (fun q hq => (h.norm_field_le hq hB).trans hhalf)
    (fun q hq hqK => by simp [h.field_eq_zero hq hqK]) hs hy v

include h hVd hVs hg hJ hχ hχI hχ0 in
/-- **The path is nearly symmetric** off the image of the core. -/
theorem isNearlySymmetricPathFor_freePath {B μ M : ℝ}
    (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10)
    (hhalf : 4 * B * t ^ 18 ≤ 1 / 2) (hμ : 0 < μ) (hM : 0 ≤ M)
    (hsmall : 8 * M * (4 * B * t ^ 18) < μ)
    (hsize : ∀ ζ ∈ closedBall (0 : ℂ) 2,
      g.inner ((c.coord 0).symm ζ) (Stab.planeDeriv (c.coord 0).symm ζ 1)
        (Stab.planeDeriv (c.coord 0).symm ζ 1) ∈ Icc μ M) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk
      (freeNearDiagonal c marks t V \ freeZoneChart c h.pos h.lt_half '' freeCore t K₃) g
      (freePath c h.pos h.lt_half χ χ₃ J) := by
  obtain ⟨hφ, hφ'⟩ := contMDiffOn_zoneAnnulus c t
  obtain ⟨hτ, hτ'⟩ := contMDiffOn_zonePoint c t
  refine isNearlySymmetricPathFor_zonePath (M := M) _ _ _ _ _ _ _ (contMDiffOn_coordOuter c _).1
    (contMDiffOn_coordOuter c _).2 hφ hφ' hτ hτ'
    (h.isNearlySymmetricPathFor_freeBase hVd hVs hg hJ hχ hχI hχ0)
    h.mapsTo_freeNearDiagonal (fun q hq => (h.norm_field_le hq hB).trans hhalf)
    (fun q hq hqK => by simp [h.field_eq_zero hq hqK]) h.isCompact_core h.core_subset
    (fun q hq => h.nodup _ hq.1) h.contMDiffOn_field hg hμ (fun q hq => ?_)
  have hqs := h.core_subset hq
  have hp := fun a b (hab : a < b) => pow_ordering h.pos h.lt_half (a := a) (b := b) hab
  obtain ⟨-, hζ, -, hu⟩ := (h.mem_source_iff).1 hqs
  refine ⟨?_, ?_, lt_of_le_of_lt (mul_le_mul_of_nonneg_left (h.norm_field_le hqs hB)
    (by positivity)) hsmall⟩
  · rw [planeDeriv_coordOuter]
    exact hsize q.2.1 (mem_closedBall_zero_iff.2 (by
      linarith [hζ.2, hp 0 10 (by norm_num), pow_zero t, pow_pos h.pos 10]))
  · rw [h.planeDeriv_zonePoint hqs]
    exact hsize (AngleTorus.chart torusCenter q.2.2) (mem_closedBall_zero_iff.2 (by
      linarith [hu.2, hp 0 28 (by norm_num), pow_zero t, pow_pos h.pos 28]))

include h hVd hVs hg hJ hχ hχI hχ0 in
/-- **It is `i` where a point is in the outer band.** -/
theorem freePath_eq_I_band {B : ℝ} (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10)
    (hhalf : 4 * B * t ^ 18 ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace X (m + 1 + 1)} (hy : ∃ a ∈ points y, a ∈ coordBand c (t ^ 7) 2)
    (v : Fin (m + 1 + 1) → ℂ) :
    freePath c h.pos h.lt_half χ χ₃ J s y v = Complex.I • v := by
  obtain ⟨a, ha, has, ha1, ha2⟩ := hy
  have hp := fun a b (hab : a < b) => pow_ordering h.pos h.lt_half (a := a) (b := b) hab
  rw [h.freePath_eq_base hVd hVs hg hJ hχ hχI hχ0 hB hhalf hs]
  swap
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨b, hb, a', ha', hbv, hav, hpts⟩ := h.points_eq (h.core_subset hq)
    obtain ⟨-, hζ, -, hu⟩ := (h.mem_source_iff).1 (h.core_subset hq)
    rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · rw [hbv] at ha1; linarith [hu.2, hp 7 28 (by norm_num)]
    · rw [hav] at ha1
      linarith [hζ.2, hp 8 10 (by norm_num), hp 7 8 (by norm_num), pow_pos h.pos 10]
    · linarith [h.far _ hq.1 a ha has]
  refine splitPath_apply_of_eq _ _ _ (contMDiffOn_coordOuter c _).1 (contMDiffOn_coordOuter c _).2
    (fun hyt => ?_) v
  set Φ := splitChart (d := m + 1) (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
    (disjoint_coordOuter_coordDisc c (t ^ 6))
  rw [← Φ.right_inv hyt, coe_splitChart, points_gluePoint, Multiset.mem_cons] at ha
  rcases ha with hae | ha
  · have : χ (Φ.symm y).2 = 0 := hχ0 _ fun hK => by
      rw [← hae] at hK
      obtain ⟨-, hK₁⟩ := isCompact_freeNewCore (marks := marks) h.target h.pos h.lt_half
      linarith [mem_ball_zero_iff.1 (hK₁ hK).2, hp 7 25 (by norm_num), pow_pos h.pos 25]
    rw [this, Scaling.scaleToI_zero]
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    have hxV : (Φ.symm y).1 ∈ V := hVs _ ⟨x, hx, has⟩
    rw [show Scaling.modelMap (J s (Φ.symm y).1) = Scaling.mulI (Fin (m + 1) → ℂ) from
      ContinuousLinearMap.ext (hJ.2.1 s hs _ hxV), Scaling.scaleToI_mulI]

open Classical in
include h hVd hVs hg hJ hχ hχI hχ0 in
/-- **It is `i` unless one point is inside, off the image of the core.** -/
theorem freePath_eq_I_many {B : ℝ} (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10)
    (hhalf : 4 * B * t ^ 18 ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace X (m + 1 + 1)}
    (h2 : (points y).countP (· ∈ coordDisc c (t ^ 6)) ≠ 1)
    (hy : y ∉ freeZoneChart c h.pos h.lt_half '' freeCore t K₃) (v : Fin (m + 1 + 1) → ℂ) :
    freePath c h.pos h.lt_half χ χ₃ J s y v = Complex.I • v := by
  rw [h.freePath_eq_base hVd hVs hg hJ hχ hχI hχ0 hB hhalf hs hy]
  exact splitPath_apply_of_eq _ _ _ (contMDiffOn_coordOuter c _).1 (contMDiffOn_coordOuter c _).2
    (fun hyt => absurd hyt (notMem_target_of_countP_ne_one h2)) v

include h hVd hVs hg hJ hχ hχI hχ0 in
/-- **It is the split path where one point is inside.** -/
theorem freePath_eq_split {B : ℝ} (hB : ∀ r, |deriv (freeBeta t) r| ≤ B / t ^ 10)
    (hhalf : 4 * B * t ^ 18 ≤ 1 / 2) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace X (m + 1 + 1)}
    (hy : y ∈ (splitChart (d := m + 1) (coordOuter c (t ^ 6)) (isOpen_coordDisc c (t ^ 6))
      (disjoint_coordOuter_coordDisc c (t ^ 6))).target) (v : Fin (m + 1 + 1) → ℂ) :
    freePath c h.pos h.lt_half χ χ₃ J s y v = freeBase c t χ J s y v := by
  classical
  refine h.freePath_eq_base hVd hVs hg hJ hχ hχI hχ0 hB hhalf hs ?_ v
  rintro ⟨q, hq, rfl⟩
  exact notMem_target_of_countP_ne_one (Nat.ne_of_gt (h.two_le_countP (h.core_subset hq))) hy

end IsFreeInput

end FloerAnalysis.Link

end
