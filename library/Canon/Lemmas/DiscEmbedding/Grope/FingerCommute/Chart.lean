/-
Simple points of plumbed discs and small charts about them.
-/
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Basic
import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.ImmersionInjOn
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Small charts about simple points

A point of a plumbed disc is simple when it is inside and is no preimage of a double point.
Near it the thickened disc meets the discs in its core alone, so small boxes about nearby points
are charts in which the discs are one plane, and their small circles are freely homotopic to
those at the point.

## Main definitions and results

* `DiscEmbedding.PlumbedDiscs.IsSimple`.
* `DiscEmbedding.PlumbedDiscs.IsChartMissing`: a chart missing a set, the rims and double points.
* `DiscEmbedding.PlumbedDiscs.exists_sheetChart`.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding.PlumbedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {D D' : PlumbedDiscs J M ι} {K W T : Set M} {i j : ι} {x y v : ℂ}

/-- The point `x` of the disc `i` is inside and is no preimage of a double point. -/
def IsSimple (D : PlumbedDiscs J M ι) (i : ι) (x : ℂ) : Prop :=
  ‖x‖ < 1 ∧ ∀ z ∈ D.pairs, z.1 ≠ (i, x) ∧ z.2 ≠ (i, x)

/-- An open chart of `ℂ × ℂ` in `W` which misses `T` and meets the discs in simple points. -/
structure IsChartMissing (D : PlumbedDiscs J M ι) (W T : Set M) (e : ℂ × ℂ → M) : Prop where
  /-- It is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) J ∞ e
  /-- It is injective. -/
  injective : Function.Injective e
  /-- It lies in `W` off `T`. -/
  range_subset : range e ⊆ W \ T
  /-- It meets the discs in simple points. -/
  isSimple : ∀ j, ∀ y ∈ closedBall (0 : ℂ) 1, D.toFun j (y, 0) ∈ range e → D.IsSimple j y

/-- A chart is an open embedding. -/
theorem IsChartMissing.isOpenEmbedding {e : ℂ × ℂ → M} (he : D.IsChartMissing W T e) :
    IsOpenEmbedding e :=
  he.isLocalDiffeomorph.isLocalHomeomorph.isOpenEmbedding_of_injective he.injective

/-- Simple points are near simple points. -/
theorem IsSimple.eventually (h : D.IsSimple i x) : ∀ᶠ p in 𝓝 x, D.IsSimple i p := by
  refine (Filter.Eventually.and ((isOpen_lt continuous_norm continuous_const).mem_nhds h.1) ?_)
  refine (Finset.eventually_all D.pairs).2 fun z hz => ?_
  have key : ∀ w : ι × ℂ, w ≠ (i, x) → ∀ᶠ p in 𝓝 x, w ≠ (i, p) := fun w hw => by
    by_cases hi : w.1 = i
    · filter_upwards [eventually_ne_nhds (show x ≠ w.2 from fun hx => hw (Prod.ext hi hx.symm))]
        with p hp h'
      exact hp (congrArg Prod.snd h').symm
    · exact Eventually.of_forall fun p h' => hi (congrArg Prod.fst h')
  exact (key _ (h.2 z hz).1).and (key _ (h.2 z hz).2)

/-- Over a simple point only the core is in the discs. -/
theorem IsSimple.toFun_mem_support_iff (h : D.IsSimple i x) (hv : ‖v‖ < D.radius) :
    D.toFun i (x, v) ∈ D.support ↔ v = 0 := by
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨j, y, hy, he⟩ := mem_iUnion.1 hs
    rcases D.eq_cases (mem_closedBall_zero_iff.2 h.1.le) hy hv (by simpa using D.radius_pos)
        he.symm with ⟨-, -, hv0⟩ | ⟨z, hz, ⟨hi, -, hx, -⟩ | ⟨hi, -, -, hx⟩⟩
    · exact hv0
    · exact absurd (Prod.ext hi (by simp [hx, sheetFlip_zero])) (h.2 z hz).1
    · exact absurd (Prod.ext hi (by simp [hx, sheetFlip_zero])) (h.2 z hz).2
  · rintro rfl
    exact mem_iUnion.2 ⟨i, x, mem_closedBall_zero_iff.2 h.1.le, rfl⟩

/-- A simple point has one preimage. -/
theorem IsSimple.eq_of_toFun_eq (h : D.IsSimple i x) (hy : y ∈ closedBall (0 : ℂ) 1)
    (he : D.toFun j (y, 0) = D.toFun i (x, 0)) : j = i ∧ y = x := by
  have h0 : ‖(0 : ℂ)‖ < D.radius := by simpa using D.radius_pos
  rcases D.eq_cases (mem_closedBall_zero_iff.2 h.1.le) hy h0 h0
      he.symm with ⟨hij, hxy, -⟩ | ⟨z, hz, ⟨hi, -, hx, -⟩ | ⟨hi, -, -, hx⟩⟩
  · exact ⟨hij.symm, hxy.symm⟩
  · exact absurd (Prod.ext hi (by simp [hx, sheetFlip_zero])) (h.2 z hz).1
  · exact absurd (Prod.ext hi (by simp [hx, sheetFlip_zero])) (h.2 z hz).2

/-- A simple point off `K` stays simple. -/
theorem IsMovedIn.isSimple (h : D.IsMovedIn D' K) (hx : D.IsSimple i x)
    (hxK : D.toFun i (x, 0) ∉ K) : D'.IsSimple i x := by
  have hxe := (h.eventuallyEq i x hx.1.le hxK).eq_of_nhds
  have key : ∀ k w, w ∈ closedBall (0 : ℂ) 1 → D'.toFun k (w, 0) = D'.toFun i (x, 0) →
      (k, w) = (i, x) := fun k w hw he => by
    rw [hxe] at he
    rcases h.core k w (mem_closedBall_zero_iff.1 hw) with e | ⟨-, hm⟩
    · obtain ⟨rfl, rfl⟩ := hx.eq_of_toFun_eq hw (e.symm.trans he)
      rfl
    · exact absurd (he ▸ hm) hxK
  have hne : ∀ z ∈ D'.pairs, z.1 ≠ z.2 := fun z hz he => by
    have h3 := (D'.separated z hz z hz).2.2 (congrArg Prod.fst he)
    rw [congrArg Prod.snd he, sub_self, norm_zero] at h3
    linarith [D'.radius_pos]
  refine ⟨hx.1, fun z hz => ?_⟩
  obtain ⟨hn1, hn2⟩ := D'.norm_pairs z hz
  have he : D'.toFun z.1.1 (z.1.2, 0) = D'.toFun z.2.1 (z.2.2, 0) := by
    simpa [sheetFlip_zero] using
      D'.plumbed z hz 0 0 (by simpa using D'.radius_pos) (by simpa using D'.radius_pos)
  have hr := D'.radius_pos
  constructor <;> intro hzx
  · refine hne z hz (hzx.trans (key _ _ (mem_closedBall_zero_iff.2 (by linarith)) ?_).symm)
    rw [← he, hzx]
  · refine hne z hz ((key _ _ (mem_closedBall_zero_iff.2 (by linarith)) ?_).trans hzx.symm)
    rw [he, hzx]

/-- The plane squeezed into the unit disc, radially. -/
def squeezePlane : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall 0 1

/-- The two coordinates squeezed and exchanged. -/
def squeezeSwap (z : ℂ × ℂ) : ℂ × ℂ := (squeezePlane z.2, squeezePlane z.1)

theorem norm_squeezePlane_lt (z : ℂ) : ‖squeezePlane z‖ < 1 := by
  rw [← mem_ball_zero_iff, ← OpenPartialHomeomorph.univBall_target (0 : ℂ) one_pos]
  exact squeezePlane.map_source (by simp [squeezePlane])

theorem squeezePlane_eq_zero {z : ℂ} : squeezePlane z = 0 ↔ z = 0 := by
  have h0 : squeezePlane (0 : ℂ) = 0 := OpenPartialHomeomorph.univBall_apply_zero _ _
  refine ⟨fun h => squeezePlane.injOn (by simp [squeezePlane]) (by simp [squeezePlane])
    (h.trans h0.symm), fun h => h ▸ h0⟩

/-- On the unit circle the squeeze is a scaling. -/
theorem squeezePlane_circle (z : Circle) :
    squeezePlane (z : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z := by
  simp [squeezePlane, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.unitBallBall,
    OpenPartialHomeomorph.univUnitBall, Circle.norm_coe, Complex.real_smul, one_add_one_eq_two]

/-- A scaled squeeze about a point is a local diffeomorphism. -/
theorem isLocalDiffeomorph_squeezeSwap {η : ℝ} (hη : η ≠ 0) (c : ℂ × ℂ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ fun z => c + η • squeezeSwap z := by
  have hs : ContDiff ℝ ∞ squeezePlane := OpenPartialHomeomorph.contDiff_univBall
  have hi : ContDiffOn ℝ ∞ squeezePlane.symm (ball (0 : ℂ) 1) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm
  set L : ℂ × ℂ → ℂ × ℂ := fun w => η⁻¹ • (w - c)
  have hL : ContDiff ℝ ∞ L := (contDiff_id.sub contDiff_const).const_smul _
  set U : Set (ℂ × ℂ) := L ⁻¹' (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1)
  have hU : IsOpen U := (isOpen_ball.prod isOpen_ball).preimage hL.continuous
  intro z
  refine ⟨{
    toFun := fun z => c + η • squeezeSwap z
    invFun := fun w => (squeezePlane.symm (L w).2, squeezePlane.symm (L w).1)
    source := univ
    target := U
    map_source' := fun z _ => by
      simp only [U, L, mem_preimage, add_sub_cancel_left, inv_smul_smul₀ hη]
      simp [squeezeSwap, norm_squeezePlane_lt]
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun z _ => by
      have h1 : ∀ u, squeezePlane.symm (squeezePlane u) = u := fun u =>
        squeezePlane.left_inv (by simp [squeezePlane])
      simp only [L, add_sub_cancel_left, inv_smul_smul₀ hη]
      simp [squeezeSwap, h1]
    right_inv' := fun w hw => by
      have h1 : ∀ u ∈ ball (0 : ℂ) 1, squeezePlane (squeezePlane.symm u) = u := fun u hu =>
        squeezePlane.right_inv
          (by rwa [squeezePlane, OpenPartialHomeomorph.univBall_target _ one_pos])
      obtain ⟨h2, h3⟩ := hw
      simp only [squeezeSwap, h1 _ h2, h1 _ h3]
      simp only [L, Prod.mk.eta, smul_inv_smul₀ hη, add_sub_cancel]
    open_source := isOpen_univ
    open_target := hU
    contMDiffOn_toFun := (contDiff_const.add (((hs.comp contDiff_snd).prodMk
      (hs.comp contDiff_fst)).const_smul η)).contMDiff.contMDiffOn
    contMDiffOn_invFun := ((hi.comp (contDiff_snd.comp hL).contDiffOn fun w hw => hw.2).prodMk
      (hi.comp (contDiff_fst.comp hL).contDiffOn fun w hw => hw.1)).contMDiffOn },
    mem_univ z, fun _ _ => rfl⟩

variable [FiniteDimensional ℝ EM] [IsManifold J ∞ M]

/-- **Small charts near a meridian.** Near a simple point with a meridian class each point of the
disc off `T` has small charts in which the discs are the plane `z₁ = 0`; their unit circle across
the plane represents the class. -/
theorem exists_sheetChart {y₀ : ↥(W \ D.support)} {a : FundamentalGroup ↥(W \ D.support) y₀}
    (ha : D.IsMeridianClass W i x a) (hx : D.IsSimple i x) (hW : IsOpen W) (hT : IsClosed T) :
    ∃ δ > (0 : ℝ), ∀ p ∈ ball x δ, D.toFun i (p, 0) ∉ T → ∀ N ∈ 𝓝 (D.toFun i (p, 0)),
      ∃ g : ℂ × ℂ → M, D.IsChartMissing W T g ∧ range g ⊆ N ∧ g 0 = D.toFun i (p, 0) ∧
        (∀ z, g z ∈ D.support ↔ z.1 = 0) ∧ ∃ γ : C(Circle, ↥(W \ D.support)),
          (∀ z : Circle, (γ z : M) = g ((z : ℂ), 0)) ∧ FundamentalGroup.RepresentsLoop a γ := by
  obtain ⟨hxW, ε, hε, ha⟩ := ha
  have hdom : ∀ {p u : ℂ}, ‖p‖ < 1 → ‖u‖ < D.radius →
      (p, u) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun hp hu =>
    ⟨mem_ball_zero_iff.2 (hp.trans one_lt_two), mem_ball_zero_iff.2 hu⟩
  have hx0 := hdom hx.1 (show ‖(0 : ℂ)‖ < D.radius by simpa using D.radius_pos)
  have hc : ∀ z ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius, ContinuousAt (D.toFun i) z :=
    fun z hz => (D.contMDiffOn i).continuousOn.continuousAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds hz)
  obtain ⟨N₀, hN₀, hinj⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv
    (((D.contMDiffOn i).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hx0)).of_le (by simp))
    (D.bijective_mfderiv i _ hx0).1
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem hN₀
    ((hc _ hx0).preimage_mem_nhds (hW.mem_nhds hxW)))
    (continuousAt_fst.preimage_mem_nhds hx.eventually))
  refine ⟨ρ / 2, half_pos hρ, fun p hp hpT N hN => ?_⟩
  rw [mem_ball] at hp
  have hpρ : dist p x < ρ := by linarith
  have hp1 : D.IsSimple i p := (hball (show (p, (0 : ℂ)) ∈ ball (x, (0 : ℂ)) ρ by
    rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt hpρ hρ)).2
  have hp0 := hdom hp1.1 (show ‖(0 : ℂ)‖ < D.radius by simpa using D.radius_pos)
  obtain ⟨ρ', hρ', hball'⟩ := Metric.mem_nhds_iff.1
    ((hc _ hp0).preimage_mem_nhds (inter_mem hN (hT.isOpen_compl.mem_nhds hpT)))
  set η : ℝ := min (min (ρ / 2) ρ') (min ε D.radius)
  have hη : 0 < η := lt_min (lt_min (half_pos hρ) hρ') (lt_min hε D.radius_pos)
  have hηε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ D.radius := (min_le_right _ _).trans (min_le_right _ _)
  -- the box about `p`
  have hw : ∀ w : ℂ × ℂ, dist w (p, 0) < η → dist w (x, 0) < ρ ∧ ‖w.2‖ < D.radius ∧
      D.toFun i w ∈ N \ T := fun w hwd => by
    refine ⟨?_, ?_, hball' (mem_ball.2 (hwd.trans_le ((min_le_left _ _).trans (min_le_right _ _))))⟩
    · calc dist w (x, 0) ≤ dist w (p, 0) + dist (p, (0 : ℂ)) (x, 0) := dist_triangle _ _ _
        _ < ρ / 2 + ρ / 2 := add_lt_add
            (hwd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
            (by rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hp)
        _ = ρ := add_halves ρ
    · rw [← dist_zero_right]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hwd hηr)
  set φ : ℂ × ℂ → ℂ × ℂ := fun z => (p, 0) + η • squeezeSwap z
  have hφd : ∀ z, dist (φ z) (p, 0) < η := fun z => by
    simp only [φ, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη
      (max_lt (norm_squeezePlane_lt _) (norm_squeezePlane_lt _))
  have hmem : ∀ z, D.IsSimple i (φ z).1 ∧ D.toFun i (φ z) ∈ W ∧ φ z ∈ N₀ := fun z =>
    let h := hball (mem_ball.2 (hw _ (hφd z)).1)
    ⟨h.2, h.1.2, h.1.1⟩
  have hφ := isLocalDiffeomorph_squeezeSwap hη.ne' ((p, 0) : ℂ × ℂ)
  refine ⟨D.toFun i ∘ φ, ⟨fun z => IsLocalDiffeomorphAt.comp J M (hφ z)
      (D.isLocalDiffeomorphAt_toFun i (hdom (hmem z).1.1 (hw _ (hφd z)).2.1)), fun z z' h => ?_,
      fun _ ⟨z, hz⟩ => hz ▸ ⟨(hmem z).2.1, (hw _ (hφd z)).2.2.2⟩, fun j y hy ⟨z, hz⟩ => ?_⟩,
    fun _ ⟨z, hz⟩ => hz ▸ (hw _ (hφd z)).2.2.1, ?_, fun z => ?_, ?_⟩
  · have h1 := hinj (hmem z).2.2 (hmem z').2.2 h
    simp only [φ, add_right_inj, smul_right_inj hη.ne', squeezeSwap, Prod.mk.injEq] at h1
    exact Prod.ext (squeezePlane.injOn (by simp [squeezePlane]) (by simp [squeezePlane]) h1.2)
      (squeezePlane.injOn (by simp [squeezePlane]) (by simp [squeezePlane]) h1.1)
  · have hs : D.toFun i (φ z) ∈ D.support := by
      rw [show D.toFun i (φ z) = D.toFun j (y, 0) from hz]
      exact mem_iUnion.2 ⟨j, y, hy, rfl⟩
    have h0 := ((hmem z).1.toFun_mem_support_iff (hw _ (hφd z)).2.1).1 hs
    have he : D.toFun j (y, 0) = D.toFun i ((φ z).1, 0) := by
      rw [← show D.toFun i (φ z) = D.toFun j (y, 0) from hz, ← h0]
    obtain ⟨rfl, rfl⟩ := (hmem z).1.eq_of_toFun_eq hy he
    exact (hmem z).1
  · simp [φ, squeezeSwap, squeezePlane_eq_zero.2 rfl]
  · rw [Function.comp_apply, ← (φ z).eta,
      (hmem z).1.toFun_mem_support_iff (hw _ (hφd z)).2.1]
    simp [φ, squeezeSwap, hη.ne', squeezePlane_eq_zero]
  -- the circles at `x` and at `p`
  set r : ℝ := η * (Real.sqrt 2)⁻¹
  have hr : 0 < r := by positivity
  have hrη : r < η := mul_lt_of_lt_one_right hη (inv_lt_one_of_one_lt₀ (by
    rw [Real.lt_sqrt zero_le_one]; norm_num))
  obtain ⟨γx, hγx, hrep⟩ := ha r hr (hrη.le.trans hηε)
  set P : unitInterval × Circle → ℂ × ℂ := fun sz =>
    (x + (sz.1 : ℝ) • (p - x), (r : ℂ) * (sz.2 : ℂ))
  have hP : ∀ sz, P sz ∈ ball (x, (0 : ℂ)) ρ ∧ ‖(P sz).2‖ < D.radius ∧ (P sz).2 ≠ 0 := fun sz => by
    have hn : ‖(r : ℂ) * (sz.2 : ℂ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]
    refine ⟨?_, by simp only [P, hn]; linarith, mul_ne_zero (by exact_mod_cast hr.ne')
      (Circle.coe_ne_zero _)⟩
    rw [mem_ball, Prod.dist_eq]
    simp only [P, dist_eq_norm, add_sub_cancel_left, sub_zero, hn, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg sz.1.2.1]
    rw [← dist_eq_norm]
    refine max_lt ((mul_le_of_le_one_left dist_nonneg sz.1.2.2).trans_lt hpρ) ?_
    linarith [show η ≤ ρ / 2 from (min_le_left _ _).trans (min_le_left _ _)]
  have hPS : ∀ sz, D.toFun i (P sz) ∈ W \ D.support := fun sz =>
    ⟨(hball (hP sz).1).1.2, fun hs => (hP sz).2.2
      (((hball (hP sz).1).2.toFun_mem_support_iff (hP sz).2.1).1 hs)⟩
  let H : C(unitInterval × Circle, ↥(W \ D.support)) := ⟨fun sz => ⟨D.toFun i (P sz), hPS sz⟩,
    Continuous.subtype_mk ((D.contMDiffOn i).continuousOn.comp_continuous (by fun_prop) fun sz =>
      hdom (hball (hP sz).1).2.1 (hP sz).2.1) _⟩
  let γ : C(Circle, ↥(W \ D.support)) := H.comp ⟨fun z => (1, z), by fun_prop⟩
  refine ⟨γ, fun z => ?_, hrep.of_homotopic ⟨⟨H, fun z => Subtype.ext ?_, fun z => rfl⟩⟩⟩
  · show D.toFun i (P (1, z)) = D.toFun i (φ ((z : ℂ), 0))
    congr 1
    simp [P, φ, r, squeezeSwap, squeezePlane_eq_zero.2 rfl, squeezePlane_circle, mul_assoc]
  · show D.toFun i (P (0, z)) = γx z
    rw [hγx]
    simp [P]

end DiscEmbedding.PlumbedDiscs
