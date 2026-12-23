/-
Dips of the suture function at points of the rim of a sheet.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.SaddlePattern.SheetEntry
import Canon.KnotFloer.Proofs.Fibred.SheetEntryGerm
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Half discs at the rim and dips of the sign

Next to a point of the rim the sheet is a half disc in coordinates `(h, Im φ, u)`.  A dip there
changes a function that has the sign `a` at the point into one that crosses the rim at `u = ± r`,
with the sign `-a` between.  Its small germ in the half disc is then a connected part inside.  So
the open sheet is connected in each component of the sheet.

## Main definitions

* `FarFloer.FibredDetection.IsDip`

## Main results

* `FarFloer.FibredDetection.exists_isDip`
* `FarFloer.FibredDetection.joinedIn_openSheet`
-/

noncomputable section

open Set Metric Filter Topology Function Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {q : N}

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A change `d` of `s` inside `O`, where `s` has the sign `a`, after which the zeros cross the rim
there, at least one on the component of `q`, and, if `a = 1`, the small germs meet the open sheet
in connected parts of a closed subset. -/
structure IsDip (P : Piece N) (φ : N → ℂ) (s : N → ℝ) (q : N) (a : ℝ) (O : Set N)
    (d : N → ℝ) : Prop where
  /-- The change is in an open set. -/
  isOpen : IsOpen O
  /-- The point is in it. -/
  mem : q ∈ O
  /-- The change is smooth. -/
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d
  /-- It vanishes next to the outside. -/
  eventually_eq_zero : ∀ᶠ x in 𝓝ˢ Oᶜ, d x = 0
  /-- The function has the sign of `a` in the set, with room. -/
  exists_room : ∃ c > (0 : ℝ), ∀ x ∈ O, c ≤ a * s x
  /-- The new zeros cross the rim. -/
  crossing : ∀ x ∈ P.rim φ ∩ O, s x + d x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (P.height y, s y + d y, (φ y).im)) x)
  /-- One is in the set. -/
  exists_zero : ∃ x ∈ P.rim φ ∩ O, s x + d x = 0
  /-- The sheet meets the set in a connected part. -/
  isPreconnected : IsPreconnected (P.sheet φ ∩ O)
  /-- So does the open sheet, in a simply connected one. -/
  simplyConnected : SimplyConnectedSpace ↥(openSheet P φ ∩ O)
  /-- The small germs in the set are connected and stay away from its frontier. -/
  germ : a = 1 → ∃ e > (0 : ℝ), ∃ K ⊆ O, IsClosed K ∧ ∀ η ∈ Ioc 0 e,
    openSheet P φ ∩ sideGerm P.height (fun x => s x + d x) η ∩ O ⊆ K ∧
      IsPathConnected (openSheet P φ ∩ sideGerm P.height (fun x => s x + d x) η ∩ O)

variable [IsManifold (𝓡 3) ∞ N]

/-- Next to a point of the rim the sheet is a half disc in a chart. -/
private theorem exists_halfDisc (hφ : P.IsSheet φ) (hq : q ∈ P.rim φ) {U : Set N} (hU : U ∈ 𝓝 q) :
    ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, ∃ R > (0 : ℝ), q ∈ e.source ∧ e q = 0 ∧
      closedBall (0 : E3) R ⊆ e.target ∧ (∀ v ∈ closedBall (0 : E3) R, e.symm v ∈ U) ∧
      (∀ y ∈ e.source, e y 0 = P.height y ∧ e y 1 = (φ y).im) ∧
      ∀ v ∈ closedBall (0 : E3) R, (e.symm v ∈ P.sheet φ ↔ 0 ≤ v 0 ∧ v 1 = 0) ∧
        (e.symm v ∈ openSheet P φ ↔ 0 < v 0 ∧ v 1 = 0) := by
  obtain ⟨e, he, hqe, hsub, he2, hev⟩ := exists_chart_two_functions
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous))
    (show q ∈ {y | 0 < (φ y).re} by simp [hq.2]) P.isCompactSide.contMDiff.contMDiffOn
    hφ.contMDiff_im.contMDiffOn (hφ.transverse q hq.1 hq.2)
  have he0 : e q = 0 := by
    obtain ⟨h1, h2⟩ := hev q hqe
    ext i
    fin_cases i
    · simpa [hq.1] using h1
    · simpa [hq.2] using h2
    · simpa using he2
  have hsymm : e.symm 0 = q := by rw [← he0, e.left_inv hqe]
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
    (e.open_target.mem_nhds (he0 ▸ e.map_source hqe))
    ((e.continuousAt_symm (he0 ▸ e.map_source hqe)).preimage_mem_nhds (hsymm.symm ▸ hU)))
  refine ⟨e, he, R, hR, hqe, he0, fun v hv => (hball hv).1, fun v hv => (hball hv).2, hev,
    fun v hv => ?_⟩
  obtain ⟨h1, h2⟩ := hev _ (e.map_target (hball hv).1)
  rw [e.right_inv (hball hv).1] at h1 h2
  have hre := hsub (e.map_target (hball hv).1)
  constructor
  · refine ⟨fun h => ⟨h1 ▸ h.1, by rw [h2, h.2]; rfl⟩, fun h => ⟨h1 ▸ h.1, ?_⟩⟩
    exact hφ.eq_one_of_im_eq_zero (h1 ▸ h.1) (h2 ▸ h.2) (le_of_lt hre)
  · refine ⟨fun h => ⟨h1 ▸ h.1, by rw [h2, h.2]; rfl⟩, fun h => ⟨h1 ▸ h.1, ?_⟩⟩
    exact hφ.eq_one_of_im_eq_zero (h1 ▸ h.1.le) (h2 ▸ h.2) (le_of_lt hre)

omit [IsManifold (𝓡 3) ∞ N] in
/-- The open sheet is simply connected, and the sheet connected, in a half disc. -/
private theorem halfDisc_connected {e : OpenPartialHomeomorph N E3} {R : ℝ} (hR : 0 < R)
    (hball : closedBall (0 : E3) R ⊆ e.target)
    (hmem : ∀ v ∈ closedBall (0 : E3) R, (e.symm v ∈ P.sheet φ ↔ 0 ≤ v 0 ∧ v 1 = 0) ∧
      (e.symm v ∈ openSheet P φ ↔ 0 < v 0 ∧ v 1 = 0)) :
    IsPreconnected (P.sheet φ ∩ e.symm '' ball 0 R) ∧
      SimplyConnectedSpace ↥(openSheet P φ ∩ e.symm '' ball 0 R) := by
  have hlin : ∀ i : Fin 3, IsLinearMap ℝ fun v : E3 => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear
  have hsub : ball (0 : E3) R ⊆ e.target := ball_subset_closedBall.trans hball
  have h1 : P.sheet φ ∩ e.symm '' ball 0 R =
      e.symm '' (ball 0 R ∩ ({v | 0 ≤ v 0} ∩ {v | v 1 = 0})) := by
    ext x
    constructor
    · rintro ⟨hx, v, hv, rfl⟩
      exact ⟨v, ⟨hv, (hmem v (ball_subset_closedBall hv)).1.1 hx⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hc⟩, rfl⟩
      exact ⟨(hmem v (ball_subset_closedBall hv)).1.2 hc, v, hv, rfl⟩
  have h2 : e.symm '' (ball 0 R ∩ ({v | 0 < v 0} ∩ {v | v 1 = 0})) =
      openSheet P φ ∩ e.symm '' ball 0 R := by
    ext x
    constructor
    · rintro ⟨v, ⟨hv, hc⟩, rfl⟩
      exact ⟨(hmem v (ball_subset_closedBall hv)).2.2 hc, v, hv, rfl⟩
    · rintro ⟨hx, v, hv, rfl⟩
      exact ⟨v, ⟨hv, (hmem v (ball_subset_closedBall hv)).2.1 hx⟩, rfl⟩
  refine ⟨h1 ▸ ((convex_ball _ _).inter ((convex_halfSpace_ge (hlin 0) 0).inter
    (convex_hyperplane (hlin 1) 0))).isPreconnected.image _
      (e.continuousOn_symm.mono (inter_subset_left.trans hsub)), ?_⟩
  have := ((convex_ball (0 : E3) R).inter ((convex_halfSpace_gt (hlin 0) 0).inter
    (convex_hyperplane (hlin 1) 0))).contractibleSpace
      ⟨EuclideanSpace.single 0 (R / 2), by simp [abs_of_pos, hR], by simp [hR], by simp⟩
  have := (e.symm.homeomorphOfImageSubsetSource
    (inter_subset_left.trans hsub) h2).symm.contractibleSpace
  infer_instance

variable [T2Space N] [CompactSpace N] {s : N → ℝ} {a : ℝ}

/-- **A dip** of a function at a point of the rim where it has the sign `a`. -/
theorem exists_isDip (hφ : P.IsSheet φ) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s) (ha : |a| = 1)
    (hq : q ∈ P.rim φ) (hqs : 0 < a * s q) {U : Set N} (hU : U ∈ 𝓝 q) :
    ∃ (O : Set N) (d : N → ℝ), O ⊆ U ∧ IsDip P φ s q a O d := by
  set c := a * s q / 2 with hc
  have hc0 : 0 < c := half_pos hqs
  obtain ⟨e, he, R, hR, hqe, he0, hball, hin, hev, hmem⟩ := exists_halfDisc hφ hq
    (inter_mem hU ((isOpen_lt continuous_const (continuous_const.mul hs.continuous)).mem_nhds
      (show c < a * s q by linarith [hc ▸ (le_refl c)])))
  set O := e.symm '' ball 0 R
  have hsub : ball (0 : E3) R ⊆ e.target := ball_subset_closedBall.trans hball
  have hO : IsOpen O := e.isOpen_image_symm_of_subset_target isOpen_ball hsub
  have hOsrc : O ⊆ e.source := image_subset_iff.2 fun v hv => e.map_target (hsub hv)
  have hOball : ∀ x ∈ O, e x ∈ ball (0 : E3) R ∧ e.symm (e x) = x := by
    rintro _ ⟨v, hv, rfl⟩
    rw [e.right_inv (hsub hv)]
    exact ⟨hv, rfl⟩
  set K := e.symm '' closedBall 0 (R / 2)
  have hKball : closedBall (0 : E3) (R / 2) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (e.continuousOn_symm.mono (hKball.trans hsub))).isClosed
  have hKO : K ⊆ O := image_mono hKball
  obtain ⟨β, hβ0, hβ1, hβI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hO.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKO)
  set r := R / 4 with hr
  let g : N → ℝ := fun y => a * (e y 2 ^ 2 - r ^ 2) - s y
  let d : N → ℝ := fun y => β y * g y
  have hd0 : ∀ᶠ x in 𝓝ˢ Oᶜ, d x = 0 := hβ0.mono fun x hx => by simp [d, hx]
  have hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ g e.source :=
    (contMDiffOn_const.mul ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff
      |>.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas he)).pow 2).sub
        contMDiffOn_const)).sub hs.contMDiffOn
  have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d := fun x => by
    by_cases hx : x ∈ O
    · exact β.contMDiff.contMDiffAt.mul (hg.contMDiffAt (e.open_source.mem_nhds (hOsrc hx)))
    · exact contMDiffAt_const.congr_of_eventuallyEq (eventually_nhdsSet_iff_forall.1 hd0 x hx)
  have hroom : ∀ x ∈ O, c ≤ a * s x := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hin v (ball_subset_closedBall hv)).2.le
  have haa : a * a = 1 := by rw [← abs_mul_abs_self, ha, one_mul]
  have hval : ∀ x ∈ O, a * (s x + d x) = (1 - β x) * (a * s x) + β x * (e x 2 ^ 2 - r ^ 2) :=
    fun x _ => by
      simp only [d, g]
      linear_combination (β x * (e x 2 ^ 2 - r ^ 2)) * haa
  have hin' : ∀ x ∈ O, ‖e x‖ ≤ R / 2 → x ∈ K := fun x hx h =>
    ⟨e x, mem_closedBall_zero_iff.2 h, (hOball x hx).2⟩
  have hone : ∀ x ∈ K, β x = 1 := fun x hx => hβ1.self_of_nhdsSet x hx
  -- outside the small disc the new function has the sign of `a` next to the rim
  have hout : ∀ x ∈ P.sheet φ ∩ O, P.height x ≤ R / 8 → R / 2 < ‖e x‖ →
      min c (R ^ 2 / 8) ≤ a * (s x + d x) := by
    rintro x ⟨hx, hxO⟩ hh hn
    obtain ⟨e0, e1⟩ := hev x (hOsrc hxO)
    rw [hx.2, Complex.one_im] at e1
    have hsq : ‖e x‖ ^ 2 = e x 0 ^ 2 + e x 1 ^ 2 + e x 2 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h2 : R ^ 2 / 8 ≤ e x 2 ^ 2 - r ^ 2 := by
      rw [e0, e1] at hsq
      nlinarith [hx.1, norm_nonneg (e x)]
    rw [hval x hxO]
    obtain ⟨b0, b1⟩ := hβI x
    nlinarith [min_le_left c (R ^ 2 / 8), min_le_right c (R ^ 2 / 8), hroom x hxO]
  have hpt : ∀ t : ℝ, |t| < R → EuclideanSpace.single (2 : Fin 3) t ∈ ball (0 : E3) R :=
    fun t ht => by simpa using ht
  refine ⟨O, d, fun x hx => by
    obtain ⟨v, hv, rfl⟩ := hx
    exact (hin v (ball_subset_closedBall hv)).1, hO, ⟨0, mem_ball_self hR, by
      rw [← he0, e.left_inv hqe]⟩, hd, hd0, ⟨c, hc0, hroom⟩, ?_, ?_,
    (halfDisc_connected hR hball hmem).1, (halfDisc_connected hR hball hmem).2, ?_⟩
  · rintro x ⟨hx, hxO⟩ hx0
    have hxK : ‖e x‖ ≤ R / 2 := by
      by_contra! hn
      have := hout x ⟨⟨hx.1.ge, hx.2⟩, hxO⟩ (by rw [hx.1]; linarith) hn
      rw [hx0, mul_zero] at this
      linarith [lt_min hc0 (show 0 < R ^ 2 / 8 by positivity)]
    have hxs := hOsrc hxO
    have hev1 : (fun y => (P.height y, s y + d y, (φ y).im)) =ᶠ[𝓝 x]
        (fun v : E3 => (v 0, a * (v 2 ^ 2 - r ^ 2), v 1)) ∘ e := by
      filter_upwards [e.open_source.mem_nhds hxs,
        eventually_nhdsSet_iff_forall.1 hβ1 x (hin' x hxO hxK)] with y hy hy1
      obtain ⟨h1, h2⟩ := hev y hy
      simp [d, g, hy1, h1, h2]
    have hne : e x 2 ≠ 0 := fun h => by
      have h1 := hval x hxO
      rw [hx0, hone x (hin' x hxO hxK), h] at h1
      nlinarith
    let p : Fin 3 → E3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
    have hder : HasFDerivAt (fun v : E3 => (v 0, a * (v 2 ^ 2 - r ^ 2), v 1))
        ((p 0).prod (((2 * a * e x 2) • p 2).prod (p 1))) (e x) := by
      refine (p 0).hasFDerivAt.prodMk (HasFDerivAt.prodMk ?_ (p 1).hasFDerivAt)
      have h := (((p 2).hasFDerivAt (x := e x)).pow 2).sub_const (r ^ 2) |>.const_mul a
      refine h.congr_fderiv ?_
      ext v
      simp [p]
      ring
    have heM : e.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨(contMDiffOn_of_mem_maximalAtlas he).mdifferentiableOn (by simp),
        (contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)⟩
    rw [hev1.mfderiv_eq, mfderiv_comp x hder.differentiableAt.mdifferentiableAt
      (heM.mdifferentiableAt hxs)]
    rw [mfderiv_eq_fderiv, hder.fderiv]
    refine Surjective.comp (g := ⇑((p 0).prod (((2 * a * e x 2) • p 2).prod (p 1)))) ?_
      (heM.mfderiv_surjective hxs)
    rintro ⟨u, v, w⟩
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm ![u, w, v / (2 * a * e x 2)], ?_⟩
    simp [p, mul_div_cancel₀ v (mul_ne_zero (mul_ne_zero two_ne_zero ha0) hne)]
  · have hv := hpt r (by rw [abs_of_pos] <;> linarith)
    have hx : e (e.symm (EuclideanSpace.single (2 : Fin 3) r)) = _ := e.right_inv (hsub hv)
    set x := e.symm (EuclideanSpace.single (2 : Fin 3) r)
    have hxO : x ∈ O := mem_image_of_mem _ hv
    obtain ⟨hsheet, -⟩ := hmem _ (ball_subset_closedBall hv)
    refine ⟨x, ⟨⟨?_, (hsheet.2 (by simp)).2⟩, hxO⟩, ?_⟩
    · rw [← (hev x (hOsrc hxO)).1, hx]
      simp
    · have h1 := hval x hxO
      rw [hone x (hin' x hxO (by rw [hx]; simp [abs_of_pos, hr, hR]; linarith)), hx] at h1
      have : a * (s x + d x) = 0 := by rw [h1]; simp
      exact (mul_eq_zero.1 this).resolve_left fun h => by simp [h] at ha
  · intro ha1
    subst ha1
    set t := min (R / 8) (min c (R ^ 2 / 8)) / 2
    have ht : 0 < t := by positivity
    refine ⟨min t (R ^ 2 / 64), lt_min ht (by positivity), K, hKO, hK, fun η hη => ?_⟩
    have htle : t ≤ R / 8 ∧ t < c ∧ t < R ^ 2 / 8 := by
      have := min_le_left (R / 8) (min c (R ^ 2 / 8))
      have := min_le_right (R / 8) (min c (R ^ 2 / 8))
      have := min_le_left c (R ^ 2 / 8)
      have := min_le_right c (R ^ 2 / 8)
      refine ⟨?_, ?_, ?_⟩ <;> simp only [t] <;>
        linarith [lt_min hc0 (show 0 < R ^ 2 / 8 by positivity)]
    have hηt : η ≤ t ∧ η ≤ R ^ 2 / 64 :=
      ⟨hη.2.trans (min_le_left _ _), hη.2.trans (min_le_right _ _)⟩
    have hsubK : openSheet P φ ∩ sideGerm P.height (fun x => s x + d x) η ∩ O ⊆ K := by
      rintro x ⟨⟨⟨hx0, hx1⟩, -, hxh, hxs⟩, hxO⟩
      refine hin' x hxO (not_lt.1 fun hn => ?_)
      have := hout x ⟨⟨hx0.le, hx1⟩, hxO⟩ (by linarith [hηt.1, htle.1]) hn
      rw [one_mul] at this
      linarith [lt_min htle.2.1 htle.2.2, hηt.1]
    refine ⟨hsubK, ?_⟩
    set D : Set E3 := {v | 0 < v 0} ∩ {v | v 0 < η} ∩ {v | v 1 = 0} ∩
      {v | |v 2| < √(r ^ 2 + η)}
    have hDball : D ⊆ closedBall 0 (R / 2) := by
      rintro v ⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩
      rw [mem_closedBall_zero_iff]
      have hsq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      have h2' : v 2 ^ 2 < r ^ 2 + η := by
        rw [← sq_abs]
        exact (Real.lt_sqrt (abs_nonneg _)).1 h2
      rw [show v 1 = 0 from h1] at hsq
      have h0R : v 0 ≤ R / 8 := by linarith [hηt.1, htle.1, show v 0 < η from h0']
      nlinarith [norm_nonneg v, show (0 : ℝ) < v 0 from h0]
    have heq : openSheet P φ ∩ sideGerm P.height (fun x => s x + d x) η ∩ O = e.symm '' D := by
      ext x
      constructor
      · rintro hx
        obtain ⟨v, hv, rfl⟩ := hsubK hx
        have hvt := hsub (hKball hv)
        obtain ⟨⟨hxS, -, hxh, hxs⟩, hxO⟩ := hx
        obtain ⟨e0, e1⟩ := hev _ (e.map_target hvt)
        have h1 := hval _ hxO
        rw [hone _ (mem_image_of_mem _ hv), e.right_inv hvt] at h1
        rw [e.right_inv hvt] at e0 e1
        refine ⟨v, ⟨⟨⟨show 0 < v 0 from e0.trans_gt hxS.1, show v 0 < η from e0.trans_lt hxh⟩,
          ((hmem v (ball_subset_closedBall (hKball hv))).2.1 hxS).2⟩, ?_⟩, rfl⟩
        show |v 2| < √(r ^ 2 + η)
        rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
        linarith
      · rintro ⟨v, hv, rfl⟩
        have hvK := hDball hv
        have hvt := hsub (hKball hvK)
        have hxO : e.symm v ∈ O := mem_image_of_mem _ (hKball hvK)
        obtain ⟨⟨⟨h0, h0'⟩, h1⟩, h2⟩ := hv
        have hS := (hmem v (ball_subset_closedBall (hKball hvK))).2.2 ⟨h0, h1⟩
        obtain ⟨e0, -⟩ := hev _ (e.map_target hvt)
        rw [e.right_inv hvt] at e0
        have h := hval _ hxO
        rw [hone _ (mem_image_of_mem _ hvK), e.right_inv hvt] at h
        refine ⟨⟨hS, hS.1, e0 ▸ h0', ?_⟩, hxO⟩
        have h2' : v 2 ^ 2 < r ^ 2 + η := by
          rw [← sq_abs]
          exact (Real.lt_sqrt (abs_nonneg _)).1 h2
        linarith
    rw [heq]
    have hlin : ∀ i : Fin 3, IsLinearMap ℝ fun v : E3 => v i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).isLinear
    have habs : {v : E3 | |v 2| < √(r ^ 2 + η)} =
        {v : E3 | -√(r ^ 2 + η) < v 2} ∩ {v : E3 | v 2 < √(r ^ 2 + η)} :=
      Set.ext fun v => by simp [abs_lt]
    have hconv : Convex ℝ D := by
      simp only [D, habs]
      exact (((convex_halfSpace_gt (hlin 0) 0).inter (convex_halfSpace_lt (hlin 0) η)).inter
        (convex_hyperplane (hlin 1) 0)).inter
          ((convex_halfSpace_gt (hlin 2) _).inter (convex_halfSpace_lt (hlin 2) _))
    refine (hconv.isPathConnected ⟨EuclideanSpace.single 0 (η / 2), ?_⟩).image'
      (e.continuousOn_symm.mono (hDball.trans (hKball.trans hsub)))
    simp [D, hη.1, Real.sqrt_pos.2 (show 0 < r ^ 2 + η by nlinarith [hη.1])]

/-- The open sheet is connected in each component of the sheet. -/
theorem joinedIn_openSheet (hφ : P.IsSheet φ) {x y : N} (hx : x ∈ openSheet P φ)
    (hy : y ∈ openSheet P φ) (hxy : y ∈ connectedComponentIn (P.sheet φ) x) :
    JoinedIn (openSheet P φ) x y := by
  have := hφ.isTopologicalManifoldWithBoundary_sheet.1.locallyPathConnectedSpace
  set V : Set (P.sheet φ) := {z | JoinedIn (openSheet P φ) x z}
  set I₀ : Set (P.sheet φ) := Subtype.val ⁻¹' openSheet P φ
  have hI₀ : IsOpen I₀ := by
    have : I₀ = Subtype.val ⁻¹' {z | 0 < P.height z} :=
      Set.ext fun z => ⟨fun h => h.1, fun h => ⟨h, z.2.2⟩⟩
    rw [this]
    exact (isOpen_lt continuous_const P.continuous_height).preimage continuous_subtype_val
  -- around each point the open sheet has a path connected part
  have hloc : ∀ z : P.sheet φ, ∃ W, IsOpen W ∧ z ∈ W ∧
      ∀ u ∈ W ∩ I₀, ∀ v ∈ W ∩ I₀, JoinedIn (openSheet P φ) (u : N) v := by
    intro z
    rcases z.2.1.eq_or_lt with h0 | hpos
    · obtain ⟨e, -, R, hR, hze, he0, hball, -, -, hmem⟩ :=
        exists_halfDisc hφ (q := (z : N)) ⟨h0.symm, z.2.2⟩ (U := univ) univ_mem
      have hsub : ball (0 : E3) R ⊆ e.target := ball_subset_closedBall.trans hball
      have := (halfDisc_connected hR hball hmem).2
      have hp : PathConnectedSpace ↥(openSheet P φ ∩ e.symm '' ball 0 R) := inferInstance
      rw [← isPathConnected_iff_pathConnectedSpace] at hp
      refine ⟨Subtype.val ⁻¹' (e.symm '' ball 0 R),
        (e.isOpen_image_symm_of_subset_target isOpen_ball hsub).preimage continuous_subtype_val,
        ⟨0, mem_ball_self hR, by rw [← he0, e.left_inv hze]⟩, fun u hu v hv => ?_⟩
      exact (hp.joinedIn (u : N) ⟨hu.2, hu.1⟩ v ⟨hv.2, hv.1⟩).mono inter_subset_left
    · obtain ⟨W, ⟨hW, hWc⟩, hWI⟩ := (path_connected_basis z).mem_iff.1
        (hI₀.mem_nhds (show z ∈ I₀ from ⟨hpos, z.2.2⟩))
      refine ⟨interior W, isOpen_interior, mem_interior_iff_mem_nhds.2 hW, fun u hu v hv => ?_⟩
      exact ((hWc.joinedIn u (interior_subset hu.1) v (interior_subset hv.1)).map
        continuous_subtype_val).mono (image_subset_iff.2 hWI)
  set U₁ : Set (P.sheet φ) := interior {u | u ∈ I₀ → u ∈ V}
  set U₂ : Set (P.sheet φ) := interior {u | u ∈ I₀ → u ∉ V}
  have hcover : univ ⊆ U₁ ∪ U₂ := fun z _ => by
    obtain ⟨W, hW, hzW, hWj⟩ := hloc z
    by_cases h : ∃ u ∈ W ∩ I₀, u ∈ V
    · obtain ⟨u, hu, huV⟩ := h
      exact Or.inl (mem_interior.2 ⟨W, fun v hv hvI => huV.trans (hWj u hu v ⟨hv, hvI⟩), hW, hzW⟩)
    · push Not at h
      exact Or.inr (mem_interior.2 ⟨W, fun v hv hvI => h v ⟨hv, hvI⟩, hW, hzW⟩)
  have hdisj : ∀ z, z ∈ U₁ → z ∈ U₂ → False := fun z h1 h2 => by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1
      ((isOpen_interior.inter isOpen_interior : IsOpen (U₁ ∩ U₂)))
    have hzO : (z : N) ∈ O := hOe.ge ⟨h1, h2⟩
    obtain ⟨w, hwO, hw⟩ : ∃ w ∈ O, w ∈ openSheet P φ := by
      rcases z.2.1.eq_or_lt with h0 | hpos
      · exact mem_closure_iff.1 (SheetFlow.mem_closure_openSheet hφ ⟨h0.symm, z.2.2⟩) O hO hzO
      · exact ⟨z, hzO, hpos, z.2.2⟩
    have hwU : (⟨w, hw.1.le, hw.2⟩ : P.sheet φ) ∈ U₁ ∩ U₂ := hOe.le hwO
    exact interior_subset hwU.2 hw (interior_subset hwU.1 hw)
  let x' : P.sheet φ := ⟨x, hx.1.le, hx.2⟩
  let y' : P.sheet φ := ⟨y, hy.1.le, hy.2⟩
  have hcc : y' ∈ connectedComponent x' := by
    rw [connectedComponentIn_eq_image (show x ∈ P.sheet φ from x'.2)] at hxy
    obtain ⟨w, hw, hwe⟩ := hxy
    exact (Subtype.ext hwe : w = y') ▸ hw
  have hx1 : x' ∈ U₁ := by
    obtain ⟨W, hW, hxW, hWj⟩ := hloc x'
    exact mem_interior.2 ⟨W, fun v hv hvI => hWj x' ⟨hxW, hx⟩ v ⟨hv, hvI⟩, hW, hxW⟩
  rcases hcover (mem_univ y') with hy1 | hy2
  · exact interior_subset hy1 hy
  · obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_connectedComponent U₁ U₂ isOpen_interior
      isOpen_interior ((subset_univ _).trans hcover) ⟨x', mem_connectedComponent, hx1⟩
      ⟨y', hcc, hy2⟩
    exact (hdisj z hz1 hz2).elim

end FarFloer.FibredDetection

end
