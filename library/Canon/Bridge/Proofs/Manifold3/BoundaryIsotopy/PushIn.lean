/-
Pushing a 3-manifold into its interior without changing the sign of a function.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.BottomInverse
import Canon.Lemmas.Manifold.CollarFunction
import Canon.Lemmas.Manifold.CollarTwist
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.NormalisedField
import Canon.Lemmas.FurtherNotions.EmbeddedCut.FlowLines

/-!
# Pushing a manifold into its interior

A compact 3-manifold with boundary is pushed into its interior along the lines of a collar. If a
function is regular along the boundary where it vanishes, the collar can be chosen so that the push
keeps its sign.

## Main results

* `Manifold3.exists_collar_sign`: the collar.
* `Manifold3.exists_pushIn`: the push.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

/-- A number that is close to another one has the same sign. -/
theorem sign_eq_of_abs_sub_lt {a b : ℝ} (h : |a - b| < |b|) :
    SignType.sign a = SignType.sign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [abs_of_neg hb] at h
    rw [sign_neg hb, sign_neg (by linarith [(abs_lt.1 h).2])]
  · simp at h
    exact absurd h (abs_nonneg a).not_gt
  · rw [abs_of_pos hb] at h
    rw [sign_pos hb, sign_pos (by linarith [(abs_lt.1 h).1])]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- The boundary of a 3-manifold is a surface, with the restricted charts. -/
local instance chartedSpaceBoundary :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  BoundaryChart.boundaryChartedSpace 3 M

/-- A function that is regular along the boundary where it vanishes has the same sign along the
lines of a collar. -/
theorem exists_collar_sign [T2Space M] [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ q, f q = 0 → ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v) :
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ Injective c ∧
      (∀ y, c (halfLineMk 0, y) = y) ∧
      ∀ q, SignType.sign (f (c q)) = SignType.sign (f q.2) := by
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := BoundaryChart.isManifold_boundary 3 M
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c₀, hc₀, hi₀, h0⟩ : ∃ c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ IsOpenEmbedding c ∧
        ∀ y, c (halfLineMk 0, y) = y :=
    (exists_collar_boundary_halfSpace (m := 2)).imp fun _ hc => ⟨hc.1, hc.2.1, hc.2.2.1⟩
  -- a flow that raises the function on the boundary near its zeros
  let h : (𝓡∂ 3).boundary M → ℝ := fun y => f y
  have hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := hf.comp (BoundaryChart.contMDiff_subtypeVal _ hcs)
  have hval (y : (𝓡∂ 3).boundary M) : HasMFDerivAt (𝓡 2) (𝓡∂ 3)
      (Subtype.val : (𝓡∂ 3).boundary M → M) y (BoundaryChartChange.insertZeroL 3) :=
    BoundaryChart.hasMFDerivAt_subtypeVal _ hcs y
  have hh' : ∀ y, h y = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y ≠ 0 := fun y hy hd => by
    obtain ⟨v, hv, hpos⟩ := hreg y hy
    have h1 := (hf.mdifferentiableAt (x := (y : M)) (by simp)).hasMFDerivAt.comp y (hval y)
    have h2 : BoundaryStatement.insertZero 3 (BoundaryStatement.dropZero 3 v) = v :=
      BoundaryChartChange.insertZero_dropZero_of_apply_zero (hv y.2)
    refine hpos.ne' ?_
    rw [← h2]
    exact DFunLike.congr_fun (h1.mfderiv.symm.trans hd) (BoundaryStatement.dropZero 3 v)
  obtain ⟨δ, φ, hδ, -, hφ, hφ0, -, hφh⟩ := FurtherNotions.EmbeddedCut.exists_flow_across_level hh
    one_pos (fun _ _ => BoundarylessManifold.isInteriorPoint) hh'
  -- the points of the boundary are moved until the function has the value in the collar
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, 3 * δ / 4, half_pos hδ, by linarith⟩
  let τ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → ℝ :=
    fun q => χ (h q.2) * (f (c₀ q) - h q.2)
  have hτ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ τ :=
    (χ.contDiff.contMDiff.comp (hh.comp contMDiff_snd)).mul
      ((hf.comp hc₀.contMDiff).sub (hh.comp contMDiff_snd))
  let Θ : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M :=
    fun q => (q.1, φ (τ q) q.2)
  have hΘ : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ Θ :=
    contMDiff_fst.prodMk (hφ.comp (hτ.prodMk contMDiff_snd))
  have hΘ0 (y) : Θ (halfLineMk 0, y) = (halfLineMk 0, y) := by
    simp [Θ, τ, h0, h, hφ0]
  let U := {q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M | |f (c₀ q) - h q.2| < δ / 4}
  have hU : IsOpen U := isOpen_lt ((hf.continuous.comp hi₀.continuous).sub
    (hh.continuous.comp continuous_snd)).abs continuous_const
  have hsign : ∀ q ∈ U, SignType.sign (h (Θ q).2) = SignType.sign (f (c₀ q)) := fun q hq => by
    have hq' : |f (c₀ q) - h q.2| < δ / 4 := hq
    have hτq : |τ q| ≤ |f (c₀ q) - h q.2| := by
      rw [abs_mul, abs_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one
    have hq₁ := abs_lt.1 hq'
    have hτ₁ := abs_lt.1 (hτq.trans_lt hq')
    rcases le_or_gt (3 * δ / 4) |h q.2| with h1 | h1
    · have h2 : τ q = 0 := by simp [τ, χ.zero_of_le_dist (x := h q.2) (by simpa using h1)]
      show SignType.sign (h (φ (τ q) q.2)) = _
      rw [h2, hφ0, sign_eq_of_abs_sub_lt (hq'.trans_le (by linarith))]
    have h3 := abs_lt.1 h1
    have h2 : h (φ (τ q) q.2) = h q.2 + τ q := hφh _ _ (by rw [sub_zero]; linarith)
      (by rw [sub_zero, abs_le]; constructor <;> linarith)
    show SignType.sign (h (φ (τ q) q.2)) = _
    rcases le_or_gt |h q.2| (δ / 2) with h4 | h4
    · rw [h2, show τ q = f (c₀ q) - h q.2 by
        simp [τ, χ.one_of_mem_closedBall (x := h q.2) (by simpa using h4)], add_sub_cancel]
    · rw [h2, sign_eq_of_abs_sub_lt (a := f (c₀ q)) (hq'.trans (by linarith)),
        sign_eq_of_abs_sub_lt (b := h q.2) (by rw [add_sub_cancel_left]; linarith)]
  have hloc (y) : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞ Θ
      (halfLineMk 0, y) := by
    have hD := (hΘ.mdifferentiableAt (by simp) (x := (halfLineMk 0, y))).hasMFDerivAt
    have hι : HasMFDerivAt (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
        (fun z : (𝓡∂ 3).boundary M => (halfLineMk 0, z)) y _ :=
      (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡∂ 1) (halfLineMk 0) y).prodMk
        (hasMFDerivAt_id (I := 𝓡 2) y)
    have h1 := hasMFDerivAt_unique ((hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) _).comp _ hD)
      (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) (halfLineMk 0, y))
    have h2 := hD.comp y hι
    rw [show Θ ∘ (fun z => (halfLineMk 0, z)) = fun z => (halfLineMk 0, z) from funext hΘ0] at h2
    have h3 := hasMFDerivAt_unique h2 hι
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) Θ (halfLineMk 0, y)
    have hDi : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
      have h4 : (D v).1 = v.1 := DFunLike.congr_fun h1 v
      have h5 : D (0, v.2) = (0, v.2) := DFunLike.congr_fun h3 v.2
      have h6 : v = (0, v.2) := Prod.ext (by rw [← h4, hv]; rfl) rfl
      rw [h6, ← h5, ← h6, hv]
    have hDb : Bijective D := ⟨hDi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hDi⟩
    refine isLocalDiffeomorphAt_of_comp_left hi₀.injective (hc₀ _)
      (isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary (m := 2)
        (c := c₀ ∘ Θ) (hc₀.contMDiff.comp hΘ) y ?_ (Eventually.of_forall fun y' => ?_))
    · rw [mfderiv_comp _ (hc₀.contMDiff.mdifferentiableAt (by simp))
        (hΘ.mdifferentiableAt (by simp))]
      exact ((hc₀ _).bijective_mfderiv (by simp)).comp hDb
    · rw [comp_apply, hΘ0, h0]
      exact y'.2
  obtain ⟨σ, κ, hσd, hσi, hσU, hσ0, hσ, -⟩ := exists_bottomInverse hΘ0 hloc hU fun y => by
    simp [U, h0, h, hδ]
  refine ⟨c₀ ∘ σ, fun q => (hσd q).comp _ _ (hc₀ _), hi₀.injective.comp hσi, fun y => ?_,
    fun q => ?_⟩
  · rw [comp_apply, hσ0, h0]
  · rw [comp_apply, ← hsign _ (hσU q), hσ]

/-- A map of the half line with positive speed gives an immersion of a product. -/
theorem injective_mfderiv_prodMap_halfLineMap {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (hd : ∀ t, 0 < deriv φ t) (q : EuclideanHalfSpace 1 × N) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (halfLineMap φ) (id : N → N)) q) := by
  have hP : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (halfLineMap φ) (id : N → N)) q :=
    ((contMDiff_halfLineMap hφ h0).prodMap contMDiff_id).mdifferentiableAt (by simp)
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) (Prod.map (halfLineMap φ) (id : N → N)) q
  refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
  have h1 := ((hasMFDerivAt_halfLineCoord (halfLineMap φ q.1)).comp q
    ((hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) _).comp q hP.hasMFDerivAt))
  have h2 := ((hφ.differentiable (by simp)) _).hasDerivAt.hasFDerivAt.hasMFDerivAt.comp q
    ((hasMFDerivAt_halfLineCoord q.1).comp q (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) q))
  have h3 : (D v).1 0 = v.1 0 * deriv φ (halfLineCoord q.1) :=
    DFunLike.congr_fun (hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq
      (Eventually.of_forall fun p => halfLineCoord_map (h0 _ (halfLineCoord_nonneg p.1))))) v
  have h4 : (D v).2 = v.2 := DFunLike.congr_fun (hasMFDerivAt_unique
    ((hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) (Prod.map (halfLineMap φ) (id : N → N) q)).comp q
      hP.hasMFDerivAt) (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) q)) v
  rw [hv] at h3 h4
  refine Prod.ext (PiLp.ext fun j => ?_) h4.symm
  rw [Subsingleton.elim j 0]
  exact (mul_eq_zero.1 h3.symm).resolve_right (hd _).ne'

/-- **Pushing a manifold into itself.**  A compact 3-manifold is pushed off its boundary by a smooth
embedding that keeps the sign of a function that is regular along the boundary where it vanishes. -/
theorem exists_pushIn [T2Space M] [CompactSpace M] {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hreg : ∀ q, f q = 0 → ∃ v : EuclideanSpace ℝ (Fin 3), (q ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
      (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q v) :
    ∃ (e : M → M) (τ : M → ℝ), ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ e ∧ Injective e ∧
      (∀ p, Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) e p)) ∧ (∀ p, (𝓡∂ 3).IsInteriorPoint (e p)) ∧
      (∀ p, SignType.sign (f (e p)) = SignType.sign (f p)) ∧
      ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ ∧ (∀ q, q ∈ range e ↔ 0 ≤ τ q) ∧
      (∀ p, τ (e p) = 0 ↔ p ∈ (𝓡∂ 3).boundary M) ∧
      ∀ p ∈ (𝓡∂ 3).boundary M, ∃ v : EuclideanSpace ℝ (Fin 3),
        (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (e p) v ∧
        (f p = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (e p) v = (0 : ℝ)) := by
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hci, hc0, hcf⟩ := exists_collar_sign hf hreg
  obtain ⟨Φ, hmono, hd, hΦ0, hΦ1, -, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine
    (a := 1) (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by norm_num)
  have hΦ : ContDiff ℝ ∞ Φ := Φ.contMDiff.contDiff
  have hΦz : Φ 0 = 1 := by rw [hΦ0 0 zero_le_one]; norm_num
  have hΦg : ∀ t, 0 ≤ t → 1 ≤ Φ t := fun t ht => hΦz ▸ hmono.monotone ht
  have hΦn : ∀ t, 0 ≤ t → 0 ≤ Φ t := fun t ht => zero_le_one.trans (hΦg t ht)
  have hΦR : ∀ t, 3 ≤ t → Φ t = t := fun t ht => by rw [hΦ1 t ht]; ring
  have he : ∀ q, collarTwist c Φ (c q) = c (halfLineMap Φ q.1, q.2) := collarTwist_apply hci Φ
  have heo : ∀ p ∉ range c, collarTwist c Φ p = p := fun p hp => collarTwist_of_notMem_range hp Φ
  have hcoord : ∀ t, halfLineCoord (halfLineMap Φ t) = Φ (halfLineCoord t) := fun t =>
    halfLineCoord_map (hΦn _ (halfLineCoord_nonneg t))
  have hbd : ∀ q, c q ∈ (𝓡∂ 3).boundary M ↔ halfLineCoord q.1 = 0 := fun q => by
    constructor
    · intro h
      have h1 : q = (halfLineMk 0, ⟨c q, h⟩) := hci (hc0 ⟨c q, h⟩).symm
      rw [h1]
      simp
    · intro h
      have h1 : q = (halfLineMk 0, q.2) := Prod.ext (by rw [← h, halfLineMk_coord]) rfl
      rw [h1, hc0]
      exact q.2.2
  -- the height, measured from the pushed boundary
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩
  have hb1 : ∀ t, 0 ≤ t → t ≤ 2 → b t = 1 := fun t h0 h2 => b.one_of_mem_closedBall (by
    rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg h0])
  have hb0 : ∀ t, 3 ≤ t → b t = 0 := fun t h => b.zero_of_le_dist (by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)])
  let β : ℝ → ℝ := fun t => (2 - t) * b t
  have hβ : ContDiff ℝ ∞ β := (contDiff_const.sub contDiff_id).mul b.contDiff
  have hβ2 : ∀ t, 0 ≤ t → t ≤ 2 → β t = 2 - t := fun t h0 h2 => by simp [β, hb1 t h0 h2]
  have hβ3 : ∀ t, 2 ≤ t → β t ≤ 0 := fun t h =>
    mul_nonpos_of_nonpos_of_nonneg (by linarith) b.nonneg
  let τ : M → ℝ := fun p => 1 - collarFun c β p
  have hτ : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ := contMDiff_const.sub
    (contMDiff_collarFun hc hci hβ (R := 3) fun t ht => by simp [β, hb0 t ht])
  have hτc : ∀ q, τ (c q) = 1 - β (halfLineCoord q.1) := fun q => by
    simp only [τ, collarFun_apply hci]
  have hτo : ∀ p ∉ range c, τ p = 1 := fun p hp => by
    simp only [τ, collarFun_of_notMem_range hp, sub_zero]
  have hes := contMDiff_collarTwist hc hci hΦ hΦn hΦR
  refine ⟨collarTwist c Φ, τ, hes,
    injective_collarTwist hci hΦn hmono.injective.injOn, fun p => ?_, fun p => ?_, fun p => ?_, hτ,
    fun q => ?_, fun p => ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      have h1 := (((hc _).bijective_mfderiv (by simp)).1.comp
        (injective_mfderiv_prodMap_halfLineMap hΦ hΦn hd q))
      have h2 : collarTwist c Φ ∘ c = c ∘ Prod.map (halfLineMap Φ) id := funext he
      refine Injective.of_comp_right (g := mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c q) ?_
        ((hc q).bijective_mfderiv (by simp)).2
      have h3 := mfderiv_comp q (hes.mdifferentiableAt (by simp))
        (hc.contMDiff.mdifferentiableAt (by simp))
      rw [h2, mfderiv_comp q (hc.contMDiff.mdifferentiableAt (by simp))
        (((contMDiff_halfLineMap hΦ hΦn).prodMap contMDiff_id).mdifferentiableAt (by simp))] at h3
      intro v w h
      exact h1 ((DFunLike.congr_fun h3 v).trans (h.trans (DFunLike.congr_fun h3 w).symm))
    · exact ((isLocalDiffeomorphAt_collarTwist_of_notMem hc.contMDiff.continuous hci hΦR
        fun ⟨q, _, h⟩ => hp ⟨q, h⟩).bijective_mfderiv (by simp)).1
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he]
      intro h
      have h1 := (hbd _).1 h
      rw [hcoord] at h1
      linarith [hΦg _ (halfLineCoord_nonneg q.1)]
    · rw [heo p hp]
      exact fun h => hp ⟨_, hc0 ⟨p, h⟩⟩
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he, hcf, hcf]
    · rw [heo p hp]
  · rw [range_collarTwist hci (hΦz ▸ zero_le_one) (fun t ht => hmono.monotone ht) fun s hs =>
      ⟨Φ.symm s, ?_, Φ.apply_symm_apply s⟩]
    · rw [hΦz]
      by_cases hq : q ∈ range c
      · obtain ⟨q, rfl⟩ := hq
        have h1 : c q ∈ c '' {q | halfLineCoord q.1 < 1} ↔ halfLineCoord q.1 < 1 :=
          hci.mem_set_image
        rw [mem_compl_iff, h1, not_lt, hτc]
        rcases le_total (halfLineCoord q.1) 2 with h | h
        · rw [hβ2 _ (halfLineCoord_nonneg _) h]
          constructor <;> intro <;> linarith
        · exact iff_of_true (by linarith) (by linarith [hβ3 _ h])
      · rw [hτo q hq]
        exact iff_of_true (fun ⟨q', _, h⟩ => hq ⟨q', h⟩) zero_le_one
    · by_contra h
      have h1 := hmono (not_le.1 h)
      rw [Φ.apply_symm_apply] at h1
      exact h1.not_ge hs
  · by_cases hp : p ∈ range c
    · obtain ⟨q, rfl⟩ := hp
      rw [he, hτc, hbd]
      dsimp only
      rw [hcoord]
      have h0 := halfLineCoord_nonneg q.1
      rcases h0.eq_or_lt with h | h
      · rw [← h, hΦz, hβ2 1 zero_le_one (by norm_num)]
        norm_num
      · refine iff_of_false (fun h' => ?_) h.ne'
        have h1 : 1 < Φ (halfLineCoord q.1) := hΦz ▸ hmono h
        rcases le_total (Φ (halfLineCoord q.1)) 2 with h2 | h2
        · rw [hβ2 _ (by linarith) h2] at h'
          linarith
        · linarith [hβ3 _ h2]
    · rw [heo p hp, hτo p hp]
      exact iff_of_false one_ne_zero fun h => hp ⟨_, hc0 ⟨p, h⟩⟩
  · have h1 : collarTwist c Φ p = c (halfLineMk 1, ⟨p, hp⟩) := by
      have h := he (halfLineMk 0, ⟨p, hp⟩)
      rwa [hc0, halfLineMap_mk _ le_rfl, hΦz] at h
    have hcd := hc.contMDiff.mdifferentiableAt (x := (halfLineMk 1, ⟨p, hp⟩)) (by simp)
    rw [h1]
    refine ⟨mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 1, ⟨p, hp⟩)
      ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 2))),
      ?_, fun h => ?_⟩
    · rw [mfderiv_apply_mfderiv_collar (κ := -1) (σ := 1) hcd (hτ.mdifferentiableAt (by simp)) ?_]
      · exact one_pos
      · have h2 : halfLineCoord (halfLineMk 1) < 2 := by
          rw [halfLineCoord_mk_of_nonneg zero_le_one]
          norm_num
        filter_upwards [(isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
          continuous_const).mem_nhds h2] with q hq
        rw [hτc, hβ2 _ (halfLineCoord_nonneg _) (le_of_lt hq)]
        ring
    · have h2 : ∀ t, f (c (t, ⟨p, hp⟩)) = 0 := fun t => by
        rw [← sign_eq_zero_iff, hcf, h, sign_zero]
      have h3 := (hf.mdifferentiableAt (x := c (halfLineMk 1, ⟨p, hp⟩)) (by simp)).hasMFDerivAt.comp
        (halfLineMk 1) (hcd.hasMFDerivAt.comp (halfLineMk 1) ((hasMFDerivAt_id (I := 𝓡∂ 1)
          (halfLineMk 1)).prodMk (hasMFDerivAt_const (I' := 𝓡 2) (⟨p, hp⟩ : (𝓡∂ 3).boundary M)
            (halfLineMk 1))))
      exact DFunLike.congr_fun (hasMFDerivAt_unique h3 ((hasMFDerivAt_const (0 : ℝ)
        (halfLineMk 1)).congr_of_eventuallyEq (Eventually.of_forall h2)))
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))

end Manifold3
