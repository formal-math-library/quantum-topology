import Canon.Lemmas.Bordism.Torus.HandleChart
import Canon.Lemmas.Bordism.Torus.HandleConstant
import Canon.Lemmas.Bordism.Torus.HandleWindow
import Canon.Lemmas.Bordism.Torus.ProductPullback
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Handles cut out of the closed slabs

A function `G` on `ℝ^j × (ℝ × ℝ^l)` with compact region `G ≤ 1`, `|Q| ≤ 1` and regular levels
near `0` on it cuts, after scaling down, a handle out of the thin slab round the critical value of
`σ · ringFun 1 0`.  The thin slab is invertible and the rest of it has no critical points, so the
handle is invertible as soon as one of its sides is.

## Main results

* `HigherBord.TorusHandle.fits_poleRegion`: a handle fits its cuts.
* `HigherBord.TorusHandle.invVert_cell_poleRegion`: a handle with an invertible side is invertible.
-/

open Bundle Set Function Filter Metric CategoryTheory Simplicial Opposite HigherCat
  HigherCat.TwoFold
open scoped ContDiff Topology Manifold

noncomputable section

namespace HigherBord.TorusHandle

variable {j l : ℕ} {σ a : ℝ}

/-- On the two thin intervals round the critical value the function is regular. -/
theorem fderiv_ringFun_ne_zero_window (hσ : σ = 1 ∨ σ = -1) (ha : 0 < a) (ha' : a ^ 2 ≤ 1 / 16)
    (i : Fin 2) {v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)}
    (h₁ : (windowTimes (σ / 16) a ha).a i (ExtSimplex.vertex 0) ≤ σ * ringFun 1 0 v)
    (h₂ : σ * ringFun 1 0 v ≤ (windowTimes (σ / 16) a ha).b i (ExtSimplex.vertex 0)) :
    ∃ u, fderiv ℝ (fun w => σ * ringFun 1 0 w) v u ≠ 0 := by
  have hq : 0 < a ^ 2 := pow_pos ha 2
  have hd : fderiv ℝ (ringFun 1 0) v ≠ 0 := by
    revert h₁ h₂
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    all_goals intro h₁ h₂
    · change σ / 16 - a ^ 2 ≤ _ at h₁
      change _ ≤ σ / 16 - a ^ 2 / 2 at h₂
      rcases hσ with rfl | rfl <;>
        exact fderiv_ringFun_ne_zero_of_ne (by linarith) (by linarith) (fun h => by linarith)
    · change σ / 16 + a ^ 2 / 2 ≤ _ at h₁
      change _ ≤ σ / 16 + a ^ 2 at h₂
      rcases hσ with rfl | rfl <;>
        exact fderiv_ringFun_ne_zero_of_ne (by linarith) (by linarith) (fun h => by linarith)
  obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (ringFun 1 0) v u ≠ 0 := by
    by_contra hall
    exact hd (ContinuousLinearMap.ext fun u => by simpa using not_exists_not.1 hall u)
  refine ⟨u, ?_⟩
  rw [fderiv_const_mul ((contDiff_ringFun_apply 1 0).differentiable (by simp) v)]
  rcases hσ with rfl | rfl <;> simpa using hu

/-- The strips `[-19/4, -17/4]`, `[-1/4, 1/4]`, `[S, S + 1]` of the handle and its complement. -/
def splitStrips (S : ℝ) (hS : 1 ≤ S) : IntSimplex 2 0 :=
  IntSimplex.ofEnds ![-(19 / 4), -(1 / 4), S] ![-(17 / 4), 1 / 4, S + 1]
    (fun i => by fin_cases i <;> simp; all_goals linarith)
    (monotone_triple_of_le (by norm_num) (by linarith))
    (monotone_triple_of_le (by norm_num) (by linarith))

/-- The cuts of the handle and its complement inside the thin slab. -/
def splitCuts (σ a S : ℝ) (ha : 0 < a) (hS : 1 ≤ S) : Cuts 2 1 :=
  Cuts.mk (splitStrips S hS) (windowTimes (σ / 16) a ha)

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- **A handle fits its cuts.** -/
theorem fits_poleRegion
    (M : StructuredSubset F E n (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))))
    (hM : M.carrier = univ) {G : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) → ℝ}
    (hG : ContDiff ℝ ∞ G) (hlow : ∀ y, -3 < G y)
    (hR : IsCompact {y | |poleQuadratic σ y| ≤ 1 ∧ G y ≤ 1})
    (hsub : ∀ y, |poleQuadratic σ y| ≤ 1 → |G y| ≤ 1 / 4 →
      Surjective ((fderiv ℝ G y).prod (fderiv ℝ (poleQuadratic σ) y))) :
    M.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts := by
  refine ⟨⟨_, by rw [hM]; exact subset_univ _, hR, fun y _ hy => ?_⟩,
    M.transversal_pair hG (contDiff_poleQuadratic σ) ?_ ?_⟩
  · obtain ⟨-, hs⟩ := hy 0
    obtain ⟨ht₁, ht₂⟩ := hy 1
    change G y < 1 / 4 at hs
    change -1 < poleQuadratic σ y at ht₁
    change poleQuadratic σ y < 1 at ht₂
    exact ⟨(abs_lt.2 ⟨ht₁, ht₂⟩).le, by linarith⟩
  · refine Fin.forall_fin_two.2 ⟨fun y _ _ hy => ?_, fun y _ hbox hy => ?_⟩
    · obtain ⟨-, h₂⟩ := hy
      change G y ≤ -(17 / 4) at h₂
      linarith [hlow y]
    · obtain ⟨h₁, h₂⟩ := hy
      change -(1 / 4) ≤ G y at h₁
      change G y ≤ 1 / 4 at h₂
      obtain ⟨ht₁, ht₂⟩ := hbox 1
      change -1 < poleQuadratic σ y at ht₁
      change poleQuadratic σ y < 1 at ht₂
      intro c d
      obtain ⟨u, hu⟩ := hsub y (abs_lt.2 ⟨ht₁, ht₂⟩).le (abs_le.2 ⟨h₁, h₂⟩) (c, d)
      exact ⟨u, StructuredSubset.mem_tangentSpace_carrier hM _ _, (Prod.ext_iff.1 hu).1,
        (Prod.ext_iff.1 hu).2⟩
  · refine Fin.forall_fin_two.2 ⟨fun y _ _ hy => ?_, fun y _ _ hy => ?_⟩
    all_goals
      suffices h : poleQuadratic σ y ≠ 0 by
        obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (poleQuadratic σ) y u ≠ 0 := by
          by_contra hall
          exact fderiv_poleQuadratic_ne_zero h
            (ContinuousLinearMap.ext fun u => by simpa using not_exists_not.1 hall u)
        exact ⟨u, StructuredSubset.mem_tangentSpace_carrier hM _ _, hu⟩
    · obtain ⟨-, h₂⟩ := hy
      change poleQuadratic σ y ≤ -(1 / 2) at h₂
      linarith
    · obtain ⟨h₁, -⟩ := hy
      change 1 / 2 ≤ poleQuadratic σ y at h₁
      linarith

variable [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- The data of a handle scaled into the chart at the pole: a bound `B` of its region, the scale
`a` and a first function `s` on the slab with values in `(-3, S)` that is `G` in the scaled chart
and is at most `1/4` on the thin slab only in the scaled region. -/
structure IsSplit (σ : ℝ) (G : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) → ℝ)
    (B a S : ℝ) (s : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) → ℝ) : Prop where
  nonneg : 0 ≤ B
  pos : 0 < a
  scale : a * (B + 2) ≤ 1 / 4
  bound : ∀ y, |poleQuadratic σ y| ≤ 1 → G y ≤ 1 → ‖y‖ ≤ B
  one_le : 1 ≤ S
  smooth : ContDiff ℝ ∞ s
  values : ∀ v, -3 < s v ∧ s v < S
  eq_chart : ∀ y, ‖y‖ < B + 1 → s (scaledPoleInv a y) = G y
  lift : ∀ v, s v ≤ 1 / 4 → σ / 16 - a ^ 2 ≤ σ * ringFun 1 0 v →
    σ * ringFun 1 0 v ≤ σ / 16 + a ^ 2 →
    ∃ y, ‖y‖ ≤ B ∧ scaledPoleInv a y = v ∧ |poleQuadratic σ y| ≤ 1 ∧ G y = s v

variable {B S : ℝ} {s : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) → ℝ}
  {G : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) → ℝ}

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The scale of a split is small. -/
theorem IsSplit.sq_le (d : IsSplit σ G B a S s) : a ^ 2 ≤ 1 / 16 := by
  have h := d.scale
  have : a ≤ 1 / 8 := by nlinarith [d.pos, mul_nonneg d.pos.le d.nonneg]
  nlinarith [d.pos]

/-- The scaled chart on the ball of radius `B + 2`. -/
theorem IsSplit.chart (d : IsSplit σ G B a S s)
    {y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))} (hy : ‖y‖ < B + 2) :
    scaledPoleInv a y ∈ poleRegion a (B + 2) ∧ scaledPoleMap a (scaledPoleInv a y) = y ∧
      σ * ringFun 1 0 (scaledPoleInv a y) = σ / 16 + a ^ 2 * poleQuadratic σ y :=
  scaledPoleInv_spec d.pos d.scale hy

/-- A handle with compact region can be scaled into the chart. -/
theorem exists_isSplit (hG : ContDiff ℝ ∞ G) (hlow : ∀ y, -3 < G y)
    (hR : IsCompact {y | |poleQuadratic σ y| ≤ 1 ∧ G y ≤ 1}) :
    ∃ B a S s, IsSplit σ G B a S s := by
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧
      ∀ y, |poleQuadratic σ y| ≤ 1 → G y ≤ 1 → ‖y‖ ≤ B := by
    obtain ⟨B, hB⟩ := hR.isBounded.exists_norm_le
    exact ⟨max B 0, le_max_right _ _, fun y h₁ h₂ => (hB y ⟨h₁, h₂⟩).trans (le_max_left _ _)⟩
  obtain ⟨a, hadef⟩ : ∃ a, a = 1 / (4 * (B + 2)) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; positivity
  have har : a * (B + 2) ≤ 1 / 4 := by rw [hadef]; field_simp; norm_num
  have hspec : ∀ y : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)), ‖y‖ < B + 2 → _ :=
    fun y hy => scaledPoleInv_spec (σ := σ) ha har hy
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤)
    𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))
    (isOpen_poleRegion (j := j) (l := l) a (B + 2)).isClosed_compl
    ((isCompact_closedBall 0 (B + 1)).image (contDiff_scaledPoleInv a).continuous).isClosed
    (disjoint_left.2 fun v hv ⟨y, hy, hyv⟩ => hv (hyv ▸ (hspec y
      ((mem_closedBall_zero_iff.1 hy).trans_lt (by linarith))).1))
  have hφs : ContDiff ℝ ∞ φ := contMDiff_iff_contDiff.1 φ.contMDiff
  obtain ⟨B', hB'⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin j) ×
    (ℝ × EuclideanSpace ℝ (Fin l))) (B + 2)).bddAbove_image hG.continuous.continuousOn
  refine ⟨B, a, max B' 0 + 3, fun v => (1 - φ v) * 2 + φ v * G (scaledPoleMap a v), ?_⟩
  have heq : ∀ y, ‖y‖ < B + 1 → (1 - φ (scaledPoleInv a y)) * 2 +
      φ (scaledPoleInv a y) * G (scaledPoleMap a (scaledPoleInv a y)) = G y := fun y hy => by
    have e : φ (scaledPoleInv a y) = 1 := hφ1 ⟨y, mem_closedBall_zero_iff.2 hy.le, rfl⟩
    rw [e, (hspec y (by linarith)).2.1, sub_self, zero_mul, one_mul, zero_add]
  refine ⟨hB0, ha, har, hB, by linarith [le_max_right B' 0],
    ((contDiff_const.sub hφs).mul contDiff_const).add
      (hφs.mul (hG.comp (contDiff_scaledPoleMap a))), fun v => ?_, heq, fun v hsv ht₁ ht₂ => ?_⟩
  · obtain ⟨hφ₀, hφ₁⟩ := hφI v
    rcases hφ₀.eq_or_lt with he | hpos
    · constructor <;> simp only [← he] <;> linarith [le_max_right B' 0]
    · have hv : v ∈ poleRegion a (B + 2) := by
        by_contra hv
        exact hpos.ne' (hφ0 hv)
      have hGv : G (scaledPoleMap a v) ≤ B' :=
        hB' ⟨_, mem_closedBall_zero_iff.2 hv.2.2.le, rfl⟩
      have hl := hlow (scaledPoleMap a v)
      constructor
      · nlinarith [mul_pos hpos (show 0 < G (scaledPoleMap a v) + 3 by linarith)]
      · nlinarith [le_max_left B' 0, le_max_right B' 0,
          mul_pos hpos (show 0 < max B' 0 + 3 - G (scaledPoleMap a v) by
            linarith [le_max_left B' 0])]
  · obtain ⟨hφ₀, hφ₁⟩ := hφI v
    have hv : v ∈ poleRegion a (B + 2) := by
      by_contra hv
      simp only [hφ0 hv, Pi.zero_apply] at hsv
      linarith
    have hkg := scaledPoleInv_poleMap ha.ne' hv
    obtain ⟨-, -, hf⟩ := hspec (scaledPoleMap a v) hv.2.2
    rw [hkg] at hf
    have hq : 0 < a ^ 2 := pow_pos ha 2
    have hQ : |poleQuadratic σ (scaledPoleMap a v)| ≤ 1 :=
      abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have hGv : G (scaledPoleMap a v) ≤ 1 / 4 := by
      by_contra hgt
      rcases hφ₀.eq_or_lt with he | hpos
      · rw [← he] at hsv; linarith
      · nlinarith [mul_pos hpos (show 0 < G (scaledPoleMap a v) - 1 / 4 by linarith)]
    have hyB := hB _ hQ (by linarith)
    refine ⟨_, hyB, hkg, hQ, ?_⟩
    have := heq (scaledPoleMap a v) (by linarith)
    rw [hkg] at this
    exact this.symm

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The functions of a split are regular in the second line on the thin intervals. -/
theorem exists_tangent_window {N : StructuredSubset F E n
      (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))} (hN : N.carrier = univ)
    (hσ : σ = 1 ∨ σ = -1) (d : IsSplit σ G B a S s) (i : Fin 2)
    (v : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))
    (hv : σ * ringFun 1 0 v ∈ Icc ((windowTimes (σ / 16) a d.pos).a i (ExtSimplex.vertex 0))
      ((windowTimes (σ / 16) a d.pos).b i (ExtSimplex.vertex 0))) :
    ∃ u ∈ tangentSpace N.carrier v, fderiv ℝ (fun w => σ * ringFun 1 0 w) v u ≠ 0 := by
  obtain ⟨u, hu⟩ := fderiv_ringFun_ne_zero_window hσ d.pos d.sq_le i hv.1 hv.2
  exact ⟨u, StructuredSubset.mem_tangentSpace_carrier hN _ _, hu⟩

omit [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E] in
/-- The thin slab cut into the handle and the rest fits. -/
theorem fits_split {N : StructuredSubset F E n
      (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))} (hN : N.carrier = univ)
    (hσ : σ = 1 ∨ σ = -1)
    (hsub : ∀ y, |poleQuadratic σ y| ≤ 1 → |G y| ≤ 1 / 4 →
      Surjective ((fderiv ℝ G y).prod (fderiv ℝ (poleQuadratic σ) y)))
    (d : IsSplit σ G B a S s) :
    N.Fits (fun v => ![s v, σ * ringFun 1 0 v]) (splitCuts σ a S d.pos d.one_le) := by
  obtain ⟨K, hK, hKv⟩ := exists_isCompact_ringFun j l
  have hs := d.smooth
  have hf : ContDiff ℝ ∞ fun w : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) =>
      σ * ringFun 1 0 w := contDiff_const.mul (contDiff_ringFun_apply 1 0)
  have hq : 0 < a ^ 2 := pow_pos d.pos 2
  have hbox : ∀ v, (splitCuts σ a S d.pos d.one_le).InBox ![s v, σ * ringFun 1 0 v] →
      σ / 16 - a ^ 2 ≤ σ * ringFun 1 0 v ∧ σ * ringFun 1 0 v ≤ σ / 16 + a ^ 2 :=
    fun v hv => ⟨(hv 1).1.le, (hv 1).2.le⟩
  refine ⟨⟨K, by rw [hN]; exact subset_univ _, hK, fun v _ hv =>
      hKv 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ v ?_⟩,
    N.transversal_pair hs hf ?_ fun i v _ _ hv => exists_tangent_window hN hσ d i v hv⟩
  · obtain ⟨h₁, h₂⟩ := hbox v hv
    have := d.sq_le
    rcases hσ with rfl | rfl <;> linarith
  show ∀ i : Fin 3, _
  intro i v _ hv hvs c e
  obtain ⟨ht₁, ht₂⟩ := hbox v hv
  obtain ⟨hv₁, hv₂⟩ : (splitStrips S d.one_le).a i (ExtSimplex.vertex 0) ≤ s v ∧
      s v ≤ (splitStrips S d.one_le).b i (ExtSimplex.vertex 0) := hvs
  obtain rfl : i = 1 := by
    have := d.values v
    fin_cases i <;> simp [splitStrips, IntSimplex.ofEnds] at hv₁ hv₂ ⊢ <;> linarith
  change -(1 / 4) ≤ s v at hv₁
  change s v ≤ 1 / 4 at hv₂
  obtain ⟨y, hyB, rfl, hQ, hGy⟩ := d.lift v hv₂ ht₁ ht₂
  obtain ⟨u, hu⟩ := hsub y hQ (abs_le.2 ⟨by linarith, by linarith⟩) (c, e / a ^ 2)
  have hkd := ((contDiff_scaledPoleInv (j := j) (l := l) a).differentiable (by simp) y).hasFDerivAt
  have hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) (B + 1) :=
    mem_ball_zero_iff.2 (by linarith)
  have h1 : fderiv ℝ G y =
      (fderiv ℝ s (scaledPoleInv a y)).comp (fderiv ℝ (scaledPoleInv a) y) :=
    ((((hs.differentiable (by simp)) _).hasFDerivAt.comp y hkd).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hy).mono fun w hw =>
        (d.eq_chart w (mem_ball_zero_iff.1 hw)).symm)).fderiv
  have h2 : (a ^ 2) • fderiv ℝ (poleQuadratic σ) y =
      (fderiv ℝ (fun w => σ * ringFun 1 0 w) (scaledPoleInv a y)).comp
        (fderiv ℝ (scaledPoleInv a) y) :=
    (((((contDiff_poleQuadratic σ).differentiable (by simp)) y).hasFDerivAt.const_mul
        (a ^ 2)).const_add (σ / 16)).unique
      (((hf.differentiable (by simp)) _).hasFDerivAt.comp y hkd |>.congr_of_eventuallyEq
        ((isOpen_ball.eventually_mem hy).mono fun w hw =>
          (d.chart (y := w) (by linarith [mem_ball_zero_iff.1 hw])).2.2.symm))
  refine ⟨fderiv ℝ (scaledPoleInv a) y u, StructuredSubset.mem_tangentSpace_carrier hN _ _,
    (DFunLike.congr_fun h1 u).symm.trans (Prod.ext_iff.1 hu).1, ?_⟩
  refine (DFunLike.congr_fun h2 u).symm.trans ?_
  show a ^ 2 * fderiv ℝ (poleQuadratic σ) y u = e
  rw [show fderiv ℝ (poleQuadratic σ) y u = e / a ^ 2 from (Prod.ext_iff.1 hu).2,
    mul_div_cancel₀ _ hq.ne']

/-- The whole thin slab does not depend on the first function, up to paths. -/
theorem piZero_mk_cell_split_outer {N : StructuredSubset F E n
      (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l))} (hN : N.carrier = univ)
    (hσ : σ = 1 ∨ σ = -1) (d : IsSplit σ G B a S s)
    (h : N.Fits (fun v => ![s v, σ * ringFun 1 0 v]) (splitCuts σ a S d.pos d.one_le))
    (h' : N.Fits (fun v => ![0, σ * ringFun 1 0 v])
      (windowCuts σ a S d.pos (by linarith [d.one_le]))) :
    ((N.cell _ (contDiff_pair d.smooth (contDiff_const.mul (contDiff_ringFun_apply 1 0))) _
        h).horFace 1).cls =
      (N.cell _ (contDiff_pair contDiff_const (contDiff_const.mul (contDiff_ringFun_apply 1 0))) _
        h').cls := by
  obtain ⟨K, hK, hKv⟩ := exists_isCompact_ringFun j l
  have hS4 : -4 < S := by linarith [d.one_le]
  have hf : ContDiff ℝ ∞ fun w : ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l) =>
      σ * ringFun 1 0 w := contDiff_const.mul (contDiff_ringFun_apply 1 0)
  have ew : (splitCuts σ a S d.pos d.one_le).select (SimplexCategory.δ (1 : Fin 3)) (𝟙 _) =
      windowCuts σ a S d.pos hS4 :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩, fun _ => rfl⟩)
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩, fun _ => rfl⟩)
  have hs1 : N.Fits (fun v => ![s v, σ * ringFun 1 0 v]) (windowCuts σ a S d.pos hS4) :=
    ew ▸ h.select _ _
  let H : (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)) × ℝ → Fin (1 + 1) → ℝ :=
    fun z => ![(1 - z.2) * s z.1, σ * ringFun 1 0 z.1]
  have hH : ContDiff ℝ ∞ H := contDiff_pair
    ((contDiff_const.sub contDiff_snd).mul (d.smooth.comp contDiff_fst)) (hf.comp contDiff_fst)
  have hfh : N.FitsHomotopy H (windowCuts σ a S d.pos hS4) (windowCuts σ a S d.pos hS4) := by
    refine ⟨⟨K, by rw [hN]; exact subset_univ _, hK, fun p v _ hv => ?_⟩, fun p => ?_⟩
    · rw [Cuts.lerp_self] at hv
      obtain ⟨h₁, h₂⟩ : σ / 16 - a ^ 2 < σ * ringFun 1 0 v ∧
          σ * ringFun 1 0 v < σ / 16 + a ^ 2 := hv 1
      have := d.sq_le
      exact hKv 1 ⟨zero_le_one, le_rfl⟩ 0 ⟨le_rfl, zero_le_one⟩ v
        (by rcases hσ with rfl | rfl <;> linarith)
    · rw [Cuts.lerp_self]
      refine N.transversal_pair ((contDiff_const (c := 1 - p.1)).mul d.smooth) hf
        (Fin.forall_fin_two.2 ⟨fun v _ _ hv => ?_, fun v _ _ hv => ?_⟩)
        fun i v _ _ hv => exists_tangent_window hN hσ d i v hv
      · obtain ⟨-, h₂⟩ := hv
        change (1 - p.1) * s v ≤ -(17 / 4) at h₂
        nlinarith [d.values v, p.2.1, p.2.2]
      · obtain ⟨h₁, -⟩ := hv
        change S ≤ (1 - p.1) * s v at h₁
        nlinarith [d.values v, d.one_le, p.2.1, p.2.2]
  rw [Cell.horFace, N.reindex_cell (contDiff_pair d.smooth hf) h, Cell.cls, Cell.cls,
    N.cell_congr (hf' := contDiff_pair d.smooth hf) (h.select _ _) hs1 rfl ew]
  have e0 : (fun v => H (v, 0)) = fun v => ![s v, σ * ringFun 1 0 v] := by simp [H]
  have e1 : (fun v => H (v, 1)) = fun v => ![0, σ * ringFun 1 0 v] := by simp [H]
  exact ((congrArg SSet.π₀.mk (N.cell_congr hs1 hfh.left e0.symm rfl)).trans
    (N.piZero_mk_cell_eq_of_homotopy hH hfh)).trans
      (congrArg SSet.π₀.mk (N.cell_congr hfh.right h' e1 rfl))

/-- A handle, with its second line rescaled to the thin intervals. -/
theorem piZero_mk_cell_scaled (hG : ContDiff ℝ ∞ G) (d : IsSplit σ G B a S s)
    {P : StructuredSubset F E n (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)))}
    (h : P.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts) :
    ∃ hJ : P.Fits (fun y => ![G y, σ / 16 + a ^ 2 * poleQuadratic σ y])
        (Cuts.mk handleStrips (windowTimes (σ / 16) a d.pos)),
      SSet.π₀.mk (P.cell _
          (contDiff_pair hG (contDiff_const.add (contDiff_const.mul (contDiff_poleQuadratic σ))))
          _ hJ) =
        SSet.π₀.mk (P.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) _ h) := by
  have hl : ∀ (i : Fin (1 + 1)) (j : Fin ((index 1 1 i).len + 1)),
      (Cuts.mk handleStrips (windowTimes (σ / 16) a d.pos)).left i j =
        ![1, a ^ 2] i * handleCuts.left i j + ![0, σ / 16] i := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · show (-(19 / 4) : ℝ) = 1 * (-(19 / 4)) + 0; ring
    · show (-(1 / 4) : ℝ) = 1 * (-(1 / 4)) + 0; ring
    · show σ / 16 - a ^ 2 = a ^ 2 * (-1) + σ / 16; ring
    · show σ / 16 + a ^ 2 / 2 = a ^ 2 * (1 / 2) + σ / 16; ring
  have hr : ∀ (i : Fin (1 + 1)) (j : Fin ((index 1 1 i).len + 1)),
      (Cuts.mk handleStrips (windowTimes (σ / 16) a d.pos)).right i j =
        ![1, a ^ 2] i * handleCuts.right i j + ![0, σ / 16] i := by
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · show (-(17 / 4) : ℝ) = 1 * (-(17 / 4)) + 0; ring
    · show (1 / 4 : ℝ) = 1 * (1 / 4) + 0; ring
    · show σ / 16 - a ^ 2 / 2 = a ^ 2 * (-(1 / 2)) + σ / 16; ring
    · show σ / 16 + a ^ 2 = a ^ 2 * 1 + σ / 16; ring
  obtain ⟨hJ, e⟩ := P.piZero_mk_cell_eq_of_affine
    (contDiff_pair hG (contDiff_poleQuadratic σ)) ![1, a ^ 2] ![0, σ / 16]
    (Fin.forall_fin_two.2 ⟨one_pos, pow_pos d.pos 2⟩) hl hr
    (g := fun y => ![G y, σ / 16 + a ^ 2 * poleQuadratic σ y])
    (contDiff_pair hG (contDiff_const.add (contDiff_const.mul (contDiff_poleQuadratic σ))))
    (fun y => Fin.forall_fin_two.2 ⟨by simp, by simp; ring⟩) h
  exact ⟨hJ, e.symm⟩

/-- The scaled region of a split is the handle, up to paths, if the structures agree at the
pole. -/
theorem piZero_mk_cell_split_inner (hσ : σ = 1 ∨ σ = -1) (hn : n = j + l + 1)
    (hG : ContDiff ℝ ∞ G) (hlow : ∀ y, -3 < G y)
    (hR : IsCompact {y | |poleQuadratic σ y| ≤ 1 ∧ G y ≤ 1})
    (hsub : ∀ y, |poleQuadratic σ y| ≤ 1 → |G y| ≤ 1 / 4 →
      Surjective ((fderiv ℝ G y).prod (fderiv ℝ (poleQuadratic σ) y)))
    (d : IsSplit σ G B a S s)
    (M : StructuredSubset F E n (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))))
    (hM : M.carrier = univ) (h : M.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts) :
    ∃ (N : StructuredSubset F E n (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)))
      (_ : N.carrier = univ)
      (hT : N.Fits (fun v => ![s v, σ * ringFun 1 0 v]) (splitCuts σ a S d.pos d.one_le)),
      ((N.cell _ (contDiff_pair d.smooth (contDiff_const.mul (contDiff_ringFun_apply 1 0))) _
        hT).horFace 2).cls =
      (M.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) _ h).cls := by
  have hq : 0 < a ^ 2 := pow_pos d.pos 2
  have hB := d.nonneg
  have hk := contDiff_scaledPoleInv (j := j) (l := l) a
  have hg := contDiff_scaledPoleMap (j := j) (l := l) a
  have hdimY : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) = n := by
    simp [Module.finrank_prod, hn]; omega
  have hdimV : Module.finrank ℝ
      (ℝ × EuclideanSpace ℝ (Fin j) × EuclideanSpace ℝ (Fin l)) = n := by
    simp [Module.finrank_prod, hn]; omega
  have hYsub := isSubmanifold_univ_of_finrank hdimY
  have hgk : LeftInvOn (scaledPoleMap a) (scaledPoleInv a)
      (univ ∩ ball (0 : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) (B + 2)) :=
    fun y hy => (d.chart (mem_ball_zero_iff.1 hy.2)).2.1
  let L := fderiv ℝ (scaledPoleMap (j := j) (l := l) a) (scaledPoleInv a 0)
  have hLk : ∀ u, L (fderiv ℝ (scaledPoleInv a) 0 u) = u := fun u =>
    fderiv_fderiv_eq_self (StructuredSubset.isSubmanifold_inter_open hYsub isOpen_ball)
      ⟨mem_univ _, mem_ball_self (by linarith)⟩ (hk.differentiable (by simp) _)
      (hg.differentiable (by simp) _) hgk
      (by rw [tangentSpace_inter_of_isOpen isOpen_ball (mem_ball_self (by linarith)),
        tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]; trivial)
  have hLinj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
      (hdimV.trans hdimY.symm)).2 fun u => ⟨_, hLk u⟩
  let N := constantStructure M hdimV ⟨0, StructuredSubset.mem_carrier hM 0⟩ L hLinj
    fun u => StructuredSubset.mem_tangentSpace_carrier hM _ _
  have hN : N.carrier = univ := rfl
  have hT := fits_split (N := N) hN hσ hsub d
  refine ⟨N, hN, hT, ?_⟩
  let ψ : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) →
      EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)) :=
    fun y => ((B + 1) / max (B + 1) ‖y‖) • y
  have hψc : Continuous ψ := (continuous_const.div₀ (continuous_const.max continuous_norm)
    fun y => (lt_of_lt_of_le (by linarith) (le_max_left _ _)).ne').smul continuous_id
  have hψid : ∀ y, ‖y‖ ≤ B + 1 → ψ y = y := fun y hy => by
    simp only [ψ, max_eq_left hy, div_self (show B + 1 ≠ 0 by linarith), one_smul]
  have hψm : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)))),
      ψ y ∈ univ ∩ ball 0 (B + 2) := fun y _ => by
    have hm : 0 < max (B + 1) ‖y‖ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have : ‖ψ y‖ ≤ B + 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    exact ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩
  have hψt : ∀ y ∈ (univ : Set (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l)))),
      tangentSpace univ (ψ y) = tangentSpace univ y := fun y _ => by
    rw [tangentSpace_eq_top_of_mem_nhds Filter.univ_mem,
      tangentSpace_eq_top_of_mem_nhds Filter.univ_mem]
  have hkM : MapsTo (scaledPoleInv a)
      (univ ∩ ball (0 : EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))) (B + 2))
      N.carrier := fun _ _ => mem_univ _
  set P := N.pullChart hYsub hk hg isOpen_ball hkM hgk hψc hψm hψt with hPdef
  have hPc : P.carrier = univ := rfl
  have hPh := fits_poleRegion P hPc hG hlow hR hsub
  have hPM : SSet.π₀.mk (P.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) handleCuts hPh) =
      SSet.π₀.mk (M.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) _ h) := by
    refine (M.piZero_mk_cell_eq_of_total_zero P hM hPc (fun u hv hu hv' hu' => ?_) _ h _).symm
    refine (N.total_pullChart hYsub hk hg isOpen_ball hkM hgk hψc hψm hψt (mem_univ _)
      (hψid 0 (by rw [norm_zero]; linarith)) ⟨u, hu'⟩ (mem_univ _)
      (StructuredSubset.mem_tangentSpace_carrier hN _ _)).trans ?_
    exact M.total_congr rfl (hLk u)
  obtain ⟨hJ, hNP⟩ := piZero_mk_cell_scaled hG d hPh
  have ej : (splitCuts σ a S d.pos d.one_le).select (SimplexCategory.δ (2 : Fin 3)) (𝟙 _) =
      Cuts.mk handleStrips (windowTimes (σ / 16) a d.pos) :=
    Cuts.ext_ends (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩, fun _ => rfl⟩)
      (Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩, fun _ => rfl⟩)
  have hN2 : N.Fits (fun v => ![s v, σ * ringFun 1 0 v])
      (Cuts.mk handleStrips (windowTimes (σ / 16) a d.pos)) := ej ▸ hT.select _ _
  rw [Cell.horFace, N.reindex_cell _ hT, Cell.cls, Cell.cls,
    N.cell_congr (hf' := contDiff_pair d.smooth (contDiff_const.mul (contDiff_ringFun_apply 1 0)))
      (hT.select _ _) hN2 rfl ej]
  have har₁ : a * (B + 1) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by linarith) d.pos.le).trans d.scale
  refine ((N.piZero_mk_cell_pullChart hYsub hk hg isOpen_ball hkM hgk hψc hψm hψt
    (O₁ := ball 0 (B + 1)) isOpen_ball
    (fun y hy => hψid y (mem_ball_zero_iff.1 hy.2).le)
    (O₂ := poleRegion a (B + 1)) (isOpen_poleRegion a (B + 1))
    (fun y hy => ⟨mem_univ _, (scaledPoleInv_spec (σ := σ) d.pos har₁
      (mem_ball_zero_iff.1 hy.2)).1⟩)
    (fun v hv => ⟨mem_univ _, mem_ball_zero_iff.2 hv.2.2.2⟩)
    (fun v hv => scaledPoleInv_poleMap d.pos.ne' hv.2)
    (contDiff_pair d.smooth (contDiff_const.mul (contDiff_ringFun_apply 1 0)))
    (contDiff_pair hG (contDiff_const.add (contDiff_const.mul (contDiff_poleQuadratic σ))))
    ?_ (K₁ := closedBall 0 B) isClosed_closedBall
    (closedBall_subset_ball (by linarith)) ?_ (K₂ := scaledPoleInv a '' closedBall 0 B)
    ((isCompact_closedBall 0 B).image hk.continuous).isClosed ?_ ?_ hN2 hJ).symm).trans
      (hNP.trans hPM)
  · intro y hy
    have hy' := mem_ball_zero_iff.1 hy.2
    show ![s (scaledPoleInv a y), σ * ringFun 1 0 (scaledPoleInv a y)] =
      ![G y, σ / 16 + a ^ 2 * poleQuadratic σ y]
    rw [d.eq_chart y hy', (d.chart (y := y) (by linarith)).2.2]
  · intro y _ hy
    obtain ⟨-, h₀⟩ := hy 0
    obtain ⟨h₁, h₂⟩ := hy 1
    change G y < 1 / 4 at h₀
    change σ / 16 - a ^ 2 < σ / 16 + a ^ 2 * poleQuadratic σ y at h₁
    change σ / 16 + a ^ 2 * poleQuadratic σ y < σ / 16 + a ^ 2 at h₂
    exact mem_closedBall_zero_iff.2
      (d.bound y (abs_le.2 ⟨by nlinarith, by nlinarith⟩) (by linarith))
  · rintro v ⟨y, hy, rfl⟩
    exact (scaledPoleInv_spec (σ := σ) d.pos har₁
      ((mem_closedBall_zero_iff.1 hy).trans_lt (by linarith))).1
  · intro v _ hv
    obtain ⟨y, hy, hyv, -⟩ := d.lift v (hv 0).2.le (hv 1).1.le (hv 1).2.le
    exact ⟨y, mem_closedBall_zero_iff.2 hy, hyv⟩

/-- **A handle with an invertible side is invertible.** -/
theorem invVert_cell_poleRegion (hC : IsSymmetricMonoidalComplete C) (hn : n = j + l + 1)
    (hP : ∀ (ι : Type) [Fintype ι] (a : ι → ℕ), ∑ i, a i = j + l → Torus.ClosedInvertible Z a)
    (hσ : σ = 1 ∨ σ = -1) (hG : ContDiff ℝ ∞ G) (hlow : ∀ y, -3 < G y) (h0 : G 0 < -(1 / 4))
    (hR : IsCompact {y | |poleQuadratic σ y| ≤ 1 ∧ G y ≤ 1})
    (hsub : ∀ y, |poleQuadratic σ y| ≤ 1 → |G y| ≤ 1 / 4 →
      Surjective ((fderiv ℝ G y).prod (fderiv ℝ (poleQuadratic σ) y)))
    (i₀ : Fin 2)
    (hside : ∀ (M : StructuredSubset F E n
        (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))))
      (_ : M.carrier = univ) (h : M.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts),
      InvHor C Z ((M.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) _ h).vertFace i₀))
    (M : StructuredSubset F E n (EuclideanSpace ℝ (Fin j) × (ℝ × EuclideanSpace ℝ (Fin l))))
    (hM : M.carrier = univ) (h : M.Fits (fun y => ![G y, poleQuadratic σ y]) handleCuts) :
    InvVert C Z (M.cell _ (contDiff_pair hG (contDiff_poleQuadratic σ)) _ h) := by
  obtain ⟨B, a, S, s, d⟩ := exists_isSplit hG hlow hR
  obtain ⟨N, hN, hT, hd2⟩ := piZero_mk_cell_split_inner hσ hn hG hlow hR hsub d M hM h
  have hS : 0 < S := by linarith [d.one_le]
  have hc0 := fits_window (N := N) hN hσ d.pos d.sq_le hS
  have hd1 := piZero_mk_cell_split_outer hN hσ d hT hc0
  obtain ⟨hW, hWside⟩ := invVert_cell_window hC hn hP hN hσ d.pos d.sq_le hS hc0
  set q := N.cell _ (contDiff_pair d.smooth (contDiff_const.mul (contDiff_ringFun_apply 1 0))) _ hT
    with hqdef
  -- the rest has no critical points
  have hd0 : InvVert C Z (q.horFace 0) := by
    rw [hqdef, Cell.horFace, N.reindex_cell _ hT]
    refine N.invVert_cell_of_regular hC _ _ fun v _ hv => ?_
    obtain ⟨h₁, h₂⟩ := hv 1
    obtain ⟨h₀, -⟩ := hv 0
    change σ / 16 - a ^ 2 < σ * ringFun 1 0 v at h₁
    change σ * ringFun 1 0 v < σ / 16 + a ^ 2 at h₂
    change -(1 / 4) < s v at h₀
    have hd : fderiv ℝ (ringFun 1 0) v ≠ 0 := fun hd => by
      have hq := d.sq_le
      have e := eq_pole_of_fderiv_ringFun_eq_zero (by rcases hσ with rfl | rfl <;> linarith)
        (by rcases hσ with rfl | rfl <;> linarith) hd
      rw [e, ← scaledPoleInv_zero a, d.eq_chart 0 (by rw [norm_zero]; linarith [d.nonneg])] at h₀
      linarith
    obtain ⟨u, hu⟩ : ∃ u, fderiv ℝ (ringFun 1 0) v u ≠ 0 := by
      by_contra hall
      exact hd (ContinuousLinearMap.ext fun u => by simpa using not_exists_not.1 hall u)
    refine ⟨u, StructuredSubset.mem_tangentSpace_carrier hN _ _, ?_⟩
    rw [fderiv_pair_apply (d.smooth.differentiable (by simp) v)
      (((contDiff_ringFun_apply 1 0).differentiable (by simp) v).const_mul σ)]
    show fderiv ℝ (fun w => σ * ringFun 1 0 w) v u ≠ 0
    rw [fderiv_const_mul ((contDiff_ringFun_apply 1 0).differentiable (by simp) v)]
    rcases hσ with rfl | rfl <;> simpa using hu
  have ecomm : ∀ m : Fin 3, (q.vertFace i₀).horFace m = (q.horFace m).vertFace i₀ := fun m =>
    (Cell.reindex_reindex _ _ _ _ q).trans (((Cell.reindex_reindex _ _ _ _ q).trans (by
      simp only [Category.id_comp, Category.comp_id])).symm)
  have hside₀ : InvHor C Z ((q.horFace 0).vertFace i₀) := by
    rw [← ecomm]
    refine invHor_horFace_zero hC _ ?_ ?_
    · rw [ecomm]
      exact (invHor_congr hC (Cell.cls_reindex _ _ hd2)).2 (hside M hM h)
    · rw [ecomm]
      exact (invHor_congr hC (Cell.cls_reindex _ _ hd1)).2 (hWside i₀)
  exact (invVert_congr hC hd2).1 (invVert_horFace_two hC q ((invVert_congr hC hd1).2 hW) hd0 i₀
    hside₀)

end HigherBord.TorusHandle
