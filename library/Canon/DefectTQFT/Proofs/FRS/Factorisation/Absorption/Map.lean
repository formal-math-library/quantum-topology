/-
The map of a filling onto its gluing with a gluing cobordism.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Cylinder
import Canon.DefectTQFT.Proofs.FRS.Factorisation.GluingUnique.DiscSides
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingMarks
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InverseDiffeomorph

/-!
# Absorbing a gluing cobordism into a collar

The cylinder of a gluing cobordism is put into a part of the outgoing collar of the filling: the
depth is unchanged near the end, and from a given depth on it is moved by the length of the
cylinder.  So the filling is mapped onto its gluing, identifying just the caps, and near the end
the discs between the caps are met at a linear signed depth.

## Main definitions

* `DefectTQFT.FRS.absorbDepth d`: the change of depth.
* `DefectTQFT.FRS.absorbMap M q j₁ j₂ d`: the map onto the gluing.
* `DefectTQFT.FRS.ArcPairs.signedSide`, `DefectTQFT.FRS.ArcPairs.signedCollar`: the two sides of a
  disc at a signed depth.

## Main results

* `DefectTQFT.FRS.IsGluingParam.absorbMap_eq_iff`: the fibres.
* `DefectTQFT.FRS.IsGluingParam.isLocalDiffeomorphAt_signedCollar`: smoothness across the discs.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Set Filter Topology Function
open Manifold
open Metric (ball)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The change of depth: nothing up to `d / 3`, a shift by `1` from `2 d / 3` on. -/
def absorbDepth (d s : ℝ) : ℝ :=
  s + Real.smoothTransition ((s - d / 3) / (d / 3))

variable {d : ℝ} (hd : 0 < d)
include hd

theorem absorbDepth_of_le {s : ℝ} (hs : s ≤ d / 3) : absorbDepth d s = s := by
  rw [absorbDepth, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), add_zero]

theorem absorbDepth_of_ge {s : ℝ} (hs : 2 * d / 3 ≤ s) : absorbDepth d s = s + 1 := by
  rw [absorbDepth, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))]

theorem monotone_absorbShift :
    Monotone fun s => Real.smoothTransition ((s - d / 3) / (d / 3)) := fun s t h =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by linarith))

theorem strictMono_absorbDepth : StrictMono (absorbDepth d) :=
  strictMono_id.add_monotone (monotone_absorbShift hd)

omit hd in
theorem le_absorbDepth (d s : ℝ) : s ≤ absorbDepth d s :=
  le_add_of_nonneg_right (Real.smoothTransition.nonneg _)

omit hd in
theorem contDiff_absorbDepth (d : ℝ) : ContDiff ℝ ∞ (absorbDepth d) :=
  contDiff_id.add (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

theorem exists_hasDerivAt_absorbDepth (s : ℝ) :
    ∃ c > (0 : ℝ), HasDerivAt (absorbDepth d) c s := by
  have h : Differentiable ℝ fun s => Real.smoothTransition ((s - d / 3) / (d / 3)) :=
    (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _)).differentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  exact ⟨1 + deriv (fun s => Real.smoothTransition ((s - d / 3) / (d / 3))) s,
    by linarith [(monotone_absorbShift hd).deriv_nonneg (x := s)],
    (hasDerivAt_id s).add (h s).hasDerivAt⟩

/-- Every depth is reached. -/
theorem exists_absorbDepth_eq (u : ℝ) : ∃ s, absorbDepth d s = u ∧ (0 ≤ u → 0 ≤ s) := by
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge (contDiff_absorbDepth d).continuous
    ⟨min u (d / 3), by rw [absorbDepth_of_le hd (min_le_right _ _)]; exact min_le_left _ _⟩
    ⟨max u 0, (le_max_left _ _).trans (le_absorbDepth d _)⟩
  refine ⟨s, hs, fun hu => le_of_not_gt fun h => ?_⟩
  have := strictMono_absorbDepth hd h
  rw [hs, absorbDepth_of_le hd (by linarith)] at this
  linarith

/-- The height at a depth is a change of coordinates. -/
theorem isLocalDiffeomorphAt_absorbHeight {F : Type} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] (z : ℝ × F) :
    IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 2)) ∞
      (fun z : ℝ × F => (1 - absorbDepth d z.1, z.2)) z := by
  obtain ⟨G, hG⟩ := exists_diffeomorph_of_bijective_mfderiv (n := ∞)
    (f := fun s => 1 - absorbDepth d s) (by simp)
    ((contDiff_const.sub (contDiff_absorbDepth d)).contMDiff)
    ⟨fun s t e => (strictMono_absorbDepth hd).injective (sub_right_injective e), fun u => by
      obtain ⟨s, hs, -⟩ := exists_absorbDepth_eq hd (1 - u)
      exact ⟨s, by simp [hs]⟩⟩ fun s => by
    obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_absorbDepth hd s
    rw [mfderiv_eq_fderiv, (hcs.const_sub 1).hasFDerivAt.fderiv]
    change Bijective fun x : ℝ => x * -c
    exact (Equiv.mulRight₀ (-c) (neg_ne_zero.2 hc.ne')).bijective
  refine ((G.prodCongr (Diffeomorph.refl (𝓡 2) F ∞)).isLocalDiffeomorph z).congr_of_eventuallyEq
    (Eventually.of_forall fun w => ?_)
  exact Prod.ext (congrFun hG w.1).symm rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T} {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier}
  {δ : ℝ} {M : DecoratedCobordism R S} {X : BordismB R.surface T.surface}
  {j₁ : M.toBordismB.carrier → X.carrier} {j₂ : N.toBordismB.carrier → X.carrier}

omit hd

/-- The filling mapped onto its gluing. -/
def absorbMap (M : DecoratedCobordism R S) {Y Z : Type}
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → Y) (j₁ : M.toBordismB.carrier → Z) (j₂ : Y → Z)
    (d : ℝ) : M.toBordismB.carrier → Z :=
  Function.extend M.toBordismB.outCollar
    (fun p => extendedCylinder M q j₁ j₂ (1 - absorbDepth d (halfLineCoord p.1), p.2)) j₁

/-- The two sides of the disc `i` at a signed depth, positive on the upper one. -/
def ArcPairs.signedSide (P : ArcPairs S) {Y : Type}
    (q : Icc (0 : ℝ) 1 × S.surface.carrier → Y) (i : Fin P.num)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : Y :=
  P.capSide q i (decide (0 ≤ z.1)) (|z.1|, z.2)

/-- The outgoing collar over the two caps of a pair at a signed depth. -/
def ArcPairs.signedCollar (P : ArcPairs S) (M : DecoratedCobordism R S) (i : Fin P.num)
    (z : ℝ × EuclideanSpace ℝ (Fin 2)) : M.toBordismB.carrier :=
  M.toBordismB.outCollar (halfLineMk |z.1|, P.capCoord i (decide (0 ≤ z.1)) z.2)

theorem absorbMap_collar {s : ℝ} (hs : 0 ≤ s) (y : S.surface.carrier) :
    absorbMap M q j₁ j₂ d (M.toBordismB.outCollar (halfLineMk s, y)) =
      extendedCylinder M q j₁ j₂ (1 - absorbDepth d s, y) := by
  rw [absorbMap, M.toBordismB.injective_outCollar.extend_apply, halfLineCoord_mk_of_nonneg hs]

theorem exists_outCollar_eq {x : M.toBordismB.carrier} (hx : x ∈ range M.toBordismB.outCollar) :
    ∃ s, 0 ≤ s ∧ ∃ y, M.toBordismB.outCollar (halfLineMk s, y) = x := by
  obtain ⟨⟨a, y⟩, rfl⟩ := hx
  exact ⟨_, halfLineCoord_nonneg a, y, by rw [halfLineMk_coord]⟩

include hd

/-- Deeper than `2 d / 3` it is the first map of the gluing. -/
theorem absorbMap_of_notMem {x : M.toBordismB.carrier}
    (hx : x ∉ M.toBordismB.outCollar '' {p | halfLineCoord p.1 < 2 * d / 3}) :
    absorbMap M q j₁ j₂ d x = j₁ x := by
  by_cases hr : x ∈ range M.toBordismB.outCollar
  · obtain ⟨s, hs, y, rfl⟩ := exists_outCollar_eq hr
    have : 2 * d / 3 ≤ s := le_of_not_gt fun h => hx
      ⟨_, show halfLineCoord (halfLineMk s) < _ by rwa [halfLineCoord_mk_of_nonneg hs], rfl⟩
    rw [absorbMap_collar hs, absorbDepth_of_ge hd this, sub_add_cancel_right,
      extendedCylinder_of_nonpos (by linarith), neg_neg]
  · exact extend_apply' _ _ _ fun ⟨p, hp⟩ => hr ⟨p, hp⟩

theorem absorbMap_eventuallyEq {x : M.toBordismB.carrier} {D : ℝ} (hD : 2 * d / 3 ≤ D)
    (hx : x ∉ M.toBordismB.outCollar '' {p | halfLineCoord p.1 ≤ D}) :
    absorbMap M q j₁ j₂ d =ᶠ[𝓝 x] j₁ := by
  filter_upwards [(isClosed_image_halfLineCoord_le
    M.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous D).isOpen_compl.mem_nhds hx]
    with w hw
  exact absorbMap_of_notMem hd fun ⟨p, hp, e⟩ => hw ⟨p, hp.le.trans hD, e⟩

namespace IsGluingParam

variable (h : IsGluingParam P glue N q δ)
  (hg : BordismB.IsGluing M.toBordismB N.toBordismB X j₁ j₂)
include h hg

theorem continuous_absorbMap : Continuous (absorbMap M q j₁ j₂ d) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range M.toBordismB.outCollar
  · obtain ⟨p, rfl⟩ := hx
    have he : IsOpenEmbedding M.toBordismB.outCollar :=
      M.toBordismB.isLocalDiffeomorph_outCollar.isLocalHomeomorph.isOpenEmbedding_of_injective
        M.toBordismB.injective_outCollar
    refine he.continuousAt_iff.1 (Continuous.continuousAt ?_)
    rw [show absorbMap M q j₁ j₂ d ∘ M.toBordismB.outCollar = _ from
      Function.extend_comp M.toBordismB.injective_outCollar _ _]
    exact (h.continuous_extendedCylinder hg).comp ((continuous_const.sub
      ((contDiff_absorbDepth d).continuous.comp
        (continuous_halfLineCoord.comp continuous_fst))).prodMk continuous_snd)
  · exact hg.continuous_left.continuousAt.congr_of_eventuallyEq
      (absorbMap_eventuallyEq hd le_rfl fun ⟨p, _, e⟩ => hx ⟨p, e⟩)

theorem surjective_absorbMap : Surjective (absorbMap M q j₁ j₂ d) := by
  intro x
  have key : ∀ v : ℝ, v ≤ 1 → ∀ y, ∃ w, absorbMap M q j₁ j₂ d w =
      extendedCylinder M q j₁ j₂ (v, y) := fun v hv y => by
    obtain ⟨s, hs, hs0⟩ := exists_absorbDepth_eq hd (1 - v)
    exact ⟨M.toBordismB.outCollar (halfLineMk s, y),
      by rw [absorbMap_collar (hs0 (by linarith)), hs, sub_sub_cancel]⟩
  rcases (Set.ext_iff.1 hg.range_union x).2 trivial with ⟨w, rfl⟩ | ⟨w, rfl⟩
  · by_cases hw : w ∈ range M.toBordismB.outCollar
    · obtain ⟨s, hs, y, rfl⟩ := exists_outCollar_eq hw
      obtain ⟨w', hw'⟩ := key (-s) (by linarith) y
      exact ⟨w', hw'.trans (by rw [extendedCylinder_of_nonpos (by linarith), neg_neg])⟩
    · exact ⟨w, extend_apply' _ _ _ fun ⟨p, e⟩ => hw ⟨p, e⟩⟩
  · obtain ⟨⟨v, y⟩, hv, e⟩ := h.exists_extendedCylinder_eq hg w
    obtain ⟨w', hw'⟩ := key v hv.2 y
    exact ⟨w', hw'.trans e⟩

/-- **Only the caps on the end are identified.** -/
theorem absorbMap_eq_iff (a b : M.toBordismB.carrier) :
    absorbMap M q j₁ j₂ d a = absorbMap M q j₁ j₂ d b ↔ a = b ∨ ∃ y y',
      a = M.toBordismB.outEnd y ∧ b = M.toBordismB.outEnd y' ∧ P.Identified y y' := by
  have hz : ∀ {s : ℝ}, 0 ≤ s → absorbDepth d s = 0 → s = 0 := fun hs e =>
    le_antisymm (e ▸ le_absorbDepth d _) hs
  have h1 : ∀ s : ℝ, 0 ≤ s → 1 - absorbDepth d s ≤ 1 := fun s hs => by
    linarith [le_absorbDepth d s]
  refine ⟨fun e => ?_, ?_⟩
  · -- a value off the collar is met by no value in the collar
    have cross : ∀ {w : M.toBordismB.carrier}, w ∉ range M.toBordismB.outCollar →
        ∀ {s : ℝ}, 0 ≤ s → ∀ y, j₁ w ≠ extendedCylinder M q j₁ j₂ (1 - absorbDepth d s, y) := by
      intro w hw s hs y e
      rcases le_or_gt (1 - absorbDepth d s) 0 with hv | hv
      · rw [extendedCylinder_of_nonpos hv] at e
        exact hw ⟨_, (hg.injective_left e).symm⟩
      · rw [h.extendedCylinder_of_nonneg hg hv.le] at e
        obtain ⟨y', hy', -⟩ := (hg.eq_iff _ _).1 e
        exact hw ⟨_, hy'.symm⟩
    by_cases ha : a ∈ range M.toBordismB.outCollar <;>
      by_cases hb : b ∈ range M.toBordismB.outCollar
    · obtain ⟨s, hs, y, rfl⟩ := exists_outCollar_eq ha
      obtain ⟨t, ht, z, rfl⟩ := exists_outCollar_eq hb
      rw [absorbMap_collar hs, absorbMap_collar ht,
        h.extendedCylinder_eq_iff hg (h1 s hs) (h1 t ht)] at e
      rcases e with e | ⟨e₁, e₂, hid⟩
      · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
        have := (strictMono_absorbDepth hd).injective (sub_right_injective e₁)
        exact .inl (by rw [this, show y = z from e₂])
      · obtain rfl := hz hs (by linarith)
        obtain rfl := hz ht (by linarith)
        exact .inr ⟨y, z, rfl, rfl, hid⟩
    · obtain ⟨s, hs, y, rfl⟩ := exists_outCollar_eq ha
      rw [absorbMap_collar hs, show absorbMap M q j₁ j₂ d b = j₁ b from
        extend_apply' _ _ _ fun ⟨p, e⟩ => hb ⟨p, e⟩] at e
      exact absurd e.symm (cross hb hs y)
    · obtain ⟨t, ht, z, rfl⟩ := exists_outCollar_eq hb
      rw [absorbMap_collar ht, show absorbMap M q j₁ j₂ d a = j₁ a from
        extend_apply' _ _ _ fun ⟨p, e⟩ => ha ⟨p, e⟩] at e
      exact absurd e (cross ha ht z)
    · rw [show absorbMap M q j₁ j₂ d a = j₁ a from extend_apply' _ _ _ fun ⟨p, e⟩ => ha ⟨p, e⟩,
        show absorbMap M q j₁ j₂ d b = j₁ b from extend_apply' _ _ _ fun ⟨p, e⟩ => hb ⟨p, e⟩]
        at e
      exact .inl (hg.injective_left e)
  · rintro (rfl | ⟨y, y', rfl, rfl, hid⟩)
    · rfl
    · show absorbMap M q j₁ j₂ d (M.toBordismB.outCollar (halfLineMk 0, y)) =
        absorbMap M q j₁ j₂ d (M.toBordismB.outCollar (halfLineMk 0, y'))
      rw [absorbMap_collar le_rfl, absorbMap_collar le_rfl,
        h.extendedCylinder_eq_iff hg (h1 0 le_rfl) (h1 0 le_rfl),
        absorbDepth_of_le hd (by linarith), sub_zero]
      exact .inr ⟨rfl, rfl, hid⟩

/-- Near the end the depth is kept. -/
theorem absorbMap_of_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ d / 3) (hs1 : s ≤ 1)
    (y : S.surface.carrier) :
    absorbMap M q j₁ j₂ d (M.toBordismB.outCollar (halfLineMk s, y)) =
      j₂ (q (projIcc (0 : ℝ) 1 zero_le_one (1 - s), y)) := by
  rw [absorbMap_collar hs, absorbDepth_of_le hd hs',
    h.extendedCylinder_of_nonneg hg (by linarith)]

theorem absorbMap_outEnd {y : S.surface.carrier} (hy : y ∉ P.openCaps) :
    absorbMap M q j₁ j₂ d (M.toBordismB.outEnd y) = X.outEnd (glue y) := by
  obtain ⟨e, he, hec⟩ := hg.exists_outCollar
  show absorbMap M q j₁ j₂ d (M.toBordismB.outCollar (halfLineMk 0, y)) = _
  rw [h.absorbMap_of_le hd hg le_rfl (by linarith) zero_le_one, sub_zero, projIcc_right,
    h.outEnd y hy]
  exact hec (halfLineMk 0, glue y)
    (show halfLineCoord (halfLineMk 0) < e by rwa [halfLineCoord_mk_of_nonneg le_rfl])

/-- Where the cylinder follows the outgoing collar, so does the map. -/
theorem absorbMap_product {p : T.surface.carrier}
    (hp : ∃ r > (0 : ℝ), ∀ᶠ w in 𝓝 p, ∃ y, y ∉ P.closedCaps ∧ glue y = w ∧
      ∀ t : Icc (0 : ℝ) 1, 1 - r < t →
        q (t, y) = N.toBordismB.outCollar (halfLineMk (1 - (t : ℝ)), w)) :
    ∃ r > (0 : ℝ), ∀ᶠ w in 𝓝 p, ∃ y, y ∉ P.closedCaps ∧ glue y = w ∧ ∀ t, 0 ≤ t → t < r →
      absorbMap M q j₁ j₂ d (M.toBordismB.outCollar (halfLineMk t, y)) =
        X.outCollar (halfLineMk t, w) := by
  obtain ⟨r, hr, hev⟩ := hp
  obtain ⟨e, he, hec⟩ := hg.exists_outCollar
  refine ⟨min (min r e) (min (d / 3) 1), lt_min (lt_min hr he) (lt_min (by linarith) one_pos), ?_⟩
  filter_upwards [hev] with w hw
  obtain ⟨y, hy, hyw, hq⟩ := hw
  refine ⟨y, hy, hyw, fun t ht htr => ?_⟩
  simp only [lt_min_iff] at htr
  rw [h.absorbMap_of_le hd hg ht htr.2.1.le htr.2.2.le, hq _ (by
    rw [projIcc_of_mem _ ⟨by linarith [htr.2.2], by linarith⟩]; linarith [htr.1.1]),
    projIcc_of_mem _ ⟨by linarith [htr.2.2], by linarith⟩]
  simp only [sub_sub_cancel]
  exact hec (halfLineMk t, w) (show halfLineCoord (halfLineMk t) < e by
    rw [halfLineCoord_mk_of_nonneg ht]; exact htr.1.2)

/-- **In the collar it is a local diffeomorphism**, at the bottom of the cylinder over the points
near which this follows the incoming collar. -/
theorem isLocalDiffeomorphAt_absorbMap_collar {s : ℝ} (hs : 0 < s) {y : S.surface.carrier}
    (hy : absorbDepth d s = 1 → ∃ r > (0 : ℝ), ∀ᶠ y' in 𝓝 y, ∀ t : Icc (0 : ℝ) 1, (t : ℝ) < r →
      q (t, y') = N.toBordismB.inCollar (halfLineMk (t : ℝ), y')) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (absorbMap M q j₁ j₂ d)
      (M.toBordismB.outCollar (halfLineMk s, y)) := by
  have hι := (isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) (J := 𝓡 2) (p := (s, y))
    (by simpa using hs)).comp _ _ (M.toBordismB.isLocalDiffeomorph_outCollar _)
  have h' := ((isLocalDiffeomorphAt_absorbHeight hd (s, y)).comp _ _
    (h.isLocalDiffeomorphAt_extendedCylinder hg
      (v := 1 - absorbDepth d s) (y := y) (by linarith [le_absorbDepth d s])
      fun e => hy (by linarith))).congr_of_eventuallyEq (f' :=
      absorbMap M q j₁ j₂ d ∘ M.toBordismB.outCollar ∘ fun z : ℝ × S.surface.carrier =>
        (halfLineMk (0 + z.1), z.2)) (by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show 0 < ((s, y) : ℝ × S.surface.carrier).1 from hs)] with z hz
    simp only [Function.comp_apply, zero_add]
    exact absorbMap_collar (le_of_lt hz) z.2)
  simpa using isLocalDiffeomorphAt_of_comp_right hι h'

/-- **Smooth across the discs at a signed depth**, while the cylinder is not left. -/
theorem isLocalDiffeomorphAt_signedCollar {i : Fin P.num} {x : ℝ} {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ ball 0 1) (hx : absorbDepth d |x| < 1) (hd1 : d < 3)
    (hdisc : x = 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (P.signedSide q i) (0, w)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ (2 + 1)) ∞
      (fun z => absorbMap M q j₁ j₂ d (P.signedCollar M i z)) (x, w) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · have hout : P.signedSide q i ((0 : ℝ), w) ∉
        N.toBordismB.inCollar '' {p | p.1.1 0 = 0} := by
      rintro ⟨⟨t, y⟩, hp, e⟩
      have ht : t = halfLineMk 0 :=
        halfLine_ext (hp.trans (halfLineCoord_mk_of_nonneg le_rfl).symm)
      subst ht
      rw [ArcPairs.signedSide, P.capSide_eq_depth] at e
      have e' := h.eq_of_lt_one (a := (⟨0, left_mem_Icc.2 zero_le_one⟩, y)) (by norm_num)
        ((h.inEnd y).trans e)
      have := congrArg (fun a : Icc (0 : ℝ) 1 × S.surface.carrier => (a.1 : ℝ)) e'
      simp [ArcPairs.capDepth] at this
    refine ((hdisc rfl).comp _ _ (hg.isLocalDiffeomorphAt_right _ hout)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds
      (show -(d / 3) < (0 : ℝ) by linarith) (show (0 : ℝ) < d / 3 by linarith))] with z hz
    have hz' : |z.1| ≤ d / 3 := abs_le.2 ⟨hz.1.le, hz.2.le⟩
    rw [ArcPairs.signedCollar, h.absorbMap_of_le hd hg (abs_nonneg _) hz' (by linarith)]
    simp only [Function.comp_apply, ArcPairs.signedSide, P.capSide_eq_depth]
    rfl
  · -- off the disc one side is seen
    obtain ⟨e, b, he, hpos, hside⟩ : ∃ (e : ℝ) (b : Bool), (e = 1 ∨ e = -1) ∧ 0 < e * x ∧
        ∀ y : ℝ, 0 < e * y → |y| = e * y ∧ decide (0 ≤ y) = b := by
      rcases lt_or_gt_of_ne hx0 with hneg | hpos
      · exact ⟨-1, false, .inr rfl, by linarith, fun y hy => ⟨by
          rw [abs_of_neg (by linarith)]; ring, decide_eq_false (by linarith)⟩⟩
      · exact ⟨1, true, .inl rfl, by linarith, fun y hy => ⟨by
          rw [abs_of_pos (by linarith)]; ring, decide_eq_true (by linarith)⟩⟩
    have hscale : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun y : ℝ => e * y) x := by
      have he0 : e ≠ 0 := by rcases he with rfl | rfl <;> norm_num
      exact ((ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ)
        (Units.mk0 e he0)).toDiffeomorph).isLocalDiffeomorph x
    have hpair := hscale.prodMap (ArcPairs.isLocalDiffeomorphAt_capCoord (i := i) (b := b) hw)
    obtain ⟨habs, hb⟩ := hside x hpos
    have hcomp := (hpair.comp _ _ ((isLocalDiffeomorphAt_prod_halfLineMk_add (a := 0) (J := 𝓡 2)
      (p := (e * x, P.capCoord i b w)) (by simpa using hpos)).comp _ _
        (M.toBordismB.isLocalDiffeomorph_outCollar _))).comp _ _
      (show IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (absorbMap M q j₁ j₂ d)
        (M.toBordismB.outCollar (halfLineMk (0 + e * x), P.capCoord i b w)) by
      rw [zero_add]
      exact h.isLocalDiffeomorphAt_absorbMap_collar hd hg hpos
        fun e1 => absurd (habs ▸ e1) hx.ne)
    have hfin := hcomp.congr_of_eventuallyEq
      (f' := fun z => absorbMap M q j₁ j₂ d (P.signedCollar M i z)) (by
    filter_upwards [continuous_fst.continuousAt.eventually
      ((isOpen_lt continuous_const (continuous_const.mul continuous_id)).mem_nhds hpos)] with z hz
    obtain ⟨ha, hb⟩ := hside z.1 hz
    simp [ArcPairs.signedCollar, ha, hb])
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hfin
    exact hfin

end IsGluingParam

end DefectTQFT.FRS

end
