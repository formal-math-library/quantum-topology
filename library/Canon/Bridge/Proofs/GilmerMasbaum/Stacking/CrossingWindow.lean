/-
The window of one crossing of two upright strands of the standard handlebody.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Stacking.UprightMove
import Canon.Other.Proofs.Lemmas.Skein.Encircling.CrossingChart
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.Smoothing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SlabWindow
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Resolving a crossing of an upright link

Near a level of the plane let an upright link consist of a straight strand at height `7/16` and of
a slanted one at height `9/16` that passes over it.  Its class is `A` times that of the link with
the two arcs running along the level direction plus `A⁻¹` times that of the link with the two arcs
turning back.

## Main definitions

* `Canon.BHMVPlanar.windowChart`: the chart at the crossing;
* `Canon.BHMVPlanar.passArc`, `Canon.BHMVPlanar.turnArc`: the arcs of the smoothings in the plane.

## Main results

* `Canon.BHMVPlanar.IsUpright.exists_resolved`
-/

noncomputable section

open Set Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (IsPositiveEmbedding modelBox smoothingWidth crossingModel smoothingModelA smoothingModelB
  boxMap vertical bend)
open Skein.LineKink (Space)
open Skein.Encircling (crossingChart crossingHeight IsCrossing)

/-- The coordinates of a window shifted to a centre, with the heights doubled above `7/16`. -/
def windowShift (x₀ y₀ : ℝ) (q : Space) : Space := !₂[x₀ + q 0, y₀ + q 1, 7 / 16 + 2 * q 2]

/-- The chart at the crossing: in the cube the straight strand is the second axis and the slanted
one, of slope `κ`, the first. -/
def windowChart (x₀ y₀ κ δ : ℝ) : Space → Space :=
  windowShift x₀ y₀ ∘ crossingChart true 1 κ δ 0 0 ∘ boxMap 1 1

variable {x₀ y₀ κ δ : ℝ}

private lemma contDiff_windowShift : ContDiff ℝ ∞ (windowShift x₀ y₀) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [windowShift] <;> fun_prop

private lemma fderiv_windowShift (p v : Space) :
    fderiv ℝ (windowShift x₀ y₀) p v = !₂[v 0, v 1, 2 * v 2] := by
  have hd := ((contDiff_windowShift (x₀ := x₀) (y₀ := y₀)).differentiable (by simp) p).hasFDerivAt
  have hi : ∀ (i : Fin 3) (D : Space →L[ℝ] ℝ),
      HasFDerivAt (fun z => windowShift x₀ y₀ z i) D p →
      fderiv ℝ (windowShift x₀ y₀) p v i = D v := fun i D hD =>
    congrArg (fun T : Space →L[ℝ] ℝ => T v)
      (((EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp p hd).unique hD)
  ext i
  fin_cases i
  · exact hi 0 _ ((EuclideanSpace.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_add x₀)
  · exact hi 1 _ ((EuclideanSpace.proj (1 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_add y₀)
  · exact hi 2 _ (((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.const_mul
      2).const_add (7 / 16))

/-- The window is small enough for the chart. -/
structure IsWindow (κ δ : ℝ) : Prop where
  slope_pos : 0 < κ
  pos : 0 < δ
  fst_lt : κ * δ < 1
  snd_lt : 2 * δ < 1

lemma IsWindow.isCrossing (h : IsWindow κ δ) : IsCrossing true 1 κ δ 0 0 :=
  ⟨.inl rfl, h.pos, by simpa using h.slope_pos,
    by simpa [abs_of_pos h.slope_pos] using h.fst_lt, by simpa using h.snd_lt⟩

lemma contDiff_windowChart : ContDiff ℝ ∞ (windowChart x₀ y₀ κ δ) :=
  contDiff_windowShift.comp (Skein.Encircling.contDiff_crossingChart.comp
    (Skein.contDiff_boxMap 1 1))

/-- The chart is a positive embedding of space into itself. -/
lemma isPositiveEmbedding_windowChart (h : IsWindow κ δ) :
    IsPositiveEmbedding (standardOrientation 3) (windowChart x₀ y₀ κ δ) := by
  have hb : ContDiff ℝ ∞ (boxMap 1 1) := Skein.contDiff_boxMap 1 1
  have hc : ContDiff ℝ ∞ (crossingChart true 1 κ δ 0 0) := Skein.Encircling.contDiff_crossingChart
  have hs : ContDiff ℝ ∞ (windowShift x₀ y₀) := contDiff_windowShift
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving contDiff_windowChart.contMDiff ?_ ?_
  · refine Injective.comp (fun p q e => ?_)
      (h.isCrossing.injective.comp (Skein.injective_boxMap one_ne_zero one_ne_zero))
    ext i
    have := congrArg (fun z : Space => z i) e
    fin_cases i <;> simpa [windowShift] using this
  have hbo : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (boxMap 1 1) := fun p => by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv,
      Skein.fderiv_boxMap_apply]
    exact mul_pos (mul_pos (Skein.Torus.deriv_squash_pos _) (Skein.Torus.deriv_squash_pos _))
      (Skein.Torus.deriv_squash_pos _)
  have hso : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      (windowShift x₀ y₀) := fun p => by
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, Skein.Closure.differential_eq_fderiv, fderiv_windowShift]
  exact hso.comp (h.isCrossing.isOrientationPreserving.comp hbo
    (hc.contMDiff.mdifferentiable (by simp)) (hb.contMDiff.mdifferentiable (by simp)))
    (hs.contMDiff.mdifferentiable (by simp))
    ((hc.comp hb).contMDiff.mdifferentiable (by simp))

lemma windowChart_zero (p : Space) :
    windowChart x₀ y₀ κ δ p 0 = x₀ + κ * δ * Skein.Torus.squash (p 0) := by
  simp [windowChart, windowShift, crossingChart, boxMap]

lemma windowChart_one (p : Space) : windowChart x₀ y₀ κ δ p 1 =
    y₀ + δ * (Skein.Torus.squash (p 0) + Skein.Torus.squash (p 1)) := by
  simp [windowChart, windowShift, crossingChart, boxMap]

lemma windowChart_two (p : Space) : windowChart x₀ y₀ κ δ p 2 = 9 / 16 +
    2 * crossingHeight (Skein.Torus.squash (p 2) - bend (Skein.Torus.squash (p 0) ^ 2)) := by
  simp [windowChart, windowShift, crossingChart, boxMap, Skein.Encircling.upperHeight]
  ring

/-- In the cube the chart is the affine map of the plane coordinates. -/
lemma windowChart_of_mem {p : Space} (hp : p ∈ modelBox) :
    windowChart x₀ y₀ κ δ p = !₂[x₀ + κ * δ * p 0, y₀ + δ * (p 0 + p 1),
      9 / 16 + 2 * crossingHeight (p 2 - bend (p 0 ^ 2))] := by
  ext i
  fin_cases i <;> simp [windowChart_zero, windowChart_one, windowChart_two,
    Skein.Torus.squash_eq_self (hp _).le]

/-- The bounds of the chart. -/
lemma windowChart_bounds (hκ : 0 < κ) (hδ : 0 < δ) (p : Space) :
    |windowChart x₀ y₀ κ δ p 0 - x₀| < 3 * (κ * δ) ∧
      |windowChart x₀ y₀ κ δ p 1 - y₀| < 6 * δ ∧
      windowChart x₀ y₀ κ δ p 2 ∈ Ioo (0 : ℝ) 1 := by
  rw [windowChart_zero, windowChart_one, windowChart_two]
  obtain ⟨a, b⟩ := abs_lt.1 (Skein.Torus.squash_abs_lt (p 0))
  obtain ⟨c, d⟩ := abs_lt.1 (Skein.Torus.squash_abs_lt (p 1))
  obtain ⟨e, f⟩ := abs_lt.1 (Skein.Encircling.abs_crossingHeight_lt
    (Skein.Torus.squash (p 2) - bend (Skein.Torus.squash (p 0) ^ 2)))
  have := mul_pos hκ hδ
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-- Near the heights of the models the chart keeps the framing upright. -/
lemma fderiv_windowChart_vertical {p : Space} (hp : p ∈ modelBox)
    (hp' : |p 2 - bend (p 0 ^ 2)| < 1 / 15) :
    fderiv ℝ (windowChart x₀ y₀ κ δ) p vertical = !₂[0, 0, 2] := by
  have hb := (Skein.contDiff_boxMap (1 : ℝ) 1).differentiable (by simp)
  have hc : Differentiable ℝ (crossingChart true 1 κ δ 0 0) :=
    Skein.Encircling.contDiff_crossingChart.differentiable (n := ∞) (by simp)
  have hs := (contDiff_windowShift (x₀ := x₀) (y₀ := y₀)).differentiable (by simp)
  have hv : fderiv ℝ (boxMap 1 1) p vertical = vertical := by
    rw [Skein.fderiv_boxMap_apply]
    ext i
    fin_cases i <;> simp [vertical, Skein.Torus.deriv_squash_eq_one (hp _)]
  have he : boxMap 1 1 p = p := by
    rw [Skein.boxMap_of_mem hp]
    ext i
    fin_cases i <;> simp
  rw [windowChart, fderiv_comp p (hs _) ((hc _).comp p (hb p)), fderiv_comp p (hc _) (hb p)]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hv, he,
    IsCrossing.fderiv_vertical hp', fderiv_windowShift]
  ext i
  fin_cases i <;> simp [vertical]

/-- The arcs of the smoothing that follows the levels, in the plane. -/
def passArc (x₀ y₀ κ δ : ℝ) (σ : ℝ) (y : ℝ) : ℝ :=
  x₀ + κ * δ * (((y - y₀) / δ + σ * smoothingWidth ((y - y₀) / δ)) / 2)

/-- The arcs of the smoothing that turns back, in the plane. -/
def turnArc (x₀ y₀ κ δ : ℝ) (σ : ℝ) (t : ℝ) : ℝ × ℝ :=
  (x₀ + κ * δ * ((t + σ * smoothingWidth t) / 2), y₀ + δ * (σ * smoothingWidth t))

lemma smoothingWidth_lt_one {w : ℝ} (h : |w| < 1) : smoothingWidth w < 1 := by
  rcases le_or_gt (1 / 2) |w| with h' | h'
  · rwa [Skein.smoothingWidth_of_half_le_abs h']
  · linarith [Skein.smoothingWidth_le_abs_add w]

lemma mem_modelBox_of_sums {p : Space} {s t : ℝ} (hs : p 0 + p 1 = s) (ht : p 0 - p 1 = t)
    (hs' : |s| < 1) (ht' : |t| < 1) (h2 : p 2 = 0) : p ∈ modelBox := by
  obtain ⟨a, b⟩ := abs_lt.1 hs'
  obtain ⟨c, d⟩ := abs_lt.1 ht'
  intro i
  fin_cases i
  · exact abs_lt.2 ⟨by simp only [Fin.zero_eta]; linarith,
      by simp only [Fin.zero_eta]; linarith⟩
  · exact abs_lt.2 ⟨by simp only [Fin.mk_one]; linarith, by simp only [Fin.mk_one]; linarith⟩
  · simp [h2]

lemma not_mem_modelBox_of_sum_eq {p : Space} {w : ℝ} (hw : 1 ≤ |w|)
    (h : |p 0 + p 1| = |w| ∧ p 0 - p 1 = w ∨ |p 0 - p 1| = |w| ∧ p 0 + p 1 = w) :
    p ∉ modelBox := fun hp => by
  obtain ⟨a, b⟩ := abs_lt.1 (hp 0)
  obtain ⟨c, d⟩ := abs_lt.1 (hp 1)
  rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
  · rcases abs_eq_abs.1 e with e | e <;> rcases le_abs.1 hw with hw | hw <;> linarith

/-- The shadow of the smoothing along the levels. -/
lemma mem_shadow_smoothingModelA (hδ : δ ≠ 0) {q : ℝ × ℝ} :
    q ∈ (fun p : Space => (p 0, p 1)) ''
        (windowChart x₀ y₀ κ δ '' (smoothingModelA ∩ modelBox)) ↔
      |(q.2 - y₀) / δ| < 1 ∧ (q.1 = passArc x₀ y₀ κ δ 1 q.2 ∨
        q.1 = passArc x₀ y₀ κ δ (-1) q.2) := by
  constructor
  · rintro ⟨_, ⟨p, ⟨hA, hp⟩, rfl⟩, rfl⟩
    obtain ⟨hA, -⟩ := Skein.mem_smoothingModelA_iff.1 hA
    have hw : (windowChart x₀ y₀ κ δ p 1 - y₀) / δ = p 0 + p 1 := by
      simp [windowChart_of_mem hp, hδ]
    refine ⟨?_, ?_⟩
    · show |(windowChart x₀ y₀ κ δ p 1 - y₀) / δ| < 1
      rw [hw]
      by_contra hge
      rw [not_lt] at hge
      refine not_mem_modelBox_of_sum_eq hge (.inr ⟨?_, rfl⟩) hp
      rw [hA, Skein.smoothingWidth_of_half_le_abs (by linarith)]
    · rcases (abs_eq (Skein.smoothingWidth_pos _).le).1 hA with h | h
      · refine .inl ?_
        show windowChart x₀ y₀ κ δ p 0 = passArc _ _ _ _ _ (windowChart x₀ y₀ κ δ p 1)
        rw [passArc, hw]
        simp [windowChart_of_mem hp]
        exact .inl (by linarith)
      · refine .inr ?_
        show windowChart x₀ y₀ κ δ p 0 = passArc _ _ _ _ _ (windowChart x₀ y₀ κ δ p 1)
        rw [passArc, hw]
        simp [windowChart_of_mem hp]
        exact .inl (by linarith)
  · rintro ⟨hw, h⟩
    obtain ⟨σ, hσ, h⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ q.1 = passArc x₀ y₀ κ δ σ q.2 :=
      h.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
    set w := (q.2 - y₀) / δ with hwd
    set p : Space := !₂[(w + σ * smoothingWidth w) / 2, (w - σ * smoothingWidth w) / 2, 0]
    have hd : |σ * smoothingWidth w| < 1 := by
      rcases hσ with rfl | rfl <;>
        simpa [abs_of_pos (Skein.smoothingWidth_pos w)] using smoothingWidth_lt_one hw
    have hp : p ∈ modelBox := mem_modelBox_of_sums (s := w) (t := σ * smoothingWidth w)
      (by simp [p]; ring) (by simp [p]; ring) hw hd (by simp [p])
    refine ⟨_, ⟨p, ⟨Skein.mem_smoothingModelA_iff.2 ⟨?_, by simp [p]⟩, hp⟩, rfl⟩, Prod.ext ?_ ?_⟩
    · rw [show p 0 + p 1 = w by simp [p]; ring, show p 0 - p 1 = σ * smoothingWidth w by
        simp [p]; ring]
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (Skein.smoothingWidth_pos w)]
    · show windowChart x₀ y₀ κ δ p 0 = q.1
      rw [h, passArc, ← hwd]
      simp [windowChart_of_mem hp, p]
    · show windowChart x₀ y₀ κ δ p 1 = q.2
      rw [windowChart_of_mem hp]
      simp [p]
      rw [show (w + σ * smoothingWidth w) / 2 + (w - σ * smoothingWidth w) / 2 = w by ring, hwd,
        mul_div_cancel₀ _ hδ]
      ring

/-- The shadow of the smoothing that turns back. -/
lemma mem_shadow_smoothingModelB {q : ℝ × ℝ} :
    q ∈ (fun p : Space => (p 0, p 1)) ''
        (windowChart x₀ y₀ κ δ '' (smoothingModelB ∩ modelBox)) ↔
      q ∈ turnArc x₀ y₀ κ δ 1 '' Ioo (-1) 1 ∪ turnArc x₀ y₀ κ δ (-1) '' Ioo (-1) 1 := by
  constructor
  · rintro ⟨_, ⟨p, ⟨hB, hp⟩, rfl⟩, rfl⟩
    obtain ⟨hB, -⟩ := Skein.mem_smoothingModelB_iff.1 hB
    have ht : p 0 - p 1 ∈ Ioo (-1 : ℝ) 1 := by
      refine abs_lt.1 ?_
      by_contra hge
      rw [not_lt] at hge
      refine not_mem_modelBox_of_sum_eq hge (.inl ⟨?_, rfl⟩) hp
      rw [hB, Skein.smoothingWidth_of_half_le_abs (by linarith)]
    rcases (abs_eq (Skein.smoothingWidth_pos _).le).1 hB with h | h
    · refine .inl ⟨_, ht, ?_⟩
      simp [windowChart_of_mem hp, turnArc, ← h]
    · refine .inr ⟨_, ht, ?_⟩
      simp [windowChart_of_mem hp, turnArc, ← h]
  · intro h
    obtain ⟨σ, hσ, t, ht, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∃ t ∈ Ioo (-1 : ℝ) 1, turnArc x₀ y₀ κ δ σ t = q :=
      h.elim (fun h => ⟨1, .inl rfl, h⟩) fun h => ⟨-1, .inr rfl, h⟩
    have ht' : |t| < 1 := abs_lt.2 ht
    set p : Space := !₂[(t + σ * smoothingWidth t) / 2, (σ * smoothingWidth t - t) / 2, 0]
    have hd : |σ * smoothingWidth t| < 1 := by
      rcases hσ with rfl | rfl <;>
        simpa [abs_of_pos (Skein.smoothingWidth_pos t)] using smoothingWidth_lt_one ht'
    have hp : p ∈ modelBox := mem_modelBox_of_sums (s := σ * smoothingWidth t) (t := t)
      (by simp [p]; ring) (by simp [p]; ring) hd ht' (by simp [p])
    refine ⟨_, ⟨p, ⟨Skein.mem_smoothingModelB_iff.2 ⟨?_, by simp [p]⟩, hp⟩, rfl⟩, Prod.ext ?_ ?_⟩
    · rw [show p 0 - p 1 = t by simp [p]; ring, show p 0 + p 1 = σ * smoothingWidth t by
        simp [p]; ring]
      rcases hσ with rfl | rfl <;> simp [abs_of_pos (Skein.smoothingWidth_pos t)]
    · show windowChart x₀ y₀ κ δ p 0 = _
      simp [windowChart_of_mem hp, p, turnArc]
    · show windowChart x₀ y₀ κ δ p 1 = _
      simp [windowChart_of_mem hp, p, turnArc]
      exact .inl (by ring)

variable {g : ℕ} {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])} {S : Set Space}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **Resolving a crossing.** An upright link that in a window consists of a straight strand and of
a slanted one above it is resolved into two upright links that agree with it outside the cube of
the window and carry the models of the smoothings inside. -/
theorem IsUpright.exists_resolved (hL : IsUpright L S) (hw : IsWindow κ δ)
    (hreg : ∀ q : ℝ × ℝ, |q.1 - x₀| < 3 * (κ * δ) → |q.2 - y₀| < 6 * δ → q ∈ planarRegion g)
    (hS : ∀ q : Space, |q 0 - x₀| < κ * δ → |q 1 - y₀| < 2 * δ →
      (q ∈ S ↔ q 0 = x₀ ∧ q 2 = 7 / 16 ∨ q 0 = x₀ + κ * (q 1 - y₀) ∧ q 2 = 9 / 16)) :
    ∃ LA LB : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      IsUpright LA (S \ windowChart x₀ y₀ κ δ '' modelBox ∪
          windowChart x₀ y₀ κ δ '' (smoothingModelA ∩ modelBox)) ∧
        IsUpright LB (S \ windowChart x₀ y₀ κ δ '' modelBox ∪
          windowChart x₀ y₀ κ δ '' (smoothingModelB ∩ modelBox)) ∧
        SkeinModule.mk (standardHandlebodyOrientation [g]) R A L =
          (A : R) • SkeinModule.mk _ R A LA +
            ((A⁻¹ : Rˣ) : R) • SkeinModule.mk _ R A LB := by
  set ψ := windowChart x₀ y₀ κ δ
  have hmem : ∀ p, ψ p ∈ standardHandlebodyUnion [g] := fun p => by
    obtain ⟨a, b, c⟩ := windowChart_bounds (x₀ := x₀) (y₀ := y₀) hw.slope_pos hw.pos p
    exact mem_union_singleton.2 ⟨hreg (ψ p 0, ψ p 1) a b, c⟩
  let φ : Space → standardHandlebodyUnion [g] := fun p => ⟨ψ p, hmem p⟩
  have hψ := isPositiveEmbedding_windowChart (x₀ := x₀) (y₀ := y₀) hw
  have hs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := fun p =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ φ univ p).1 (hψ.2.1 p)
  have hφ : IsPositiveEmbedding (standardHandlebodyOrientation [g]) φ := by
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving hs
      (fun a b e => hψ.1.injective (congrArg Subtype.val e)) fun p => ?_
    exact PreservesOrientationAt.of_comp_left (o'' := standardOrientation 3) (g := Subtype.val)
      (isOrientationPreserving_standardHandlebodyOrientation [g] _)
      (hψ.isOrientationPreserving p)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))
  set tv := tangentMap (𝓡 3) (𝓡 3) (Subtype.val : standardHandlebodyUnion [g] → Space)
  have hinj : Injective tv := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective :
      Injective (Subtype.val : standardHandlebodyUnion [g] → Space))
    fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) p).1
  -- the models in space
  have hpiece : ∀ {M : Set Space}, (∀ p ∈ M ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15) →
      tv '' Skein.localPiece φ M = upright '' (ψ '' (M ∩ modelBox)) := fun {M} hM => by
    rw [Skein.localPiece, image_image, image_image]
    refine image_congr fun p hp => ?_
    refine (tangentMap_comp_at (g := Subtype.val) (f := φ) (⟨p, vertical⟩ : TangentBundle (𝓡 3) Space)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (hs.mdifferentiableAt (by simp))).symm.trans ?_
    refine TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (Subtype.val ∘ φ) p vertical = (!₂[0, 0, 2] : Space)
    rw [mfderiv_eq_fderiv]
    exact fderiv_windowChart_vertical hp.2 (hM p hp)
  have hflat : ∀ {M : Set Space}, (∀ p ∈ M, p 2 = 0) →
      ∀ p ∈ M ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15 := fun hM p hp => by
    rw [hM p hp.1]
    exact Skein.Encircling.bend_sq_mem _
  have hcross : ∀ p ∈ crossingModel ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15 := by
    rintro p ⟨⟨-, h⟩ | ⟨h, h'⟩, -⟩
    · rw [h, sub_self]; norm_num
    · rw [h, h']; exact Skein.Encircling.bend_sq_mem 0
  have hbend : bend (0 ^ 2) = 1 / 16 := by
    simp [bend, Real.smoothTransition.one_of_one_le]
  -- the crossing
  have hin : S ∩ ψ '' modelBox = ψ '' (crossingModel ∩ modelBox) := by
    have key : ∀ p ∈ modelBox, ψ p ∈ S ↔ p ∈ crossingModel := fun p hp => by
      have e : ψ p = _ := windowChart_of_mem hp
      have hκδ : 0 < κ * δ := mul_pos hw.slope_pos hw.pos
      have hh : ∀ a : ℝ, |a| ≤ 1 / 15 →
          (crossingHeight (p 2 - bend (p 0 ^ 2)) = a ↔ p 2 - bend (p 0 ^ 2) = a) := fun a ha => by
        conv_lhs => rw [← Skein.Encircling.crossingHeight_eq_self ha]
        exact Skein.Encircling.crossingHeight_injective.eq_iff
      rw [hS (ψ p)]
      · rw [e]
        simp only [crossingModel, mem_union, mem_ofPred_eq]
        simp [hκδ.ne']
        rw [or_comm]
        refine or_congr ⟨fun ⟨h, h'⟩ => ⟨?_, ?_⟩, fun ⟨h, h'⟩ => ⟨?_, ?_⟩⟩
          ⟨fun ⟨h, h'⟩ => ⟨h, ?_⟩, fun ⟨h, h'⟩ => ⟨h, ?_⟩⟩
        · exact (mul_left_cancel₀ hκδ.ne' (by linarith : κ * δ * p 1 = κ * δ * 0))
        · linarith [(hh 0 (by norm_num)).1 (by linarith)]
        · rw [h]; ring
        · rw [h', sub_self, (Skein.Encircling.crossingHeight_eq_self (t := 0) (by norm_num))]
        · have := (hh (-(1 / 16)) (by norm_num)).1 (by linarith)
          rw [h, hbend] at this
          linarith
        · rw [h, h', hbend, Skein.Encircling.crossingHeight_eq_self (by norm_num)]
          norm_num
      · rw [e]
        simpa [abs_mul, abs_of_pos hw.slope_pos, abs_of_pos hw.pos] using
          mul_lt_mul_of_pos_left (hp 0) hκδ
      · rw [e]
        simp [abs_mul, abs_of_pos hw.pos]
        rw [mul_comm 2 δ]
        exact mul_lt_mul_of_pos_left
          ((abs_add_le _ _).trans_lt (by linarith [hp 0, hp 1])) hw.pos
    ext q
    constructor
    · rintro ⟨hq, p, hp, rfl⟩
      exact ⟨p, ⟨(key p hp).1 hq, hp⟩, rfl⟩
    · rintro ⟨p, ⟨hc, hp⟩, rfl⟩
      exact ⟨(key p hp).2 hc, p, hp, rfl⟩
  set K := {z ∈ L.support | z.proj ∉ φ '' modelBox}
  have hK : tv '' K = upright '' (S \ ψ '' modelBox) := by
    ext z
    constructor
    · rintro ⟨w, ⟨hw₁, hw₂⟩, rfl⟩
      obtain ⟨q, hq, e⟩ : tv w ∈ upright '' S :=
        hL.subset (by rw [inSpace, FramedLink.support_map]; exact mem_image_of_mem tv hw₁)
      refine ⟨q, ⟨hq, ?_⟩, e⟩
      rintro ⟨p, hp, rfl⟩
      exact hw₂ ⟨p, hp, Subtype.ext (congrArg TotalSpace.proj e)⟩
    · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
      have hz : upright q ∈ (inSpace L).support := hL.symm.subset (mem_image_of_mem _ hq)
      rw [inSpace, FramedLink.support_map] at hz
      obtain ⟨w, hw₁, e⟩ := hz
      refine ⟨w, ⟨hw₁, ?_⟩, e⟩
      rintro ⟨p, hp, e'⟩
      exact hn ⟨p, hp, (congrArg Subtype.val e').trans (congrArg TotalSpace.proj e)⟩
  have hC : Skein.AgreesWith φ K crossingModel L := by
    refine ⟨Set.disjoint_left.2 ?_, hinj.image_injective ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h
      exact hz.2 h
    rw [image_union, hK, hpiece hcross, ← hin, ← image_union, sdiff_union_inter]
    exact Eq.trans (FramedLink.support_map ..).symm hL
  obtain ⟨LA, LB, hA, hB⟩ := Skein.exists_kauffmanTriple hφ hC
  have hup : ∀ {M : Set Space} {L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])},
      (∀ p ∈ M ∩ modelBox, |p 2 - bend (p 0 ^ 2)| < 1 / 15) → Skein.AgreesWith φ K M L' →
      IsUpright L' (S \ ψ '' modelBox ∪ ψ '' (M ∩ modelBox)) := fun hM h => by
    rw [IsUpright, image_union, ← hK, ← hpiece hM, ← image_union, ← h.2, inSpace,
      FramedLink.support_map]
  exact ⟨LA, LB, hup (hflat fun p hp => hp.2) hA, hup (hflat fun p hp => hp.2) hB,
    SkeinModule.mk_kauffmanTriple ⟨φ, K, hφ, hC, hA, hB⟩⟩

end Canon.BHMVPlanar

end
