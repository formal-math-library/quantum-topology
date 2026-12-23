/-
The families of graphs over a winding family.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.FloerAnalysis.SURG.EndClassCurves
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.FloerAnalysis.SURG.TriangleCircles.Basic
import Canon.Lemmas.FloerAnalysis.SURG.TriangleFrame.Basic

/-!
# Graphs over the winding families

A band along the longitude, twisted with it, and the bands about the translates of the other
cores are disjoint bands whose cores are a winding family.  The graphs in them are curve families
that do not disconnect the surface.  Graphs over winding families with different turns meet only
on circles with one index and at one angle.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand`: the band along the longitude.
* `FloerAnalysis.Surgery.WindingFrame.windingBand`: the bands about the winding family.
* `FloerAnalysis.Surgery.WindingFrame.graphFamily`: the graphs in them.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.windingBand_disjoint`: the bands.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.isPreconnected_graphFamily`: the complement.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.crosses_graphFamily`: transversality.
* `FloerAnalysis.Surgery.WindingFrame.IsLongitudeBand.exists_pos_notMem_graphFamily`: the middle of
  the radius of the longitude is off the graphs of small heights.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

open Isotopy (IsBand bandDeriv)

/-- **A sheared band**: the middle of a band about a graph, made a band. -/
theorem isBand_shear {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hper : Periodic v (2 * π)) {c : ℝ}
    (hc : 0 < c) (hvc : ∀ s, |v s| + c ≤ 1) : IsBand fun p : ℝ × ℝ => G (p.1, v p.1 + c * p.2) := by
  have hsmall : ∀ p : ℝ × ℝ, |p.2| < 1 → |v p.1 + c * p.2| < 1 := fun p hp => by
    refine ((abs_add_le _ _).trans_lt ?_).trans_le (hvc p.1)
    rw [abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hp hc
    linarith
  refine ⟨hG.contMDiff.comp (contDiff_fst.prodMk
    ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff,
    fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · rw [show v (s + 2 * π) = v s from hper s]
    exact hG.periodic s _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := fun q => (q.1, v q.1 + c * q.2)
        invFun := fun q => (q.1, c⁻¹ * (q.2 - v q.1))
        left_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        right_inv := fun q => Prod.ext rfl (by simp [hc.ne'])
        contMDiff_toFun := (contDiff_fst.prodMk
          ((hv.comp contDiff_fst).add (contDiff_const.mul contDiff_snd))).contMDiff
        contMDiff_invFun := (contDiff_fst.prodMk
          (contDiff_const.mul (contDiff_snd.sub (hv.comp contDiff_fst)))).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) (hsmall p hp))
  · obtain ⟨h2, k, hk⟩ := hG.injective _ _ (hsmall p hp) (hsmall q hq) h
    refine ⟨?_, k, hk⟩
    simp only at h2 hk
    rw [show p.1 = q.1 + k * (2 * π) by linarith, (hper.int_mul k) q.1] at h2
    exact mul_left_cancel₀ hc.ne' (add_left_cancel h2)

/-- On the middle interval the profile is that without turns, raised by the turns on the left. -/
theorem windingTurns_middle (a b : ℕ) {t : ℝ} (ht : |t| ≤ 1 / 4) :
    windingTurns (1 / 2) (1 / 4) a b t = a + windingTurns (1 / 2) (1 / 4) 0 0 t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [windingTurns, windingTurns, Real.smoothStep_of_ge (by norm_num) (by linarith),
    Real.smoothStep_of_le (by norm_num) h2]
  simp

namespace WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)

/-- A band along the longitude of the frame that misses the middle halves of the other bands. -/
structure IsLongitudeBand (κ : ℝ) (L : ℝ × ℝ → S) : Prop
    extends IsLongBand (F.band F.μ) F.long F.s₀ κ L where
  /-- The other bands are missed. -/
  notMem_band : ∀ j ≠ F.μ, ∀ p q : ℝ × ℝ, |p.2| ≤ 1 / 2 → |q.2| < 1 → L q ≠ F.band j p

/-- The bands about the circles of a winding family: the twisted band along the longitude and
bands about the translates of the other cores. -/
def windingBand (L : ℝ × ℝ → S) (a b : ℕ) : Fin d → ℝ × ℝ → S :=
  update (fun j p => F.band j (p.1, translateHeight p.1 + 1 / 4 * p.2)) F.μ
    (bandShift (F.band F.μ) (windingShift (1 / 2) (1 / 4) a b) ∘ L)

/-- The family of the graphs of `f` over a winding family. -/
def graphFamily (L : ℝ × ℝ → S) (a b : ℕ) (f : Fin d → ℝ → ℝ) : Fin d → Circle → S := fun j =>
  graphCircle (F.windingBand L a b j) (f j)

/-- The band about a translate. -/
theorem windingBand_of_ne (L : ℝ × ℝ → S) (a b : ℕ) {j : Fin d} (hj : j ≠ F.μ) (p : ℝ × ℝ) :
    F.windingBand L a b j p = F.band j (p.1, translateHeight p.1 + 1 / 4 * p.2) := by
  rw [windingBand, update_of_ne hj]

/-- The band about the wound longitude. -/
theorem windingBand_self (L : ℝ × ℝ → S) (a b : ℕ) :
    F.windingBand L a b F.μ =
      bandShift (F.band F.μ) (windingShift (1 / 2) (1 / 4) a b) ∘ L :=
  update_self _ _ _

/-- The strip of the band about a translate is in the middle half of the band. -/
theorem abs_translate_add_le (s : ℝ) {r : ℝ} (hr : |r| < 1) :
    |translateHeight s + 1 / 4 * r| ≤ 1 / 2 := by
  refine (abs_add_le _ _).trans ?_
  have h := translateHeight_spec.2.2 s
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith

/-- The graph over the wound longitude. -/
theorem graphFamily_self (L : ℝ × ℝ → S) (a b : ℕ) (f : Fin d → ℝ → ℝ) :
    F.graphFamily L a b f F.μ = windingGraph (F.band F.μ) L a b (f F.μ) := by
  rw [graphFamily, windingBand_self]
  exact funext fun u => rfl

namespace IsLongitudeBand

variable {F} {κ : ℝ} {L : ℝ × ℝ → S} (hL : F.IsLongitudeBand κ L) {a b a' b' : ℕ}
  {f f' : Fin d → ℝ → ℝ}

include hL

/-- The strip of the twisted band along the longitude misses the middle halves of the other
bands. -/
theorem windingBand_self_ne {j : Fin d} (hj : j ≠ F.μ) {p q : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2)
    (hq : |q.2| < 1) : F.windingBand L a b F.μ q ≠ F.band j p := by
  rw [windingBand_self, comp_apply]
  by_cases hb : ∀ r : ℝ × ℝ, |r.2| < 1 → F.band F.μ r ≠ L q
  · rw [bandShift_of_notMem _ hb]
    exact hL.notMem_band j hj p q hp hq
  push Not at hb
  obtain ⟨r, hr, he⟩ := hb
  rw [← he, (F.isBand F.μ).bandShift_apply _ hr]
  exact fun h => hj (F.band_disjoint F.μ j (r.1 + windingShift (1 / 2) (1 / 4) a b r.2, r.2) p hr (hp.trans_lt (by norm_num)) h).symm

/-- The strips of the bands about a winding family are disjoint. -/
theorem windingBand_disjoint (i j : Fin d) (p q : ℝ × ℝ) (hp : |p.2| < 1) (hq : |q.2| < 1)
    (he : F.windingBand L a b i p = F.windingBand L a b j q) : i = j := by
  by_contra hij
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [F.windingBand_of_ne L a b (Ne.symm hij)] at he
    exact hL.windingBand_self_ne (p := (_, _)) (Ne.symm hij) (abs_translate_add_le _ hq) hp he
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [F.windingBand_of_ne L a b hi] at he
    exact hL.windingBand_self_ne (p := (_, _)) hi (abs_translate_add_le _ hp) hq he.symm
  rw [F.windingBand_of_ne L a b hi, F.windingBand_of_ne L a b hj] at he
  exact hij (F.band_disjoint i j _ _ ((abs_translate_add_le _ hp).trans_lt (by norm_num))
    ((abs_translate_add_le _ hq).trans_lt (by norm_num)) he)

/-- The bands about a winding family are bands. -/
theorem isBand_windingBand [RiemannSurface S] (j : Fin d) :
    IsBand (F.windingBand L a b j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [windingBand_self]
    have hs := (isMiddle.isShift (by norm_num : (1 / 2 : ℝ) < 1) a b)
    refine ⟨((F.isBand F.μ).contMDiff_bandShift hs).comp hL.isBand.contMDiff,
      fun s t => congrArg (bandShift _ _) (hL.isBand.periodic s t), fun p hp => ?_, fun p q hp hq h =>
        hL.isBand.injective p q hp hq (((F.isBand F.μ).shiftDiffeomorph hs).injective h)⟩
    exact (hL.isBand.isLocalDiffeomorphAt p hp).comp _ _
      (((F.isBand F.μ).shiftDiffeomorph hs).isLocalDiffeomorph (L p))
  · rw [show F.windingBand L a b j =
      fun p => F.band j (p.1, translateHeight p.1 + 1 / 4 * p.2) from update_of_ne hj _ _]
    refine isBand_shear (F.isBand j) translateHeight_spec.1 translateHeight_spec.2.1
      (by norm_num) fun s => ?_
    linarith [translateHeight_spec.2.2 s]

/-- The cores of the bands are the winding family. -/
theorem winding_exp (j : Fin d) (s : ℝ) :
    F.winding a b j (Circle.exp s) = F.windingBand L a b j (s, 0) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [winding_self, windingBand_self, windingCurve, comp_apply, comp_apply, hL.core]
  · rw [F.winding_exp a b hj, F.windingBand_of_ne L a b hj]
    simp

section Families

variable [RiemannSurface S] (hf : ∀ j, ContDiff ℝ ∞ (f j))
  (hper : ∀ j, Periodic (f j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)

/-- A point of a graph. -/
theorem graphFamily_exp (hper : ∀ j, Periodic (f j) (2 * π)) (j : Fin d) (s : ℝ) :
    F.graphFamily L a b f j (Circle.exp s) = F.windingBand L a b j (s, f j s) :=
  Manifold.circleDescent_exp ((hL.isBand_windingBand j).periodic_graph (hper j)) s

/-- With height zero it is the winding family. -/
theorem graphFamily_zero : F.graphFamily L a b 0 = F.winding a b := funext fun j => funext fun u => by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [hL.graphFamily_exp (f := 0) (fun _ _ => rfl), hL.winding_exp]
  rfl

include hf hper hsmall

/-- The graphs are smoothly embedded. -/
theorem isSmoothEmbedding_graphFamily (j : Fin d) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.graphFamily L a b f j) :=
  (hL.isBand_windingBand j).isSmoothEmbedding_graph (hf j) (hper j) (hsmall j)

/-- The graphs are a curve family. -/
theorem isCurveFamily_graphFamily : CurveFamily.IsCurveFamily (F.graphFamily L a b f) :=
  TorusChart.isCurveFamily (hL.isSmoothEmbedding_graphFamily hf hper hsmall) fun i j hij =>
    disjoint_left.2 fun x hi hj => by
      obtain ⟨u, rfl⟩ := hi
      obtain ⟨v, hv⟩ := hj
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      obtain ⟨r, rfl⟩ := Circle.exp_surjective v
      rw [hL.graphFamily_exp hper, hL.graphFamily_exp hper] at hv
      exact hij (hL.windingBand_disjoint j i (r, f j r) (s, f i s) (hsmall j r) (hsmall i s) hv).symm

omit hf hsmall in
/-- **Moving the winding family in its bands** leaves the complement connected. -/
theorem isPreconnected_graphFamily {m : ℝ} (hm : m < 1) (hlt : ∀ j s, |f j s| < m) :
    IsPreconnected (circleSet (F.graphFamily L a b f))ᶜ := by
  have hm0 : 0 < m := (abs_nonneg _).trans_lt (hlt F.μ 0)
  have hG := fun j => hL.isBand_windingBand (a := a) (b := b) j
  have key := isPreconnected_diff_graphs hG hL.windingBand_disjoint (D := ∅)
    (fun _ _ _ => notMem_empty _) hm hper hlt (isPreconnected_diff_strips hG
      hL.windingBand_disjoint (fun _ _ _ => notMem_empty _) hm0 hm ?_)
  · convert key using 1
    simp only [circleSet, union_empty, graphFamily,
      range_graphCircle ((hG _).periodic_graph (hper _))]
  · convert F.isPreconnected_winding a b using 1
    simp only [circleSet, union_empty]
    refine congrArg _ (iUnion_congr fun j => ?_)
    rw [← show range (F.winding a b j ∘ Circle.exp) = range (F.winding a b j) from
      Circle.exp_surjective.range_comp _]
    exact congrArg range (funext fun s => (hL.winding_exp j s).symm)

end Families

section Meeting

variable [RiemannSurface S] (hper : ∀ j, Periodic (f j) (2 * π))
  (hper' : ∀ j, Periodic (f' j) (2 * π)) (hsmall : ∀ j s, |f j s| < 1)
  (hsmall' : ∀ j s, |f' j s| < 1)

include hper hper' hsmall hsmall'

/-- **Common points** of graphs over two winding families have one index and one angle. -/
theorem eq_of_graphFamily_eq {i j : Fin d} {u v : Circle}
    (he : F.graphFamily L a b f i u = F.graphFamily L a' b' f' j v) : i = j ∧ u = v := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  rw [hL.graphFamily_exp hper, hL.graphFamily_exp hper'] at he
  have hp := hsmall i s
  have hq := hsmall' j r
  rcases eq_or_ne i F.μ with rfl | hi <;> rcases eq_or_ne j F.μ with rfl | hj
  · rw [← hL.graphFamily_exp hper, ← hL.graphFamily_exp hper', graphFamily_self,
      graphFamily_self] at he
    exact ⟨rfl, hL.exp_eq_of_windingGraph_eq (F.isBand _) (hper _) (hper' _) (hsmall _)
      (hsmall' _) he⟩
  · rw [F.windingBand_of_ne L a' b' hj] at he
    exact absurd he (hL.windingBand_self_ne (p := (_, _)) hj (abs_translate_add_le _ hq) hp)
  · rw [F.windingBand_of_ne L a b hi] at he
    exact absurd he.symm (hL.windingBand_self_ne (p := (_, _)) hi (abs_translate_add_le _ hp) hq)
  · rw [F.windingBand_of_ne L a b hi, ← F.windingBand_of_ne L a' b' hi,
      F.windingBand_of_ne L a' b' hj, ← F.windingBand_of_ne L a' b' hj] at he
    obtain rfl := hL.windingBand_disjoint i j (s, f i s) (r, f' j r) hp hq he
    obtain ⟨-, k, hk⟩ := (hL.isBand_windingBand i).injective (s, f i s) (r, f' i r) hp hq he
    exact ⟨rfl, Circle.exp_eq_exp.2 ⟨k, by simp only at hk; linarith⟩⟩

/-- Graphs over the translate with index `j` meet where their heights agree. -/
theorem graphFamily_eq_iff_of_ne {j : Fin d} (hj : j ≠ F.μ) (s : ℝ) :
    F.graphFamily L a b f j (Circle.exp s) = F.graphFamily L a' b' f' j (Circle.exp s) ↔
      f j s = f' j s := by
  rw [hL.graphFamily_exp hper, hL.graphFamily_exp hper', F.windingBand_of_ne L a b hj,
    ← F.windingBand_of_ne L a' b' hj (s, f j s)]
  exact ⟨fun h => ((hL.isBand_windingBand j).injective (s, _) (s, _) (hsmall j s)
    (hsmall' j s) h).1, fun h => by rw [h]⟩

/-- **Transversality** of graphs over two winding families: where the heights, and for the wound
longitudes the levels, agree their derivatives must differ. -/
theorem crosses_graphFamily (hf : ∀ j, ContDiff ℝ ∞ (f j)) (hf' : ∀ j, ContDiff ℝ ∞ (f' j))
    (hd : ∀ j ≠ F.μ, ∀ s, f j s = f' j s → deriv (f j) s ≠ deriv (f' j) s)
    (hdμ : ∀ θ, |θ| ≤ π → ∀ k : ℤ,
      graphLevel F.s₀ κ a b (f F.μ) θ - graphLevel F.s₀ κ a' b' (f' F.μ) θ = k * (2 * π) →
      deriv (graphLevel F.s₀ κ a b (f F.μ)) θ ≠ deriv (graphLevel F.s₀ κ a' b' (f' F.μ)) θ) :
    CurveFamily.Crosses (F.graphFamily L a b f) (F.graphFamily L a' b' f') := by
  intro i j u v he
  obtain ⟨rfl, rfl⟩ := hL.eq_of_graphFamily_eq hper hper' hsmall hsmall' he
  rcases eq_or_ne i F.μ with rfl | hi
  · obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ π ∧ Circle.exp θ = u :=
      ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg u⟩
    rw [graphFamily_self, graphFamily_self] at he ⊢
    obtain ⟨k, hk⟩ := (hL.windingGraph_eq_iff (F.isBand _) (hper _) (hper' _) (hsmall _)
      (hsmall' _) hθ).1 he
    exact hL.im_velocity_windingGraph_ne_zero' (F.isBand _) (hf _) (hf' _) (hper _) (hper' _)
      (hsmall _) (hsmall' _) hθ hk (hdμ θ hθ k hk)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    have hB : F.windingBand L a' b' i = F.windingBand L a b i :=
      funext fun p => by rw [F.windingBand_of_ne L a b hi, F.windingBand_of_ne L a' b' hi]
    have hG := hL.isBand_windingBand (a := a) (b := b) i
    have hv : ∀ g : Fin d → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) → (∀ j, Periodic (g j) (2 * π)) →
        (∀ j s, |g j s| < 1) → velocity (graphCircle (F.windingBand L a b i) (g i)) (Circle.exp s) =
          bandDeriv (F.windingBand L a b i) (s, g i s) (1, deriv (g i) s) := fun g hg hgp hgs =>
      hG.velocity_eq (((hG.isSmoothEmbedding_graph (hg i) (hgp i) (hgs i)).contMDiff.comp
        contMDiff_circleExp).of_le (by simp))
        ((hasDerivAt_id s).prodMk (((hg i).differentiable (by simp)) s).hasDerivAt)
        (Eventually.of_forall fun r => Manifold.circleDescent_exp (hG.periodic_graph (hgp i)) r)
    have h := (hL.graphFamily_eq_iff_of_ne hper hper' hsmall hsmall' hi s).1 he
    rw [graphFamily, graphFamily, hB, hv f hf hper hsmall, hv f' hf' hper' hsmall', ← h]
    exact hG.im_conj_mul_ne_zero (hsmall i s) (by simpa [sub_ne_zero] using (hd i hi s h).symm)

end Meeting

/-- **The middle of the radius of the longitude**, with the basepoints, is off the graphs over
every winding family whose heights along the longitude are small there. -/
theorem exists_pos_notMem_graphFamily [RiemannSurface S] :
    ∃ ζ > 0, ∀ (a b : ℕ) (f : Fin d → ℝ → ℝ), (∀ j, Periodic (f j) (2 * π)) →
      (∀ j s, |f j s| < 1) → ∀ t, |t| ≤ 1 / 4 → |f F.μ t| < ζ →
        F.band F.μ (F.s₀, t) ∉ circleSet (F.graphFamily L a b f) := by
  obtain ⟨m, hm, hmle⟩ := (isCompact_Icc (a := -(1 / 4 : ℝ)) (b := 1 / 4)).exists_forall_le'
    (f := fun t => min (windingTurns (1 / 2) (1 / 4) 0 0 t)
      (1 - windingTurns (1 / 2) (1 / 4) 0 0 t)) (a := (0 : ℝ))
    (((contDiff_windingTurns _ _ 0 0).continuous.min
      (continuous_const.sub (contDiff_windingTurns _ _ 0 0).continuous)).continuousOn)
    fun t ht => by
      obtain ⟨h1, h2⟩ := isMiddle.windingTurns_mem_middle 0 0 ht
      simp only [Nat.cast_zero, zero_add] at h1 h2
      exact lt_min h1 (by linarith)
  refine ⟨m, hm, fun a b f hper hsmall t ht hft hmem => ?_⟩
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 hmem
  have ht1 : |t| < 1 := ht.trans_lt (by norm_num)
  rcases eq_or_ne j F.μ with rfl | hj
  swap
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [hL.graphFamily_exp hper, F.windingBand_of_ne L a b hj] at hu
    exact hj (F.band_disjoint j F.μ (_, _) (F.s₀, t)
      ((abs_translate_add_le _ (hsmall j s)).trans_lt (by norm_num)) ht1 hu)
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ, |θ| ≤ π ∧ Circle.exp θ = u :=
    ⟨_, Complex.abs_arg_le_pi _, Circle.exp_arg u⟩
  rw [graphFamily_self] at hu
  rcases lt_or_ge |θ| (3 / 4) with h1 | h1
  swap
  · rw [hL.windingGraph_eq (F.isBand _) (hper _) (hsmall _) (le_trans (by norm_num) h1) hθ] at hu
    rw [hL.eq_height (p := (F.s₀, t)) (ht.trans (by norm_num)) hθ (hsmall _ _) (F.isBand _) hu]
      at h1
    linarith
  rw [hL.windingGraph_exp (F.isBand _) (hper _) (hsmall _) h1] at hu
  obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ) (F.s₀, t) (h1.trans (by norm_num)) ht1 hu
  obtain rfl : θ = t := h2
  simp only [graphLevel, windingShift, windingTurns_middle a b ht] at hk
  have h3 := hmle θ (abs_le.1 ht)
  have h4 := le_min_iff.1 h3
  have hb : |κ * f F.μ θ| < m := by
    rw [abs_mul, abs_of_pos hL.pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hL.le_one).trans_lt hft
  obtain ⟨h5, h6⟩ := abs_lt.1 hb
  have hπ := Real.pi_gt_three
  have h7 : (-((k : ℝ) + a) - 1) * (2 * π) < 0 := by nlinarith
  have h8 : 0 < -((k : ℝ) + a) * (2 * π) := by nlinarith
  have h9 : -((k : ℝ) + a) - 1 < 0 := neg_of_mul_neg_left h7 (by positivity)
  have h10 : 0 < -((k : ℝ) + a) := pos_of_mul_pos_left h8 (by positivity)
  have h11 : -(k + (a : ℤ)) - 1 < 0 := by exact_mod_cast h9
  have h12 : 0 < -(k + (a : ℤ)) := by exact_mod_cast h10
  omega

end IsLongitudeBand

end WindingFrame

end FloerAnalysis.Surgery
