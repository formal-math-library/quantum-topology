/-
A diagram with the field of a side flow is read off the flow.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Lifts
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.FlowDiagram.Reading
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Sutured.DiagramOfField.LevelTime
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.DiagramOfField.Circles
import Canon.Lemmas.Sutured.LevelNearBoundary
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush

/-!
# The reading of a diagram with the field of a side flow

On a copy of a side let the field of a diagram be that of the side off a closed part around the
annuli whose image the orbits at zeros miss.  The orbits of the field slowed at the ends cross
level zero at most once, and those through the regular points and the connections cross it.  The
point of crossing reads the diagram off the flow.

## Main results

* `FarFloer.Sutured.TautFlow.mem_ascendingTrace_iff`
* `FarFloer.Sutured.TautFlow.nonempty_flowReading`
-/

noncomputable section

open Set Filter Function Topology Canon.Sutured
open Manifold3 (circleSet)
open scoped Manifold ContDiff

namespace FarFloer.Sutured.TautFlow

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oN : Manifold.Orientation (𝓡 3) N} {h s : N → ℝ} {e : M → N} {U : Set N} {W : Set M}

/-- On level zero the trace of the trajectories out of a point below is the set out of its
image. -/
theorem mem_ascendingTrace_iff (hc : γ.IsSideCopy oN h s e) (hU : IsOpen U) (hW : IsClosed W)
    (hWU : e '' W ⊆ U) {X : N → E3} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hw : ∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (w q)) = X (e q)) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    (hmono : ∀ (c : ℝ → M) (t : ℝ), IsMIntegralCurveAt c w t →
      0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))))
    (hbW : ∀ r, (𝓡∂ 3).IsBoundaryPoint r → |f r| < 1 → r ∈ W) {p q : M}
    (hp : -1 < f p) (hpW : p ∉ W) (hZU : ∀ x ∈ U, x ∉ unstableIn h X (e p))
    (hq : (𝓡∂ 3).IsInteriorPoint q) (hq0 : f q = 0) :
    q ∈ _root_.Sutured.ascendingTrace w f p ↔ e q ∈ unstableIn h X (e p) := by
  constructor
  · rintro ⟨-, -, c, hcw, rfl, hlim⟩
    have hgm : MonotoneOn (fun t => f (c t)) (Iic 0) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0)
        (hf.continuous.comp_continuousOn hcw.continuousOn) (f' := fun t =>
          (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t)))) ?_ ?_ <;>
        intro t ht <;> rw [interior_Iic] at ht
      · exact (Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hf (c t)).mdifferentiableAt (by simp))
          (hcw.isMIntegralCurveAt (Iic_mem_nhds ht)).hasMFDerivAt).hasDerivWithinAt
      · exact hmono c t (hcw.isMIntegralCurveAt (Iic_mem_nhds ht))
    refine (mem_unstableIn_of_curve hc hWU hw hW hU hZU hpW (c := c) (σ := fun _ => 1)
      continuousOn_const (fun _ _ => one_pos) (Eventually.of_forall fun _ => rfl)
      (fun t ht => by rw [one_smul]; exact hcw t ht) (fun t ht => ?_) hlim).1
    by_cases hb : (𝓡∂ 3).IsBoundaryPoint (c t)
    · refine Or.inl (hbW _ hb (abs_lt.2 ⟨hp.trans_le ?_, ?_⟩))
      · exact le_of_tendsto ((hf.continuous.tendsto p).comp hlim)
          ((eventually_le_atBot t).mono fun u hu => hgm (hu.trans ht) ht hu)
      · exact ((hgm ht self_mem_Iic ht).trans_eq hq0).trans_lt one_pos
    · exact Or.inr (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 hb)
  · intro hx
    obtain ⟨c, hcw, h0, -, hlim⟩ := exists_curve_of_mem_unstableIn hc hWU hw hZU hx
    exact ⟨hq, hq0, c, hcw, h0, hlim⟩

variable (F : SideFlow oN h s)

/-- **The reading.**  A diagram whose field is that of a side flow off a closed part around the
annuli that the orbits at zeros miss is read off the flow. -/
theorem nonempty_flowReading [CompactSpace N] [T2Space N] [Nonempty (Fin γ.numAnnuli)]
    (hc : γ.IsSideCopy oN h s e) (hh : Continuous h) (hU : IsOpen U) (hW : IsClosed W)
    (hAW : γ.annuli ⊆ W) (hWU : e '' W ⊆ U)
    (hZU : ∀ x ∈ U, ∀ p, x ∉ unstableIn h F.field p ∪ stableIn h F.field p)
    (D : _root_.Sutured.BalancedDiagram γ)
    (hw : ∀ q ∉ W, (show E3 from mfderiv (𝓡∂ 3) (𝓡 3) e q (D.field q)) = F.field (e q))
    {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {μ : M → ℝ}
    (hΘ : _root_.Sutured.IsHeightFlow v D.height Θ) (hv : ∀ q, v q = μ q • D.field q)
    (hμ : Continuous μ) (hμpos : ∀ q, |D.height q| < 1 → 0 < μ q)
    (hμ1 : ∀ q, D.field q = 0 → ∀ᶠ r in 𝓝 q, μ r = 1)
    (li hi' : Fin D.size ≃ Fin F.size) (hli : ∀ i, e (D.lowerZero i) = F.low (li i))
    (hhi : ∀ j, e (D.upperZero j) = F.high (hi' j)) : Nonempty (FlowReading γ F e) := by
  classical
  obtain ⟨-, hfs, -, hzero, hlz, huz, ⟨hI, hm, hp, hsut⟩, -, -⟩ := id D.isGradientLike
  set a := D.lowerZero
  set b := D.upperZero
  set f := D.height
  have hT := hc.tori_eq
  have hfc : Continuous f := hfs.continuous
  have hint : ∀ q, (𝓡∂ 3).IsInteriorPoint q → 0 < μ q := fun q hq =>
    hμpos q (hΘ.abs_lt_one q hq)
  have hv0 : ∀ q, |f q| < 1 → (v q = 0 ↔ D.field q = 0) := fun q hq => by
    rw [hv]; exact smul_eq_zero.trans (or_iff_right (hμpos q hq).ne')
  have haz : ∀ i, D.field (a i) = 0 := fun i => (hzero _).2 (Or.inl ⟨i, rfl⟩)
  have hbz : ∀ j, D.field (b j) = 0 := fun j => (hzero _).2 (Or.inr ⟨j, rfl⟩)
  have hposA : ∀ i, 0 < h (e (a i)) := fun i => hli i ▸ (F.low_zero _).1
  have hposB : ∀ j, 0 < h (e (b j)) := fun j => hhi j ▸ (F.high_zero _).1
  have hoffW : ∀ x, 0 < h x → ∀ p, x ∈ unstableIn h F.field p ∪ stableIn h F.field p →
      x ∉ e '' W := fun x _ p hx hxW => hZU x (hWU hxW) p hx
  have haX : ∀ i, F.field (e (a i)) = 0 := fun i => by
    rw [hli]; exact Canon.IsLinearZero.field_eq_zero (F.low_zero _).2.1
  have hbX : ∀ j, F.field (e (b j)) = 0 := fun j => by
    rw [hhi]; exact Canon.IsLinearZero.field_eq_zero (F.high_zero _).2.1
  have haW : ∀ i, a i ∉ W := fun i hiW => hZU _ (hWU (mem_image_of_mem e hiW)) _
    (Or.inl (mem_unstableIn_self (hposA i) (haX i)).1)
  have hbW : ∀ j, b j ∉ W := fun j hjW => hZU _ (hWU (mem_image_of_mem e hjW)) _
    (Or.inl (mem_unstableIn_self (hposB j) (hbX j)).1)
  -- the orbits at the zeros
  have hU₁ : ∀ {q} p, (𝓡∂ 3).IsInteriorPoint q → D.field p = 0 → p ∉ W →
      (e q ∈ unstableIn h F.field (e p) ↔ Tendsto (fun t => Θ t q) atBot (𝓝 p)) :=
    fun p hq hp0 hpW => mem_unstableIn_iff_tendsto hc hWU hw hΘ hv hμ hint hW hU
      (fun x hx hx' => hZU x hx _ (Or.inl hx')) hpW (hμ1 p hp0) hq
  have hS₁ : ∀ {q} p, (𝓡∂ 3).IsInteriorPoint q → D.field p = 0 → p ∉ W →
      (e q ∈ stableIn h F.field (e p) ↔ Tendsto (fun t => Θ t q) atTop (𝓝 p)) :=
    fun p hq hp0 hpW => mem_stableIn_iff_tendsto hc hWU hw hΘ hv hμ hint hW hU
      (fun x hx hx' => hZU x hx _ (Or.inr hx')) hpW (hμ1 p hp0) hq
  have hshift : ∀ {l : Filter ℝ} {p q : M} (τ : ℝ), Tendsto (fun u => u + τ) l l →
      Tendsto (fun t => Θ t q) l (𝓝 p) → Tendsto (fun t => Θ t (Θ τ q)) l (𝓝 p) :=
    fun τ hl hlim => (hlim.comp hl).congr fun t => hΘ.map_add t τ _
  -- crossing level zero
  have hfin : ∀ I : Set ℝ, I ⊆ Ioo (-1) 1 → {p | v p = 0 ∧ f p ∈ I}.Finite := fun I hI' =>
    ((finite_range a).union (finite_range b)).subset fun p hp' =>
      (hzero p).1 ((hv0 p (abs_lt.2 (hI' hp'.2))).1 hp'.1)
  have hcross : ∀ q, (𝓡∂ 3).IsInteriorPoint q → v q ≠ 0 →
      (∃ t, f (Θ t q) = 0) ∨ (∃ j, Tendsto (fun t => Θ t q) atBot (𝓝 (b j))) ∨
        ∃ i, Tendsto (fun t => Θ t q) atTop (𝓝 (a i)) := by
    intro q hq hq0
    obtain ⟨hlo, hhi⟩ := abs_lt.1 (hΘ.abs_lt_one q hq)
    rcases le_total 0 (f q) with hle | hle
    · refine (hΘ.exists_time_or_tendsto_atBot hq0 hle (hfin _ fun x hx =>
        ⟨neg_one_lt_zero.trans_le hx.1, hx.2.trans_lt hhi⟩)).imp_right fun ⟨p, hp0, hpI, hlim⟩ => ?_
      have hp1 : |f p| < 1 := abs_lt.2 ⟨neg_one_lt_zero.trans_le hpI.1, hpI.2.trans_lt hhi⟩
      rcases (hzero p).1 ((hv0 p hp1).1 hp0) with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact absurd hpI.1 (not_le.2 (hlz i).2)
      · exact Or.inl ⟨j, hlim⟩
    · have hfin' : {p | -v p = 0 ∧ -f p ∈ Icc (0 : ℝ) (-f q)}.Finite := by
        refine (hfin (Icc (f q) 0) fun x hx => ⟨hlo.trans_le hx.1, hx.2.trans_lt one_pos⟩).subset ?_
        rintro p ⟨hp0, h1, h2⟩
        exact ⟨neg_eq_zero.1 hp0, by linarith, by linarith⟩
      rcases hΘ.neg.exists_time_or_tendsto_atBot (q := q) (c := 0) (neg_ne_zero.2 hq0)
        (neg_nonneg.2 hle) hfin' with ⟨t, ht⟩ | ⟨p, hp0, hpI, hlim⟩
      · exact Or.inl ⟨-t, neg_eq_zero.1 ht⟩
      · have hp1 : |f p| < 1 := abs_lt.2 ⟨by linarith [hpI.2], by linarith [hpI.1]⟩
        rcases (hzero p).1 ((hv0 p hp1).1 (neg_eq_zero.1 hp0)) with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · exact Or.inr (Or.inr ⟨i, (hlim.comp tendsto_neg_atTop_atBot).congr fun t => by simp⟩)
        · exact absurd hpI.1 (not_le.2 (neg_neg_of_pos (huz j).2))
  have : Nonempty M := ⟨γ.suture (Classical.arbitrary _) 1⟩
  -- the crossing point
  set g := invFun e
  have hg : ∀ q, g (e q) = q := fun q => leftInverse_invFun hc.isEmbedding.injective q
  have hge : ∀ y, 0 ≤ h y → e (g y) = y := fun y hy => invFun_eq (hc.range_eq.superset hy)
  have hgi : ∀ y, 0 < h y → (𝓡∂ 3).IsInteriorPoint (g y) := fun y hy =>
    (isSideCopy_signs hc _).2.2 ((hge y hy.le).symm ▸ hy)
  have hgc : ContinuousOn g {y | 0 ≤ h y} := fun y hy =>
    hc.isEmbedding.isInducing.continuousWithinAt_iff.2
      (continuousWithinAt_id.congr (fun z hz => hge z hz) (hge y hy))
  set τ : M → M := fun q => Θ (_root_.Sutured.levelTime f Θ 0 q) q
  have hτ0 : ∀ q, v q ≠ 0 → (∃ t, f (Θ t q) = 0) → ∀ t, τ (Θ t q) = τ q := fun q hq hex t => by
    show Θ _ (Θ t q) = _
    rw [hΘ.levelTime_flow hq hex, ← hΘ.map_add, sub_add_cancel]
  set S : Set M := {q | v q ≠ 0 ∧ ∃ t, f (Θ t q) = 0}
  have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun q ⟨hq0, hex⟩ => by
    filter_upwards [hΘ.eventually_field_ne_zero hq0,
      hΘ.eventually_levelTime_mem hq0 hex one_pos] with r hr hr'
    exact ⟨hr, hr'.1⟩
  set dom : Set N := {y | 0 < h y ∧ g y ∈ S}
  have hdo : IsOpen dom := (hgc.mono fun y (hy : 0 < h y) => hy.le).isOpen_inter_preimage
    (isOpen_lt continuous_const hh) hSo
  have hτint : ∀ q, (𝓡∂ 3).IsInteriorPoint q → q ∈ S → τ q ∈ range D.inclusion := fun q hq hqS => by
    rw [D.range_inclusion]
    exact ⟨(hΘ.mem_interior_iff _ q).2 hq, _root_.Sutured.IsHeightFlow.apply_levelTime hqS.2⟩
  -- a point of the surface
  have hSne : Nonempty D.Surface := by
    obtain ⟨r₀, hr₀⟩ : (S ∩ (𝓡∂ 3).interior M).Nonempty := by
      obtain ⟨i⟩ := ‹Nonempty (Fin γ.numAnnuli)›
      have hq₀ : γ.suture i 1 ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
      have hf0 : |f (γ.suture i 1)| < 1 := by rw [hsut i 1]; norm_num
      have hS0 : γ.suture i 1 ∈ S := ⟨fun h0 => by
        rcases (hzero _).1 ((hv0 _ hf0).1 h0) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hk ▸ (hlz k).1.1) hq₀
        · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hk ▸ (huz k).1.1) hq₀,
        0, by rw [hΘ.map_zero]; exact hsut i 1⟩
      exact ((𝓡∂ 3).dense_interior (M := M)).inter_open_nonempty S hSo ⟨_, hS0⟩
    exact ⟨(hτint r₀ hr₀.2 hr₀.1).choose⟩
  set back : N → D.Surface := fun y => invFun D.inclusion (τ (g y))
  have hback : ∀ y ∈ dom, D.inclusion (back y) = τ (g y) := fun y hy =>
    invFun_eq (hτint _ (hgi y hy.1) hy.2)
  have hS' : ∀ P, v (D.inclusion P) ≠ 0 ∧ f (D.inclusion P) = 0 ∧
      (𝓡∂ 3).IsInteriorPoint (D.inclusion P) := fun P => by
    obtain ⟨hi₀, h0⟩ := D.range_inclusion.subset (mem_range_self P)
    refine ⟨fun hv' => ?_, h0, hi₀⟩
    rcases (hzero _).1 ((hv0 _ (by rw [show f _ = 0 from h0]; norm_num)).1 hv') with
      ⟨k, hk⟩ | ⟨k, hk⟩
    · exact (hlz k).2.ne ((congrArg f hk).trans h0)
    · exact (huz k).2.ne' ((congrArg f hk).trans h0)
  have hidom : ∀ P, e (D.inclusion P) ∈ dom ∧ back (e (D.inclusion P)) = P := fun P => by
    obtain ⟨h1, h2, h3⟩ := hS' P
    refine ⟨⟨(isSideCopy_signs hc _).2.1 h3, ?_⟩, ?_⟩
    · rw [hg]; exact ⟨h1, 0, by rw [hΘ.map_zero]; exact h2⟩
    · show invFun D.inclusion (τ (g _)) = P
      rw [hg, show τ (D.inclusion P) = D.inclusion P from by
        show Θ _ _ = _
        rw [hΘ.levelTime_eq h1 (t := 0) (by rw [hΘ.map_zero]; exact h2), hΘ.map_zero]]
      exact leftInverse_invFun D.isEmbedding.injective P
  have hflow : ∀ r, (𝓡∂ 3).IsInteriorPoint r → r ∈ S → ∀ t,
      e (Θ t r) ∈ dom ∧ back (e (Θ t r)) = back (e r) := fun r hr ⟨hr0, hex⟩ t => by
    refine ⟨⟨(isSideCopy_signs hc _).2.1 ((hΘ.mem_interior_iff t r).2 hr), ?_⟩, ?_⟩
    · rw [hg]
      obtain ⟨u, hu⟩ := hex
      exact ⟨hΘ.field_flow_ne_zero hr0 t, u - t, by rw [← hΘ.map_add, sub_add_cancel]; exact hu⟩
    · show invFun D.inclusion (τ (g _)) = invFun D.inclusion (τ (g _))
      rw [hg, hg, hτ0 r hr0 hex]
  -- the circles
  have htrA : ∀ i P, P ∈ range (D.lower i) ↔
      e (D.inclusion P) ∈ unstableIn h F.field (e (a i)) := fun i P => by
    obtain ⟨-, h0, hi₀⟩ := hS' P
    rw [← mem_ascendingTrace_iff hc hU hW hWU hw hfs
      (fun c t hct => D.isGradientLike.mfderiv_nonneg_of_curve hct) (fun r hr hlt => ?_)
      (abs_lt.1 (hΘ.abs_lt_one _ (hlz i).1.1)).1 (haW i)
      (fun x hx hx' => hZU x hx _ (Or.inl hx')) hi₀ h0]
    · rw [← D.isEmbedding.injective.mem_set_image, D.range_lower]
      exact ⟨fun ⟨_, hx⟩ => ⟨hi₀, h0, hx⟩, fun ⟨_, _, hx⟩ => ⟨mem_range_self P, hx⟩⟩
    · obtain ⟨k, z, t, ht, rfl⟩ := D.isGradientLike.mem_annulus_of_boundary hT hr hlt.ne
      exact hAW (mem_iUnion.2 ⟨k, (z, t), Ioo_subset_Icc_self ht, rfl⟩)
  have htrB : ∀ j P, P ∈ range (D.upper j) ↔
      e (D.inclusion P) ∈ stableIn h F.field (e (b j)) := fun j P => by
    obtain ⟨-, h0, hi₀⟩ := hS' P
    rw [← unstableIn_neg h F.field (e (b j))]
    rw [← mem_ascendingTrace_iff (X := fun y => -F.field y) (w := fun q => -D.field q)
      (f := fun q => -f q) hc hU hW hWU
      (fun q hq => (map_neg (mfderiv (𝓡∂ 3) (𝓡 3) e q) (D.field q)).trans
        (congrArg Neg.neg (hw q hq))) hfs.neg
      (fun c t hct => D.isGradientLike.mfderiv_nonneg_of_curve_neg hct) (fun r hr hlt => ?_)
      (neg_lt_neg (abs_lt.1 (hΘ.abs_lt_one _ (huz j).1.1)).2) (hbW j)
      (fun x hx hx' => hZU x hx _ (Or.inr (unstableIn_neg h F.field _ ▸ hx'))) hi₀
      (neg_eq_zero.2 h0)]
    · rw [_root_.Sutured.mem_ascendingTrace_neg, ← D.isEmbedding.injective.mem_set_image,
        D.range_upper]
      exact ⟨fun ⟨_, hx⟩ => ⟨hi₀, h0, hx⟩, fun ⟨_, _, hx⟩ => ⟨mem_range_self P, hx⟩⟩
    · rw [abs_neg] at hlt
      obtain ⟨k, z, t, ht, rfl⟩ := D.isGradientLike.mem_annulus_of_boundary hT hr hlt.ne
      exact hAW (mem_iUnion.2 ⟨k, (z, t), Ioo_subset_Icc_self ht, rfl⟩)
  -- from a point to its crossing
  have hto : ∀ y ∈ dom, e (D.inclusion (back y)) =
      e (Θ (_root_.Sutured.levelTime f Θ 0 (g y)) (g y)) := fun y hy => congrArg e (hback y hy)
  have hsame : ∀ y ∈ dom, ∀ p, D.field p = 0 → p ∉ W →
      (e (D.inclusion (back y)) ∈ unstableIn h F.field (e p) ↔ y ∈ unstableIn h F.field (e p)) ∧
      (e (D.inclusion (back y)) ∈ stableIn h F.field (e p) ↔ y ∈ stableIn h F.field (e p)) := by
    intro y hy p hp0 hpW
    have hr := hgi y hy.1
    rw [hto y hy]
    set t := _root_.Sutured.levelTime f Θ 0 (g y)
    have ht := (hΘ.mem_interior_iff t (g y)).2 hr
    conv => enter [1, 2]; rw [← hge y hy.1.le]
    conv => enter [2, 2]; rw [← hge y hy.1.le]
    rw [hU₁ p ht hp0 hpW, hU₁ p hr hp0 hpW, hS₁ p ht hp0 hpW, hS₁ p hr hp0 hpW]
    refine ⟨⟨fun hl => ?_, hshift t (tendsto_atBot_add_const_right _ t tendsto_id)⟩,
      fun hl => ?_, hshift t (tendsto_atTop_add_const_right _ t tendsto_id)⟩
    · have := hshift (-t) (tendsto_atBot_add_const_right _ (-t) tendsto_id) hl
      rwa [hΘ.flow_neg_flow] at this
    · have := hshift (-t) (tendsto_atTop_add_const_right _ (-t) tendsto_id) hl
      rwa [hΘ.flow_neg_flow] at this
  have hlow : ∀ i, ∀ y ∈ dom, back y ∈ range (D.lower i) ↔
      y ∈ unstableIn h F.field (F.low (li i)) := fun i y hy => by
    rw [htrA i, (hsame y hy (a i) (haz i) (haW i)).1, hli]
  have hupp : ∀ j, ∀ y ∈ dom, back y ∈ range (D.upper j) ↔
      y ∈ stableIn h F.field (F.high (hi' j)) := fun j y hy => by
    rw [htrB j, (hsame y hy (b j) (hbz j) (hbW j)).2, hhi]
  -- no orbit that crosses ends at a zero on the same side
  have hnoside : ∀ y ∈ dom, (∀ i, y ∉ stableIn h F.field (F.low (li i))) ∧
      ∀ j, y ∉ unstableIn h F.field (F.high (hi' j)) := by
    intro y hy
    obtain ⟨hy0, u, hu⟩ := hy.2
    have hm' := (hΘ.strictMono_height hy0).monotone
    refine ⟨fun i hi₁ => ?_, fun j hj => ?_⟩
    · rw [← hli, ← hge y hy.1.le, hS₁ _ (hgi y hy.1) (haz i) (haW i)] at hi₁
      have := hm'.ge_of_tendsto ((hfc.tendsto _).comp hi₁) u
      exact (hlz i).2.not_ge (hu ▸ this)
    · rw [← hhi, ← hge y hy.1.le, hU₁ _ (hgi y hy.1) (hbz j) (hbW j)] at hj
      have := hm'.le_of_tendsto ((hfc.tendsto _).comp hj) u
      exact (huz j).2.not_ge (hu ▸ this)
  have hregdom : F.regular ⊆ dom := fun y hy => by
    obtain ⟨hy1, hy2⟩ := hy
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hy2
    have hr := hgi y hy1
    have hv' : v (g y) ≠ 0 := fun h0 => by
      rcases (hzero _).1 ((hv0 _ (hΘ.abs_lt_one _ hr)).1 h0) with ⟨i, hi₁⟩ | ⟨j, hj⟩
      · exact (hy2.1 (li i)).1 (by
          rw [← hge y hy1.le, ← hi₁, ← hli]
          exact (mem_unstableIn_self (hposA i) (haX i)).1)
      · exact (hy2.2 (hi' j)).1 (by
          rw [← hge y hy1.le, ← hj, ← hhi]
          exact (mem_unstableIn_self (hposB j) (hbX j)).1)
    refine ⟨hy1, hv', ?_⟩
    rcases hcross _ hr hv' with hex | ⟨j, hj⟩ | ⟨i, hi₁⟩
    · exact hex
    · refine absurd ?_ (hy2.2 (hi' j)).1
      rw [← hge y hy1.le, ← hhi]
      exact (hU₁ _ hr (hbz j) (hbW j)).2 hj
    · refine absurd ?_ (hy2.1 (li i)).2
      rw [← hge y hy1.le, ← hli]
      exact (hS₁ _ hr (haz i) (haW i)).2 hi₁
  have hcondom : ∀ i j, F.connection i j ⊆ dom \ e '' W := fun i j y ⟨hyu, hys⟩ => by
    obtain ⟨k, rfl⟩ := li.surjective i
    obtain ⟨l, rfl⟩ := hi'.surjective j
    have hy1 : 0 < h y := by
      obtain ⟨c, -, hpos, hc0, -⟩ := hyu
      exact hc0 ▸ hpos 0 self_mem_Iic
    refine ⟨⟨hy1, ?_⟩, hoffW y hy1 _ (Or.inl hyu)⟩
    have hr := hgi y hy1
    rw [← hli, ← hge y hy1.le, hU₁ _ hr (haz k) (haW k)] at hyu
    rw [← hhi, ← hge y hy1.le, hS₁ _ hr (hbz l) (hbW l)] at hys
    have hA' := (hfc.tendsto _).comp hyu
    have hB' := (hfc.tendsto _).comp hys
    have hv' : v (g y) ≠ 0 := fun h0 => by
      simp only [hΘ.flow_of_eq_zero h0] at hA' hB'
      exact ((hlz k).2.trans (huz l).2).ne
        ((tendsto_nhds_unique hA' tendsto_const_nhds).trans
          (tendsto_nhds_unique tendsto_const_nhds hB'))
    obtain ⟨u₁, hu₁⟩ := (hA'.eventually (eventually_lt_nhds (hlz k).2)).exists
    obtain ⟨u₂, hu₂⟩ := (hB'.eventually (eventually_gt_nhds (huz l).2)).exists
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := u₁) (b := u₂)
      (hfc.comp (hΘ.continuous_orbit (g y))).continuousOn
      (mem_uIcc.2 (Or.inl ⟨le_of_lt hu₁, le_of_lt hu₂⟩))
    exact ⟨hv', u, hu⟩
  have hreg : ∀ y ∈ dom, (y ∈ F.regular ↔ back y ∉ circleSet D.lower ∪ circleSet D.upper) := by
    intro y hy
    simp only [Manifold3.circleSet, mem_union, mem_iUnion, not_or, not_exists]
    obtain ⟨hnA, hnB⟩ := hnoside y hy
    constructor
    · intro hyr
      have hy2 := hyr.2
      simp only [mem_union, mem_iUnion, not_or, not_exists] at hy2
      exact ⟨fun i hi₁ => (hy2.1 (li i)).1 ((hlow i y hy).1 hi₁),
        fun j hj => (hy2.2 (hi' j)).2 ((hupp j y hy).1 hj)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨hy.1, ?_⟩
      simp only [mem_union, mem_iUnion, not_or, not_exists]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · obtain ⟨k, rfl⟩ := li.surjective i
        exact ⟨fun hi₁ => h1 k ((hlow k y hy).2 hi₁), hnA k⟩
      · obtain ⟨l, rfl⟩ := hi'.surjective j
        exact ⟨hnB l, fun hj => h2 l ((hupp l y hy).2 hj)⟩
  refine ⟨{ diagram := D, lowIndex := li, highIndex := hi', domain := dom, back := back,
            tube := e '' W,
            isClosed_tube := (hW.isCompact.image hc.contMDiff.continuous).isClosed,
            isOpen_domain := hdo, domain_pos := fun y hy => hy.1, regular_subset := hregdom,
            connection_subset := hcondom, continuousOn_back := ?_,
            inclusion_mem := fun P => (hidom P).1, back_inclusion := fun P => (hidom P).2,
            mem_lower_iff := hlow, mem_upper_iff := hupp, mem_regular_iff := hreg,
            back_segment := ?_, isPreconnected_fibre := ?_, mfderiv_field := ?_,
            near_suture := ?_ }⟩
  · intro y hy
    refine D.isEmbedding.isInducing.continuousWithinAt_iff.2 ?_
    refine (ContinuousAt.comp_continuousWithinAt (g := τ) (f := g)
      (hΘ.continuousAt_flow_levelTime hy.2.1 hy.2.2)
      ((hgc y hy.1.le).mono fun z hz => hz.1.le)).congr (fun z hz => hback z hz) (hback y hy)
  · intro c t₁ t₂ hcc hseg hca
    obtain ⟨t, ht⟩ := exists_flow_eq_of_segment hc hw hΘ hv hμ hint hcc hseg
      (hge _ hca.1.le)
    obtain ⟨h1, h2⟩ := hflow _ (hgi _ hca.1) hca.2 t
    rw [← ht]
    exact ⟨h1, h2.trans (congrArg back (hge _ hca.1.le))⟩
  · intro P _
    obtain ⟨h1, h2, h3⟩ := hS' P
    have hSP : D.inclusion P ∈ S := ⟨h1, 0, by rw [hΘ.map_zero]; exact h2⟩
    convert isPreconnected_range (hc.contMDiff.continuous.comp
      (hΘ.continuous_orbit (D.inclusion P)))
      using 1
    refine Subset.antisymm (fun y ⟨hy, hyP⟩ => ⟨-_root_.Sutured.levelTime f Θ 0 (g y), ?_⟩) ?_
    · show e (Θ _ _) = y
      rw [← hyP, hback y hy, hΘ.flow_neg_flow]
      exact hge y hy.1.le
    · rintro _ ⟨t, rfl⟩
      obtain ⟨h4, h5⟩ := hflow _ h3 hSP t
      exact ⟨h4, h5.trans (hidom P).2⟩
  · intro P hP
    refine hw _ fun hW' => ?_
    obtain ⟨i, hi₁⟩ := mem_iUnion.1 hP.1
    exact hZU _ (hWU (mem_image_of_mem e hW')) _ (Or.inl ((htrA i P).1 hi₁))
  · intro x hx hsx
    rcases eq_or_neBot (𝓝[F.regular] x) with hbot | hne
    · rw [hbot]; exact eventually_bot
    obtain ⟨δ, hδ, hT₀, hP₀, hm₀⟩ := hc.exists_width
    set r₀ := g x
    have hr₀ : e r₀ = x := hge x hx.ge
    have hr₀b : r₀ ∈ (𝓡∂ 3).boundary M := (isSideCopy_signs hc _).1.2 (hr₀.symm ▸ hx)
    have hr₀f : f r₀ = 0 := by
      have hb' := γ.boundary_eq.subset hr₀b
      rw [hT, union_empty] at hb'
      rcases hb' with (hq | hq) | hq
      · have := hP₀ r₀ hq; rw [hr₀, hsx] at this; linarith [hδ.1]
      · have := hm₀ r₀ hq; rw [hr₀, hsx] at this; linarith [hδ.1]
      · obtain ⟨k, ⟨z, t⟩, ht, hzt⟩ := mem_iUnion.1 hq
        have := hT₀ k z t (Ioo_subset_Icc_self ht)
        rw [hzt, hr₀, hsx] at this
        obtain rfl : t = 0 := (mul_eq_zero.1 this.symm).resolve_left hδ.1.ne'
        rw [← hzt]; exact hsut k z
    have hr₀1 : |f r₀| < 1 := by rw [hr₀f]; norm_num
    have hr₀v : v r₀ ≠ 0 := fun h0 => by
      have hbp : (𝓡∂ 3).IsBoundaryPoint r₀ := hr₀b
      rcases (hzero _).1 ((hv0 _ hr₀1).1 h0) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hk ▸ (hlz k).1.1) hbp
      · exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hk ▸ (huz k).1.1) hbp
    have hr₀W : r₀ ∈ W := by
      obtain ⟨k, z, t, ht, hzt⟩ := D.isGradientLike.mem_annulus_of_boundary hT hr₀b hr₀1.ne
      exact hAW (mem_iUnion.2 ⟨k, (z, t), Ioo_subset_Icc_self ht, hzt⟩)
    obtain ⟨V, hV, hVU, hVc⟩ := D.exists_nhds_isPreconnected_surface hr₀b hr₀f
      ((hU.preimage hc.contMDiff.continuous).mem_nhds (hWU (mem_image_of_mem e hr₀W)))
    have hexr : ∃ t, f (Θ t r₀) = 0 := ⟨0, by rw [hΘ.map_zero]; exact hr₀f⟩
    have hτr₀ : τ r₀ = r₀ := by
      show Θ _ _ = _
      rw [hΘ.levelTime_eq hr₀v (t := 0) (by rw [hΘ.map_zero]; exact hr₀f), hΘ.map_zero]
    have hlim : Tendsto (fun y => D.inclusion (back y)) (𝓝[F.regular] x) (𝓝 r₀) := by
      have h1 : Tendsto (fun y => τ (g y)) (𝓝[F.regular] x) (𝓝 r₀) := by
        have := (hΘ.continuousAt_flow_levelTime hr₀v hexr).tendsto.comp
          ((hgc x hx.ge).mono fun y (hy : y ∈ F.regular) => show 0 ≤ h y from hy.1.le).tendsto
        rwa [show Θ _ r₀ = r₀ from hτr₀] at this
      exact h1.congr' (eventually_nhdsWithin_of_forall fun y hy => (hback y (hregdom hy)).symm)
    have hnc : ∀ P, D.inclusion P ∈ V → P ∉ circleSet D.lower ∪ circleSet D.upper := by
      intro P hP hc'
      simp only [Manifold3.circleSet, mem_union, mem_iUnion] at hc'
      rcases hc' with ⟨i, hi₁⟩ | ⟨j, hj⟩
      · exact hZU _ (hVU hP) _ (Or.inl ((htrA i P).1 hi₁))
      · exact hZU _ (hVU hP) _ (Or.inr ((htrB j P).1 hj))
    have hpre : IsPreconnected (D.inclusion ⁻¹' V) := by
      refine D.isEmbedding.isInducing.isPreconnected_image.1 ?_
      rwa [image_preimage_eq_inter_range]
    filter_upwards [hlim.eventually hV] with y hy
    refine ⟨hnc _ hy, r₀, mem_closure_of_tendsto hlim ?_, hr₀b⟩
    filter_upwards [hlim.eventually hV] with z hz
    exact mem_image_of_mem _ (hpre.subset_connectedComponentIn hy
      (fun P hP => hnc P hP) hz)

end FarFloer.Sutured.TautFlow

end
