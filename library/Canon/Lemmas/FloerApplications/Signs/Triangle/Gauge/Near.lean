/-
A gauge on the triangle deforms to gauges of the nearby members of a family.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.CornerPoint
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FoldFamily
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Unique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Gauges along a continuous family on the triangle

Let a gauge of one member of a continuous family on the triangle be given.  Its compositions with
the three folds deform to gauges of the folds of a nearby member, and the three are glued by a
partition of unity.  The conditions on a gauge are affine, so the result is a gauge with the same
shift, uniformly close to the given one.

## Main results

* `FarFloer.Signs.IsTriangleGauge.eventually_exists_gauge`: close gauges of nearby members.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerCoordinate cornerRep
  IsOverTriangle IsContinuousTriangleFamily)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v} {r : ℝ → StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ}

/-- A combination of three maps with weights adding up to one takes the value that those with
nonzero weight take. -/
private theorem apply_combination {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] (f : V →L[ℝ] E) {A B C : V →L[ℝ] V}
    {a b c : ℝ} (hsum : a + b + c = 1) {w : V} {T : E} (hA : a ≠ 0 → f (A w) = T)
    (hB : b ≠ 0 → f (B w) = T) (hC : c ≠ 0 → f (C w) = T) :
    f ((a • A + b • B + c • C) w) = T := by
  have key : ∀ {t : ℝ} {u : E}, (t ≠ 0 → u = T) → t • u = t • T := fun {t u} h => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [zero_smul, zero_smul]
    · rw [h ht]
  simp only [_root_.add_apply, _root_.smul_apply, map_add, map_smul, key hA, key hB, key hC]
  rw [← add_smul, ← add_smul, hsum, one_smul]

/-- **Gauges of nearby members**, uniformly close to a given one. -/
theorem IsTriangleGauge.eventually_exists_gauge (hF : F.ExtendsLocally)
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1, IsOverTriangle (r τ) K ψ)
    (hc : IsContinuousTriangleFamily r (fun _ => K) x y v) (hK : IsComplexFamily K) {τ₀ : ℝ}
    (hτ₀ : τ₀ ∈ Icc (0 : ℝ) 1) {G₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG₀ : IsTriangleGauge F (r τ₀) x y v k G₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝[Icc (0 : ℝ) 1] τ₀, ∃ G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      IsTriangleGauge F (r τ) x y v k G ∧ ∀ p ∈ triangleStrip, ‖G p - G₀ p‖ ≤ δ := by
  obtain ⟨C₁, hC₁⟩ := hG₀.exists_bound (hr τ₀ hτ₀) hK
  set C := max C₁ 1
  have hC : ∀ p ∈ triangleStrip, ‖Ring.inverse (G₀ p)‖ ≤ C := fun p hp => by
    have h := (hC₁ p hp.1).2
    rw [extendOne_of_mem hp] at h
    exact h.trans (le_max_left _ _)
  have hC0 : 0 < C := lt_max_of_lt_right one_pos
  set δ' := min δ (1 / (2 * C))
  have hδ' : 0 < δ' := lt_min hδ (by positivity)
  -- the cutoff near the corner and the two folds
  obtain ⟨ε₁, hε₁, hε₁2, hlt⟩ := exists_cornerCoordinate_lt 2
  set ε := ε₁ / 2 with hεdef
  have hε : 0 < ε := half_pos hε₁
  let β : ContDiffBump (0 : ℝ × ℝ) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hβ0 : ∀ p : ℝ × ℝ, ε ≤ ‖p‖ → β p = 0 := fun p hp =>
    β.zero_of_le_dist (by simpa [dist_zero_right] using hp)
  have hβ1 : ∀ p : ℝ × ℝ, ‖p‖ ≤ ε / 2 → β p = 1 := fun p hp =>
    β.one_of_mem_closedBall (by simpa [dist_zero_right] using hp)
  set η := ε / 4 with hηdef
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 / 2 := by linarith
  set φ : ℝ → ℝ := fun t => Real.smoothTransition ((t + 2 * η) / (4 * η)) with hφ
  have hφ0 : ∀ t ≤ -(2 * η), φ t = 0 := fun t ht => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hφ1 : ∀ t, 2 * η ≤ t → φ t = 1 := fun t ht => Real.smoothTransition.one_of_one_le
    ((one_le_div (by positivity)).2 (by linarith))
  have hφI : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set a : ℝ × ℝ → ℝ := fun p => β p
  set b : ℝ × ℝ → ℝ := fun p => (1 - β p) * (1 - φ p.2)
  set c : ℝ × ℝ → ℝ := fun p => (1 - β p) * φ p.2
  have hsum : ∀ p, a p + b p + c p = 1 := fun p => by simp only [a, b, c]; ring
  have hnn : ∀ p, 0 ≤ a p ∧ 0 ≤ b p ∧ 0 ≤ c p := fun p =>
    ⟨β.nonneg, mul_nonneg (sub_nonneg.2 β.le_one) (sub_nonneg.2 (hφI p.2).2),
      mul_nonneg (sub_nonneg.2 β.le_one) (hφI p.2).1⟩
  have haw : ∀ p ∈ triangleStrip, a p ≠ 0 → p.1 < 1 / 2 ∧ cornerCoordinate p ∈ strip ∧
      cornerPoint (cornerFold (cornerCoordinate p)) = p := fun p hp h => by
    have hn : ‖p‖ < ε := not_le.1 fun h' => h (hβ0 p h')
    have hs : p.1 < 1 / 2 := by
      linarith [(le_abs_self p.1).trans (norm_fst_le p)]
    refine ⟨hs, (cornerCoordinate_mem hp hs).1, ?_⟩
    rw [cornerFold, foldTime_of_le one_pos
      (show (cornerCoordinate p).2 ≤ -(2 * 1) by linarith [hlt p hp (by linarith)]), Prod.mk.eta,
      cornerPoint_cornerCoordinate hp hs]
  have hout : ∀ p : ℝ × ℝ, 0 ≤ p.1 → β p ≠ 1 → η ≤ p.1 ∨ 2 * η < |p.2| := fun p hp h => by
    by_contra h'
    push Not at h'
    refine h (hβ1 p ?_)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp]
    exact max_le (by linarith [h'.1]) (by linarith [h'.2])
  have hbw : ∀ p ∈ strip, b p ≠ 0 → p.2 ≤ -(2 * η) ∨ (η ≤ p.1 ∧ p.2 ≤ 1) := fun p hp h => by
    have hb := left_ne_zero_of_mul h
    have ht : p.2 < 2 * η := not_le.1 fun h' => right_ne_zero_of_mul h (by rw [hφ1 _ h', sub_self])
    rcases hout p hp.1.1 (fun e => hb (by rw [e, sub_self])) with hs | ha
    · exact Or.inr ⟨hs, by linarith⟩
    · rcases lt_abs.1 ha with h' | h'
      · linarith
      · exact Or.inl (by linarith)
  have hcw : ∀ p ∈ strip, c p ≠ 0 → 2 * η ≤ p.2 ∨ (η ≤ p.1 ∧ -1 ≤ p.2) := fun p hp h => by
    have hb := left_ne_zero_of_mul h
    have ht : -(2 * η) < p.2 := not_le.1 fun h' => right_ne_zero_of_mul h (hφ0 _ h')
    rcases hout p hp.1.1 (fun e => hb (by rw [e, sub_self])) with hs | ha
    · exact Or.inr ⟨hs, by linarith⟩
    · rcases lt_abs.1 ha with h' | h'
      · exact Or.inl h'.le
      · linarith
  -- the gauges of the folds
  obtain ⟨hcl, φl, hrl⟩ := isContinuousFamily_leftFold hr hc hη hη1
  obtain ⟨hcr, φr, hrr⟩ := isContinuousFamily_rightFold hr hc hη hη1
  obtain ⟨hcc, φc, hrc⟩ := isContinuousFamily_cornerFold hr hc hK
  filter_upwards [self_mem_nhdsWithin,
    (hG₀.isGauge_leftFold hη hη1).eventually_exists_gauge hF.1 hrl hcl hτ₀ hδ',
    (hG₀.isGauge_rightFold (hr τ₀ hτ₀) hη hη1).eventually_exists_gauge
      (show (shiftAngle F.ac k).ExtendsLocally from hF.2.2) hrr hcr hτ₀ hδ',
    (hG₀.isGauge_cornerFold (hr τ₀ hτ₀)).eventually_exists_gauge hF.2.1 hrc hcc hτ₀ hδ']
    with τ hτ ⟨L, hL, hLn⟩ ⟨R, hR, hRn⟩ ⟨Q, hQ, hQn⟩
  set G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p =>
    a p • Q (cornerCoordinate p) + b p • L p + c p • R p with hGdef
  have hLp : ∀ p ∈ strip, b p ≠ 0 → leftFold η p = p := fun p hp h =>
    (leftFold_eq hη hη1 p).1 (hbw p hp h)
  have hRp : ∀ p ∈ strip, c p ≠ 0 → rightFold η p = p := fun p hp h =>
    (rightFold_eq hη hη1 p).1 (hcw p hp h)
  -- distance
  have hGn : ∀ p ∈ triangleStrip, ‖G p - G₀ p‖ ≤ δ' := fun p hp => by
    have hw : ∀ {w : ℝ} {H : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, 0 ≤ w → (w ≠ 0 → ‖H - G₀ p‖ ≤ δ') →
        ‖w • (H - G₀ p)‖ ≤ w * δ' := fun {w H} h0 h => by
      rw [norm_smul, Real.norm_of_nonneg h0]
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · exact mul_le_mul_of_nonneg_left (h hw) h0
    have e : G p - G₀ p = a p • (Q (cornerCoordinate p) - G₀ p) + b p • (L p - G₀ p) +
        c p • (R p - G₀ p) := by
      calc G p - G₀ p = G p - (a p + b p + c p) • G₀ p := by rw [hsum, one_smul]
        _ = _ := by simp only [hGdef]; module
    rw [e]
    refine (norm_add₃_le (a := a p • (Q (cornerCoordinate p) - G₀ p))).trans
      ((add_le_add (add_le_add (hw (hnn p).1 fun h => ?_) (hw (hnn p).2.1 fun h => ?_))
        (hw (hnn p).2.2 fun h => ?_)).trans
          (le_of_eq (by rw [← add_mul, ← add_mul, hsum, one_mul])))
    · obtain ⟨-, hm, e⟩ := haw p hp h
      have := hQn _ hm
      rwa [e] at this
    · have := hLn p hp.1
      rwa [hLp p hp.1 h] at this
    · have := hRn p hp.1
      rwa [hRp p hp.1 h] at this
  have hframe : ∀ p ∈ triangleStrip, ∀ (w : Fin d → ℂ)
      (T : TangentSpace 𝓘(ℝ, Fin d → ℂ) ((r τ).map p)),
      (a p ≠ 0 → (r τ).frame p (Q (cornerCoordinate p) w) = T) →
      (b p ≠ 0 → (r τ).frame p (L p w) = T) → (c p ≠ 0 → (r τ).frame p (R p w) = T) →
      (r τ).frame p (G p w) = T := fun p _ w T h1 h2 h3 =>
    apply_combination _ (hsum p) h1 h2 h3
  have hp1 : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ triangleStrip := fun t =>
    ⟨⟨by simp, mem_univ _⟩, fun h => by simpa using congrArg Prod.fst (mem_singleton_iff.1 h)⟩
  refine ⟨G, ⟨fun p hp => ?_, fun p hp => ?_, fun p hp w => ?_, fun t w => ?_, fun t ht w => ?_,
    fun t ht w => ?_, ?_, ?_, ?_⟩, fun p hp => (hGn p hp).trans (min_le_left _ _)⟩
  · -- smoothness
    have hbs : ContDiffOn ℝ ∞ (fun p => b p • L p + c p • R p) triangleStrip :=
      ((((contDiff_const.sub β.contDiff).mul (contDiff_const.sub
        ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).comp
          contDiff_snd))).contDiffOn.smul hL.contDiffOn).add
      (((contDiff_const.sub β.contDiff).mul
        ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).comp
          contDiff_snd)).contDiffOn.smul hR.contDiffOn)).mono fun q hq => hq.1
    have has : ContDiffWithinAt ℝ ∞ (fun p => a p • Q (cornerCoordinate p)) triangleStrip p := by
      rcases lt_or_ge ‖p‖ ε₁ with hn | hn
      · have hmem : triangleStrip ∩ {q | ‖q‖ < ε₁} ∈ 𝓝[triangleStrip] p :=
          inter_mem_nhdsWithin _ ((isOpen_lt continuous_norm continuous_const).mem_nhds hn)
        refine ContDiffWithinAt.mono_of_mem_nhdsWithin (s := triangleStrip ∩ {q | ‖q‖ < ε₁})
          (β.contDiff.contDiffOn.smul (hQ.contDiffOn.comp (contDiffOn_cornerCoordinate.mono
            fun q hq => ⟨hq.1, ?_⟩) fun q hq => (cornerCoordinate_mem hq.1 ?_).1) p ⟨hp, hn⟩) hmem
        all_goals
          have hn' : ‖q‖ < ε₁ := hq.2
          show q.1 < 1 / 2
          linarith [(le_abs_self q.1).trans (norm_fst_le q)]
      · refine contDiffWithinAt_const.congr_of_eventuallyEq (f := fun _ => (0 : _ →L[ℝ] _)) ?_ ?_
        · filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
            continuous_norm).mem_nhds (show ε < ‖p‖ by linarith))] with q hq
          simp only [a, hβ0 q (le_of_lt hq)]
          module
        · simp only [a, hβ0 p (by linarith)]
          module
    have := has.add (hbs p hp)
    simpa only [hGdef, add_assoc] using this
  · exact ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_and_norm_inverse_le (hG₀.isUnit hp)
      (hC p hp) (by
        calc C * ‖G p - G₀ p‖ ≤ C * (1 / (2 * C)) := by
              gcongr; exact (hGn p hp).trans (min_le_right _ _)
          _ = 1 / 2 := by field_simp)).1
  · have hm : ∀ (t : ℝ) (H : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
        (t ≠ 0 → frameStructure (r τ) p * H = H * FloerAnalysis.Gauge.mulI d) →
        t • H (Complex.I • w) = t • frameStructure (r τ) p (H w) := fun t H h => by
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · exact congrArg (t • ·) (DFunLike.congr_fun (h ht) w).symm
    have e : G p (Complex.I • w) = frameStructure (r τ) p (G p w) := by
      simp only [hGdef, _root_.add_apply, _root_.smul_apply, map_add, map_smul]
      rw [hm _ _ fun h => ?_, hm _ _ fun h => ?_, hm _ _ fun h => ?_]
      · have := hR.frameStructure_mul (hrr τ hτ) hp.1
        change frameStructure (r τ) (rightFold η p) * _ = _ at this
        rwa [hRp p hp.1 h] at this
      · have := hL.frameStructure_mul (hrl τ hτ) hp.1
        change frameStructure (r τ) (leftFold η p) * _ = _ at this
        rwa [hLp p hp.1 h] at this
      · obtain ⟨-, hcm, ep⟩ := haw p hp h
        have := hQ.frameStructure_mul (hrc τ hτ) hcm
        change frameStructure (r τ) (cornerPoint (cornerFold (cornerCoordinate p))) * _ = _ at this
        rwa [ep] at this
    rw [e, frame_triangleStructure (hr τ hτ) hp]
  · -- the edge `s = 1`
    refine hframe _ (hp1 t) w _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · exact absurd (haw _ (hp1 t) h).1 (by norm_num)
    · have := hL.edge_one t w
      have e := hLp _ (hp1 t).1 h
      change (r τ).frame (leftFold η (1, t)) (L (1, t) w) =
        F.ab.frameα ((r τ).map (leftFold η (1, t))) w at this
      rwa [e] at this
    · have := hR.edge_one t w
      have e := hRp _ (hp1 t).1 h
      change (r τ).frame (rightFold η (1, t)) (R (1, t) w) =
        F.ac.frameα ((r τ).map (rightFold η (1, t))) w at this
      rw [e, F.frame_α _ (map_mem_of_image_eq ((hr τ hτ).2.2.2.2.1 t).1)] at this
      exact this
  · -- the edge `s = 0` before the corner
    have hp0 := (edge_mem_triangleStrip ht.ne).1
    refine hframe _ hp0 w _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · obtain ⟨hs, hcm, ep⟩ := haw _ hp0 h
      have e1 : ((1 : ℝ), (cornerCoordinate (0, t)).2) = cornerCoordinate (0, t) :=
        Prod.ext (cornerCoordinate_edge.2 ht).symm rfl
      have := hQ.edge_one (cornerCoordinate (0, t)).2 w
      rw [e1] at this
      change (r τ).frame (cornerPoint (cornerFold (cornerCoordinate (0, t))))
          (Q (cornerCoordinate (0, t)) w) =
        F.bc.frameα ((r τ).map (cornerPoint (cornerFold (cornerCoordinate (0, t))))) w at this
      rw [ep, F.frame_β _ (map_mem_of_image_eq (((hr τ hτ).2.2.2.2.1 t).2.1 ht))] at this
      exact this
    · have := hL.edge_zero t w
      have e := hLp _ hp0.1 h
      change (r τ).frame (leftFold η (0, t)) (L (0, t) w) =
        F.ab.frameβ ((r τ).map (leftFold η (0, t))) w at this
      rwa [e] at this
    · exact absurd (hcw _ hp0.1 h) (fun h' => by rcases h' with h' | ⟨h', -⟩ <;> linarith)
  · -- the edge `s = 0` after the corner
    have hp0 := (edge_mem_triangleStrip ht.ne').1
    refine hframe _ hp0 w _ (fun h => ?_) (fun h => ?_) (fun h => ?_)
    · obtain ⟨hs, hcm, ep⟩ := haw _ hp0 h
      have e0 : ((0 : ℝ), (cornerCoordinate (0, t)).2) = cornerCoordinate (0, t) :=
        Prod.ext (cornerCoordinate_edge.1 ht).symm rfl
      have := hQ.edge_zero (cornerCoordinate (0, t)).2 w
      rw [e0] at this
      change (r τ).frame (cornerPoint (cornerFold (cornerCoordinate (0, t))))
          (Q (cornerCoordinate (0, t)) w) =
        F.bc.frameβ ((r τ).map (cornerPoint (cornerFold (cornerCoordinate (0, t))))) w at this
      rw [ep, F.frame_γ _ (map_mem_of_image_eq (((hr τ hτ).2.2.2.2.1 t).2.2 ht))] at this
      exact this
    · exact absurd (hbw _ hp0.1 h) (fun h' => by rcases h' with h' | ⟨h', -⟩ <;> linarith)
    · have := hR.edge_zero t w
      have e := hRp _ hp0.1 h
      change (r τ).frame (rightFold η (0, t)) (R (0, t) w) =
        F.ac.frameβ ((r τ).map (rightFold η (0, t))) w at this
      rwa [e] at this
  · -- the left end
    refine convergesAtEnd_of_endMap (ε := 1) (T := 1) (by simpa using hL.left) fun p hp hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have hn : ε ≤ ‖p‖ := by
      have := (le_abs_self (-p.2)).trans ((abs_neg _).trans_le (norm_snd_le p))
      linarith
    have ea : a p = 0 := hβ0 p hn
    have eφ : φ p.2 = 0 := hφ0 _ (by linarith)
    have e : G p = L p := by
      simp only [hGdef, a, b, c] at ea ⊢
      rw [ea, eφ]
      module
    show ((r τ).frameInChart x p).comp (G p) = _
    rw [show endMap 1 p = p by simp [endMap_apply], e]
    show _ = ((r τ).frameInChart x (leftFold η p)).comp (L p)
    rw [(leftFold_eq hη hη1 p).1 (Or.inl (by linarith))]
  · -- the middle corner
    obtain ⟨T, hT'⟩ := ContactIndependence.exists_forall_norm_cornerPoint_lt (half_pos hε)
    refine convergesAtEnd_of_endMap (ε := 1) (T := max T 2) (by simpa using hQ.left)
      fun q hq hT => ?_
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    have hq0 : q.2 < 0 := by linarith [le_max_right T 2]
    have ea : β (cornerPoint q) = 1 := hβ1 _ (hT' q (by linarith [le_max_left T 2])).le
    have e : G (cornerPoint q) = Q q := by
      simp only [hGdef, a, b, c]
      rw [ea, ContactIndependence.cornerCoordinate_cornerPoint hq0 hq.1]
      module
    show ((r τ).frameInChart y (cornerPoint q)).comp (G (cornerPoint q)) = _
    rw [show endMap 1 q = q by simp [endMap_apply], e]
    show _ = ((r τ).frameInChart y (cornerPoint (cornerFold q))).comp (Q q)
    rw [cornerFold, foldTime_of_le one_pos (by linarith [le_max_right T 2])]
  · -- the right end
    refine convergesAtEnd_of_endMap (ε := 1) (T := 1)
      (by simpa [shiftEnd_zero, shiftAngle] using hR.right) fun p hp hT => ?_
    simp only [Units.val_one, Int.cast_one, one_mul] at hT
    have hn : ε ≤ ‖p‖ := by
      have := (le_abs_self p.2).trans (norm_snd_le p)
      linarith
    have ea : a p = 0 := hβ0 p hn
    have eφ : φ p.2 = 1 := hφ1 _ (by linarith)
    have e : G p = R p := by
      simp only [hGdef, a, b, c] at ea ⊢
      rw [ea, eφ]
      module
    show ((r τ).frameInChart v p).comp (G p) = _
    rw [show endMap 1 p = p by simp [endMap_apply], e]
    show _ = ((r τ).frameInChart v (rightFold η p)).comp (R p)
    rw [(rightFold_eq hη hη1 p).1 (Or.inl (by linarith))]

end FarFloer.Signs
