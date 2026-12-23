/-
Local signs of maps into oriented three-manifolds.
-/
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Lemmas.Manifold.Orientation.SmoothSign
import Canon.Lemmas.Topology.LocalDegree

/-!
# Local signs and orientation preserving homeomorphisms

Local signs compose with maps of local degree one, are one for smooth positive maps, and decide
whether a homeomorphism preserves orientations.

## Main results

* `FiniteTypeFoundations.hasLocalSign_of_preservesAt`.
* `FiniteTypeFoundations.exists_transition`, `FiniteTypeFoundations.exists_positive_map`.
* `FiniteTypeFoundations.homeomorphPreserves_of_hasLocalSign`.
-/

open Set Topology Filter Module DoubleModels
open scoped Manifold

noncomputable section

namespace FiniteTypeFoundations

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N] {o : Manifold.Orientation (𝓡 3) N} {f : Space → N} {T : Space → Space}
  {y : Space}

/-- A map of local degree one does not change a local sign. -/
theorem hasLocalSign_comp {s : ℤ} (h : o.HasLocalSign f (T y) s)
    (hT : IsOrientationPreservingAt T y) : o.HasLocalSign (f ∘ T) y s := by
  obtain ⟨A, hA, hop⟩ := h
  exact ⟨A, hA, hop.comp hT⟩

/-- Two positive maps differ by a map of local degree one. -/
theorem isOrientationPreservingAt_of_hasLocalSign {U W : Set Space} (hW : IsOpen W)
    (hTc : ContinuousOn T W) (hTi : InjOn T W) (hTm : MapsTo T W U) (hy : y ∈ W)
    (hfc : ContinuousOn f U) (hfi : InjOn f U) (h : o.HasLocalSign f (T y) 1)
    (h' : o.HasLocalSign (f ∘ T) y 1) : IsOrientationPreservingAt T y := by
  refine (isOrientationPreservingAt_or_reflect hW hTc hTi hy).resolve_right fun hT => ?_
  obtain ⟨R, hR, hdet⟩ := exists_reflection_three
  have hRR : ∀ v, R.toContinuousLinearEquiv (reflect 3 v) + 0 = v := fun v => by
    show R (reflect 3 v) + 0 = v
    rw [hR, reflect_reflect, add_zero]
  have h2 : o.HasLocalSign (fun w => f (R.toContinuousLinearEquiv w + 0))
      ((reflect 3 ∘ T) y) (-1 * 1) := by
    refine Manifold.Orientation.HasLocalSign.comp_linear_add _ 0
      (Or.inr ⟨rfl, lt_of_eq_of_lt hdet (by norm_num)⟩) ?_
    rwa [Function.comp_apply, hRR]
  have h3 : o.HasLocalSign (f ∘ T) y (-1 * 1) := (hasLocalSign_comp h2 hT).congr
    (Eventually.of_forall fun w => congrArg f (hRR (T w)))
  exact absurd (h'.unique hW (hfc.comp hTc hTm) (hfi.comp hTi hTm) hy h3) (by norm_num)

/-- **A smooth positive map has local sign one.** -/
theorem hasLocalSign_of_preservesAt
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o f y)
    (hd : MDifferentiableAt (𝓡 3) (𝓡 3) f y) (hc : ∀ᶠ z in 𝓝 y, ContinuousAt f z) :
    o.HasLocalSign f y 1 :=
  Manifold.Orientation.hasLocalSign_of_preservesAt h hd hc

/-- An injective map is compared with an open embedding through a transition map. -/
theorem exists_transition {X : Type} [TopologicalSpace X] {U₁ U₂ : Set Space} {k₁ k₂ : Space → X}
    {q₁ q₂ : Space} (hU₁ : IsOpen U₁) (hc₁ : ContinuousOn k₁ U₁) (hi₁ : InjOn k₁ U₁)
    (hq₁ : q₁ ∈ U₁) (hemb : IsOpenEmbedding (U₂.domRestrict k₂)) (hq₂ : q₂ ∈ U₂)
    (he : k₁ q₁ = k₂ q₂) :
    ∃ (W : Set Space) (T : Space → Space), IsOpen W ∧ q₁ ∈ W ∧ ContinuousOn T W ∧ InjOn T W ∧
      MapsTo T W U₂ ∧ T q₁ = q₂ ∧ k₂ ∘ T =ᶠ[𝓝 q₁] k₁ := by
  have : Nonempty U₂ := ⟨⟨q₂, hq₂⟩⟩
  let e := hemb.toOpenPartialHomeomorph (U₂.domRestrict k₂)
  let W : Set Space := U₁ ∩ k₁ ⁻¹' range (U₂.domRestrict k₂)
  have hW : IsOpen W := hc₁.isOpen_inter_preimage hU₁ hemb.isOpen_range
  have hmem : ∀ v ∈ W, k₁ v ∈ e.target := fun v hv => by simpa [e] using hv.2
  have hk : ∀ v ∈ W, k₂ (e.symm (k₁ v) : U₂) = k₁ v := fun v hv => e.right_inv (hmem v hv)
  have hq₁W : q₁ ∈ W := ⟨hq₁, ⟨q₂, hq₂⟩, he.symm⟩
  refine ⟨W, fun v => ((e.symm (k₁ v) : U₂) : Space), hW, hq₁W,
    continuous_subtype_val.comp_continuousOn
      (e.continuousOn_symm.comp (hc₁.mono inter_subset_left) hmem),
    fun a ha b hb h => hi₁ ha.1 hb.1 ?_, fun v _ => (e.symm (k₁ v)).2, ?_,
    eventually_of_mem (hW.mem_nhds hq₁W) hk⟩
  · calc k₁ a = k₂ (e.symm (k₁ a) : U₂) := (hk a ha).symm
      _ = k₂ (e.symm (k₁ b) : U₂) := congrArg k₂ h
      _ = k₁ b := hk b hb
  · exact (injOn_iff_injective.2 hemb.injective) (e.symm (k₁ q₁)).2 hq₂ ((hk q₁ hq₁W).trans he)

/-- Around every point there is a connected positive map. -/
theorem exists_positive_map (o : Manifold.Orientation (𝓡 3) N) (x : N) :
    ∃ (V : Set Space) (g : Space → N), IsOpen V ∧ IsPreconnected V ∧ ContinuousOn g V ∧
      InjOn g V ∧ x ∈ g '' V ∧ ∀ a ∈ V, o.HasLocalSign g a 1 := by
  set c := chartAt (EuclideanSpace ℝ (Fin 3)) x
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 c.open_target _
    (c.map_source (mem_chart_source _ x))
  let B : Set Space := Metric.ball (c x) r
  have hB : IsOpen B := Metric.isOpen_ball
  have hBc : IsPreconnected B := (convex_ball _ r).isPreconnected
  have hc : ContinuousOn c.symm B := c.continuousOn_symm.mono hsub
  have hi : InjOn c.symm B := c.symm.injOn.mono hsub
  have hx : c x ∈ B := Metric.mem_ball_self hr
  obtain ⟨s, hs⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o hB hc hi hx
  rcases hs.eq_one_or_neg_one with rfl | rfl
  · exact ⟨B, c.symm, hB, hBc, hc, hi, ⟨c x, hx, c.left_inv (mem_chart_source _ x)⟩,
      fun a ha => hs.of_isPreconnected (by norm_num) hB hc hi hBc Subset.rfl hx ha⟩
  · obtain ⟨R, -, hdet⟩ := exists_reflection_three
    let L := R.toContinuousLinearEquiv
    refine ⟨L ⁻¹' B, fun w => c.symm (L w + 0), hB.preimage L.continuous, ?_,
      hc.comp (L.continuous.add continuous_const).continuousOn fun w hw => by simpa using hw,
      fun a ha b hb e => L.injective (add_left_injective (0 : Space)
        (hi (by simpa using ha) (by simpa using hb) e)),
      ⟨L.symm (c x), by simpa using hx, ?_⟩, fun a ha => ?_⟩
    · exact L.toHomeomorph.isPreconnected_preimage.2 hBc
    · show c.symm (L (L.symm (c x)) + 0) = x
      rw [L.apply_symm_apply, add_zero, c.left_inv (mem_chart_source _ x)]
    · have h1 : o.HasLocalSign c.symm (L a + 0) (-1) :=
        hs.of_isPreconnected (by norm_num) hB hc hi hBc Subset.rfl hx (by simpa using ha)
      have h2 := Manifold.Orientation.HasLocalSign.comp_linear_add (d := -1) L 0
        (Or.inr ⟨rfl, lt_of_eq_of_lt hdet (by norm_num)⟩) h1
      simpa using h2

/-- **A homeomorphism which takes positive maps to positive maps preserves orientation.** -/
theorem homeomorphPreserves_of_hasLocalSign {N' : Type} [TopologicalSpace N']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N'] [IsManifold (𝓡 3) 1 N']
    {o' : Manifold.Orientation (𝓡 3) N'} {h : N ≃ₜ N'}
    (hh : ∀ (U : Set Space) (f : Space → N), IsOpen U → ContinuousOn f U → InjOn f U →
      ∀ y ∈ U, o.HasLocalSign f y 1 → o'.HasLocalSign (h ∘ f) y 1) :
    o.HomeomorphPreserves o' h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x _ => ?_
  obtain ⟨R, -, hdet⟩ := exists_reflection_three
  let w : _root_.Orientation ℝ Space (Fin (finrank ℝ Space)) :=
    (Manifold.Orientation.euclidean 3).toFun 0
  let w' : _root_.Orientation ℝ Space (Fin (finrank ℝ Space)) := o.toFun x
  obtain ⟨A, hA⟩ : ∃ A : Space ≃ₗ[ℝ] Space,
      _root_.Orientation.map (Fin (finrank ℝ Space)) A w = w' := by
    rcases _root_.Orientation.eq_or_eq_neg w' w (Fintype.card_fin _) with hx | hx
    · exact ⟨LinearEquiv.refl ℝ _, by rw [_root_.Orientation.map_refl]; exact hx.symm⟩
    · refine ⟨R.toLinearEquiv, ?_⟩
      rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2
        (lt_of_eq_of_lt hdet (by norm_num))]
      exact hx.symm
  set φ := extChartAt (𝓡 3) x with hφ
  set ψ := extChartAt (𝓡 3) (h x)
  let Ac : Space ≃L[ℝ] Space := A.toContinuousLinearEquiv
  let f : Space → N := fun v => φ.symm (Ac v)
  let U : Set Space := Ac ⁻¹' φ.target
  have hU : IsOpen U := (isOpen_extChartAt_target x).preimage Ac.continuous
  have hfc : ContinuousOn f U :=
    (continuousOn_extChartAt_symm x).comp Ac.continuous.continuousOn fun v hv => hv
  have hfi : InjOn f U := fun a ha b hb e => Ac.injective (φ.symm.injOn ha hb e)
  set q : Space := Ac.symm (φ x) with hq
  have hqU : q ∈ U := by
    show Ac (Ac.symm (φ x)) ∈ φ.target
    rw [Ac.apply_symm_apply]
    exact mem_extChartAt_target x
  have hfq : f q = x := by
    show φ.symm (Ac (Ac.symm (φ x))) = x
    rw [Ac.apply_symm_apply, hφ, extChartAt_to_inv]
  have hsign : o.HasLocalSign f q 1 := by
    refine ⟨A, Or.inl ⟨rfl, hA.trans (by rw [hfq])⟩, ?_⟩
    refine (isOrientationPreservingAt_id q).congr
      (eventually_of_mem (hU.mem_nhds hqU) fun v hv => ?_)
    show v = A.symm (extChartAt (𝓡 3) (f q) (φ.symm (Ac v)))
    rw [hfq, ← hφ, φ.right_inv hv]
    exact (A.symm_apply_apply v).symm
  obtain ⟨A', hA', hop⟩ := hh U f hU hfc hfi q hqU hsign
  have hA'' : _root_.Orientation.map (Fin (finrank ℝ Space)) A'
      ((Manifold.Orientation.euclidean 3).toFun 0) = o'.toFun (h x) := by
    have h1 := (hA'.resolve_right fun h => absurd h.1 (by norm_num)).2
    rw [Function.comp_apply, hfq] at h1
    exact h1
  have hop' : IsOrientationPreservingAt (fun v => A'.symm (ψ (h (f v)))) q := by
    have h1 := hop
    simp only [Function.comp_apply, hfq] at h1
    exact h1
  obtain ⟨ε, hε, K, hK, hK01, hK0⟩ := hop'.exists_ball_homotopy
  refine ⟨A.symm.trans A', Ac.symm ⁻¹' Metric.ball q ε,
    fun z => ψ (h x) + A'.toContinuousLinearEquiv (K (z.2, Ac.symm z.1)), ?_, ?_, ?_,
    fun v hv => ⟨?_, ?_, fun t ht => ?_⟩⟩
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    refine (Manifold.Orientation.map_trans_apply A.symm A' _).trans ?_
    refine Eq.trans (congrArg _ ?_) hA''
    refine (congrArg (_root_.Orientation.map (Fin (finrank ℝ Space)) A.symm) hA).symm.trans ?_
    rw [← _root_.Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  · exact Ac.symm.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds q hε)
  · refine continuousOn_const.add (A'.toContinuousLinearEquiv.continuous.comp_continuousOn ?_)
    exact hK.comp (continuousOn_snd.prodMk
      (Ac.symm.continuous.comp continuous_fst).continuousOn) fun z hz => ⟨hz.2, hz.1⟩
  · show ψ (h x) + A' (K ((0 : ℝ), Ac.symm v)) = ψ (h (φ.symm v))
    rw [(hK01 _ hv).1, map_sub, A'.apply_symm_apply, A'.apply_symm_apply, hfq,
      show f (Ac.symm v) = φ.symm v from congrArg φ.symm (Ac.apply_symm_apply v),
      add_sub_cancel]
  · show ψ (h x) + A' (K ((1 : ℝ), Ac.symm v)) - ψ (h x) = A' (A.symm (v - φ x))
    rw [(hK01 _ hv).2, add_sub_cancel_left, map_sub A.symm]
    rfl
  · show ψ (h x) + A' (K (t, Ac.symm v)) = ψ (h x) ↔ v = φ x
    rw [add_eq_left, LinearEquiv.map_eq_zero_iff, hK0 t ht _ hv, hq, EmbeddingLike.apply_eq_iff_eq]

end FiniteTypeFoundations

end
