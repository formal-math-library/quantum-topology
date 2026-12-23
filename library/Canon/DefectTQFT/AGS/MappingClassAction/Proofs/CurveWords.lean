import Canon.DefectTQFT.AGS.MappingClassAction.Proofs.ClosedModel
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.DefectTQFT.AGS.CiliumSweep
import Canon.Lemmas.DefectTQFT.AGS.DiscComplementPuncture
import Canon.Lemmas.DefectTQFT.AGS.SmallLoop
import Canon.Lemmas.GroupTheory.FreeGroupHopfian
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.PlanarSubset
import Canon.Lemmas.Surface.PointPush.Exists
import Canon.Lemmas.Surface.SphereSimplyConnected
import Canon.Lemmas.Topology.SquarePath
import Canon.Lemmas.FurtherTheory.FatGraph.Plaquette

/-!
# Every curve of a closed surface with a fat graph has a word

Route: an injective map homotopic to the identity, a point push followed by an expansion of a
plane around a point off the curve, carries the curve into the surface of the graph and through
the vertex.  There a sweep along the strip takes it off the cilium.  The loops of the graph
generate the group of its surface, which is free of the same rank as the group of the closed
surface less a point.

## Main results

* `DefectTQFT.AGS.surjective_graphClassHom`: the loops generate the group of the graph surface.
* `DefectTQFT.AGS.exists_isCurveWord`: every simple closed curve has a word.
-/

open Set Function Metric Topology FactorizationHomology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace DefectTQFT.AGS

variable {g : ℕ}

/-- The loops of the standard fat graph generate the fundamental group of its surface. -/
theorem surjective_graphClassHom (hg : 0 < g) :
    Surjective (graphClassHom (standardPattern g)) := by
  obtain ⟨D, J, J', hD, hJ, hJr, -, hJ', hbij, -⟩ := exists_standardModel_group hg
  obtain ⟨h₁⟩ := nonempty_homeomorph_compl_disc_compl_centre hD
  let h : GluingPattern.Carrier.{0} (standardPattern g) ≃ₜ
      ↥({D 0}ᶜ : Set (Surface.standard g)) :=
    hJ.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr hJr).trans h₁)
  let b := basePoint (standardPattern g)
  let m := FundamentalGroup.Concat.map J' (rfl : J' b = J' b)
  let Θ := MulEquiv.ofBijective _ hbij
  have hsurj : Surjective m := fun x => by
    obtain ⟨a, rfl⟩ := hbij.2 x
    exact ⟨_, rfl⟩
  have : PathConnectedSpace (GluingPattern.Carrier.{0} (standardPattern g)) := by
    have := planeHomeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (Orthant ∅)
      (GluingPattern.Carrier.{0} (standardPattern g))
    have : CompactSpace (Surface.standard g) :=
      isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
    have : ConnectedSpace (Surface.standard g) :=
      isConnected_iff_connectedSpace.1
        (_root_.Surface.StandardModel.isPathConnected_carrier g).isConnected
    have : PreconnectedSpace ↥(D '' closedBall 0 1)ᶜ :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_compl_disc hD one_pos)
    let h₀ := hJ.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hJr)
    have : PreconnectedSpace (GluingPattern.Carrier.{0} (standardPattern g)) :=
      h₀.symm.surjective.denseRange.preconnectedSpace h₀.symm.continuous
    have : ConnectedSpace (GluingPattern.Carrier.{0} (standardPattern g)) :=
      { toNonempty := ⟨basePoint _⟩ }
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let p : Path (J' b) (h b) :=
    (PathConnectedSpace.somePath (h.symm (J' b)) b).map h.continuous |>.cast
      (h.apply_symm_apply _).symm rfl
  let E := (Θ.trans (FundamentalGroup.Concat.basepointChange p)).trans
    (MulEquiv.ofBijective _ (bijective_concat_map h (rfl : h b = h b))).symm
  let f := Θ.symm.toMonoidHom.comp (m.comp E.toMonoidHom)
  have hf : Surjective f := Θ.symm.surjective.comp (hsurj.comp E.surjective)
  have hinj : Injective m := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := E.surjective x
    obtain ⟨a', rfl⟩ := E.surjective y
    exact congrArg E (FreeGroup.injective_of_surjective_endomorphism hf
      (congrArg Θ.symm hxy))
  intro x
  obtain ⟨a, ha⟩ := hbij.2 (m x)
  exact ⟨a, hinj ha⟩

/-- A homotopy of the identity of an embedded space that moves only a compact set extends. -/
theorem exists_homotopy_extend {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] [T2Space Y]
    {D : Z → Y} (hD : IsOpenEmbedding D) {K : Set Z} (hK : IsCompact K) {P : I × Z → Z}
    (hP : Continuous P) (h0 : ∀ z, P (0, z) = z) (hfix : ∀ s, ∀ z ∉ K, P (s, z) = z) :
    ∃ F : C(I × Y, Y), (∀ y, F (0, y) = y) ∧ (∀ s z, F (s, D z) = D (P (s, z))) ∧
      ∀ s y, y ∉ D '' K → F (s, y) = y := by
  let F : I × Y → Y := fun q => Function.extend D (fun z => D (P (q.1, z))) id q.2
  have happ : ∀ s z, F (s, D z) = D (P (s, z)) := fun s z => hD.injective.extend_apply _ _ z
  have hout : ∀ s y, y ∉ D '' K → F (s, y) = y := fun s y hy => by
    by_cases h : y ∈ range D
    · obtain ⟨z, rfl⟩ := h
      rw [happ, hfix s z fun hz => hy ⟨z, hz, rfl⟩]
    · exact Function.extend_apply' _ _ _ h
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨s, y⟩ => ?_
    by_cases hy : y ∈ range D
    · obtain ⟨z, rfl⟩ := hy
      refine ((IsOpenEmbedding.id.prodMap hD).continuousAt_iff (x := (s, z))).1 ?_
      exact ((hD.continuous.comp hP).congr fun q => (happ q.1 q.2).symm).continuousAt
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [((hK.image hD.continuous).isClosed.isOpen_compl.preimage
        continuous_snd).mem_nhds fun h => hy (image_subset_range _ _ h)] with q hq
      exact (hout q.1 q.2 hq).symm
  refine ⟨⟨F, hF⟩, fun y => ?_, happ, hout⟩
  show F (0, y) = y
  by_cases h : y ∈ range D
  · obtain ⟨z, rfl⟩ := h
    rw [happ, h0]
  · exact Function.extend_apply' _ _ _ h

/-- A homotopy of the plane, fixed outside the disc of radius `3`, that ends at an injective map
which carries a small disc about a point of the unit disc over the disc of radius `2`. -/
theorem exists_plane_spread {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ P : I × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous P ∧ (∀ z, P (0, z) = z) ∧
      (∀ s z, z ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 → P (s, z) = z) ∧
      Injective (fun z => P (1, z)) ∧ ∀ z, P (1, z) ∈ ball 0 2 → z ∈ ball u r := by
  let ρ := min (r / 2) 1
  have hρ : 0 < ρ := lt_min (half_pos hr) one_pos
  let K := 6 / ρ
  have hKρ : K * ρ = 6 := div_mul_cancel₀ 6 hρ.ne'
  have hK : 6 ≤ K := by
    show 6 ≤ 6 / ρ
    rw [le_div_iff₀ hρ]
    nlinarith [min_le_right (r / 2) 1]
  let η : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => min 1 (max 0 ((3 - ‖z‖) / 2))
  let L : ℝ → ℝ := fun s => 1 + max 0 s * (K - 1)
  let κ : ℝ → ℝ → ℝ := fun s t => max 1 (3 * L s / (3 + (L s - 1) * max 0 t))
  have hL : ∀ s, 1 ≤ L s := fun s => by
    have : 0 ≤ max 0 s * (K - 1) := mul_nonneg (le_max_left _ _) (by linarith)
    show 1 ≤ 1 + max 0 s * (K - 1)
    linarith
  have hden : ∀ s t, 0 < 3 + (L s - 1) * max 0 t := fun s t => by
    nlinarith [hL s, le_max_left (0 : ℝ) t]
  have hκc : Continuous fun q : ℝ × ℝ => κ q.1 q.2 := by
    refine continuous_const.max (Continuous.div ?_ ?_ fun q => (hden q.1 q.2).ne') <;>
      fun_prop
  let T : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s z =>
    z - (s * η z) • u
  refine ⟨fun q => κ q.1 ‖T q.1 q.2‖ • T q.1 q.2, ?_, fun z => ?_, fun s z hz => ?_, ?_⟩
  · have hT : Continuous fun q : I × EuclideanSpace ℝ (Fin 2) => T q.1 q.2 := by fun_prop
    exact (hκc.comp ((continuous_subtype_val.comp continuous_fst).prodMk hT.norm)).smul hT
  · simp [T, κ, L]
  · have hz3 : 3 < ‖z‖ := not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)
    have hη : η z = 0 := by
      show min 1 (max 0 _) = 0
      rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    have hT : T s z = z := by simp [T, hη]
    show κ s ‖T s z‖ • T s z = z
    have hκ : κ s ‖z‖ = 1 := by
      refine max_eq_left ((div_le_one (hden _ _)).2 ?_)
      rw [max_eq_right (norm_nonneg z)]
      nlinarith [hL s]
    rw [hT, hκ, one_smul]
  -- the end of the homotopy
  have hη : ∀ a b, |η a - η b| ≤ ‖a - b‖ / 2 := fun a b => by
    refine (abs_min_sub_min_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    refine (abs_max_sub_max_le_max _ _ _ _).trans
      (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
    rw [show (3 - ‖a‖) / 2 - (3 - ‖b‖) / 2 = (‖b‖ - ‖a‖) / 2 by ring, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2), norm_sub_rev]
    gcongr
    exact abs_norm_sub_norm_le b a
  have hTlow : ∀ a b, ‖a - b‖ / 2 ≤ ‖T 1 a - T 1 b‖ := fun a b => by
    have e : a - b = (T 1 a - T 1 b) + (η a - η b) • u := by
      simp only [T, one_mul]
      module
    have h1 := norm_add_le (T 1 a - T 1 b) ((η a - η b) • u)
    rw [← e, norm_smul, Real.norm_eq_abs] at h1
    nlinarith [hη a b, norm_nonneg u, abs_nonneg (η a - η b)]
  have hTu : T 1 u = 0 := by
    have : η u = 1 :=
      min_eq_left ((by linarith : (1 : ℝ) ≤ (3 - ‖u‖) / 2).trans (le_max_right _ _))
    simp [T, this]
  let f : ℝ → ℝ := fun t => 3 * K * t / (3 + (K - 1) * t)
  have hf : ∀ {s t : ℝ}, 0 ≤ s → s < t → f s < f t := fun {s t} hs hst => by
    show 3 * K * s / _ < 3 * K * t / _
    rw [div_lt_div_iff₀ (by nlinarith) (by nlinarith)]
    nlinarith
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin 2), ‖κ 1 ‖z‖ • z‖ = max ‖z‖ (f ‖z‖) :=
      fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_max_of_lt_left one_pos)]
    show max 1 (3 * L 1 / (3 + (L 1 - 1) * max 0 ‖z‖)) * ‖z‖ = _
    rw [max_mul_of_nonneg _ _ (norm_nonneg z), one_mul, max_eq_right (norm_nonneg z)]
    simp only [f, L, max_eq_right (zero_le_one (α := ℝ)), one_mul, add_sub_cancel]
    ring_nf
  have hX : Injective fun z : EuclideanSpace ℝ (Fin 2) => κ 1 ‖z‖ • z := fun a b hab => by
    have h := congrArg norm hab
    rw [hnorm, hnorm] at h
    have hab' : ‖a‖ = ‖b‖ := by
      rcases lt_trichotomy ‖a‖ ‖b‖ with h' | h' | h'
      · exact absurd h (max_lt_max h' (hf (norm_nonneg a) h')).ne
      · exact h'
      · exact absurd h (max_lt_max h' (hf (norm_nonneg b) h')).ne'
    simp only [hab'] at hab
    exact smul_right_injective _ (lt_max_of_lt_left one_pos).ne' hab
  refine ⟨fun a b hab => ?_, fun z hz => ?_⟩
  · have h := hTlow a b
    rw [show T 1 a = T 1 b from hX hab, sub_self, norm_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))
  · have hz' : f ‖T 1 z‖ < 2 := lt_of_le_of_lt (le_max_right ‖T 1 z‖ _)
      (by rw [← hnorm]; exact mem_ball_zero_iff.1 hz)
    have hTz : ‖T 1 z‖ < ρ := by
      rw [show f ‖T 1 z‖ = 3 * K * ‖T 1 z‖ / (3 + (K - 1) * ‖T 1 z‖) from rfl,
        div_lt_iff₀ (by nlinarith [norm_nonneg (T 1 z)])] at hz'
      nlinarith [norm_nonneg (T 1 z)]
    have := hTlow z u
    rw [hTu, sub_zero] at this
    rw [mem_ball, dist_eq_norm]
    linarith [min_le_left (r / 2) 1]

/-- Loops freely homotopic to a loop freely homotopic to a third are freely homotopic to it. -/
theorem homotopic_conj_trans {X : Type*} [TopologicalSpace X] {a b c : X} {l : Path a a}
    {m : Path b b} {k : Path c c} {p : Path a b} {q : Path b c}
    (h₁ : l.Homotopic ((p.trans m).trans p.symm))
    (h₂ : m.Homotopic ((q.trans k).trans q.symm)) :
    l.Homotopic (((p.trans q).trans k).trans (p.trans q).symm) := by
  rw [← Path.Homotopic.Quotient.eq] at h₁ h₂ ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm] at h₁ h₂ ⊢
  rw [h₁, h₂]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The image of a loop under a map homotopic to the identity is freely homotopic to it. -/
theorem exists_homotopic_conj {X : Type*} [TopologicalSpace X] {h : C(X, X)}
    (F : (ContinuousMap.id X).Homotopy h) {x y : X} (δ : Path x x) (δ' : Path y y)
    (hδ : ∀ t, δ' t = h (δ t)) :
    ∃ β : Path y x, δ'.Homotopic ((β.trans δ).trans β.symm) := by
  obtain rfl : h x = y := by rw [← δ'.source, hδ, δ.source]
  obtain rfl : δ' = δ.map h.continuous := Path.ext (funext hδ)
  refine ⟨(F.evalAt x).symm, Path.Homotopic.conj_of_continuous_family
    ⟨fun q => F (unitInterval.symm q.1, δ q.2), by fun_prop⟩ (fun u => ?_) (fun u => ?_)
    (fun s => ?_) (fun s => ?_)⟩
  · simp
  · simp
  · simp [ContinuousMap.Homotopy.evalAt]; rfl
  · simp [ContinuousMap.Homotopy.evalAt]; rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}

/-- **Every curve has a word.** -/
theorem exists_isCurveWord (hS : Surface.IsOfType S g 0 0) (e : FatGraph (standardPattern g) o)
    {c : Set S} (hc : Surface.IsSimpleClosedCurve c) :
    ∃ w, IsSimpleLoopWord (standardPattern g) w ∧ IsCurveWord e c w := by
  have : ConnectedSpace S := hS.connectedSpace
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have heo := e.isFatGraphEmbedding.1
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain ⟨γ, hγi, hγc, hγ⟩ := exists_smallLoop (standardPattern 0) (basePoint _) rfl
    obtain ⟨k, hk, rfl⟩ := hc
    have hw : FundamentalGroup.Concat.mk γ = graphClassHom (standardPattern 0) 1 := by
      rw [map_one, FundamentalGroup.Concat.one_eq_mk_refl]
      exact congrArg (fun q => MulOpposite.op (FundamentalGroup.fromPath q))
        (Path.Homotopic.Quotient.eq.2 hγ)
    refine ⟨1, ⟨γ, hw, hγi, fun t ht => hγc t ht.2⟩, γ, k 1,
      FundamentalGroup.circleLoop ⟨k, hk.continuous⟩, PathConnectedSpace.somePath _ _, hw, ?_, ?_,
      ?_⟩
    · intro s hs t ht hst
      have h := hk.injective hst
      have hmem : ∀ {q : I}, q ∈ Ico (0 : I) 1 → 2 * Real.pi * q ∈ Ico 0 (2 * Real.pi) :=
        fun {q} hq => ⟨by have := q.2.1; positivity, by
          nlinarith [(show (q : ℝ) < 1 from hq.2), Real.pi_pos]⟩
      exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne'
        (Circle.exp_injOn_Ico (by simp) (hmem hs) (hmem ht) h))
    · refine subset_antisymm (range_subset_iff.2 fun t => mem_range_self _) ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc 0 (2 * Real.pi), Circle.exp s = z := by
        have h1 := Complex.neg_pi_lt_arg (z : ℂ)
        have h2 := Complex.arg_le_pi (z : ℂ)
        rcases le_total 0 (Complex.arg z) with h | h
        · exact ⟨_, ⟨h, by linarith [Real.pi_pos]⟩, Circle.exp_arg z⟩
        · exact ⟨Complex.arg z + 2 * Real.pi, ⟨by linarith, by linarith⟩, by
            rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]⟩
      refine ⟨⟨s / (2 * Real.pi), div_nonneg hs.1 Real.two_pi_pos.le,
        (div_le_one Real.two_pi_pos).2 hs.2⟩, ?_⟩
      exact congrArg k (congrArg Circle.exp (mul_div_cancel₀ s Real.two_pi_pos.ne'))
    · have := hS.subsingleton_fundamentalGroup_zero (e.toMap (basePoint (standardPattern 0)))
      exact Path.Homotopic.Quotient.eq.1 (congrArg FundamentalGroup.toPath
        (Subsingleton.elim (FundamentalGroup.fromPath _) (FundamentalGroup.fromPath _)))
  -- a plane whose part outside the disc of radius two lies in the graph surface
  obtain ⟨D, J, J', hD, hJ, hJr, hfar, hJ', hbij, -⟩ := exists_standardModel_group hg
  obtain ⟨h₁⟩ := hS.nonempty_homeomorph_closedModel
  obtain ⟨h₂⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : ConnectedSpace (Surface.standard g) :=
    (h₁.trans h₂).surjective.connectedSpace (h₁.trans h₂).continuous
  let b := basePoint (standardPattern g)
  let i₀ : Fin (2 * g) := ⟨0, by omega⟩
  have hfar2 : ∀ t, J (handleLoop (standardPattern g) i₀ t) ∉ D '' closedBall 0 2 :=
      fun t h =>
    hfar i₀ t (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_of_compl_disc hD hJ hJr heo
    (FurtherTheory.FatGraph.nonempty_compl_homeomorph hg e.isFatGraphEmbedding)
    ((handleLoop (standardPattern g) i₀).map J'.continuous)
    (fun t => by rw [show (((handleLoop (standardPattern g) i₀).map J'.continuous) t :
      Surface.standard g) = J (handleLoop (standardPattern g) i₀ t) from hJ' _]; exact hfar2 t)
    (fun h => FreeGroup.of_ne_one i₀ (hbij.1 (by
      rw [map_one, MonoidHom.comp_apply, graphClassHom, FreeGroup.lift_apply_of, map_concat_mk]
      exact congrArg MulOpposite.op (Path.Homotopic.Quotient.eq.2 h))))
  have hb3 : J b ∉ D '' closedBall 0 3 := by
    simpa only [Path.source] using hfar i₀ 0
  have hΦb : Φ (J b) = e.toMap b := hΦ _ fun h => hb3
    (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))) h)
  have hD' : IsOpenEmbedding (Φ ∘ D) := Φ.isOpenEmbedding.comp hD
  have heb : e.toMap b ∉ Φ ∘ D '' closedBall 0 3 := by
    rw [image_comp, ← hΦb, Φ.injective.mem_set_image]
    exact hb3
  have hout : ∀ y, y ∉ Φ ∘ D '' ball 0 2 → y ∈ range e.toMap := fun y hy => by
    obtain ⟨x, rfl⟩ := Φ.surjective y
    rw [image_comp, Φ.injective.mem_set_image] at hy
    obtain ⟨m, rfl⟩ : x ∈ range J := hJr ▸
      fun h => hy (image_mono (closedBall_subset_ball one_lt_two) h)
    exact ⟨m, (hΦ m hy).symm⟩
  -- push a point of the curve to the vertex
  obtain ⟨x₀, hx₀⟩ := hc.isConnected.nonempty
  obtain ⟨G, p, -, hGs, hG0, hp, -⟩ := Surface.exists_isotopy_tracking o
    (PathConnectedSpace.somePath x₀ (e.toMap b))
    fun t => BoundarylessManifold.isInteriorPoint
  have hG1 : G 1 x₀ = e.toMap b := by
    have := hp 1
    rw [p.target] at this
    simpa using this.symm
  have hc₁ : Surface.IsSimpleClosedCurve (G 1 '' c) :=
    (Surface.isSimpleClosedCurve_image_homeomorph _ c).2 hc
  obtain ⟨γ₁, hγ₁, hr₁⟩ := hc₁
  have hplanar : Surface.IsPlanarAt ((Φ ∘ D) 0) :=
    (Surface.isPlanarAt_iff_of_isOpenEmbedding hD').2 (Surface.isPlanarAt_euclideanSpace 0)
  obtain ⟨_, ⟨u, hu, rfl⟩, hu'⟩ := not_subset.1 (hplanar.not_subset_range
    ((hD'.isOpenMap _ isOpen_ball).mem_nhds
      (mem_image_of_mem _ (mem_ball_self (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := 1)
      one_pos))) hγ₁)
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.1
    (((isCompact_range hγ₁.continuous).isClosed.isOpen_compl).preimage hD'.continuous) u hu'
  obtain ⟨P, hP, hP0, hPfix, hPinj, hPr⟩ := exists_plane_spread (mem_ball_zero_iff.1 hu) hr
  obtain ⟨F, hF0, hFapp, hFfix⟩ := exists_homotopy_extend hD' (isCompact_closedBall 0 3) hP hP0
    hPfix
  have hF1 : Injective fun y => F (1, y) := by
    have hcase : ∀ a v, a ∉ range (Φ ∘ D) → F (1, a) ≠ F (1, (Φ ∘ D) v) :=
        fun a v ha h => by
      rw [hFfix 1 a fun h' => ha (image_subset_range _ _ h'), hFapp] at h
      exact ha ⟨_, h.symm⟩
    intro a a' h
    by_cases ha : a ∈ range (Φ ∘ D) <;> by_cases ha' : a' ∈ range (Φ ∘ D)
    · obtain ⟨v, rfl⟩ := ha
      obtain ⟨v', rfl⟩ := ha'
      simp only [hFapp] at h
      exact congrArg (Φ ∘ D) (hPinj (hD'.injective h))
    · obtain ⟨v, rfl⟩ := ha
      exact absurd h.symm (hcase a' v ha')
    · obtain ⟨v', rfl⟩ := ha'
      exact absurd h (hcase a v' ha)
    · simpa only [hFfix 1 a fun h' => ha (image_subset_range _ _ h'),
        hFfix 1 a' fun h' => ha' (image_subset_range _ _ h')] using h
  -- the composite and its homotopy
  have hGc : Continuous fun q : ℝ × S => G q.1 q.2 := hGs.continuous
  let h : C(S, S) :=
    ⟨fun y => F (1, G 1 y),
      F.continuous.comp ((Continuous.prodMk_right 1).comp (G 1).continuous)⟩
  let H : (ContinuousMap.id S).Homotopy h :=
    { toFun := fun q => F (q.1, G q.1 q.2)
      continuous_toFun := F.continuous.comp (continuous_fst.prodMk
        (hGc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      map_zero_left := fun y => by simp [hG0, hF0]
      map_one_left := fun y => by simp [h] }
  have hh : IsEmbedding h :=
    (h.continuous.isClosedEmbedding (hF1.comp (G 1).injective)).isEmbedding
  have hsub : h '' c ⊆ range e.toMap := by
    rintro _ ⟨y, hy, rfl⟩
    refine hout _ ?_
    have hy₁ : G 1 y ∈ range γ₁ := hr₁ ▸ mem_image_of_mem _ hy
    show F (1, G 1 y) ∉ _
    by_cases hy' : G 1 y ∈ range (Φ ∘ D)
    · obtain ⟨v, hv⟩ := hy'
      rw [← hv, hFapp, hD'.injective.mem_set_image]
      intro hP2
      exact hru (hPr v hP2) (hv.symm ▸ hy₁)
    · rw [hFfix 1 _ fun h' => hy' (image_subset_range _ _ h')]
      exact fun h' => hy' (image_subset_range _ _ h')
  have hbc : b ∈ e.toMap ⁻¹' (h '' c) :=
    ⟨x₀, hx₀, show F (1, G 1 x₀) = _ by rw [hG1]; exact hFfix 1 _ heb⟩
  -- inside the surface of the graph
  have hc₂ : Surface.IsSimpleClosedCurve (e.toMap ⁻¹' (h '' c)) := by
    obtain ⟨k, hk, hkc⟩ := hc.image hh
    have hmem : ∀ z, k z ∈ range e.toMap := fun z => hsub (hkc ▸ mem_range_self z)
    refine ⟨fun z => heo.isEmbedding.toHomeomorph.symm ⟨k z, hmem z⟩,
      heo.isEmbedding.toHomeomorph.symm.isEmbedding.comp (hk.codRestrict _ hmem), ?_⟩
    ext m
    rw [mem_preimage, ← hkc]
    exact exists_congr fun z => by
      rw [Homeomorph.symm_apply_eq, Subtype.ext_iff]
      rfl
  obtain ⟨γ, x, δ, β, hγi, hγc, hδi, hδr, hγ⟩ := exists_loop_offCilium _ hc₂ hbc
  obtain ⟨w, hw⟩ := surjective_graphClassHom hg (FundamentalGroup.Concat.mk γ)
  have hmem : ∀ t, e.toMap (δ t) ∈ range h := fun t =>
    image_subset_range _ _ (show δ t ∈ e.toMap ⁻¹' (h '' c) from hδr ▸ mem_range_self t)
  let k : I → S := fun t => hh.toHomeomorph.symm ⟨e.toMap (δ t), hmem t⟩
  have hk : ∀ t, h (k t) = e.toMap (δ t) := fun t =>
    congrArg Subtype.val (hh.toHomeomorph.apply_symm_apply ⟨e.toMap (δ t), hmem t⟩)
  have hend : k 1 = k 0 := hh.injective (by rw [hk, hk, δ.source, δ.target])
  let δ' : Path (k 0) (k 0) :=
    { toFun := k
      continuous_toFun := hh.toHomeomorph.symm.continuous.comp
        ((e.toMap.continuous.comp δ.continuous).subtype_mk _)
      source' := rfl
      target' := hend }
  obtain ⟨α, hα⟩ := exists_homotopic_conj H δ' (δ.map e.toMap.continuous) fun t => (hk t).symm
  have hγe : (γ.map e.toMap.continuous).Homotopic
      (((β.map e.toMap.continuous).trans (δ.map e.toMap.continuous)).trans
        (β.map e.toMap.continuous).symm) := by
    have := hγ.map e.toMap
    simpa only [Path.map_trans, Path.map_symm] using this
  refine ⟨w, ⟨γ, hw.symm, hγi, hγc⟩, γ, k 0, δ', (β.map e.toMap.continuous).trans α, hw.symm, ?_,
    ?_, homotopic_conj_trans hγe hα⟩
  · intro s hs t ht hst
    refine hδi hs ht (heo.injective ?_)
    rw [← hk, ← hk]
    exact congrArg h hst
  · refine hh.injective.image_injective ?_
    rw [← range_comp, show h ∘ δ' = e.toMap ∘ δ from funext hk, range_comp, hδr,
      image_preimage_eq_of_subset hsub]

end DefectTQFT.AGS
