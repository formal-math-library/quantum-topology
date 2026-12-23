/-
Straightened stubs exist.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.Annulus
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubPiece
import Canon.FoamCategories.Lasagna.DrawnLink

/-!
# Straightened stubs exist

Let a link be drawn and a disc of its diagram lie in the preimage of a round disc whose rim the
link crosses, the segments entering the preimage all meeting the disc and each in one piece (there
may be none).  On a
thin convex body round the disc the stubs are straight, beyond it each is in the preimage up to
one point of the rim, as the link is transversal there, and a homeomorphism of the plane that fixes
the body makes these pieces radial.

## Main results

* `FloerLinks.RoundMoves.exists_straightened`: the homeomorphism.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.RoundMoves

/-- A round disc can be made so large that a bounded set is inside it. -/
theorem exists_subset_interior_roundDisc {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (o : ℝ × ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Q ⊆ interior (roundDisc o ρ) := by
  obtain ⟨C, hC⟩ := (hQ.image (show Continuous fun z : ℝ × ℝ =>
    (z.1 - o.1) ^ 2 + (z.2 - o.2) ^ 2 by fun_prop)).bddAbove
  refine ⟨|C| + 1, by positivity, fun z hz => ?_⟩
  refine (mem_interior_iff_discFun (by positivity)).2 ?_
  have h1 := hC (mem_image_of_mem _ hz)
  simp only [discFun]
  nlinarith [le_abs_self C, abs_nonneg C]

/-- A round disc is taken onto another by a homeomorphism of the plane. -/
theorem exists_homeomorph_roundDisc {o c : ℝ × ℝ} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) :
    ∃ A : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), A '' roundDisc o ρ = roundDisc c r := by
  have hk : 0 < r / ρ := div_pos hr hρ
  refine ⟨((Homeomorph.addRight (-o)).trans (Homeomorph.smulOfNeZero (r / ρ) hk.ne')).trans
    (Homeomorph.addLeft c), ?_⟩
  set A := ((Homeomorph.addRight (-o)).trans (Homeomorph.smulOfNeZero (r / ρ) hk.ne')).trans
    (Homeomorph.addLeft c)
  have key : ∀ x, discFun c r (A x) = (r / ρ) ^ 2 * discFun o ρ x := fun x => by
    simp [A, discFun]
    field_simp
    ring
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_roundDisc_iff_discFun] at hx ⊢
    rw [key]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hx
  · intro hz
    refine ⟨A.symm z, ?_, A.apply_symm_apply z⟩
    rw [mem_roundDisc_iff_discFun] at hz ⊢
    rw [← A.apply_symm_apply z, key] at hz
    exact nonpos_of_mul_nonpos_right hz (pow_pos hk 2)

/-- A connected part of a segment is convex. -/
theorem convex_of_isPreconnected_subset_segment {a b : ℝ × ℝ} (hab : a ≠ b) {S : Set (ℝ × ℝ)}
    (hS : S ⊆ segment ℝ a b) (hc : IsPreconnected S) : Convex ℝ S := by
  rw [convex_iff_segment_subset]
  intro x hx y hy z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have hz := (convex_segment a b).segment_subset (hS hx) (hS hy) ⟨s, t, hs, ht, hst, rfl⟩
  have hmem : segParam a b (s • x + t • y) ∈ uIcc (segParam a b x) (segParam a b y) := by
    rw [← segment_eq_uIcc]
    refine ⟨s, t, hs, ht, hst, ?_⟩
    simp only [segParam, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ← mul_div_assoc, ← add_div]
    congr 1
    linear_combination (-(a.1 * (b.1 - a.1) + a.2 * (b.2 - a.2))) * hst
  obtain ⟨w, hw, hwe⟩ := (hc.image _ (continuous_segParam a b).continuousOn).ordConnected
    |>.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) hmem
  rwa [← (lineMap_segParam hab hz).1, ← hwe, (lineMap_segParam hab (hS hw)).1]

/-- A compact convex part of a segment that holds its start but not its end runs from the start to
one point. -/
theorem exists_eq_segment {a b : ℝ × ℝ} {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKc : Convex ℝ K)
    (hsub : K ⊆ segment ℝ a b) (ha : a ∈ K) (hb : b ∉ K) :
    ∃ t ∈ Ico (0 : ℝ) 1, K = segment ℝ a (lineMap a b t) ∧
      ∀ s ∈ Ioc t 1, lineMap a b s ∉ K := by
  set T : Set ℝ := Icc 0 1 ∩ lineMap a b ⁻¹' K
  have hTc : IsCompact T :=
    isCompact_Icc.inter_right (hK.isClosed.preimage AffineMap.lineMap_continuous)
  have hT0 : T.Nonempty := ⟨0, left_mem_Icc.2 zero_le_one, by simpa using ha⟩
  obtain ⟨t, ⟨htI, htK⟩, htmax⟩ := hTc.exists_isMaxOn hT0 continuous_id.continuousOn
  refine ⟨t, ⟨htI.1, htI.2.lt_of_ne fun h => hb (by simpa [h] using htK)⟩,
    Subset.antisymm (fun z hz => ?_) (hKc.segment_subset ha htK),
    fun s hs hmem => hs.1.not_ge (htmax ⟨⟨htI.1.trans hs.1.le, hs.2⟩, hmem⟩)⟩
  obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ a b).subset (hsub hz)
  have e : lineMap a b '' Icc 0 t = segment ℝ a (lineMap a b t) := by
    rw [← segment_eq_Icc htI.1, image_segment, AffineMap.lineMap_apply_zero]
  exact e ▸ mem_image_of_mem _ ⟨hs.1, htmax ⟨hs, hz⟩⟩

variable {D : DrawnDiagram} {m : ℕ} {U : Set (ℝ × ℝ)}

/-- A drawn link is not over the rim inside a straight piece of a segment that it runs along
within the disc, being transversal there. -/
theorem ne_zero_of_segment_subset {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) {c : ℝ × ℝ} {r : ℝ} (hL : CrossesRim L c r)
    {e : Fin D.numEdges} {p v : ℝ × ℝ} (hpv : p ≠ v)
    (hsub : segment ℝ p v ⊆ segment ℝ (D.tail e) (D.head e))
    (hV : segment ℝ p v ⊆ h ⁻¹' roundDisc c r) {w : ℝ × ℝ} (hw : w ∈ openSegment ℝ p v) :
    discFun c r (h w) ≠ 0 := by
  intro h0
  obtain ⟨-, -, comp, u, hu, -, -, -⟩ := hD
  obtain ⟨huc, hum, hup⟩ := hu e
  obtain ⟨s, hs, rfl⟩ := (openSegment_eq_image_lineMap ℝ p v).subset hw
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, lineMap p v s ∈ segment ℝ p v := fun s hs =>
    segment_eq_image_lineMap ℝ p v ▸ mem_image_of_mem _ hs
  set φ : ℝ → ℝ := fun s => segParam (D.tail e) (D.head e) (lineMap p v s)
  have hφ : ∀ s ∈ Icc (0 : ℝ) 1, lineMap (D.tail e) (D.head e) (φ s) = lineMap p v s ∧
      φ s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    lineMap_segParam (D.tail_ne_head e) (hsub (hmem s hs))
  set γ : ℝ → ℝ := fun s => u e (φ s)
  have hγc : ContinuousOn γ (Icc 0 1) :=
    huc.comp ((continuous_segParam _ _).comp AffineMap.lineMap_continuous).continuousOn
      fun s hs => (hφ s hs).2
  have hγi : InjOn γ (Icc 0 1) := fun s hs t ht he => AffineMap.lineMap_injective ℝ hpv (by
    rw [← (hφ s hs).1, ← (hφ t ht).1, hum.injOn (hφ s hs).2 (hφ t ht).2 he])
  have hproj : ∀ s ∈ Icc (0 : ℝ) 1, rimFun L c r (comp e) (γ s) =
      discFun c r (h (lineMap p v s)) := fun s hs => by
    show discFun c r (planeProj (L (comp e) (u e (φ s)))) = _
    rw [hup _ (hφ s hs).2, (hφ s hs).1]
  have hs' : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hz : rimFun L c r (comp e) (γ s) = 0 := (hproj s hs').trans h0
  have hmax : IsLocalMax (rimFun L c r (comp e)) (γ s) := by
    have hnh : uIcc (γ 0) (γ 1) ∈ 𝓝 (γ s) := by
      rcases hγc.strictMonoOn_of_injOn_Icc' zero_le_one hγi with hm | hm
      · exact mem_of_superset (Icc_mem_nhds (hm (left_mem_Icc.2 zero_le_one) hs' hs.1)
          (hm hs' (right_mem_Icc.2 zero_le_one) hs.2)) Icc_subset_uIcc
      · exact mem_of_superset (Icc_mem_nhds (hm hs' (right_mem_Icc.2 zero_le_one) hs.2)
          (hm (left_mem_Icc.2 zero_le_one) hs' hs.1)) Icc_subset_uIcc'
    filter_upwards [hnh] with θ hθ
    obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc
      (by rwa [uIcc_of_le zero_le_one]) hθ
    rw [uIcc_of_le zero_le_one] at ht
    rw [hproj t ht, hz]
    exact mem_roundDisc_iff_discFun.1 (hV (hmem t ht))
  exact hL.deriv_ne hz (IsLocalMax.deriv_eq_zero hmax)

/-- Of a stub beyond the body a piece in `V` lies, of which only the end is on the rim. -/
theorem exists_reach {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) {c : ℝ × ℝ} {r : ℝ} (hL : CrossesRim L c r)
    (havoid : Avoids D U (h ⁻¹' roundDisc c r))
    (hconn : ∀ e, IsPreconnected (segment ℝ (D.tail e) (D.head e) ∩ h ⁻¹' roundDisc c r))
    (x : Stub D U) {q : ℝ × ℝ} (hq : q ∈ segment ℝ x.near x.far)
    (hqV : q ∈ interior (h ⁻¹' roundDisc c r)) :
    ∃ z, q ≠ z ∧ segment ℝ q x.far ∩ h ⁻¹' roundDisc c r = segment ℝ q z ∧
      z ∈ frontier (h ⁻¹' roundDisc c r) ∧
      segment ℝ q z \ {z} ⊆ interior (h ⁻¹' roundDisc c r) := by
  set V := h ⁻¹' roundDisc c r with hV
  have hr := hL.radius_pos.ne'
  have hVc : IsClosed V := (isCompact_roundDisc c r).isClosed.preimage h.continuous
  have hsub : segment ℝ q x.far ⊆ segment ℝ (D.tail x.edge) (D.head x.edge) :=
    ((convex_segment _ _).segment_subset hq (right_mem_segment ℝ _ _)).trans x.segment_subset
  have hK : Convex ℝ (segment ℝ q x.far ∩ V) := by
    have := (convex_segment (𝕜 := ℝ) q x.far).inter
      (convex_of_isPreconnected_subset_segment (D.tail_ne_head x.edge) inter_subset_left
        (hconn x.edge))
    rwa [← inter_assoc, inter_eq_left.2 hsub] at this
  have hKc : IsCompact (segment ℝ q x.far ∩ V) :=
    ((segment_eq_image_lineMap ℝ q x.far).symm ▸
      isCompact_Icc.image AffineMap.lineMap_continuous).inter_right hVc
  obtain ⟨t, ht, hKe, hbeyond⟩ := exists_eq_segment hKc hK inter_subset_left
    ⟨left_mem_segment ℝ _ _, interior_subset hqV⟩ fun h => havoid.far_notMem x h.2
  have hzK : lineMap q x.far t ∈ segment ℝ q x.far ∩ V := hKe.symm ▸ right_mem_segment ℝ _ _
  have hzi : lineMap q x.far t ∉ interior V := fun hi => by
    have hev := AffineMap.lineMap_continuous.continuousAt (x := t) |>.preimage_mem_nhds
      (isOpen_interior.mem_nhds hi)
    obtain ⟨s, hs, hsI⟩ :=
      ((Filter.Eventually.filter_mono nhdsWithin_le_nhds hev).and (Ioc_mem_nhdsGT ht.2)).exists
    exact hbeyond s hsI ⟨segment_eq_image_lineMap ℝ q x.far ▸
      mem_image_of_mem _ ⟨ht.1.trans hsI.1.le, hsI.2⟩, interior_subset hs⟩
  have hne : q ≠ lineMap q x.far t := fun h => hzi (h ▸ hqV)
  refine ⟨_, hne, hKe, hVc.frontier_eq ▸ ⟨hzK.2, hzi⟩, fun w hw => ?_⟩
  rcases (insert_endpoints_openSegment ℝ _ _).symm.subset hw.1 with rfl | rfl | ho
  · exact hqV
  · exact absurd rfl hw.2
  · have hKV : segment ℝ q (lineMap q x.far t) ⊆ V := hKe ▸ inter_subset_right
    have h0 := ne_zero_of_segment_subset hD hL hne
      ((hKe.symm.subset.trans inter_subset_left).trans hsub) hKV ho
    rw [hV, ← h.preimage_interior, mem_preimage, mem_interior_iff_discFun hr]
    exact lt_of_le_of_ne (mem_roundDisc_iff_discFun.1 (hKV hw.1)) h0

/-- A stub is not the only one. -/
theorem exists_stub_ne (x : Stub D U) : ∃ x y : Stub D U, x ≠ y := by
  by_cases hleaves : D.tail x.edge ∉ U ∧ D.head x.edge ∉ U
  · -- the segment touches the disc inside, and its other half is a stub as well
    refine ⟨x, ⟨(x.edge, !x.forwards), x.not_inDisc, x.2.2.1, ?_⟩, fun h => ?_⟩
    · cases x.forwards
      exacts [hleaves.2, hleaves.1]
    · exact absurd (congrArg (fun y : Stub D U => y.1.2) h).symm (Bool.not_ne_self _)
  replace hleaves : ∃ e, ¬InDisc D U e ∧ (D.tail e ∈ U ∨ D.head e ∈ U) :=
    ⟨x.edge, x.not_inDisc, (not_and_or.1 hleaves).imp not_not.1 not_not.1⟩
  classical
  choose f hf using fun e => (D.existsUnique_next e).exists
  have hfi : Function.Injective f := fun a b e =>
    D.head_injective ((hf a).symm.trans (e ▸ hf b))
  have hcard : ({e | D.head e ∈ U} : Finset (Fin D.numEdges)).card =
      ({e | D.tail e ∈ U} : Finset (Fin D.numEdges)).card :=
    Finset.card_bij (fun e _ => f e) (fun e he => by simpa [hf] using he)
      (fun a _ b _ h => hfi h) fun b hb => by
        obtain ⟨a, rfl⟩ := Finite.surjective_of_injective hfi b
        exact ⟨a, by simpa [hf] using hb, rfl⟩
  have hboth : (∃ e, D.tail e ∈ U ∧ D.head e ∉ U) ∧ ∃ e, D.head e ∈ U ∧ D.tail e ∉ U := by
    obtain ⟨e, he, ht | hh⟩ := hleaves
    · refine ⟨⟨e, ht, fun hh => he ⟨ht, hh⟩⟩, by_contra fun hno => ?_⟩
      push Not at hno
      have := Finset.card_lt_card (s := ({e | D.head e ∈ U} : Finset (Fin D.numEdges)))
        (t := {e | D.tail e ∈ U}) ((Finset.ssubset_iff_of_subset fun a ha => by
          simpa using hno a (by simpa using ha)).2 ⟨e, by simpa using ht, by
            simpa using fun hh => he ⟨ht, hh⟩⟩)
      exact this.ne hcard
    · refine ⟨by_contra fun hno => ?_, ⟨e, hh, fun ht => he ⟨ht, hh⟩⟩⟩
      push Not at hno
      have := Finset.card_lt_card (s := ({e | D.tail e ∈ U} : Finset (Fin D.numEdges)))
        (t := {e | D.head e ∈ U}) ((Finset.ssubset_iff_of_subset fun a ha => by
          simpa using hno a (by simpa using ha)).2 ⟨e, by simpa using hh, by
            simpa using fun ht => he ⟨ht, hh⟩⟩)
      exact this.ne hcard.symm
  obtain ⟨⟨e, ht, hh⟩, e', hh', ht'⟩ := hboth
  exact ⟨⟨(e, true), fun h => hh h.2, ⟨_, left_mem_segment ℝ _ _, ht⟩, hh⟩,
    ⟨(e', false), fun h => ht' h.1, ⟨_, right_mem_segment ℝ _ _, hh'⟩, ht'⟩,
    fun h => Bool.noConfusion (congrArg (fun x : Stub D U => x.1.2) h)⟩

/-- The radial segment from a point inside a circle other than the centre passes the point. -/
theorem mem_segment_radialEnd {o q : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hq : q ∈ interior (roundDisc o ρ)) (hne : q ≠ o) : q ∈ segment ℝ o (radialEnd o ρ q) := by
  obtain ⟨τ, hτ, he⟩ := exists_radialEnd_eq ((mem_interior_iff_discFun hρ.ne').1 hq) hρ hne
  rw [he, segment_eq_image_lineMap]
  refine ⟨τ⁻¹, ⟨inv_nonneg.2 (by linarith), inv_le_one_of_one_le₀ hτ.le⟩, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  match_scalars <;> field [(one_pos.trans hτ).ne']

/-- On a ray to a point off a compact set a piece leads from a convex body in it to its rim. -/
theorem exists_rayArc {Q V : Set (ℝ × ℝ)} (hQc : IsCompact Q) (hQ : Convex ℝ Q) (hVc : IsClosed V)
    (hQV : Q ⊆ interior V) {o v : ℝ × ℝ} (ho : o ∈ interior Q) (hv : v ∉ V) :
    ∃ t s : ℝ, 0 < t ∧ t < s ∧ lineMap o v t ∈ frontier Q ∧ lineMap o v s ∈ frontier V ∧
      ∀ u ∈ Ioo t s, lineMap o v u ∈ interior V \ Q := by
  obtain ⟨t, ht, hfr, -, hbeyond⟩ :=
    exists_exit hQc hQ ho fun h => hv (interior_subset (hQV h))
  set T : Set ℝ := Icc t 1 ∩ (lineMap o v ⁻¹' interior V)ᶜ
  have hTc : IsCompact T := isCompact_Icc.inter_right
    (isOpen_interior.preimage AffineMap.lineMap_continuous).isClosed_compl
  have hT0 : T.Nonempty := ⟨1, right_mem_Icc.2 ht.2.le, fun h => hv (interior_subset (by
    simpa using h))⟩
  obtain ⟨s, ⟨hsI, hsV⟩, hmin⟩ := hTc.exists_isMinOn hT0 continuous_id.continuousOn
  have hts : t < s := hsI.1.lt_of_ne fun h =>
    hsV (h ▸ hQV (hQc.isClosed.frontier_subset hfr))
  have hin : ∀ u ∈ Ico t s, lineMap o v u ∈ interior V := fun u hu => by_contra fun h =>
    hu.2.not_ge (hmin ⟨⟨hu.1, hu.2.le.trans hsI.2⟩, h⟩)
  refine ⟨t, s, ht.1, hts, hfr, hVc.frontier_eq ▸ ⟨?_, hsV⟩, fun u hu =>
    ⟨hin u (Ioo_subset_Ico_self hu), hbeyond u ⟨hu.1, hu.2.le.trans hsI.2⟩⟩⟩
  have hcl : s ∈ closure (Ioo t s) := by
    rw [closure_Ioo hts.ne]
    exact right_mem_Icc.2 hts.le
  exact closure_minimal (s := Ioo t s) (t := lineMap o v ⁻¹' V)
    (fun u hu => interior_subset (s := V) (hin u (Ioo_subset_Ico_self hu)))
    (hVc.preimage AffineMap.lineMap_continuous) hcl

/-- A homeomorphism of the plane fixes a body and takes a round disc round it onto any disc
round it. -/
theorem exists_homeomorph_disc {Q : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hQc : IsCompact Q) (hQ : Convex ℝ Q) (ho : o ∈ interior Q)
    (hQD : Q ⊆ interior (roundDisc o ρ)) (Ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hQV : Q ⊆ interior (Ψ '' roundDisc o ρ)) :
    ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn k id Q ∧ k '' roundDisc o ρ = Ψ '' roundDisc o ρ := by
  set V := Ψ '' roundDisc o ρ
  have hVc : IsCompact V := (isCompact_roundDisc o ρ).image Ψ.continuous
  obtain ⟨C, hC⟩ := hVc.isBounded.exists_norm_le
  let K : ℝ := |C| + |o.1| + 1
  let v : Bool → ℝ × ℝ := fun b => o + (bif b then (K, 0) else (-K, 0))
  have hK : 0 < K := by positivity
  have hv : ∀ b, v b ∉ V := fun b hb => by
    have h1 : |(v b).1| ≤ C := (norm_fst_le (v b)).trans (hC _ hb)
    rw [abs_le] at h1
    cases b <;> simp [v, K] at h1 <;>
      linarith [le_abs_self C, le_abs_self o.1, neg_abs_le o.1]
  have hray := fun b => exists_rayArc hQc hQ hVc.isClosed hQV ho (hv b)
  choose t s ht hts hq hz hbetween using hray
  have hinj : ∀ b b' : Bool, ∀ a a' : ℝ, 0 < a → 0 < a' →
      lineMap o (v b) a = lineMap o (v b') a' → b = b' := by
    intro b b' a a' ha ha' h
    have h1 := congrArg Prod.fst h
    cases b <;> cases b' <;> simp [v, AffineMap.lineMap_apply_module] at h1 ⊢ <;>
      nlinarith [mul_pos ha hK, mul_pos ha' hK]
  have hvo : ∀ b, o ≠ v b := fun b h => hv b (h ▸ interior_subset (hQV (interior_subset ho)))
  have hne : ∀ b, lineMap o (v b) (t b) ≠ o := fun b h => (ht b).ne' <|
    AffineMap.lineMap_injective ℝ (hvo b) (by rw [h, AffineMap.lineMap_apply_zero])
  have hmem : ∀ b, ∀ w ∈ segment ℝ (lineMap o (v b) (t b)) (lineMap o (v b) (s b)),
      ∃ u ∈ Icc (t b) (s b), lineMap o (v b) u = w := fun b w hw => by
    rw [← image_segment, segment_eq_Icc (hts b).le] at hw
    exact hw
  obtain ⟨k, hk, hkim, -⟩ := exists_homeomorph_radial hQc hQ ho hQD Ψ hQV
    (q := fun b => lineMap o (v b) (t b)) (w := fun b => radialEnd o ρ (lineMap o (v b) (t b)))
    (z := fun b => lineMap o (v b) (s b))
    (L := fun b => segment ℝ (lineMap o (v b) (t b)) (lineMap o (v b) (s b)))
    ⟨true, false, Bool.noConfusion⟩ hq (fun b b' h => hinj b b' _ _ (ht b) (ht b') h)
    (fun b => (mem_frontier_iff_discFun hρ.ne').2 (radialEnd_mem (hne b)))
    (fun b => mem_segment_radialEnd hρ (hQD (hQc.isClosed.frontier_subset (hq b))) (hne b))
    (fun b => Jordan.isArc_segment fun h =>
      (hts b).ne (AffineMap.lineMap_injective ℝ (hvo b) h))
    hz
    (fun b w hw => by
      obtain ⟨u, hu, rfl⟩ := hmem b w hw
      rcases hu.1.eq_or_lt with rfl | h1
      · exact .inr (.inl rfl)
      rcases hu.2.eq_or_lt with rfl | h2
      · exact .inr (.inr rfl)
      exact .inl (hbetween b u ⟨h1, h2⟩))
    fun b b' hne' => disjoint_left.2 fun w hw hw' => by
      obtain ⟨u, hu, rfl⟩ := hmem b w hw
      obtain ⟨u', hu', h⟩ := hmem b' _ hw'
      exact hne' (hinj b b' u u' ((ht b).trans_le hu.1) ((ht b').trans_le hu'.1) h.symm)
  exact ⟨k, hk, hkim⟩

/-- **Straightened stubs exist.** -/
theorem exists_straightened (hU : StrictConvex ℝ U) (hUc : IsCompact U)
    (hne : (interior U).Nonempty) (hfit : FitsDisc D U m) {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hD : Draws D L h) {c : ℝ × ℝ} {r : ℝ}
    (hL : Adapted.CrossesRim L c r) (hsub : U ⊆ interior (h ⁻¹' roundDisc c r))
    (havoid : Avoids D U (h ⁻¹' roundDisc c r))
    (hstub : ∀ e, (segment ℝ (D.tail e) (D.head e) ∩ h ⁻¹' roundDisc c r).Nonempty →
      (segment ℝ (D.tail e) (D.head e) ∩ U).Nonempty)
    (hconn : ∀ e, IsPreconnected (segment ℝ (D.tail e) (D.head e) ∩ h ⁻¹' roundDisc c r)) :
    ∃ (Q : Set (ℝ × ℝ)) (o : ℝ × ℝ) (ρ : ℝ) (k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)),
      Straightened D m U Q (h ⁻¹' roundDisc c r) o ρ k := by
  set V := h ⁻¹' roundDisc c r
  obtain ⟨ε, hε, hεV⟩ := hUc.exists_cthickening_subset_open isOpen_interior hsub
  set Q := Metric.cthickening ε U
  obtain ⟨o, ho⟩ := hne
  have hQc : IsCompact Q := hUc.cthickening
  have hUQ : U ⊆ interior Q := (Metric.self_subset_thickening hε U).trans
    (interior_maximal (Metric.thickening_subset_cthickening ε U) Metric.isOpen_thickening)
  have hb : IsBody D U Q :=
    ⟨⟨fun e he hm => havoid.vertex_notMem e he (interior_subset (hεV hm)),
      fun i p hp hpU hm => havoid.crossing_notMem i p hp hpU (interior_subset (hεV hm))⟩,
      hQc, hU.convex.cthickening ε, hUQ⟩
  obtain ⟨ρ, hρ, hQρ⟩ := exists_subset_interior_roundDisc hQc o
  obtain ⟨A, hA⟩ := exists_homeomorph_roundDisc (o := o) (c := c) hρ hL.radius_pos
  set Ψ := A.trans h.symm
  have hΨ : Ψ '' roundDisc o ρ = V := by
    show (h.symm ∘ A) '' _ = _
    rw [image_comp, hA, h.image_symm]
  have hreach := fun x : Stub D U => exists_reach hD hL havoid hconn x (hb.exit_mem_segment x)
    (hεV (hb.exit_mem_body x))
  choose z hqz hKe hz hint using hreach
  have hoU : o ∈ U := interior_subset ho
  have hqo : ∀ x, hb.exit x ≠ o := fun x h => hb.exit_notMem_disc x (h.symm ▸ hoU)
  have hqf : ∀ x, hb.exit x ∈ frontier Q := fun x =>
    let ⟨_, _, _, h, _⟩ := hb.exit_spec x
    h
  rcases isEmpty_or_nonempty (Stub D U) with hnone | ⟨⟨x₀⟩⟩
  · obtain ⟨k, hk, hkim⟩ := exists_homeomorph_disc hρ hQc hb.convex (hb.subset hoU) hQρ Ψ
      (hΨ ▸ hεV)
    exact ⟨Q, o, ρ, k,
      { strictConvex := hU
        fit := hfit
        center_mem := ho
        body := hb
        radius_pos := hρ
        body_subset := hQρ
        avoids := havoid
        stub := hstub
        image_disc := hkim.trans hΨ
        fixed := hk
        radial := fun x => isEmptyElim x }⟩
  obtain ⟨k, hk, hkim, hkseg⟩ := exists_homeomorph_radial hQc hb.convex
    (hb.subset hoU) hQρ Ψ (hΨ ▸ hεV) (q := hb.exit)
    (w := fun x => radialEnd o ρ (hb.exit x)) (z := z)
    (L := fun x => segment ℝ (hb.exit x) (z x)) (exists_stub_ne x₀) hqf
    (hb.exit_injective hU hfit)
    (fun x => (mem_frontier_iff_discFun hρ.ne').2 (radialEnd_mem (hqo x)))
    (fun x => mem_segment_radialEnd hρ (hQρ (hb.exit_mem_body x)) (hqo x))
    (fun x => Jordan.isArc_segment (hqz x)) (fun x => hΨ.symm ▸ hz x)
    (fun x w hw => by
      rw [hΨ]
      by_cases hwz : w = z x
      · exact .inr (.inr hwz)
      by_cases hwq : w = hb.exit x
      · exact .inr (.inl hwq)
      refine .inl ⟨hint x ⟨hw, hwz⟩, ?_⟩
      obtain ⟨t, ht, hte, -, -, hbeyond⟩ := hb.exit_spec x
      obtain ⟨s, hs, rfl⟩ := (segment_eq_image_lineMap ℝ (hb.exit x) x.far).subset
        ((hKe x).symm.subset hw).1
      rw [hte, show lineMap (lineMap x.near x.far t) x.far s =
        lineMap x.near x.far (t + s * (1 - t)) by
          simp only [AffineMap.lineMap_apply_module]; module]
      have hs0 : 0 < s := hs.1.lt_of_ne fun h => hwq (by simp [← h])
      exact hbeyond _ ⟨by nlinarith [ht.2], by nlinarith [ht.2, hs.2]⟩)
    fun x y hxy => disjoint_left.2 fun w hx hy => by
      have hx' := (hKe x).symm.subset hx
      have hy' := (hKe y).symm.subset hy
      have hsub : ∀ x : Stub D U, segment ℝ (hb.exit x) x.far ⊆ segment ℝ x.near x.far := fun x =>
        (convex_segment _ _).segment_subset (hb.exit_mem_segment x) (right_mem_segment ℝ _ _)
      have hwU := havoid.mem_of_mem_stubs hxy (hsub x hx'.1) (hsub y hy'.1) hx'.2 hU hfit
      have hwn : w = x.near := Stub.eq_near hU hfit (x.segment_subset (hsub x hx'.1)) hwU
      obtain ⟨t, ht, hte, -, -, -⟩ := hb.exit_spec x
      obtain ⟨s, hs, hse⟩ := (segment_eq_image_lineMap ℝ (hb.exit x) x.far).subset hx'.1
      rw [hte, show lineMap (lineMap x.near x.far t) x.far s =
        lineMap x.near x.far (t + s * (1 - t)) by
          simp only [AffineMap.lineMap_apply_module]; module, hwn] at hse
      have := AffineMap.lineMap_injective ℝ x.near_ne_far
        (hse.trans (AffineMap.lineMap_apply_zero (k := ℝ) x.near x.far).symm)
      nlinarith [ht.1, ht.2, hs.1, mul_nonneg hs.1 (sub_nonneg.2 ht.2.le)]
  exact ⟨Q, o, ρ, k,
    { strictConvex := hU
      fit := hfit
      center_mem := ho
      body := hb
      radius_pos := hρ
      body_subset := hQρ
      avoids := havoid
      stub := hstub
      image_disc := hkim.trans hΨ
      fixed := hk
      radial := fun x => (hkseg x).trans (hKe x).symm }⟩

end FloerLinks.RoundMoves

end
