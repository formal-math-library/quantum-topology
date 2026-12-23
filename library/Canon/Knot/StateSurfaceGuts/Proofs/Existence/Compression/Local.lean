/-
The part `P` of the boundary of a pared manifold near each of its points.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Interface
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Topology.BallGluing
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The boundary part of a pared manifold near a point

Near each of its points the part `P` of the boundary is the whole boundary or lies on one side of
an arc, so its relative interior is locally connected up to the point.  Hence a connected part of
`P` meets one component of an open part only.

## Main results

* `SkeinStructure.Guts.IsPared.exists_nhdsWithin_isPreconnected`.
* `SkeinStructure.Guts.mem_connectedComponentIn_of_locally`.
-/

open Set Metric Topology Filter

noncomputable section

namespace SkeinStructure.Guts

/-- A connected set, near each point of which a set `W` is connected and comes close, meets one
component of `W` only. -/
theorem mem_connectedComponentIn_of_locally {Y : Type*} [TopologicalSpace Y] {C W : Set Y}
    (hC : IsPreconnected C)
    (hloc : ∀ x ∈ C, ∃ N ∈ 𝓝 x, IsPreconnected (N ∩ W) ∧ x ∈ closure (N ∩ W)) {a b : Y}
    (ha : a ∈ C ∩ W) (hb : b ∈ C ∩ W) : b ∈ connectedComponentIn W a := by
  set S := connectedComponentIn W a with hS
  have key : ∀ N : Set Y, IsPreconnected (N ∩ W) → (N ∩ S).Nonempty → N ∩ W ⊆ S := by
    rintro N hN ⟨y, hyN, hyS⟩
    rw [hS, connectedComponentIn_eq hyS]
    exact hN.subset_connectedComponentIn ⟨hyN, connectedComponentIn_subset _ _ hyS⟩
      inter_subset_right
  have hclo : ∀ y ∈ C, y ∈ closure W := fun y hy => by
    obtain ⟨N, -, -, h⟩ := hloc y hy
    exact closure_mono inter_subset_right h
  have h : ∀ y ∈ C, y ∈ closure S := by
    intro y hy
    refine (hC.induction₂ (fun x y => x ∈ closure S ↔ y ∈ closure S) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) ha.1 hy).1
      (subset_closure (mem_connectedComponentIn ha.2))
    obtain ⟨N, hN, hNc, hxN⟩ := hloc x hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hN), self_mem_nhdsWithin]
      with y hyN hyC
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨p, hp, hpS⟩ := mem_closure_iff_nhds.1 h N hN
      refine closure_mono (key N hNc ⟨p, hp, hpS⟩) ?_
      exact closure_mono (inter_subset_inter_left _ interior_subset)
        (isOpen_interior.inter_closure ⟨hyN, hclo y hyC⟩)
    · obtain ⟨p, hp, hpS⟩ := mem_closure_iff.1 h _ isOpen_interior hyN
      exact closure_mono (key N hNc ⟨p, interior_subset hp, hpS⟩) hxN
  obtain ⟨N, hN, hNc, -⟩ := hloc b hb.1
  obtain ⟨p, hp, hpS⟩ := mem_closure_iff_nhds.1 (h b hb.1) N hN
  exact key N hNc ⟨p, hp, hpS⟩ ⟨mem_of_mem_nhds hN, hb.2⟩

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- The points of the boundary near which the whole boundary lies in `P`. -/
theorem mem_nhdsWithin_of_notMem_parabolic {y : X}
    (hy : y ∉ parabolic P) : P ∈ 𝓝[TopManifold.boundary 3 X] y := by
  refine mem_of_superset (inter_mem_nhdsWithin _
    (isClosed_closure.isOpen_compl.mem_nhds hy)) ?_
  rintro z ⟨hz, hz'⟩
  by_contra hzP
  exact hz' (subset_closure ⟨hz, hzP⟩)

/-- Near a point of `P` the interior of `P` in the boundary is connected and comes close to the
point, inside any given neighbourhood. -/
theorem IsPared.exists_nhdsWithin_isPreconnected (hX : IsPared P) {x : X} (hx : x ∈ P) {U : Set X}
    (hU : U ∈ 𝓝 x) :
    ∃ N ⊆ U, N ⊆ TopManifold.boundary 3 X ∧ N ∈ 𝓝[TopManifold.boundary 3 X] x ∧
      IsPreconnected (N ∩ {y | P ∈ 𝓝[TopManifold.boundary 3 X] y}) ∧
      x ∈ closure (N ∩ {y | P ∈ 𝓝[TopManifold.boundary 3 X] y}) := by
  have := hX.t2Space
  set bd := TopManifold.boundary 3 X with hbd
  have hxb : x ∈ bd := hX.subset_boundary hx
  obtain ⟨Ψ, hΨ⟩ := TopManifold.exists_chart_boundary (n := 2) (⟨x, hxb⟩ : bd)
  let ψ : OpenPartialHomeomorph bd ℂ :=
    Ψ.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph
  have hψ : (⟨x, hxb⟩ : bd) ∈ ψ.source := by simp [ψ, hΨ]
  let back : ℂ → X := fun w => ψ.symm w
  have hback : ψ.symm (ψ ⟨x, hxb⟩) = ⟨x, hxb⟩ := ψ.left_inv hψ
  have hbackc : ContinuousOn back ψ.target :=
    continuous_subtype_val.comp_continuousOn ψ.continuousOn_symm
  have hbx : back (ψ ⟨x, hxb⟩) = x := congrArg Subtype.val hback
  -- images of small open plane sets are neighbourhoods in the boundary
  have himg : ∀ B : Set ℂ, IsOpen B → B ⊆ ψ.target → ∀ w ∈ B, back '' B ∈ 𝓝[bd] back w := by
    intro B hB hBt w hw
    have h := (ψ.symm.isOpen_image_of_subset_source hB hBt).mem_nhds (mem_image_of_mem _ hw)
    exact mem_of_superset ((mem_nhds_subtype_iff_nhdsWithin).1 h) (by rw [← image_comp]; rfl)
  by_cases hxA : x ∈ parabolic P
  swap
  · have hW : ψ.target ∩ back ⁻¹' (U ∩ (parabolic P)ᶜ) ∈ 𝓝 (ψ ⟨x, hxb⟩) := by
      refine inter_mem (ψ.open_target.mem_nhds (ψ.map_source hψ)) ?_
      refine (hbackc.continuousAt (ψ.open_target.mem_nhds (ψ.map_source hψ))).preimage_mem_nhds ?_
      rw [hbx]
      exact inter_mem hU (isClosed_closure.isOpen_compl.mem_nhds hxA)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hW
    have hI : back '' ball (ψ ⟨x, hxb⟩) r ⊆ {y | P ∈ 𝓝[bd] y} := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_nhdsWithin_of_notMem_parabolic (hball hw).2.2
    refine ⟨back '' ball (ψ ⟨x, hxb⟩) r, image_subset_iff.2 fun w hw => (hball hw).2.1,
      image_subset_iff.2 fun w _ => (ψ.symm w).2, ?_, ?_, ?_⟩
    · simpa only [hbx] using himg _ isOpen_ball (fun w hw => (hball hw).1) _ (mem_ball_self hr)
    · rw [inter_eq_left.2 hI]
      exact (convex_ball _ _).isPreconnected.image _ (hbackc.mono fun w hw => (hball hw).1)
    · rw [inter_eq_left.2 hI]
      exact subset_closure ⟨_, mem_ball_self hr, hbx⟩
  obtain ⟨k, A, hAe, hAd, hAu, hAP, -, -⟩ := hX.exists_annuli
  have hxA' := hxA
  rw [hAu] at hxA'
  obtain ⟨i, ⟨u, v⟩, huv⟩ := mem_iUnion.1 hxA'
  have hv : (v : ℝ) = 0 ∨ (v : ℝ) = 1 := by
    rcases (hAP i (u, v)).1 (huv ▸ hx) with h | h <;> simp at h <;> simp [h]
  set σ : ℝ := 1 - 2 * v with hσ
  let R : Set ℂ := Icc (-1) 1 ×ℂ Icc 0 1
  have hRc : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hRconv : Convex ℝ R :=
    ((convex_Icc (-1 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm)
  have hRi : interior R = Ioo (-1) 1 ×ℂ Ioo 0 1 := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  let F : ℝ × ℂ → Circle × unitInterval := fun p =>
    (Circle.exp (p.1 * p.2.re) * u, projIcc 0 1 zero_le_one (v + σ * p.1 * p.2.im))
  have hF : Continuous F := by fun_prop
  have hF0 : ∀ c : ℂ, F (0, c) = (u, v) := fun c => by simp [F]
  -- a small square in the domain of the chart
  have hsource : ∀ᶠ p : Circle × unitInterval in 𝓝 (u, v), ∀ h : A i p ∈ bd,
      (⟨A i p, h⟩ : bd) ∈ ψ.source := by
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 ψ.open_source
    have hxO : A i (u, v) ∈ O := by
      rw [huv]
      have : (⟨x, hxb⟩ : bd) ∈ Subtype.val ⁻¹' O := hOe ▸ hψ
      exact this
    filter_upwards [(A i).continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hxO)] with p hp h
    rw [← hOe]
    exact hp
  have hsmall : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ c ∈ R, ∀ h : A i (F (η, c)) ∈ bd,
      (⟨A i (F (η, c)), h⟩ : bd) ∈ ψ.source :=
    hRc.eventually_forall_of_forall_eventually fun c _ =>
      (hF.continuousAt (x := (0, c))).eventually (by rw [hF0]; exact hsource)
  obtain ⟨η, hη0, hη, hη1⟩ : ∃ η : ℝ, 0 < η ∧ (∀ c ∈ R, ∀ h : A i (F (η, c)) ∈ bd,
      (⟨A i (F (η, c)), h⟩ : bd) ∈ ψ.source) ∧ η < 1 := by
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
    refine ⟨min (δ / 2) (1 / 2), by positivity, hball ?_, by
      linarith [min_le_right (δ / 2) (1 / 2 : ℝ)]⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    linarith [min_le_left (δ / 2) (1 / 2 : ℝ)]
  -- the closed disc onto the square
  obtain ⟨e, he⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ) (F := ℂ) rfl
    (convex_closedBall (0 : ℂ) 1) (isCompact_closedBall 0 1)
    (by simp [interior_closedBall (0 : ℂ) one_ne_zero]) hRconv hRc
    ⟨⟨0, 1 / 2⟩, by rw [hRi]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩⟩
  simp only [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm] at he
  have hAbd : ∀ p, A i p ∈ bd := fun p => by
    have hcl : parabolic P ⊆ closure bd := closure_mono sdiff_subset
    rw [(TopManifold.isClosed_boundary_of_forall_exists_chart
      hX.isManifold.exists_halfSpace_chart).closure_eq, hAu] at hcl
    exact hcl (mem_iUnion.2 ⟨i, mem_range_self p⟩)
  classical
  let G : ℂ → ℂ := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then
    ψ ⟨A i (F (η, e ⟨z, h⟩)), hAbd _⟩ else 0
  have hGc : ContinuousOn G (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun z : closedBall (0 : ℂ) 1 => (⟨A i (F (η, e z)), hAbd _⟩ : bd) :=
      ((A i).continuous.comp (hF.comp (continuous_const.prodMk
        (continuous_subtype_val.comp e.continuous)))).subtype_mk _
    refine (ψ.continuousOn.comp_continuous this fun z => hη _ (e z).2 _).congr fun z => ?_
    simp only [Function.comp_apply, Set.domRestrict_apply, G]
    rw [dif_pos z.2]
  have hFim : ∀ c ∈ R, ((F (η, c)).2 : ℝ) = v + σ * η * c.im := by
    intro c hc
    obtain ⟨-, h0, h1⟩ := hc
    simp only [F]
    rw [projIcc_of_mem]
    rcases hv with h | h <;> simp [hσ, h] <;> constructor <;> nlinarith
  have hσ0 : σ ≠ 0 := by rcases hv with h | h <;> norm_num [hσ, h]
  have hFinj : InjOn (fun c => F (η, c)) R := by
    intro c hc c' hc' h
    have h2 := congrArg (fun p : Circle × unitInterval => (p.2 : ℝ)) h
    simp only [hFim c hc, hFim c' hc', add_right_inj, mul_eq_mul_left_iff, mul_eq_zero, hσ0,
      hη0.ne', or_self, or_false] at h2
    have h1 := mul_right_cancel (congrArg Prod.fst h)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h1
    refine Complex.ext ?_ h2
    have hb : |η * (c.re - c'.re)| < 2 * Real.pi := by
      have hd : |c.re - c'.re| ≤ 2 := abs_le.2 ⟨by linarith [hc.1.1, hc'.1.2],
        by linarith [hc.1.2, hc'.1.1]⟩
      rw [abs_mul, abs_of_pos hη0]
      nlinarith [Real.pi_gt_three, abs_nonneg (c.re - c'.re)]
    dsimp only at hn
    rw [show η * (c.re - c'.re) = n * (2 * Real.pi) by linarith, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), mul_lt_iff_lt_one_left (by positivity),
      ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hb
    subst hb
    simp only [Int.cast_zero, zero_mul, add_zero] at hn
    exact mul_left_cancel₀ hη0.ne' hn
  have hGi : InjOn G (closedBall 0 1) := by
    intro z hz z' hz' h
    simp only [G, dif_pos hz, dif_pos hz'] at h
    have h' := (hAe i).injective
      (congrArg Subtype.val (ψ.injOn (hη _ (e _).2 _) (hη _ (e _).2 _) h) :)
    exact congrArg Subtype.val (e.injective (Subtype.ext (hFinj (e _).2 (e _).2 h')))
  -- extend to the plane
  have hJ : Jordan.IsJordanCurve (sphere (0 : ℂ) 1) :=
    ⟨fun z : Circle => (z : ℂ), continuous_subtype_val, Circle.coe_injective,
      Subtype.range_coe⟩
  have hJ' : Jordan.IsJordanCurve (G '' sphere 0 1) := by
    refine ⟨fun z : Circle => G z, hGc.comp_continuous continuous_subtype_val fun z =>
      sphere_subset_closedBall z.2, fun a b h => ?_, ?_⟩
    · exact Circle.coe_injective (hGi (sphere_subset_closedBall a.2)
        (sphere_subset_closedBall b.2) h)
    · rw [show range (fun z : Circle => G z) = G '' range (fun z : Circle => (z : ℂ)) from
        range_comp G _]
      exact congrArg (image G) Subtype.range_coe
  obtain ⟨H, hH⟩ := Jordan.exists_homeomorph_plane hJ hJ' (hGc.mono sphere_subset_closedBall)
    (hGi.mono sphere_subset_closedBall) rfl
  have hball : H '' ball 0 1 = G '' ball 0 1 := by
    rw [← Jordan.inside_image_sphere H.continuous.continuousOn H.injective.injOn,
      ← Jordan.inside_image_sphere hGc hGi, EqOn.image_eq hH]
  have hcl : H '' closedBall 0 1 = G '' closedBall 0 1 := by
    rw [← ball_union_sphere, image_union, image_union, hball, EqOn.image_eq hH]
  -- the middle of the bottom
  have he0 : (0 : ℂ) ∈ R := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  set z₀ : closedBall (0 : ℂ) 1 := e.symm ⟨0, he0⟩ with hz₀
  have hz₀n : ‖(z₀ : ℂ)‖ = 1 := by
    rw [he, hz₀, e.apply_symm_apply, (hRc.isClosed).frontier_eq, Set.mem_sdiff, hRi]
    exact ⟨he0, fun h => lt_irrefl 0 h.2.1⟩
  have hF00 : F (η, (0 : ℂ)) = (u, v) := by simp [F]
  have hGz₀ : G z₀ = ψ ⟨x, hxb⟩ := by
    simp only [G]
    rw [dif_pos z₀.2]
    refine congrArg ψ (Subtype.ext ?_)
    simp [hz₀, hF00, huv]
  have hHz₀ : H z₀ = ψ ⟨x, hxb⟩ := (hH (mem_sphere_zero_iff_norm.2 hz₀n)).trans hGz₀
  -- the parabolic locus near `x` is in the square
  let O : Set (Circle × unitInterval) :=
    ((fun t => Circle.exp t * u) '' Ioo (-η) η) ×ˢ {w : unitInterval | |(w : ℝ) - v| < η}
  have hO : IsOpen O := by
    refine IsOpen.prod ?_ (isOpen_lt (by fun_prop) continuous_const)
    rw [show (fun t => Circle.exp t * u) = Homeomorph.mulRight u ∘ Circle.exp from rfl, image_comp]
    exact (Homeomorph.mulRight u).isOpenMap _
      (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)
  have hOR : O ⊆ (fun c => F (η, c)) '' R := by
    rintro ⟨a, w⟩ ⟨⟨t, ht, rfl⟩, hw⟩
    have hc : (⟨t / η, σ * ((w : ℝ) - v) / η⟩ : ℂ) ∈ R := by
      have hw' : |(w : ℝ) - v| < η := hw
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only
      · rw [le_div_iff₀ hη0]; linarith [ht.1]
      · rw [div_le_one hη0]; linarith [ht.2]
      · refine div_nonneg ?_ hη0.le
        rcases hv with h | h <;> simp [hσ, h] <;> linarith [w.2.1, w.2.2]
      · rw [div_le_one hη0]
        rcases hv with h | h <;> simp [hσ, h] at hw' ⊢ <;> linarith [abs_lt.1 hw']
    refine ⟨_, hc, Prod.ext ?_ (Subtype.ext ?_)⟩
    · simp only [F]
      rw [mul_div_cancel₀ t hη0.ne']
    · rw [hFim _ hc]
      simp only
      rcases hv with h | h
      · simp [hσ, h]; field_simp
      · simp [hσ, h]; field_simp; ring
  let K : Set X := A i '' Oᶜ ∪ ⋃ j ∈ {j | j ≠ i}, range (A j)
  have hK : IsClosed K := (hO.isClosed_compl.isCompact.image (A i).continuous).isClosed.union
    ((Set.toFinite _).isClosed_biUnion fun j _ => (isCompact_range (A j).continuous).isClosed)
  have hxK : x ∉ K := by
    rintro (⟨p, hp, hpx⟩ | hj)
    · refine hp ?_
      rw [(hAe i).injective (hpx.trans huv.symm)]
      exact ⟨⟨0, by simp [hη0], by simp⟩, by simp [hη0]⟩
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hj
      exact disjoint_left.1 (hAd hj) hxj ⟨_, huv⟩
  have hpar : ∀ w ∈ ψ.target, back w ∈ parabolic P → back w ∉ K → w ∈ H '' closedBall 0 1 := by
    intro w hw hp hpK
    rw [hAu] at hp
    obtain ⟨j, p, hjp⟩ := mem_iUnion.1 hp
    obtain rfl : j = i := by
      by_contra hne
      exact hpK (Or.inr (mem_iUnion₂.2 ⟨j, hne, p, hjp⟩))
    obtain ⟨c, hc, hcp⟩ := hOR (by_contra fun h => hpK (Or.inl ⟨p, h, hjp⟩))
    rw [hcl]
    refine ⟨e.symm ⟨c, hc⟩, (e.symm _).2, ?_⟩
    simp only [G, dif_pos (e.symm ⟨c, hc⟩).2, Subtype.coe_eta, e.apply_symm_apply]
    conv_rhs => rw [← ψ.right_inv hw]
    congr 1
    exact Subtype.ext ((congrArg (A j) hcp).trans hjp)
  -- a box about the middle of the bottom
  have hW : H ⁻¹' (ψ.target ∩ back ⁻¹' (U ∩ Kᶜ)) ∈ 𝓝 (z₀ : ℂ) := by
    refine H.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hHz₀]
    refine inter_mem (ψ.open_target.mem_nhds (ψ.map_source hψ))
      ((hbackc.continuousAt (ψ.open_target.mem_nhds (ψ.map_source hψ))).preimage_mem_nhds ?_)
    rw [hbx]
    exact inter_mem hU (hK.isOpen_compl.mem_nhds hxK)
  set φ : ℝ := (z₀ : ℂ).arg
  have hexp : Complex.exp (φ * Complex.I) = z₀ := by
    have := Complex.norm_mul_exp_arg_mul_I (z₀ : ℂ)
    rwa [hz₀n, Complex.ofReal_one, one_mul] at this
  obtain ⟨δ, hδ, hbox⟩ : ∃ δ > 0, Complex.exp '' (Ioo (-δ) δ ×ℂ Ioo (φ - δ) (φ + δ)) ⊆
      H ⁻¹' (ψ.target ∩ back ⁻¹' (U ∩ Kᶜ)) := by
    rw [← hexp] at hW
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1
      (Complex.continuous_exp.continuousAt.preimage_mem_nhds hW)
    refine ⟨δ / 2, by positivity, image_subset_iff.2 fun c hc => h ?_⟩
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hc
    have a1 : |(c - φ * Complex.I).re| < δ / 2 := by simp [abs_lt, h1, h2]
    have a2 : |(c - φ * Complex.I).im| < δ / 2 := by
      simp only [Complex.sub_im, Complex.mul_I_im, Complex.ofReal_re, abs_lt]
      constructor <;> linarith
    linarith
  set B := Complex.exp '' (Ioo (-δ) δ ×ℂ Ioo (φ - δ) (φ + δ)) with hB
  have hBo : IsOpen B := Complex.isOpenMap_exp _ (isOpen_Ioo.reProdIm isOpen_Ioo)
  have hz₀B : (z₀ : ℂ) ∈ B :=
    ⟨φ * Complex.I, ⟨by simp [hδ], by simp [hδ]⟩, hexp⟩
  have hHt : H '' B ⊆ ψ.target := image_subset_iff.2 fun p hp => (hbox hp).1
  have hiff : ∀ p ∈ B, P ∈ 𝓝[bd] back (H p) ↔ 1 < ‖p‖ := by
    intro p hp
    obtain ⟨hpt, -, hpK⟩ := hbox hp
    refine ⟨fun h => not_le.1 fun hle => ?_, fun hlt => ?_⟩
    · have hcont : ContinuousWithinAt (fun q => back (H q)) (ball 0 1) p :=
        ((hbackc.continuousAt (ψ.open_target.mem_nhds hpt)).comp
          H.continuous.continuousAt).continuousWithinAt
      have hev : ∀ᶠ q in 𝓝[ball (0 : ℂ) 1] p, back (H q) ∈ P :=
        (tendsto_nhdsWithin_iff.2 ⟨hcont, Eventually.of_forall fun q => (ψ.symm (H q)).2⟩
          ).eventually h
      have hne : (𝓝[ball (0 : ℂ) 1] p).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_ball _ one_ne_zero]
        exact mem_closedBall_zero_iff.2 hle
      obtain ⟨q, hqP, hq⟩ := (hev.and self_mem_nhdsWithin).exists
      obtain ⟨z, hz, hzq⟩ : H q ∈ G '' ball 0 1 := hball ▸ mem_image_of_mem H hq
      have hz' := ball_subset_closedBall hz
      rw [show back (H q) = A i (F (η, e ⟨z, hz'⟩)) by
        simp only [back, ← hzq, G, dif_pos hz']
        rw [ψ.left_inv (hη _ (e _).2 _)]] at hqP
      have hint : (e ⟨z, hz'⟩ : ℂ) ∈ interior R := by
        by_contra hni
        have := (he ⟨z, hz'⟩).2 (by
          rw [hRc.isClosed.frontier_eq]
          exact ⟨(e ⟨z, hz'⟩).2, hni⟩)
        rw [mem_ball_zero_iff] at hz
        exact hz.ne this
      rw [hRi] at hint
      obtain ⟨-, h0, h1⟩ := hint
      have h2 := hFim _ (e ⟨z, hz'⟩).2
      rcases (hAP i _).1 hqP with h | h <;> rw [h] at h2 <;>
        rcases hv with h' | h' <;> norm_num [hσ, h', hη0.ne'] at h2 <;> nlinarith
    · refine mem_nhdsWithin_of_notMem_parabolic fun hmem => ?_
      obtain ⟨q, hq, hqp⟩ := hpar _ hpt hmem hpK
      rw [H.injective hqp] at hq
      exact absurd (mem_closedBall_zero_iff.1 hq) (not_le.2 hlt)
  have hNI : back '' (H '' B) ∩ {y | P ∈ 𝓝[bd] y} =
      back '' (H '' (Complex.exp '' (Ioo 0 δ ×ℂ Ioo (φ - δ) (φ + δ)))) := by
    ext y
    constructor
    · rintro ⟨⟨_, ⟨p, hp, rfl⟩, rfl⟩, h⟩
      obtain ⟨c, hc, rfl⟩ := hp
      have h1 := (hiff _ ⟨c, hc, rfl⟩).1 h
      rw [Complex.norm_exp, Real.one_lt_exp_iff] at h1
      exact ⟨_, ⟨_, ⟨c, Complex.mem_reProdIm.2 ⟨⟨h1, hc.1.2⟩, hc.2⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩
      have hc' : c ∈ Ioo (-δ) δ ×ℂ Ioo (φ - δ) (φ + δ) :=
        ⟨⟨by linarith [hc.1.1], hc.1.2⟩, hc.2⟩
      refine ⟨⟨_, ⟨_, ⟨c, hc', rfl⟩, rfl⟩, rfl⟩, (hiff _ ⟨c, hc', rfl⟩).2 ?_⟩
      rw [Complex.norm_exp, Real.one_lt_exp_iff]
      exact hc.1.1
  have hbb : (Ioo 0 δ ×ℂ Ioo (φ - δ) (φ + δ) : Set ℂ) ⊆ Ioo (-δ) δ ×ℂ Ioo (φ - δ) (φ + δ) :=
    fun c hc => ⟨⟨by linarith [hc.1.1], hc.1.2⟩, hc.2⟩
  have hsub : H '' (Complex.exp '' (Ioo 0 δ ×ℂ Ioo (φ - δ) (φ + δ))) ⊆ ψ.target :=
    (image_mono (image_mono hbb)).trans hHt
  refine ⟨back '' (H '' B), image_subset_iff.2 (image_subset_iff.2 fun p hp => (hbox hp).2.1),
    image_subset_iff.2 fun w _ => (ψ.symm w).2, ?_, ?_, ?_⟩
  · have := himg _ (H.isOpenMap _ hBo) hHt _ (mem_image_of_mem H hz₀B)
    rwa [hHz₀, hbx] at this
  · rw [hNI]
    exact ((((((convex_Ioo (0 : ℝ) δ).linear_preimage Complex.reLm).inter
      ((convex_Ioo (φ - δ) (φ + δ)).linear_preimage Complex.imLm)).isPreconnected.image _
      Complex.continuous_exp.continuousOn).image _ H.continuous.continuousOn).image _
        (hbackc.mono hsub))
  · rw [hNI, ← image_comp, ← image_comp, ← hbx, ← hHz₀, ← hexp]
    refine ContinuousWithinAt.mem_closure_image (s := Ioo 0 δ ×ℂ Ioo (φ - δ) (φ + δ))
      (f := (back ∘ H) ∘ Complex.exp) ?_ ?_
    · refine ((ContinuousAt.comp ?_ H.continuous.continuousAt).comp
        Complex.continuous_exp.continuousAt).continuousWithinAt
      exact hbackc.continuousAt (ψ.open_target.mem_nhds (hexp ▸ hHt (mem_image_of_mem H hz₀B)))
    · rw [Complex.closure_reProdIm, closure_Ioo hδ.ne, closure_Ioo (by linarith)]
      exact ⟨by simp [hδ.le], by simp [hδ.le]⟩

end SkeinStructure.Guts

end
