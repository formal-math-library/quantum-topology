/-
A piece with a product between two of its spheres is planar.
-/
import Canon.Bridge.Proofs.KneserMilnor.Count.PositiveEnd
import Canon.Bridge.Proofs.KneserMilnor.Count.Skeleton
import Canon.Bridge.Proofs.KneserMilnor.SphereCollar
import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Discs
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Pieces with a product between two spheres

Let an injective image of the product of the sphere with an interval have its two ends in the zeros
of a sphere system, the function being positive inside over one point.  By invariance of domain
each end fills its sphere, so collars lengthen the product to an open one, which is planar and
meets the piece of the start in the product only; so it contains the piece.

* `KneserMilnor.isPlanar_piece_of_product`.
* `KneserMilnor.IsProductOn.isPlanar_piece`.
-/

open Set Metric Filter Topology Geometry Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 : Set E3 := sphere 0 1

/-- The line squeezed into the interval. -/
private def squeeze (t : ℝ) : Ioo (-1 : ℝ) 1 :=
  ⟨t / (1 + |t|), by
    have h : 0 < 1 + |t| := by positivity
    rw [mem_Ioo, lt_div_iff₀ h, div_lt_iff₀ h]
    constructor <;> linarith [le_abs_self t, neg_abs_le t]⟩

/-- The squeeze is continuous. -/
private theorem continuous_squeeze : Continuous squeeze :=
  (continuous_id.div (by fun_prop) fun t => by positivity).subtype_mk _

/-- The squeeze is injective on the half line. -/
private theorem squeeze_injOn : InjOn squeeze (Ici 0) := by
  intro s (hs : 0 ≤ s) t (ht : 0 ≤ t) e
  have e' : s / (1 + |s|) = t / (1 + |t|) := congrArg Subtype.val e
  rw [abs_of_nonneg hs, abs_of_nonneg ht,
    div_eq_div_iff (by positivity) (by positivity)] at e'
  linarith

variable {N : Type*} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- An embedded sphere of zeros fills the zeros near it and has a half collar on the negative
side. -/
private theorem exists_negative_collar (hh : IsSphereSystem h) {g : S2 → N} (hg : Continuous g)
    (hinj : Function.Injective g) (h0 : ∀ v, h (g v) = 0) :
    (∃ A : S2 × ℝ → N, Continuous A ∧ (∀ v, A (v, 0) = g v) ∧
      (∀ v t, 0 < t → h (A (v, t)) < 0) ∧ InjOn A (univ ×ˢ Ici 0)) ∧
    ∀ v, ∀ᶠ y in 𝓝 (g v), h y = 0 → y ∈ range g := by
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_space (0 : E3) zero_le_one).isPreconnected
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨c, hc, hmid, hs⟩ := hh.exists_collar (h0 v₀)
  have hsub : range g ⊆ middle c := hmid ▸ (isPreconnected_range hg).subset_connectedComponentIn
    (mem_range_self v₀) (range_subset_iff.2 h0)
  choose m hm using fun v => hsub (mem_range_self v)
  have hj : IsEmbedding fun u : S2 => c (u, ⟨0, by simp⟩) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft _)
  have hmc : Continuous m := hj.continuous_iff.2 (by
    rwa [show (fun u : S2 => c (u, ⟨0, by simp⟩)) ∘ m = g from funext hm])
  have hmi : Function.Injective m := fun v w e => hinj (by rw [← hm v, ← hm w, e])
  have hrange : middle c ⊆ range g := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := surjective_of_injective_sphere2 hmc hmi u
    exact ⟨v, (hm v).symm⟩
  refine ⟨⟨fun p => c (m p.1, squeeze p.2), hc.continuous.comp ((hmc.comp continuous_fst).prodMk
    (continuous_squeeze.comp continuous_snd)), fun v => ?_, fun v t ht => ?_, ?_⟩, fun v => ?_⟩
  · show c (m v, squeeze 0) = g v
    rw [← hm v, show squeeze 0 = ⟨0, by simp⟩ from Subtype.ext (by simp [squeeze])]
  · refine not_le.1 fun hle => ?_
    have := (hs _ _).1.1 hle
    exact this.not_gt (div_pos ht (by positivity))
  · rintro ⟨v, s⟩ ⟨-, hs'⟩ ⟨w, t⟩ ⟨-, ht'⟩ e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hc.injective e)
    exact Prod.ext (hmi e1) (squeeze_injOn hs' ht' e2)
  · filter_upwards [hh.eventually_mem_zeros (h0 v)] with y hy hy0
    refine hrange (hmid ▸ ?_)
    rw [connectedComponentIn_eq (hmid ▸ hsub (mem_range_self v))]
    exact hy hy0

/-- A product is positive beside an end in the zeros if it is positive inside over one point. -/
private theorem exists_pos_beside (hh : IsSphereSystem h) {G : S2 × ℝ → N}
    (hG : ContinuousOn G (univ ×ˢ Icc 0 1)) (hinj : InjOn G (univ ×ˢ Icc 0 1))
    (h0 : ∀ v, h (G (v, 0)) = 0) {v₀ : S2} (hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < h (G (v₀, τ))) :
    ∃ η ∈ Ioc (0 : ℝ) 1, ∀ v, ∀ τ ∈ Ioo 0 η, 0 < h (G (v, τ)) := by
  have hI : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hg : Continuous fun v : S2 => G (v, 0) :=
    hG.comp_continuous (by fun_prop) fun v => ⟨mem_univ _, hI⟩
  obtain ⟨-, hnear⟩ := exists_negative_collar hh hg
    (fun v w e => congrArg Prod.fst (hinj ⟨mem_univ _, hI⟩ ⟨mem_univ _, hI⟩ e)) h0
  have hzero : ∀ v ∈ (univ : Set S2), ∀ᶠ p in 𝓝[univ ×ˢ Icc (0 : ℝ) 1] (v, (0 : ℝ)),
      (h ∘ G) p = 0 → p.2 = 0 := fun v _ => by
    filter_upwards [(hG (v, 0) ⟨mem_univ _, hI⟩).eventually (hnear v), self_mem_nhdsWithin]
      with p hp hpI hp0
    obtain ⟨w, hw⟩ := hp hp0
    rw [← hinj ⟨mem_univ w, hI⟩ hpI hw]
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isConnected_sphere one_lt_rank_space (0 : E3) zero_le_one).isPreconnected
  obtain ⟨η, hη, hpos'⟩ := exists_pos_near_start (X := S2) (G := h ∘ G) isCompact_univ
    isPreconnected_univ (hh.contMDiff.continuous.comp_continuousOn hG) hzero (mem_univ v₀) hpos
  exact ⟨η, hη, fun v => hpos' v (mem_univ v)⟩

/-- A piece which starts an injective product of the sphere with the interval ending in zeros,
positive inside over one point, is planar. -/
theorem isPlanar_piece_of_product (hh : IsSphereSystem h) {G : S2 × ℝ → N}
    (hG : ContinuousOn G (univ ×ˢ Icc 0 1)) (hinj : InjOn G (univ ×ˢ Icc 0 1))
    (h0 : ∀ v, h (G (v, 0)) = 0) (h1 : ∀ v, h (G (v, 1)) = 0) {v₀ : S2}
    (hpos : ∀ τ ∈ Ioo (0 : ℝ) 1, 0 < h (G (v₀, τ))) : IsPlanar (piece h (G (v₀, 0))) := by
  classical
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hflip : MapsTo (fun p : S2 × ℝ => (p.1, 1 - p.2)) (univ ×ˢ Icc 0 1) (univ ×ˢ Icc 0 1) :=
    fun p hp => ⟨mem_univ _, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
  obtain ⟨η₀, hη₀, hpos₀⟩ := exists_pos_beside hh hG hinj h0 hpos
  obtain ⟨η₁, hη₁, hpos₁⟩ := exists_pos_beside (G := G ∘ fun p => (p.1, 1 - p.2)) hh
    (hG.comp (by fun_prop) hflip)
    (hinj.comp (fun p _ q _ e => Prod.ext (congrArg Prod.fst e :)
      (by linarith [(congrArg Prod.snd e : 1 - p.2 = 1 - q.2)])) hflip)
    (fun v => by simpa using h1 v) (v₀ := v₀) fun τ hτ =>
      hpos _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  obtain ⟨⟨A₀, hA₀c, hA₀g, hA₀n, hA₀i⟩, -⟩ := exists_negative_collar hh
    (hG.comp_continuous (f := fun v : S2 => (v, (0 : ℝ))) (by fun_prop) fun v => ⟨mem_univ _, hI0⟩)
    (fun v w e => congrArg Prod.fst (hinj ⟨mem_univ _, hI0⟩ ⟨mem_univ _, hI0⟩ e)) h0
  obtain ⟨⟨A₁, hA₁c, hA₁g, hA₁n, hA₁i⟩, -⟩ := exists_negative_collar hh
    (hG.comp_continuous (f := fun v : S2 => (v, (1 : ℝ))) (by fun_prop) fun v => ⟨mem_univ _, hI1⟩)
    (fun v w e => congrArg Prod.fst (hinj ⟨mem_univ _, hI1⟩ ⟨mem_univ _, hI1⟩ e)) h1
  let G' : S2 × ℝ → N := fun p => G (p.1, projIcc (0 : ℝ) 1 zero_le_one p.2)
  let H : S2 × ℝ → N := fun p => if p.2 ≤ 0 then A₀ (p.1, -p.2)
    else if p.2 ≤ 1 then G' p else A₁ (p.1, p.2 - 1)
  have hG'c : Continuous G' :=
    hG.comp_continuous (by fun_prop) fun p => ⟨mem_univ _, Subtype.coe_prop _⟩
  have hHc : Continuous H := by
    refine Continuous.if_le (hA₀c.comp (by fun_prop))
      (hG'c.if_le (hA₁c.comp (by fun_prop)) continuous_snd continuous_const fun p hp => ?_)
      continuous_snd continuous_const fun p hp => ?_
    · simp [G', hp, hA₁g]
    · simp [G', hp, hA₀g]
  have hHG : EqOn H G (univ ×ˢ Icc 0 1) := by
    rintro ⟨v, t⟩ ⟨-, ht⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [H, hA₀g]
    · simp [H, G', ht0.not_ge, ht.2, projIcc_of_mem _ ht]
  have hlow : ∀ v t, t ≤ 0 → H (v, t) = A₀ (v, -t) := fun v t ht => if_pos ht
  have hhigh : ∀ v t, 1 ≤ t → H (v, t) = A₁ (v, t - 1) := fun v t ht => by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hHG ⟨mem_univ _, hI1⟩, sub_self, hA₁g, Function.comp_apply]
    · simp only [H, if_neg (not_le.2 (zero_lt_one.trans ht')), if_neg (not_le.2 ht')]
  have hneg : ∀ v t, t ∉ Icc (0 : ℝ) 1 → h (H (v, t)) < 0 := fun v t ht => by
    rcases lt_or_ge t 0 with ht' | ht'
    · rw [hlow v t ht'.le]
      exact hA₀n _ _ (by linarith)
    · have ht1 : 1 < t := not_le.1 fun h' => ht ⟨ht', h'⟩
      rw [hhigh v t ht1.le]
      exact hA₁n _ _ (by linarith)
  have hHi : InjOn H (univ ×ˢ Icc 0 1) := hinj.congr hHG.symm
  -- the map is injective near each point of the product
  have hloc : ∀ p ∈ (univ : Set S2) ×ˢ Icc (0 : ℝ) 1, ∃ u ∈ 𝓝 p, InjOn H u := by
    rintro ⟨v, t⟩ ⟨-, ht⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · refine ⟨univ ×ˢ Ioo (-1) η₀, (isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, by norm_num, hη₀.1⟩, ?_⟩
      have hnn : ∀ w s, 0 ≤ s → s < η₀ → 0 ≤ h (H (w, s)) := fun w s h' h'' => by
        rw [hHG ⟨mem_univ _, h', h''.le.trans hη₀.2⟩]
        rcases h'.eq_or_lt with rfl | h'
        exacts [(h0 w).ge, (hpos₀ w s ⟨h', h''⟩).le]
      rintro ⟨w, s⟩ ⟨-, hs⟩ ⟨w', s'⟩ ⟨-, hs'⟩ e
      rcases lt_or_ge s 0 with h' | h' <;> rcases lt_or_ge s' 0 with h'' | h''
      · rw [hlow w s h'.le, hlow w' s' h''.le] at e
        have := hA₀i (mk_mem_prod (mem_univ w) (mem_Ici.2 (neg_nonneg.2 h'.le)))
          (mk_mem_prod (mem_univ w') (mem_Ici.2 (neg_nonneg.2 h''.le))) e
        simpa using this
      · linarith [hneg w s fun m => h'.not_ge m.1, hnn w' s' h'' hs'.2, congrArg h e]
      · linarith [hneg w' s' fun m => h''.not_ge m.1, hnn w s h' hs.2, congrArg h e]
      · exact hHi ⟨mem_univ _, h', hs.2.le.trans hη₀.2⟩ ⟨mem_univ _, h'', hs'.2.le.trans hη₀.2⟩ e
    rcases ht.2.eq_or_lt with rfl | ht1
    · refine ⟨univ ×ˢ Ioo (1 - η₁) 2, (isOpen_univ.prod isOpen_Ioo).mem_nhds
        ⟨mem_univ _, by linarith [hη₁.1], by norm_num⟩, ?_⟩
      have hnn : ∀ w s, 1 - η₁ < s → s ≤ 1 → 0 ≤ h (H (w, s)) := fun w s h' h'' => by
        rw [hHG ⟨mem_univ _, by linarith [hη₁.2], h''⟩]
        rcases h''.eq_or_lt with rfl | h''
        · exact (h1 w).ge
        · simpa using (hpos₁ w (1 - s) ⟨by linarith, by linarith⟩).le
      rintro ⟨w, s⟩ ⟨-, hs⟩ ⟨w', s'⟩ ⟨-, hs'⟩ e
      rcases lt_or_ge 1 s with h' | h' <;> rcases lt_or_ge 1 s' with h'' | h''
      · rw [hhigh w s h'.le, hhigh w' s' h''.le] at e
        have := hA₁i (mk_mem_prod (mem_univ w) (mem_Ici.2 (sub_nonneg.2 h'.le)))
          (mk_mem_prod (mem_univ w') (mem_Ici.2 (sub_nonneg.2 h''.le))) e
        simpa using this
      · linarith [hneg w s fun m => h'.not_ge m.2, hnn w' s' hs'.1 h'', congrArg h e]
      · linarith [hneg w' s' fun m => h''.not_ge m.2, hnn w s hs.1 h', congrArg h e]
      · exact hHi ⟨mem_univ _, by linarith [hs.1, hη₁.2], h'⟩
          ⟨mem_univ _, by linarith [hs'.1, hη₁.2], h''⟩ e
    exact ⟨univ ×ˢ Ioo 0 1, (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, ht0, ht1⟩,
      hHi.mono (prod_mono subset_rfl Ioo_subset_Icc_self)⟩
  obtain ⟨Z, hZ, hZi⟩ := hHi.exists_mem_nhdsSet (isCompact_univ.prod isCompact_Icc)
    (fun p _ => hHc.continuousAt) hloc
  obtain ⟨O, hO, hKO, hOZ⟩ := mem_nhdsSet_iff_exists.1 hZ
  -- the product lengthened, read in space
  let r : E3 → S2 × ℝ := fun x =>
    (if hx : x = 0 then v₀ else ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx]⟩, ‖x‖ - 2)
  have hr0 : ContinuousOn r {x | x ≠ 0} := by
    refine ContinuousOn.prodMk ?_ (by fun_prop)
    rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
    refine ((continuous_norm.continuousOn.inv₀ fun x hx => norm_ne_zero_iff.2 hx).smul
      continuousOn_id).congr fun x hx => ?_
    simp [dif_neg (show x ≠ 0 from hx)]
  set U : Set E3 := {x | x ≠ 0} ∩ r ⁻¹' O
  have hU : IsOpen U := hr0.isOpen_inter_preimage isOpen_ne hO
  have hrc : ContinuousOn r U := hr0.mono inter_subset_left
  have hri : InjOn r U := fun x hx y hy e => by
    have e1 := congrArg (fun p : S2 × ℝ => (p.1 : E3)) e
    have e2 : ‖x‖ - 2 = ‖y‖ - 2 := congrArg Prod.snd e
    simp only [r, dif_neg (show x ≠ 0 from hx.1), dif_neg (show y ≠ 0 from hy.1)] at e1
    rw [sub_left_inj] at e2
    rw [e2] at e1
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hy.1)) e1
  have hψc : ContinuousOn (H ∘ r) U := hHc.comp_continuousOn hrc
  have hψi : InjOn (H ∘ r) U := fun x hx y hy e =>
    hri hx hy (hZi (hOZ hx.2) (hOZ hy.2) e)
  have hopen : ∀ V ⊆ U, IsOpen V → IsOpen ((H ∘ r) '' V) := fun V hV hVo =>
    isOpen_image_of_injOn_of_chartedSpace finrank_euclideanSpace_fin hVo (hψc.mono hV)
      (hψi.mono hV)
  set W := (H ∘ r) '' U
  have hKW : H '' (univ ×ˢ Icc 0 1) ⊆ W := by
    rintro _ ⟨⟨v, t⟩, hvt, rfl⟩
    have hn : ‖(t + 2) • (v : E3)‖ = t + 2 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith [hvt.2.1])]
    have hne : (t + 2) • (v : E3) ≠ 0 := fun e => by
      rw [e, norm_zero] at hn
      linarith [hvt.2.1]
    have hr : r ((t + 2) • (v : E3)) = (v, t) := by
      refine Prod.ext (Subtype.ext ?_) (by simp [r, hn])
      simp only [r, dif_neg hne, hn]
      rw [smul_smul, inv_mul_cancel₀ (by linarith [hvt.2.1]), one_smul]
    exact ⟨_, ⟨hne, show r _ ∈ O from hr.symm ▸ hKO hvt⟩, by rw [Function.comp_apply, hr]⟩
  set P := piece h (G (v₀, 0))
  have hWP : P ∩ W ⊆ H '' (univ ×ˢ Icc 0 1) := by
    rintro _ ⟨hy, x, -, rfl⟩
    refine mem_image_of_mem H ⟨mem_univ _, by_contra fun h' => ?_⟩
    exact (hneg (r x).1 _ h').not_ge (connectedComponentIn_subset _ _ hy :)
  have hPW : P ⊆ W := fun y hy => by_contra fun hyW => by
    obtain ⟨z, hzP, hzW, hzK⟩ := (isPreconnected_connectedComponentIn : IsPreconnected P) W
      (H '' (univ ×ˢ Icc 0 1))ᶜ (hopen U subset_rfl hU)
      ((isCompact_univ.prod isCompact_Icc).image hHc).isClosed.isOpen_compl
      (fun z _ => (em (z ∈ H '' (univ ×ˢ Icc 0 1))).imp (fun h' => hKW h') id)
      ⟨_, mem_connectedComponentIn (h0 v₀).ge,
        hKW ⟨(v₀, 0), ⟨mem_univ _, hI0⟩, hHG ⟨mem_univ _, hI0⟩⟩⟩
      ⟨y, hy, fun h' => hyW (hKW h')⟩
    exact hzK (hWP ⟨hzP, hzW⟩)
  refine ⟨W, hopen U subset_rfl hU, hPW, Function.invFunOn (H ∘ r) U,
    isOpenEmbedding_domRestrict (hopen U subset_rfl hU) ?_ ?_ ?_⟩
  · refine (continuousOn_open_iff (hopen U subset_rfl hU)).2 fun V hV => ?_
    rw [show W ∩ Function.invFunOn (H ∘ r) U ⁻¹' V = (H ∘ r) '' (U ∩ V) from ?_]
    · exact hopen _ inter_subset_left (hU.inter hV)
    ext y
    constructor
    · rintro ⟨hy, hyV⟩
      exact ⟨_, ⟨Function.invFunOn_mem hy, hyV⟩, Function.invFunOn_eq hy⟩
    · rintro ⟨x, ⟨hxU, hxV⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hxU, by rwa [mem_preimage, hψi.leftInvOn_invFunOn hxU]⟩
  · exact fun y hy z hz e => by
      rw [← Function.invFunOn_eq hy, ← Function.invFunOn_eq hz, e]
  · intro V hV hVo
    rw [show Function.invFunOn (H ∘ r) U '' V = U ∩ (H ∘ r) ⁻¹' V from ?_]
    · exact hψc.isOpen_inter_preimage hU hVo
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Function.invFunOn_mem (hV hy),
        show (H ∘ r) _ ∈ V from (Function.invFunOn_eq (hV hy)).symm ▸ hy⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨_, hxV, hψi.leftInvOn_invFunOn hx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : SimplicialComplex ℝ E} {φ : E → N}

/-- A piece with a product over the sphere of one of its crossings is planar. -/
theorem IsProductOn.isPlanar_piece (hp : IsPosition K φ h) {a : E}
    (ha : IsCrossing K (h ∘ φ) a) {F : E × ℝ → E}
    (hF : IsProductOn K (h ∘ φ) {x ∈ K.space | φ x ∈ connectedComponentIn {u | h u = 0} (φ a)}
      4 F) : IsPlanar (piece h (φ a)) := by
  classical
  set Sa := connectedComponentIn {u | h u = 0} (φ a)
  set S := {x ∈ K.space | φ x ∈ Sa}
  have hmesh := hp.isMesh.isSmoothComplex
  have hsph := hp.isSphereSystem
  obtain ⟨e⟩ := hsph.nonempty_homeomorph_sphere (φ a) ha.1
  have hsub : Sa ⊆ {u | h u = 0} := connectedComponentIn_subset _ _
  have himg : Sa ⊆ φ '' K.space := fun y hy => interior_subset (hp.zeros_subset (hsub hy))
  have hS : ∀ x ∈ S, x ∈ skeleton K 4 := fun x hx => by
    obtain ⟨T, hT, h4, z, hz, hzx⟩ := hmesh.exists_mem_tetrahedron (hp.zeros_subset (hsub hx.2))
    obtain rfl := hp.isMesh.injOn (K.convexHull_subset_space hT hz) hx.1 hzx
    exact ⟨T, hT, h4.le, hz⟩
  let ψ : S2 → E := fun v => Function.invFunOn φ K.space (e.symm v : N)
  have hψc : Continuous ψ := (continuousOn_invFunOn hmesh.isCompact_space hp.continuousOn_map
    hp.isMesh.injOn).comp_continuous (continuous_subtype_val.comp e.symm.continuous)
    fun v => himg (e.symm v).2
  have hψ : ∀ v, φ (ψ v) = (e.symm v : N) := fun v => Function.invFunOn_eq (himg (e.symm v).2)
  have hψS : ∀ v, ψ v ∈ S ∩ skeleton K 4 := fun v =>
    have h' : ψ v ∈ S := ⟨Function.invFunOn_mem (himg (e.symm v).2),
      by rw [hψ]; exact (e.symm v).2⟩
    ⟨h', hS _ h'⟩
  have hψi : Function.Injective ψ := fun v w h' =>
    e.symm.injective (Subtype.ext (by rw [← hψ v, ← hψ w, h']))
  have hmaps : ∀ p ∈ (univ : Set S2) ×ˢ Icc (0 : ℝ) 1, F (ψ p.1, p.2) ∈ K.space := by
    rintro ⟨v, t⟩ ⟨-, ht⟩
    obtain ⟨hv, T, hT, h4, hvT⟩ := hψS v
    exact K.convexHull_subset_space hT (hF.mem_face T hT h4 _ ⟨hv, hvT⟩ t ht)
  have hmap : MapsTo (fun p : S2 × ℝ => (ψ p.1, p.2)) (univ ×ˢ Icc 0 1)
      ((S ∩ skeleton K 4) ×ˢ Icc 0 1) := fun p hp' => ⟨hψS p.1, hp'.2⟩
  have haK : a ∈ K.space := by
    obtain ⟨-, t, ht, -, hat⟩ := ha
    exact K.convexHull_subset_space ht hat
  have haSa : φ a ∈ Sa := mem_connectedComponentIn ha.1
  have hψa : ψ (e ⟨φ a, haSa⟩) = a :=
    hp.isMesh.injOn (hψS _).1.1 haK (by rw [hψ, e.symm_apply_apply])
  have ha2 : a ∈ S ∩ skeleton K 2 := by
    obtain ⟨-, t, ht, h2, hat⟩ := ha
    exact ⟨⟨haK, haSa⟩, t, ht, h2.le, hat⟩
  have hres := isPlanar_piece_of_product hsph (G := fun p => φ (F (ψ p.1, p.2)))
    (hp.continuousOn_map.comp (hF.continuousOn.comp (by fun_prop) hmap) hmaps)
    (fun p hp' q hq h' => by
      have := hF.injOn (hmap hp') (hmap hq) (hp.isMesh.injOn (hmaps p hp') (hmaps q hq) h')
      exact Prod.ext (hψi (congrArg Prod.fst this)) (congrArg Prod.snd this :))
    (fun v => by
      show h (φ (F (ψ v, 0))) = 0
      rw [hF.apply_zero _ (hψS v), hψ]
      exact hsub (e.symm v).2)
    (fun v => (hF.apply_one _ (hψS v)).1) (v₀ := e ⟨φ a, haSa⟩) fun τ hτ => by
      show 0 < h (φ (F (ψ _, τ)))
      rw [hψa]
      exact hF.pos a ha2 τ hτ
  simp only [hψa] at hres
  rwa [hF.apply_zero a ⟨ha2.1, hS a ha2.1⟩] at hres

end KneserMilnor
