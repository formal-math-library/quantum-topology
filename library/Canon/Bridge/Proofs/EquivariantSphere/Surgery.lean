/-
Surgery of spheres along discs keeps the property of bounding balls.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent
import Canon.NormalSurfaces.BallJoins.Proofs.Union
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Surgery of spheres along discs

Let a disc meet a bicollared sphere in its rim, which divides the sphere into two discs, and let
the two spheres made of the disc and one of these be bicollared and bound balls.  Then either one
of the balls contains the sphere, which bounds a ball by Alexander's theorem in a chart around
the ball, or the balls meet just in the disc and their union is a ball with the sphere as boundary.

## Main results

* `EquivariantSphere.boundsBall_of_subset_range`: Alexander's theorem in a chart.
* `EquivariantSphere.exists_chart_of_ball`: a chart around a ball with bicollared sphere.
* `EquivariantSphere.boundsBall_of_disc`: surgery.
-/

open Set Metric Topology Manifold3

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- The sphere. -/
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {X : Type*} [TopologicalSpace X]

/-- Every point of a bicollar lies in the range of a chart. -/
theorem exists_chart_of_bicollar {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) (z : S2 × ℝ) :
    ∃ e : E3 → X, IsOpenEmbedding e ∧ c z ∈ range e := by
  let Φ : ({0}ᶜ : Set E3) ≃ₜ S2 × ℝ := (homeomorphUnitSphereProd E3).trans
    ((Homeomorph.refl _).prodCongr Real.expOrderIso.toHomeomorph.symm)
  set x := Φ.symm z
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 isOpen_compl_singleton (x : E3) x.2
  have hB : ∀ v, OpenPartialHomeomorph.univBall (x : E3) r v ∈ ({0}ᶜ : Set E3) := fun v => hsub <|
    (OpenPartialHomeomorph.univBall_target (x : E3) hr).subset
      ((OpenPartialHomeomorph.univBall (x : E3) r).map_source (by simp))
  have hj : IsOpenEmbedding fun v => (⟨_, hB v⟩ : ({0}ᶜ : Set E3)) :=
    IsOpenEmbedding.of_comp _ isOpen_compl_singleton.isOpenEmbedding_subtypeVal
      ((OpenPartialHomeomorph.univBall (x : E3) r).isOpenEmbedding
        (OpenPartialHomeomorph.univBall_source _ _))
  refine ⟨c ∘ Φ ∘ fun v => ⟨_, hB v⟩, hc.comp (Φ.isOpenEmbedding.comp hj), 0, ?_⟩
  simp only [Function.comp_apply, OpenPartialHomeomorph.univBall_apply_zero, Subtype.coe_eta, x,
    Homeomorph.apply_symm_apply]

/-- An injective continuous map of an open set of space whose values lie in charts is open. -/
theorem isOpen_image_of_charts {U : Set E3} (hU : IsOpen U) {F : E3 → X} (hF : ContinuousOn F U)
    (hi : InjOn F U) (hch : ∀ x ∈ U, ∃ e : E3 → X, IsOpenEmbedding e ∧ F x ∈ range e) :
    IsOpen (F '' U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe⟩ := hch x hx
  set W := U ∩ F ⁻¹' range e
  have hWo : IsOpen W := hF.isOpen_inter_preimage hU he.isOpen_range
  set G := (he.toOpenPartialHomeomorph e).symm ∘ F
  have hG : ∀ y ∈ W, e (G y) = F y := fun y hy =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv e he hy.2
  have hGc : ContinuousOn G W :=
    (he.toOpenPartialHomeomorph e).continuousOn_symm.comp (hF.mono inter_subset_left)
      fun y hy => by rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact hy.2
  have hGi : InjOn G W := fun y hy w hw h =>
    hi hy.1 hw.1 (by rw [← hG y hy, ← hG w hw, h])
  have heq : F '' W = e '' (G '' W) := by
    rw [image_image]
    exact image_congr fun y hy => (hG y hy).symm
  exact ⟨F '' W, image_mono inter_subset_left,
    heq ▸ he.isOpenMap _ (Canon.isOpen_image_of_continuousOn_injOn hWo hGc hGi),
    mem_image_of_mem F ⟨hx, hxe⟩⟩

/-- An embedded closed ball extended constantly to space. -/
private def extendBall (f : closedBall (0 : E3) 1 → X) (x : E3) : X :=
  if h : ‖x‖ ≤ 1 then f ⟨x, mem_closedBall_zero_iff.2 h⟩ else f ⟨0, by simp⟩

omit [TopologicalSpace X] in
private theorem extendBall_coe (f : closedBall (0 : E3) 1 → X) (x : closedBall (0 : E3) 1) :
    extendBall f x = f x :=
  dif_pos (mem_closedBall_zero_iff.1 x.2)

private theorem continuousOn_extendBall {f : closedBall (0 : E3) 1 → X} (hf : Continuous f) :
    ContinuousOn (extendBall f) (closedBall 0 1) :=
  continuousOn_iff_continuous_domRestrict.2 (by
    rw [show (closedBall (0 : E3) 1).domRestrict (extendBall f) = f from
      funext fun x => extendBall_coe f x]
    exact hf)

omit [TopologicalSpace X] in
private theorem image_extendBall (f : closedBall (0 : E3) 1 → X) :
    f '' {x | ‖(x : E3)‖ < 1} = extendBall f '' ball 0 1 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_ball_zero_iff.2 hx, extendBall_coe f x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx,
      (extendBall_coe f ⟨x, ball_subset_closedBall hx⟩).symm⟩

/-- The open part of an embedded ball is open as soon as the ball lies in charts. -/
theorem isOpen_image_lt_of_charts {f : closedBall (0 : E3) 1 → X} (hf : IsEmbedding f)
    (hch : ∀ y ∈ range f, ∃ e : E3 → X, IsOpenEmbedding e ∧ y ∈ range e) :
    IsOpen (f '' {x | ‖(x : E3)‖ < 1}) := by
  rw [image_extendBall]
  refine isOpen_image_of_charts isOpen_ball
    ((continuousOn_extendBall hf.continuous).mono ball_subset_closedBall) ?_ fun x hx =>
      hch _ ⟨⟨x, ball_subset_closedBall hx⟩, (extendBall_coe f ⟨x, ball_subset_closedBall hx⟩).symm⟩
  intro x hx y hy h
  have hx' := extendBall_coe f ⟨x, ball_subset_closedBall hx⟩
  have hy' := extendBall_coe f ⟨y, ball_subset_closedBall hy⟩
  exact congrArg Subtype.val (hf.injective (hx'.symm.trans (h.trans hy')))

/-- Every point of a ball with bicollared sphere lies in a chart. -/
theorem exists_chart_of_mem_ball {f : closedBall (0 : E3) 1 → X} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1})) {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = range fun s => c (s, 0)) {y : X} (hy : y ∈ range f) :
    ∃ e : E3 → X, IsOpenEmbedding e ∧ y ∈ range e := by
  rw [range_eq_image_union_image, hfS] at hy
  rcases hy with hy | ⟨s, rfl⟩
  · let i : ball (0 : E3) 1 → closedBall (0 : E3) 1 := Set.inclusion ball_subset_closedBall
    let φ : E3 ≃ₜ ball (0 : E3) 1 := Homeomorph.unitBall
    have hr : range (f ∘ i ∘ φ) = f '' {x | ‖(x : E3)‖ < 1} := by
      rw [range_comp f, φ.surjective.range_comp, range_inclusion]
      simp only [mem_ball_zero_iff]
    exact ⟨f ∘ i ∘ φ, ⟨hf.comp ((IsEmbedding.inclusion _).comp φ.isEmbedding), hr ▸ hfo⟩,
      hr ▸ hy⟩
  · exact exists_chart_of_bicollar hc (s, 0)

variable [T2Space X]

omit [T2Space X] in
/-- **Alexander's theorem in a chart**: a bicollared sphere in the range of a chart bounds a
ball. -/
theorem boundsBall_of_subset_range {j : E3 → X} (hj : IsOpenEmbedding j) {c : S2 × ℝ → X}
    (hc : IsOpenEmbedding c) (hS : (range fun s => c (s, 0)) ⊆ range j) :
    BoundsBall (range fun s => c (s, 0)) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hK : IsCompact (j ⁻¹' range fun s => c (s, 0)) := hj.isInducing.isCompact_iff.2 (by
    rw [image_preimage_eq_of_subset hS]
    exact isCompact_range (hc.continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  set R' := max R 1
  have hR' : 0 < R' := lt_max_of_lt_right one_pos
  let h : closedBall (0 : E3) 1 → X := fun x => j (R' • (x : E3))
  have hh : IsEmbedding h :=
    hj.isEmbedding.comp ((Homeomorph.smulOfNeZero R' hR'.ne').isEmbedding.comp
      IsEmbedding.subtypeVal)
  have himg : h '' {x | ‖(x : E3)‖ < 1} = j '' ball 0 R' := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine mem_image_of_mem j (mem_ball_zero_iff.2 ?_)
      rw [norm_smul, Real.norm_of_nonneg hR'.le]
      exact mul_lt_of_lt_one_right hR' hx
    · rintro ⟨v, hv, rfl⟩
      have hlt : ‖R'⁻¹ • v‖ < 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hR'.le, inv_mul_lt_one₀ hR']
        exact mem_ball_zero_iff.1 hv
      exact ⟨⟨_, mem_closedBall_zero_iff.2 hlt.le⟩, hlt, by simp [h, hR'.ne']⟩
  obtain ⟨g, hg, hgo, hgS, -⟩ := exists_ball_in_open_ball hh (himg ▸ hj.isOpenMap _ isOpen_ball)
    hc (fun y hy => himg.symm ▸ by
      obtain ⟨v, rfl⟩ := hS hy
      exact mem_image_of_mem j (ball_subset_ball (le_max_left _ _) (hR hy)))
  exact ⟨g, hg, hgo, hgS⟩

/-- One half of the bicollar of the sphere of a ball lies outside the ball. -/
theorem exists_outside_half {f : closedBall (0 : E3) 1 → X} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1})) {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = range fun s => c (s, 0)) :
    (∀ v t, 0 < t → c (v, t) ∉ range f) ∨ ∀ v t, t < 0 → c (v, t) ∉ range f := by
  classical
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 zero_le_one)
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
      c '' univ ×ˢ J ⊆ range f ∨ c '' univ ×ˢ J ⊆ (range f)ᶜ := by
    intro J hJ h0
    refine (((isPreconnected_univ.prod hJ).image c hc.continuous.continuousOn).subset_or_subset hfo
      hcl.isOpen_compl (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) ?_).imp
        (fun h => h.trans (image_subset_range _ _)) id
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
    by_cases hm : c q ∈ range f
    · rw [range_eq_image_union_image, hfS] at hm
      refine Or.inl (hm.resolve_right ?_)
      rintro ⟨w, hw⟩
      have h : (0 : ℝ) = q.2 := congrArg Prod.snd (hc.injective hw)
      rw [h] at h0
      exact h0 hq
    · exact Or.inr hm
  rcases hhalf (Ioi 0) isPreconnected_Ioi self_notMem_Ioi with hp | hp
  swap
  · exact Or.inl fun v t ht => hp (mem_image_of_mem c ⟨mem_univ _, ht⟩)
  rcases hhalf (Iio 0) isPreconnected_Iio self_notMem_Iio with hn | hn
  swap
  · exact Or.inr fun v t ht => hn (mem_image_of_mem c ⟨mem_univ _, ht⟩)
  -- otherwise the bicollar is inside the ball, and a point of the sphere is inside
  exfalso
  have hrange : range c ⊆ range f := by
    rintro _ ⟨⟨v, t⟩, rfl⟩
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact hn (mem_image_of_mem c ⟨mem_univ _, ht⟩)
    · obtain ⟨x, -, hx⟩ := hfS.superset ⟨v, rfl⟩
      exact ⟨x, hx⟩
    · exact hp (mem_image_of_mem c ⟨mem_univ _, ht⟩)
  obtain ⟨v⟩ := (inferInstance : Nonempty S2)
  obtain ⟨e, he, u, hu⟩ := exists_chart_of_bicollar hc (v, 0)
  let U : Set E3 := e ⁻¹' range c
  have hUo : IsOpen U := hc.isOpen_range.preimage he.continuous
  let G : E3 → E3 := fun w => ((hf.toHomeomorph.symm
    (if h : e w ∈ range f then ⟨e w, h⟩ else ⟨f ⟨0, by simp⟩, mem_range_self _⟩) :
      closedBall (0 : E3) 1) : E3)
  have hfG : ∀ w ∈ U, ∃ x : closedBall (0 : E3) 1, G w = x ∧ f x = e w := fun w hw => by
    refine ⟨_, rfl, ?_⟩
    rw [dif_pos (hrange hw), ← hf.toHomeomorph_apply_coe, Homeomorph.apply_symm_apply]
  have hGc : ContinuousOn G U := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine continuous_subtype_val.comp (hf.toHomeomorph.symm.continuous.comp ?_)
    have : Continuous fun w : U => (⟨e w, hrange w.2⟩ : range f) :=
      (he.continuous.comp continuous_subtype_val).subtype_mk _
    exact this.congr fun w => (dif_pos (hrange w.2)).symm
  have hGi : InjOn G U := fun w hw w' hw' h => by
    obtain ⟨x, hx, hxe⟩ := hfG w hw
    obtain ⟨x', hx', hxe'⟩ := hfG w' hw'
    exact he.injective (by rw [← hxe, ← hxe', Subtype.ext (hx.symm.trans (h.trans hx'))])
  have hsub : G '' U ⊆ ball 0 1 := by
    refine (interior_maximal ?_ (Canon.isOpen_image_of_continuousOn_injOn hUo hGc hGi)).trans
      (interior_closedBall (0 : E3) one_ne_zero).le
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨x, hx, -⟩ := hfG w hw
    exact hx ▸ x.2
  have huU : u ∈ U := ⟨(v, 0), hu.symm⟩
  obtain ⟨x, hx, hxe⟩ := hfG u huU
  obtain ⟨x', hx', hxe'⟩ := hfS.superset ⟨v, rfl⟩
  have hlt := mem_ball_zero_iff.1 (hsub (mem_image_of_mem G huU))
  rw [hx, hf.injective (hxe.trans (hu.trans hxe'.symm))] at hlt
  exact hlt.ne hx'

/-- **A chart around a ball** whose sphere has a bicollar. -/
theorem exists_chart_of_ball {f : closedBall (0 : E3) 1 → X} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : E3)‖ < 1})) {c : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hfS : f '' {x | ‖(x : E3)‖ = 1} = range fun s => c (s, 0)) :
    ∃ j : E3 → X, IsOpenEmbedding j ∧ range f ⊆ range j := by
  wlog hout : ∀ v t, 0 < t → c (v, t) ∉ range f generalizing c
  · have hneg := (exists_outside_half hf hfo hc hfS).resolve_left hout
    let σ : S2 × ℝ ≃ₜ S2 × ℝ := (Homeomorph.refl S2).prodCongr (Homeomorph.neg ℝ)
    exact this (hc.comp σ.isOpenEmbedding) (by simp [hfS, σ])
      fun v t ht => hneg v (-t) (neg_lt_zero.2 ht)
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hw : ∀ v : S2, ∃ s : S2, c (s, 0) = f ⟨v, sphere_subset_closedBall v.2⟩ := fun v =>
    hfS.subset ⟨⟨v, sphere_subset_closedBall v.2⟩, mem_sphere_zero_iff_norm.1 v.2, rfl⟩
  choose w hw using hw
  have hwc : Continuous w := continuous_fst.comp <|
    (hc.isInducing.continuous_iff (f := fun v => (w v, (0 : ℝ)))).2 <| by
      simpa only [Function.comp_def, hw] using
        hf.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hwi : Function.Injective w := fun v v' h => Subtype.ext
    (congrArg (fun x : closedBall (0 : E3) 1 => (x : E3))
      (hf.injective ((hw v).symm.trans ((congrArg (fun s => c (s, (0 : ℝ))) h).trans (hw v')))) :)
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let dir : E3 → S2 := fun x => if h : x = 0 then v₀ else
    ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩
  have hdir : ∀ x : E3, 1 ≤ ‖x‖ → (dir x : E3) = ‖x‖⁻¹ • x := fun x hx => by
    simp only [dir, dif_neg (norm_pos_iff.1 (one_pos.trans_le hx))]
  let g : E3 → X := fun x => if ‖x‖ ≤ 1 then extendBall f x else c (w (dir x), ‖x‖ - 1)
  have hgin : ∀ x, ‖x‖ ≤ 1 → g x = extendBall f x := fun x hx => if_pos hx
  have hgout : ∀ x, 1 ≤ ‖x‖ → g x = c (w (dir x), ‖x‖ - 1) := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [hgin x h.ge, ← h, sub_self, hw]
      refine Eq.trans ?_ (extendBall_coe f ⟨dir x, sphere_subset_closedBall (dir x).2⟩)
      rw [hdir x hx, ← h, inv_one, one_smul]
  have hgc : Continuous g := by
    rw [← continuousOn_univ, show (univ : Set E3) = closedBall 0 1 ∪ {x | 1 ≤ ‖x‖} by
      ext x; simp [le_total]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closedBall
      (isClosed_le continuous_const continuous_norm)
    · exact (continuousOn_extendBall hf.continuous).congr fun x hx =>
        hgin x (mem_closedBall_zero_iff.1 hx)
    · refine ContinuousOn.congr ?_ hgout
      refine hc.continuous.comp_continuousOn
        ((hwc.comp_continuousOn ?_).prodMk (by fun_prop))
      rw [continuousOn_iff_continuous_domRestrict]
      refine IsInducing.subtypeVal.continuous_iff.2 ?_
      have : Continuous fun x : {x : E3 | 1 ≤ ‖x‖} => ‖(x : E3)‖⁻¹ • (x : E3) :=
        (Continuous.inv₀ (f := fun x : {x : E3 | 1 ≤ ‖x‖} => ‖(x : E3)‖) (by fun_prop) fun x =>
          (one_pos.trans_le x.2).ne').smul continuous_subtype_val
      exact this.congr fun x => (hdir x x.2).symm
  have hgi : Function.Injective g := by
    intro x y h
    rcases le_or_gt ‖x‖ 1 with hx | hx <;> rcases le_or_gt ‖y‖ 1 with hy | hy
    · rw [hgin x hx, hgin y hy] at h
      have hx' := mem_closedBall_zero_iff.2 hx
      have hy' := mem_closedBall_zero_iff.2 hy
      rw [show extendBall f x = f ⟨x, hx'⟩ from dif_pos hx,
        show extendBall f y = f ⟨y, hy'⟩ from dif_pos hy] at h
      exact congrArg Subtype.val (hf.injective h)
    · rw [hgin x hx, hgout y hy.le] at h
      exact absurd (⟨⟨x, mem_closedBall_zero_iff.2 hx⟩,
        (extendBall_coe f ⟨x, mem_closedBall_zero_iff.2 hx⟩).symm.trans h⟩ : _ ∈ range f)
        (hout (w (dir y)) (‖y‖ - 1) (sub_pos.2 hy))
    · rw [hgin y hy, hgout x hx.le] at h
      exact absurd (⟨⟨y, mem_closedBall_zero_iff.2 hy⟩,
        (extendBall_coe f ⟨y, mem_closedBall_zero_iff.2 hy⟩).symm.trans h.symm⟩ : _ ∈ range f)
        (hout (w (dir x)) (‖x‖ - 1) (sub_pos.2 hx))
    · rw [hgout x hx.le, hgout y hy.le] at h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hc.injective h)
      have hn : ‖x‖ = ‖y‖ := sub_left_inj.1 h₂
      have hd : (dir x : E3) = dir y := congrArg Subtype.val (hwi h₁)
      rw [hdir x hx.le, hdir y hy.le, hn] at hd
      exact smul_right_injective E3 (inv_ne_zero (one_pos.trans hy).ne') hd
  have hch : ∀ x, ∃ e : E3 → X, IsOpenEmbedding e ∧ g x ∈ range e := fun x => by
    rcases le_or_gt ‖x‖ 1 with hx | hx
    · rw [hgin x hx]
      exact exists_chart_of_mem_ball hf hfo hc hfS
        ⟨⟨x, mem_closedBall_zero_iff.2 hx⟩, (extendBall_coe f ⟨x, mem_closedBall_zero_iff.2 hx⟩).symm⟩
    · rw [hgout x hx.le]
      exact exists_chart_of_bicollar hc _
  refine ⟨g, IsOpenEmbedding.of_continuous_injective_isOpenMap hgc hgi fun U hU =>
    isOpen_image_of_charts hU hgc.continuousOn hgi.injOn fun x _ => hch x, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨x, (hgin x (mem_closedBall_zero_iff.1 x.2)).trans (extendBall_coe f x)⟩

omit [T2Space X] in
/-- The inside of an embedded disc is connected. -/
theorem isPreconnected_range_diff_rim {d : closedBall (0 : E2) 1 → X} (hd : IsEmbedding d) :
    IsPreconnected (range d \ d '' {p | ‖(p : E2)‖ = 1}) := by
  have h : range d \ d '' {p | ‖(p : E2)‖ = 1} = d '' (Subtype.val ⁻¹' ball 0 1) := by
    rw [← image_univ, ← image_sdiff hd.injective]
    congr 1
    ext p
    simpa using (mem_closedBall_zero_iff.1 p.2).lt_iff_ne.symm
  rw [h]
  refine IsPreconnected.image ?_ _ hd.continuous.continuousOn
  rw [← IsEmbedding.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right ball_subset_closedBall]
  exact (convex_ball 0 1).isPreconnected

omit [T2Space X] in
/-- An embedded disc has a point inside. -/
private theorem exists_mem_diff_rim {d : closedBall (0 : E2) 1 → X} (hd : IsEmbedding d) :
    ∃ y ∈ range d, y ∉ d '' {p | ‖(p : E2)‖ = 1} :=
  ⟨d ⟨0, by simp⟩, mem_range_self _, fun ⟨p, hp, e⟩ => by
    simp [hd.injective e] at hp⟩

/-- **Surgery**: a disc meets a bicollared sphere in its rim, and the two spheres made of it and a
disc of the sphere are bicollared and bound balls.  Then so does the sphere. -/
theorem boundsBall_of_disc {c c₁ c₂ : S2 × ℝ → X} (hc : IsOpenEmbedding c)
    (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂)
    {d e₁ e₂ : closedBall (0 : E2) 1 → X} (hd : IsEmbedding d) (he₁ : IsEmbedding e₁)
    (he₂ : IsEmbedding e₂)
    (hrim₁ : e₁ '' {p | ‖(p : E2)‖ = 1} = d '' {p | ‖(p : E2)‖ = 1})
    (hrim₂ : e₂ '' {p | ‖(p : E2)‖ = 1} = d '' {p | ‖(p : E2)‖ = 1})
    (hS : range e₁ ∪ range e₂ = range fun s => c (s, 0))
    (hE : range e₁ ∩ range e₂ = d '' {p | ‖(p : E2)‖ = 1})
    (hD : range d ∩ (range fun s => c (s, 0)) = d '' {p | ‖(p : E2)‖ = 1})
    (h₁ : (range fun s => c₁ (s, 0)) = range d ∪ range e₁)
    (h₂ : (range fun s => c₂ (s, 0)) = range d ∪ range e₂)
    (hb₁ : BoundsBall (range fun s => c₁ (s, 0))) (hb₂ : BoundsBall (range fun s => c₂ (s, 0))) :
    BoundsBall (range fun s => c (s, 0)) := by
  set C := d '' {p | ‖(p : E2)‖ = 1}
  have : CompactSpace (closedBall (0 : E3) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  -- a ball which meets the inside of the other disc contains the sphere
  have inside : ∀ {e e' : closedBall (0 : E2) 1 → X}, IsEmbedding e →
      e '' {p | ‖(p : E2)‖ = 1} = C → range e ∪ range e' = (range fun s => c (s, 0)) →
      range e ∩ range e' = C → ∀ {f : closedBall (0 : E3) 1 → X} {k : S2 × ℝ → X},
      IsEmbedding f → IsOpen (f '' {x | ‖(x : E3)‖ < 1}) → IsOpenEmbedding k →
      f '' {x | ‖(x : E3)‖ = 1} = (range fun s => k (s, 0)) →
      (range fun s => k (s, 0)) = range d ∪ range e' → ∀ y ∈ range e, y ∉ C → y ∈ range f →
      BoundsBall (range fun s => c (s, 0)) := by
    intro e e' he her heS hee f k hf hfo hk hfS hkS y hy hyC hyf
    have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    have hmiss : ∀ z ∈ range e, z ∉ C → z ∉ range d ∪ range e' := by
      rintro z hz hzC (hzd | hze)
      · exact hzC (hD.subset ⟨hzd, heS.subset (Or.inl hz)⟩)
      · exact hzC (hee.subset ⟨hz, hze⟩)
    have hcov : range e \ C ⊆ f '' {x | ‖(x : E3)‖ < 1} ∪ (range f)ᶜ := fun z hz => by
      by_cases hzf : z ∈ range f
      · rw [range_eq_image_union_image, hfS, hkS] at hzf
        exact Or.inl (hzf.resolve_right (hmiss z hz.1 hz.2))
      · exact Or.inr hzf
    have hin : range e \ C ⊆ range f := by
      have hpre : IsPreconnected (range e \ C) := her ▸ isPreconnected_range_diff_rim he
      rcases hpre.subset_or_subset hfo hcl.isOpen_compl
        (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) hcov with h | h
      · exact h.trans (image_subset_range _ _)
      · exact absurd hyf (h ⟨hy, hyC⟩)
    obtain ⟨j, hj, hfj⟩ := exists_chart_of_ball hf hfo hk hfS
    refine boundsBall_of_subset_range hj hc (fun z hz => hfj ?_)
    have hke : range d ∪ range e' ⊆ range f :=
      hkS.symm.trans_subset (hfS.symm.trans_subset (image_subset_range _ _))
    rcases heS.superset hz with hze | hze
    · by_cases hzC : z ∈ C
      · exact hke (Or.inl (image_subset_range _ _ hzC))
      · exact hin ⟨hze, hzC⟩
    · exact hke (Or.inr hze)
  obtain ⟨f₁, hf₁, hfo₁, hfS₁⟩ := hb₁
  obtain ⟨f₂, hf₂, hfo₂, hfS₂⟩ := hb₂
  by_cases hout₁ : ∀ y ∈ range e₁, y ∉ C → y ∉ range f₂
  swap
  · push Not at hout₁
    obtain ⟨y, hy, hyC, hyf⟩ := hout₁
    exact inside he₁ hrim₁ hS hE hf₂ hfo₂ hc₂ hfS₂ h₂ y hy hyC hyf
  by_cases hout₂ : ∀ y ∈ range e₂, y ∉ C → y ∉ range f₁
  swap
  · push Not at hout₂
    obtain ⟨y, hy, hyC, hyf⟩ := hout₂
    exact inside he₂ hrim₂ ((union_comm _ _).trans hS) ((inter_comm _ _).trans hE) hf₁ hfo₁ hc₁
      hfS₁ h₁ y hy hyC hyf
  -- the balls meet just in the disc
  have hR₁ : range d ⊆ range f₁ :=
    (subset_union_left.trans h₁.superset).trans (hfS₁.symm.trans_subset (image_subset_range _ _))
  have hR₂ : range d ⊆ range f₂ :=
    (subset_union_left.trans h₂.superset).trans (hfS₂.symm.trans_subset (image_subset_range _ _))
  have hopen₁ : Disjoint (f₁ '' {x | ‖(x : E3)‖ < 1}) (range f₂) := by
    have hcov : f₁ '' {x | ‖(x : E3)‖ < 1} ⊆ f₂ '' {x | ‖(x : E3)‖ < 1} ∪ (range f₂)ᶜ := by
      intro z hz
      by_cases hzf : z ∈ range f₂
      · rw [range_eq_image_union_image, hfS₂, h₂] at hzf
        refine Or.inl (hzf.resolve_right fun hd' => ?_)
        have hz₁ : z ∉ range d ∪ range e₁ := fun h =>
          disjoint_left.1 (disjoint_image_sphere hf₁) hz (hfS₁.superset (h₁.superset h))
        rcases hd' with h | h
        · exact hz₁ (Or.inl h)
        · exact hout₂ z h (fun hC => hz₁ (Or.inl (image_subset_range _ _ hC)))
            (image_subset_range _ _ hz)
      · exact Or.inr hzf
    rcases (isPreconnected_image_lt hf₁.continuous).subset_or_subset hfo₂
      (isCompact_range hf₂.continuous).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) hcov with h | h
    · obtain ⟨y, hy, hyC⟩ := exists_mem_diff_rim he₁
      refine absurd ?_ (hout₁ y hy (fun hC => hyC (hrim₁.superset hC)))
      exact (closure_minimal (h.trans (image_subset_range _ _))
        (isCompact_range hf₂.continuous).isClosed) (range_subset_closure_image hf₁.continuous
          (image_subset_range _ _ (hfS₁.superset (h₁.superset (Or.inr hy)))))
    · exact disjoint_compl_left.mono_left h
  have hint : range f₁ ∩ range f₂ = range d := by
    refine Subset.antisymm ?_ (subset_inter hR₁ hR₂)
    rintro z ⟨hz₁, hz₂⟩
    rw [range_eq_image_union_image, hfS₁, h₁] at hz₁
    rcases hz₁ with hz | hz | hz
    · exact absurd hz₂ (disjoint_left.1 hopen₁ hz)
    · exact hz
    · exact image_subset_range _ _ (by_contra fun hC : z ∉ C => hout₁ z hz hC hz₂)
  have hB₁ := NormalSurfaces.isBallPair_of_isEmbedding hf₁ rfl hfS₁
  have hB₂ := NormalSurfaces.isBallPair_of_isEmbedding hf₂ rfl hfS₂
  have hBD : BallCut.IsBallPair E2 (range d) C := NormalSurfaces.isBallPair_of_isEmbedding hd rfl rfl
  obtain ⟨χ, hχ, hχr, hχS⟩ := NormalSurfaces.exists_isEmbedding_of_isBallPair
    (NormalSurfaces.isBallPair_union hB₁ hB₂ hBD hint (subset_union_left.trans h₁.superset)
      (subset_union_left.trans h₂.superset))
  have hrim : (range f₁ ∪ range f₂) ∩
      ((range f₁ ∩ (range fun s => c₁ (s, 0)) ∪ range f₂ ∩ range fun s => c₂ (s, 0)) \
        (range d \ C)) = range fun s => c (s, 0) := by
    rw [inter_eq_self_of_subset_right (hfS₁.symm.trans_subset (image_subset_range f₁ _)),
      inter_eq_self_of_subset_right (hfS₂.symm.trans_subset (image_subset_range f₂ _)), h₁, h₂,
      ← hS]
    ext z
    constructor
    · rintro ⟨-, hz, hn⟩
      rcases hz with (hz | hz) | (hz | hz)
      exacts [Or.inl (image_subset_range _ _ (hrim₁.superset (by_contra fun h => hn ⟨hz, h⟩))),
        Or.inl hz, Or.inl (image_subset_range _ _ (hrim₁.superset (by_contra fun h => hn ⟨hz, h⟩))),
        Or.inr hz]
    · intro hz
      have hzd : z ∉ range d \ C := fun h => h.2 (hD.subset ⟨h.1, hS.subset hz⟩)
      rcases hz with hz | hz
      · exact ⟨Or.inl (image_subset_range _ _ (hfS₁.superset (h₁.superset (Or.inr hz)))),
          Or.inl (Or.inr hz), hzd⟩
      · exact ⟨Or.inr (image_subset_range _ _ (hfS₂.superset (h₂.superset (Or.inr hz)))),
          Or.inr (Or.inr hz), hzd⟩
  refine ⟨χ, hχ, isOpen_image_lt_of_charts hχ fun y hy => ?_, hχS.trans hrim⟩
  rcases hχr.subset hy with hy | hy
  exacts [exists_chart_of_mem_ball hf₁ hfo₁ hc₁ hfS₁ hy,
    exists_chart_of_mem_ball hf₂ hfo₂ hc₂ hfS₂ hy]

end EquivariantSphere
