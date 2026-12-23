/-
Maps preserving orientations of topological three-manifolds.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Punctures
import Canon.Lemmas.TopManifold.PreservesOnOpen
import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.OrientationPreserving

/-!
# Calculus of orientation-preserving maps

`TopManifold.Orientation.PreservesOn` composes, passes to smaller sets and to left inverses, and
holds on the whole of a preconnected open set once an open embedding of that set has it on some
nonempty open part.

* `KneserMilnor.mem_manifoldInterior_iff_of_domRestrict`
* `KneserMilnor.isPreconnected_inter_manifoldInterior`
* `KneserMilnor.preservesOn_congr`, `KneserMilnor.preservesOn_mono`,
  `KneserMilnor.preservesOn_id`, `KneserMilnor.preservesOn_comp`,
  `KneserMilnor.preservesOn_leftInverse`
* `KneserMilnor.preservesOn_of_isPreconnected`
-/

open Set Metric Filter Topology TopManifold AlgebraicTopology

noncomputable section

namespace KneserMilnor

universe u

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- A point of the interior is a point off the boundary. -/
theorem mem_manifoldInterior_iff {x : M} : x ∈ manifoldInterior 3 M ↔ x ∉ boundary 3 M :=
  ⟨fun h => h, fun h => h⟩

/-- An open embedding of an open set carries interior points to interior points, and only
them. -/
theorem mem_manifoldInterior_iff_of_domRestrict {U : Set M} (hU : IsOpen U) {f : M → N}
    (hf : IsOpenEmbedding (U.domRestrict f)) {x : M} (hx : x ∈ U) :
    f x ∈ manifoldInterior 3 N ↔ x ∈ manifoldInterior 3 M := by
  rw [mem_manifoldInterior_iff, mem_manifoldInterior_iff]
  refine not_congr ((mem_boundary_iff_of_isOpenEmbedding hf ⟨x, hx⟩).trans ?_)
  rw [boundary_subtype_of_isOpen hU]
  rfl

/-- Every point of a three-manifold has small open neighbourhoods whose interior points form a
preconnected nonempty set. -/
theorem exists_isOpen_isPreconnected_inter_interior (hM : IsTopologicalManifold 3 M) {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ IsPreconnected (W ∩ manifoldInterior 3 M) ∧
      (W ∩ manifoldInterior 3 M).Nonempty := by
  rcases hM.exists_chart x with ⟨Φ, hx⟩ | ⟨Φ, hx, h0⟩
  · obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 <| inter_mem
      (Φ.open_target.mem_nhds (Φ.map_source hx))
      ((Φ.continuousAt_symm (Φ.map_source hx)).preimage_mem_nhds (by rwa [Φ.left_inv hx]))
    have hint : Φ.symm '' ball (Φ x) ε ∩ manifoldInterior 3 M = Φ.symm '' ball (Φ x) ε :=
      inter_eq_left.2 (image_subset_iff.2 fun z hz => mem_manifoldInterior_iff.2
        (notMem_boundary_of_mem_source Φ (Φ.map_target (hb hz).1)))
    have hpre : IsPreconnected (Φ.symm '' ball (Φ x) ε) := (convex_ball _ _).isPreconnected.image _
      (Φ.continuousOn_symm.mono fun z hz => (hb hz).1)
    exact ⟨_, image_subset_iff.2 fun z hz => (hb hz).2,
      Φ.isOpen_image_symm_of_subset_target isOpen_ball fun z hz => (hb hz).1,
      ⟨Φ x, mem_ball_self hε, Φ.left_inv hx⟩, by rwa [hint],
      by rw [hint]; exact ⟨_, mem_image_of_mem _ (mem_ball_self hε)⟩⟩
  · have hN : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 (Φ x) := inter_mem
      (Φ.open_target.mem_nhds (Φ.map_source hx))
      ((Φ.continuousAt_symm (Φ.map_source hx)).preimage_mem_nhds (by rwa [Φ.left_inv hx]))
    rw [nhds_induced, Filter.mem_comap] at hN
    obtain ⟨t, ht, hsub⟩ := hN
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 ht
    set B : Set (EuclideanHalfSpace 3) := Subtype.val ⁻¹' ball (Φ x).1 ε
    have hB : B ⊆ Φ.target ∩ Φ.symm ⁻¹' U := (preimage_mono hb).trans hsub
    have hC : IsPreconnected (B ∩ {v | 0 < v.1 0}) := by
      refine (IsInducing.subtypeVal (t := {y : E3 | 0 ≤ y 0})).isPreconnected_image.1 ?_
      have : Subtype.val '' (B ∩ {v : EuclideanHalfSpace 3 | 0 < v.1 0}) =
          ball (Φ x).1 ε ∩ {y : E3 | 0 < y 0} := by
        ext y
        exact ⟨fun ⟨v, ⟨hv, hv0⟩, h⟩ => h ▸ ⟨hv, hv0⟩,
          fun ⟨hy, hy0⟩ => ⟨⟨y, le_of_lt hy0⟩, ⟨hy, hy0⟩, rfl⟩⟩
      refine (congrArg IsPreconnected this).mpr ?_
      exact ((convex_ball _ _).inter
        (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).isLinear 0)).isPreconnected
    have hint : Φ.symm '' B ∩ manifoldInterior 3 M = Φ.symm '' (B ∩ {v | 0 < v.1 0}) := by
      ext y
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hy⟩
        refine ⟨v, ⟨hv, lt_of_le_of_ne v.2 fun h => ?_⟩, rfl⟩
        refine mem_manifoldInterior_iff.1 hy ((mem_boundary_iff_of_mem_source Φ
          (Φ.map_target (hB hv).1)).2 ?_)
        rw [Φ.right_inv (hB hv).1]
        exact h.symm
      · rintro ⟨v, ⟨hv, hv0⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hv, mem_manifoldInterior_iff.2 fun h => ?_⟩
        rw [mem_boundary_iff_of_mem_source Φ (Φ.map_target (hB hv).1), Φ.right_inv (hB hv).1] at h
        exact (mem_ofPred.1 hv0).ne' h
    refine ⟨_, image_subset_iff.2 fun z hz => (hB hz).2,
      Φ.isOpen_image_symm_of_subset_target (isOpen_ball.preimage continuous_subtype_val)
        fun z hz => (hB hz).1, ⟨Φ x, mem_ball_self hε, Φ.left_inv hx⟩,
      hint ▸ hC.image _ (Φ.continuousOn_symm.mono fun z hz => (hB hz.1).1), hint ▸ ?_⟩
    refine ⟨_, mem_image_of_mem _
      (⟨?_, ?_⟩ : (⟨(Φ x).1 + (ε / 2) • EuclideanSpace.single 0 (1 : ℝ), ?_⟩ :
        EuclideanHalfSpace 3) ∈ B ∩ {v | 0 < v.1 0})⟩
    · simp [h0]; positivity
    · rw [mem_preimage, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
      linarith
    · simp [h0, hε]

/-- The interior points of a preconnected open set of a three-manifold form a preconnected
set. -/
theorem isPreconnected_inter_manifoldInterior (hM : IsTopologicalManifold 3 M) {U : Set M}
    (hU : IsOpen U) (hUc : IsPreconnected U) :
    IsPreconnected (U ∩ manifoldInterior 3 M) := by
  intro u v hu hv hcov hnu hnv
  set A : Set M → Set M := fun u =>
    {x | ∃ W ⊆ U, IsOpen W ∧ x ∈ W ∧ W ∩ manifoldInterior 3 M ⊆ u}
  have hA : ∀ u, IsOpen (A u) := fun u => isOpen_iff_mem_nhds.2 fun x ⟨W, hWU, hW, hxW, hWu⟩ =>
    mem_of_superset (hW.mem_nhds hxW) fun y hy => ⟨W, hWU, hW, hy, hWu⟩
  have hkey : ∀ u, IsOpen u → ∀ x ∈ U, x ∈ u → x ∈ manifoldInterior 3 M → x ∈ A u :=
    fun u hu x hxU hxu _ =>
      ⟨U ∩ u, inter_subset_left, hU.inter hu, ⟨hxU, hxu⟩, fun y hy => hy.1.2⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hall : U ⊆ A u ∪ A v := fun x hx => by
    obtain ⟨W, hWU, hW, hxW, hWc, hWn⟩ :=
      exists_isOpen_isPreconnected_inter_interior hM (hU.mem_nhds hx)
    have hsub : W ∩ manifoldInterior 3 M ⊆ U ∩ manifoldInterior 3 M :=
      inter_subset_inter_left _ hWU
    by_cases h : (W ∩ manifoldInterior 3 M ∩ u).Nonempty
    · by_cases h' : (W ∩ manifoldInterior 3 M ∩ v).Nonempty
      · obtain ⟨z, hz, hzuv⟩ := hWc u v hu hv (hsub.trans hcov) h h'
        exact absurd (show z ∈ U ∩ manifoldInterior 3 M ∩ (u ∩ v) from ⟨hsub hz, hzuv⟩)
          (hne ▸ notMem_empty z)
      · exact .inl ⟨W, hWU, hW, hxW, fun y hy =>
          (hcov (hsub hy)).resolve_right fun hv => h' ⟨y, hy, hv⟩⟩
    · exact .inr ⟨W, hWU, hW, hxW, fun y hy =>
        (hcov (hsub hy)).resolve_left fun hu => h ⟨y, hy, hu⟩⟩
  obtain ⟨a, ha, hau⟩ := hnu
  obtain ⟨b, hb, hbv⟩ := hnv
  obtain ⟨z, hzU, ⟨W, hWU, hW, hzW, hWu⟩, ⟨W', hWU', hW', hzW', hWv⟩⟩ :=
    hUc (A u) (A v) (hA u) (hA v) hall ⟨a, ha.1, hkey u hu a ha.1 hau ha.2⟩
      ⟨b, hb.1, hkey v hv b hb.1 hbv hb.2⟩
  obtain ⟨W₁, hW₁, -, -, -, y, hyW, hyi⟩ := exists_isOpen_isPreconnected_inter_interior hM
    ((hW.inter hW').mem_nhds ⟨hzW, hzW'⟩)
  exact (hne ▸ notMem_empty y) (show y ∈ U ∩ manifoldInterior 3 M ∩ (u ∩ v) from
    ⟨⟨hWU (hW₁ hyW).1, hyi⟩, hWu ⟨(hW₁ hyW).1, hyi⟩, hWv ⟨(hW₁ hyW).2, hyi⟩⟩)

variable {o : TopManifold.Orientation 3 M} {o' : TopManifold.Orientation 3 N}
  {o'' : TopManifold.Orientation 3 P}

private theorem map_eq_of_funext {W X : Type u} [TopologicalSpace W] [TopologicalSpace X]
    {f g : W → X} (hfg : f = g) (hf : Continuous f) (hfi : Function.Injective f)
    (hg : Continuous g) (hgi : Function.Injective g) {i : ℕ} {w : W}
    (α : homologyAlong ℤ ({w} : Set W) i) (ν : ∀ x : X, homologyAlong ℤ ({x} : Set X) i)
    (h : (homologyAlong.map ℤ f hf hfi w i).hom α = ν (f w)) :
    (homologyAlong.map ℤ g hg hgi w i).hom α = ν (g w) := by
  subst hfg
  exact h

/-- The interior points in a set, as a set of the interior. -/
private abbrev inner (U : Set M) := {x : ↥(manifoldInterior 3 M) // (x : M) ∈ U}

private theorem isOpenEmbedding_inner {U : Set M} (hU : IsOpen U) :
    IsOpenEmbedding (Subtype.val : inner U → ↥(manifoldInterior 3 M)) :=
  (hU.preimage continuous_subtype_val).isOpenEmbedding_subtypeVal

private theorem t1Space_interior (hM : IsTopologicalManifold 3 M) :
    T1Space ↥(manifoldInterior 3 M) :=
  have := hM.t2Space
  inferInstance

/-- A map that agrees on a set with one preserving orientation there preserves it too. -/
theorem preservesOn_congr {U : Set M} {f g : M → N} (h : o.PreservesOn o' f U)
    (hfg : EqOn f g U) : o.PreservesOn o' g U := by
  obtain ⟨hm, hc, hi, hα⟩ := h
  have hm' : ∀ x : ↥(manifoldInterior 3 M), (x : M) ∈ interior U → g x ∈ manifoldInterior 3 N :=
    fun x hx => hfg (interior_subset hx) ▸ hm x hx
  have he : (fun x : inner (interior U) => (⟨f x.1, hm x.1 x.2⟩ : ↥(manifoldInterior 3 N))) =
      fun x : inner (interior U) => ⟨g x.1, hm' x.1 x.2⟩ := funext fun x => Subtype.ext (hfg (interior_subset x.2))
  refine ⟨hm', he ▸ hc, he ▸ hi, fun x => ?_⟩
  obtain ⟨α, h1, h2⟩ := hα x
  exact ⟨α, h1, map_eq_of_funext he hc hi _ _ α (fun y => (o'.toFun y).val) h2⟩

/-- A composite of maps preserving orientation preserves it. -/
theorem preservesOn_comp (hN : IsTopologicalManifold 3 N) {U : Set M} {V : Set N} (hV : IsOpen V)
    {f : M → N} {g : N → P} (hf : o.PreservesOn o' f U) (hg : o'.PreservesOn o'' g V)
    (hUV : ∀ x ∈ U, x ∈ manifoldInterior 3 M → f x ∈ V) : o.PreservesOn o'' (g ∘ f) U := by
  have := t1Space_interior hN
  obtain ⟨hm, hc, hi, hα⟩ := hf
  obtain ⟨hm', hc', hi', hβ⟩ := (Orientation.preservesOn_iff_of_isOpen hV).1 hg
  let f' : inner (interior U) → inner V := fun x => ⟨⟨f x.1, hm x.1 x.2⟩, hUV _ (interior_subset x.2) x.1.2⟩
  have hf'c : Continuous f' := hc.subtype_mk _
  have hf'i : Function.Injective f' := fun a b h => hi (congrArg Subtype.val h)
  refine ⟨fun x hx => hm' ⟨f x, hm x hx⟩ (hUV _ (interior_subset hx) x.2), hc'.comp hf'c, hi'.comp hf'i,
    fun x => ?_⟩
  obtain ⟨α, h1, h2⟩ := hα x
  obtain ⟨β, h3, h4⟩ := hβ (f' x)
  have hb : (homologyAlong.map ℤ f' hf'c hf'i x 3).hom α = β := by
    refine (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_inner hV) (f' x) 3).1 ?_
    rw [homologyAlong.map_map, h3]
    exact h2
  refine ⟨α, h1, ?_⟩
  have h5 := homologyAlong.map_map ℤ f' hf'c hf'i _ hc' hi' x 3 α
  rw [hb, h4] at h5
  exact h5.symm

/-- The identity preserves orientation on every set. -/
theorem preservesOn_id (hM : IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M)
    {U : Set M} (hU : IsOpen U) : o.PreservesOn o id U := by
  have := t1Space_interior hM
  refine (Orientation.preservesOn_iff_of_isOpen hU).2
    ⟨fun x _ => x.2, continuous_subtype_val, Subtype.val_injective, fun x => ?_⟩
  obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_inner hU) x 3).2
    (o.toFun x.1).val
  exact ⟨α, hα, hα⟩

/-- A map preserving orientation on a set does so on every smaller open set. -/
theorem preservesOn_mono (hM : IsTopologicalManifold 3 M) {U V : Set M} {f : M → N}
    (h : o.PreservesOn o' f U) (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) :
    o.PreservesOn o' f V :=
  preservesOn_comp hM hU (preservesOn_id hM o hV) h fun _ hx _ => hVU hx

/-- A left inverse of a map preserving orientation on an open set preserves it on the image. -/
theorem preservesOn_leftInverse {U : Set M}
    (hU : IsOpen U) {f : M → N} (hf : IsOpenEmbedding (U.domRestrict f))
    (h : o.PreservesOn o' f U) {g : N → M} (hg : ∀ x ∈ U, g (f x) = x) :
    o'.PreservesOn o g (f '' U) := by
  obtain ⟨hm, hc, hi, hα⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 h
  have hm' : ∀ y : ↥(manifoldInterior 3 N), (y : N) ∈ f '' U → g y ∈ manifoldInterior 3 M := by
    rintro ⟨_, hy⟩ ⟨x, hx, rfl⟩
    rw [show g (f x) = x from hg x hx]
    exact (mem_manifoldInterior_iff_of_domRestrict hU hf hx).1 hy
  let gb : inner (f '' U) → ↥(manifoldInterior 3 M) := fun y => ⟨g y.1, hm' y.1 y.2⟩
  have hgc : Continuous gb := by
    refine Continuous.subtype_mk ?_ _
    have hcont : ContinuousOn g (f '' U) := by
      rintro _ ⟨x, hx, rfl⟩
      refine ((hf.continuousAt_iff (x := ⟨x, hx⟩)).1 ?_).continuousWithinAt
      exact continuous_subtype_val.continuousAt.congr
        (Eventually.of_forall fun z => (hg z.1 z.2).symm)
    exact hcont.comp_continuous (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2
  have hgi : Function.Injective gb := by
    rintro ⟨⟨y, h1⟩, hy'⟩ ⟨⟨z, h2⟩, hz'⟩ he
    obtain ⟨a, ha, hay⟩ : ∃ a ∈ U, f a = y := hy'
    obtain ⟨b, hb, hbz⟩ : ∃ b ∈ U, f b = z := hz'
    subst hay hbz
    obtain rfl : a = b := (hg a ha).symm.trans ((congrArg Subtype.val he).trans (hg b hb))
    rfl
  have hfU : IsOpen (f '' U) := by simpa [range_domRestrict] using hf.isOpen_range
  refine (Orientation.preservesOn_iff_of_isOpen hfU).2 ⟨hm', hgc, hgi, ?_⟩
  rintro ⟨⟨y, hy⟩, hy'⟩
  obtain ⟨x, hx, hxy⟩ : ∃ x ∈ U, f x = y := hy'
  subst hxy
  set w : inner U := ⟨⟨x, (mem_manifoldInterior_iff_of_domRestrict hU hf hx).1 hy⟩, hx⟩
  let f' : inner U → inner (f '' U) := fun z =>
    ⟨⟨f z.1, hm z.1 z.2⟩, mem_image_of_mem f z.2⟩
  have hf'c : Continuous f' := hc.subtype_mk _
  have hf'i : Function.Injective f' := fun a b h => hi (congrArg Subtype.val h)
  obtain ⟨α, h1, h2⟩ := hα w
  refine ⟨(homologyAlong.map ℤ f' hf'c hf'i w 3).hom α, ?_, ?_⟩
  · exact (homologyAlong.map_map ℤ f' hf'c hf'i _ continuous_subtype_val Subtype.val_injective
      w 3 α).trans h2
  · refine (homologyAlong.map_map ℤ f' hf'c hf'i gb hgc hgi w 3 α).trans ?_
    exact map_eq_of_funext (f := (Subtype.val : inner U → _)) (g := gb ∘ f')
      (funext fun z => Subtype.ext (hg z.1 z.2).symm) continuous_subtype_val Subtype.val_injective
      _ _ α (fun y => (o.toFun y).val) h1

private theorem regularSpace (hM : IsTopologicalManifold 3 M) : RegularSpace M := by
  have := hM.t2Space
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hM
  have : LocallyCompactSpace (EuclideanHalfSpace 3) :=
    (isClosed_le continuous_const (by fun_prop) :
      IsClosed {y : E3 | 0 ≤ y 0}).locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  infer_instance

private theorem isLocallyConsistent_orientation (o : TopManifold.Orientation 3 M) :
    IsLocallyConsistent ℤ 3 fun x => (o.toFun x).val := fun x => by
  obtain ⟨e, hx, ht, r, hr, μB, -, hμ⟩ := o.locally_consistent x
  exact ⟨_, e.isOpen_image_symm_of_subset_target isOpen_ball (ht ▸ subset_univ _),
    ⟨e x, mem_ball_self hr, e.left_inv hx⟩, μB, hμ⟩

/-- An open embedding of a preconnected open set preserving orientation on a nonempty open part
of it preserves orientation on all of it. -/
theorem preservesOn_of_isPreconnected (hM : IsTopologicalManifold 3 M)
    (hN : IsTopologicalManifold 3 N) {U : Set M} (hU : IsOpen U) (hUc : IsPreconnected U)
    {f : M → N} (hf : IsOpenEmbedding (U.domRestrict f)) {V : Set M} (hV : IsOpen V)
    (hne : V.Nonempty) (hVU : V ⊆ U) (h : o.PreservesOn o' f V) : o.PreservesOn o' f U := by
  have := hN.t2Space
  have := hN.secondCountableTopology
  have := regularSpace hN
  have := regularSpace hM
  have := t1Space_interior hM
  have := t1Space_interior hN
  have hm : ∀ x : ↥(manifoldInterior 3 M), (x : M) ∈ U → f x ∈ manifoldInterior 3 N :=
    fun x hx => (mem_manifoldInterior_iff_of_domRestrict hU hf hx).2 x.2
  let F : inner U → ↥(manifoldInterior 3 N) := fun x => ⟨f x.1, hm x.1 x.2⟩
  have hfc : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hF : IsOpenEmbedding F := by
    refine .of_continuous_injective_isOpenMap ((hfc.comp_continuous
      (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2).subtype_mk _)
      (fun a b he => ?_) fun S hS => ?_
    · have h1 : ((⟨a.1, a.2⟩ : U) : M) = ((⟨b.1, b.2⟩ : U) : M) :=
        congrArg Subtype.val (hf.injective (congrArg Subtype.val he :))
      exact Subtype.ext (Subtype.ext h1)
    · obtain ⟨O, hO, hOS⟩ := (IsInducing.subtypeVal.comp IsInducing.subtypeVal).isOpen_iff.1 hS
      refine isOpen_induced_iff.2 ⟨U.domRestrict f '' (Subtype.val ⁻¹' O),
        hf.isOpenMap _ (hO.preimage continuous_subtype_val), ?_⟩
      ext ⟨y, hy⟩
      constructor
      · rintro ⟨⟨x, hx⟩, hxO, he⟩
        have he' : f x = y := he
        exact ⟨⟨⟨x, (mem_manifoldInterior_iff_of_domRestrict hU hf hx).1 (he' ▸ hy)⟩, hx⟩,
          hOS.subset (show x ∈ O from hxO), Subtype.ext he'⟩
      · rintro ⟨x, hxS, he⟩
        exact ⟨⟨x.1, x.2⟩, hOS.superset hxS, congrArg Subtype.val he⟩
  obtain ⟨μ, hμ⟩ := homologyAlong.exists_map_eq (R := ℤ) _ (isOpenEmbedding_inner hU)
    fun x => (o.toFun x).val
  obtain ⟨ν, hν⟩ := homologyAlong.exists_map_eq (R := ℤ) F hF fun x => (o'.toFun x).val
  have hμc := (isLocallyConsistent_orientation o).of_map_eq _ (isOpenEmbedding_inner hU) hμ
  have hνc := (isLocallyConsistent_orientation o').of_map_eq F hF hν
  -- a point of agreement
  obtain ⟨v, hv⟩ := hne
  obtain ⟨W, hWV, -, -, -, x₀, hx₀, hx₀i⟩ :=
    exists_isOpen_isPreconnected_inter_interior hM (hV.mem_nhds hv)
  obtain ⟨hmV, hcV, hiV, hαV⟩ := (Orientation.preservesOn_iff_of_isOpen hV).1 h
  let j : inner V → inner U := fun x => ⟨x.1, hVU x.2⟩
  have hjc : Continuous j := continuous_subtype_val.subtype_mk _
  have hji : Function.Injective j := fun a b h => by
    have h1 : a.1 = b.1 := congrArg (fun z : inner U => z.1) h
    exact Subtype.ext h1
  set w : inner V := ⟨⟨x₀, hx₀i⟩, hWV hx₀⟩
  obtain ⟨α, h1, h2⟩ := hαV w
  have e1 : (homologyAlong.map ℤ j hjc hji w 3).hom α = μ (j w) := by
    refine (homologyAlong.bijective_map ℤ _ (isOpenEmbedding_inner hU) (j w) 3).1 ?_
    rw [homologyAlong.map_map, hμ]
    exact h1
  have e2 : (homologyAlong.map ℤ j hjc hji w 3).hom α = ν (j w) := by
    refine (homologyAlong.bijective_map ℤ F hF (j w) 3).1 ?_
    rw [homologyAlong.map_map, hν]
    exact h2
  have : PreconnectedSpace (inner U) := by
    refine ⟨(IsInducing.subtypeVal.comp IsInducing.subtypeVal).isPreconnected_image.1 ?_⟩
    rw [image_univ, show range ((Subtype.val : ↥(manifoldInterior 3 M) → M) ∘ Subtype.val) =
      U ∩ manifoldInterior 3 M from ?_]
    · exact isPreconnected_inter_manifoldInterior hM hU hUc
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ ⟨x.2, x.1.2⟩, fun hy => ⟨⟨⟨y, hy.2⟩, hy.1⟩, rfl⟩⟩
  have hchart : ∀ x : inner U,
      ∃ e : OpenPartialHomeomorph (inner U) (ULift.{u} E3), x ∈ e.source := by
    intro x
    obtain ⟨e, hx, -⟩ := o.locally_consistent x.1
    have : Nonempty (inner U) := ⟨x⟩
    exact ⟨(((isOpenEmbedding_inner hU).toOpenPartialHomeomorph _).trans e).transHomeomorph
      Homeomorph.ulift.symm, mem_univ _, hx⟩
  have := hM.t2Space
  refine (Orientation.preservesOn_iff_of_isOpen hU).2
    ⟨hm, hF.continuous, hF.injective, fun x => ⟨μ x, hμ x, ?_⟩⟩
  rw [IsLocallyConsistent.eq_of_eq hchart hμc hνc (e1.symm.trans e2) x]
  exact hν x

end KneserMilnor
