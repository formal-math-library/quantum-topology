/-
Oriented embeddings of a surface in itself that are supported in the image of an embedding.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Extension by the identity of embeddings supported in a chart

Let `c : D ⟶ S` be an oriented embedding of surfaces and `σ : D ⟶ D` an oriented embedding of
`D` in itself that is the identity outside a subset `Z` of `D` whose image under `c` is closed
in `S`.  Then `σ`, read through `c`, extends by the identity to an oriented embedding of `S`
in itself.

* `isLocalDiffeomorphAt_congr`: being a local diffeomorphism at a point only depends on the
  germ of the map.
* `Surface.extend c σ Z hZ hσ`: the extension, with its values `Surface.extend_apply` and
  `Surface.extend_of_notMem`.
* `Surface.comp_extend`, `Surface.extend_comp`, `Surface.extend_id`: the extension is `σ` on
  the image of `c`, and it is compatible with composition and identities.
* `Surface.range_extend_subset`: the image of the extension.
* `Surface.continuous_extend`: the extension depends continuously on `σ`.
-/

universe u

open scoped Manifold ContDiff Topology
open Set CategoryTheory

namespace FactorizationHomology

section Congr

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- Being a local diffeomorphism at a point only depends on the germ of the map there. -/
theorem isLocalDiffeomorphAt_congr {n : WithTop ℕ∞} {f g : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J n f x) (h : f =ᶠ[𝓝 x] g) :
    IsLocalDiffeomorphAt I J n g x := by
  obtain ⟨Φ, hx, hΦ⟩ := hf
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
  refine ⟨{ toPartialEquiv := Φ.toPartialEquiv.restr U
            open_source := Φ.open_source.inter hUo
            open_target := Φ.toOpenPartialHomeomorph.isOpen_inter_preimage_symm hUo
            contMDiffOn_toFun := Φ.contMDiffOn_toFun.mono inter_subset_left
            contMDiffOn_invFun := Φ.contMDiffOn_invFun.mono inter_subset_left },
    ⟨hx, hxU⟩, ?_⟩
  intro y hy
  exact (hU y hy.2).symm.trans (hΦ hy.1)

end Congr

namespace Surface

variable {D S : Surface.{u} false}

/-- The self-map of `S` that is `σ` inside the image of the embedding `c` of `D`, read through
`c`, and the identity outside of it. -/
noncomputable def extendFun (c : OrientedEmbedding D S) (σ : OrientedEmbedding D D) : S → S :=
  Function.extend c.1 (c.1 ∘ σ.1) id

/-- On the image of `c` the map `extendFun c σ` is `σ` read through `c`: it sends `c p` to `c (σ
p)`. -/
theorem extendFun_apply (c : OrientedEmbedding D S) (σ : OrientedEmbedding D D) (p : D) :
    extendFun c σ (c.1 p) = c.1 (σ.1 p) :=
  c.2.1.1.extend_apply _ _ p

/-- The map `extendFun c σ` after `c` is `c` after `σ`. -/
theorem extendFun_comp (c : OrientedEmbedding D S) (σ : OrientedEmbedding D D) :
    extendFun c σ ∘ c.1 = c.1 ∘ σ.1 :=
  funext (extendFun_apply c σ)

/-- The map `extendFun c σ` fixes the points outside the image of `c`. -/
theorem extendFun_of_notMem_range (c : OrientedEmbedding D S) (σ : OrientedEmbedding D D)
    {q : S} (hq : q ∉ range c.1) : extendFun c σ q = q :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hq ⟨a, ha⟩

/-- If `σ` fixes the points outside `Z`, the map `extendFun c σ` fixes the points outside the image
of `Z` under `c`. -/
theorem extendFun_of_notMem_image {c : OrientedEmbedding D S} {σ : OrientedEmbedding D D}
    {Z : Set D} (hσ : ∀ p, p ∉ Z → σ.1 p = p) {q : S} (hq : q ∉ c.1 '' Z) :
    extendFun c σ q = q := by
  by_cases h : q ∈ range c.1
  · obtain ⟨p, rfl⟩ := h
    rw [extendFun_apply, hσ p fun hp => hq ⟨p, hp, rfl⟩]
  · exact extendFun_of_notMem_range c σ h

/-- If `σ` fixes the points outside `Z` and the image of `Z` under `c` is closed, the map `extendFun
c σ` is the identity near every point outside the image of `c`. -/
theorem extendFun_eventuallyEq_id {c : OrientedEmbedding D S} {σ : OrientedEmbedding D D}
    {Z : Set D} (hZ : IsClosed (c.1 '' Z)) (hσ : ∀ p, p ∉ Z → σ.1 p = p) {q : S}
    (hq : q ∉ range c.1) : extendFun c σ =ᶠ[𝓝 q] id := by
  have hq' : q ∉ c.1 '' Z := fun h => hq (image_subset_range _ _ h)
  filter_upwards [hZ.isOpen_compl.mem_nhds hq'] with q' hq''
  exact extendFun_of_notMem_image hσ hq''

/-- If `σ` fixes the points outside `Z` and the image of `Z` under `c` is closed, the map `extendFun
c σ` is continuous. -/
theorem continuous_extendFun {c : OrientedEmbedding D S} {σ : OrientedEmbedding D D}
    {Z : Set D} (hZ : IsClosed (c.1 '' Z)) (hσ : ∀ p, p ∉ Z → σ.1 p = p) :
    Continuous (extendFun c σ) := by
  have hc : Topology.IsOpenEmbedding c.1 := c.2.1.isOpenEmbedding
  rw [continuous_iff_continuousAt]
  intro q
  by_cases hq : q ∈ range c.1
  · obtain ⟨p, rfl⟩ := hq
    rw [← hc.continuousAt_iff, extendFun_comp]
    exact (c.1.continuous.comp σ.1.continuous).continuousAt
  · exact continuousAt_id.congr (extendFun_eventuallyEq_id hZ hσ hq).symm

/-- The map `extendFun c σ` is injective. -/
theorem injective_extendFun (c : OrientedEmbedding D S) (σ : OrientedEmbedding D D) :
    Function.Injective (extendFun c σ) := by
  intro q q' h
  by_cases hq : q ∈ range c.1 <;> by_cases hq' : q' ∈ range c.1
  · obtain ⟨p, rfl⟩ := hq
    obtain ⟨p', rfl⟩ := hq'
    rw [extendFun_apply, extendFun_apply] at h
    rw [σ.2.1.1 (c.2.1.1 h)]
  · obtain ⟨p, rfl⟩ := hq
    rw [extendFun_apply, extendFun_of_notMem_range c σ hq'] at h
    exact absurd ⟨_, h⟩ hq'
  · obtain ⟨p', rfl⟩ := hq'
    rw [extendFun_apply, extendFun_of_notMem_range c σ hq] at h
    exact absurd ⟨_, h.symm⟩ hq
  · rwa [extendFun_of_notMem_range c σ hq, extendFun_of_notMem_range c σ hq'] at h

/-- If `σ` fixes the points outside `Z` and the image of `Z` under `c` is closed, the map `extendFun
c σ` is a local diffeomorphism. -/
theorem isLocalDiffeomorph_extendFun {c : OrientedEmbedding D S} {σ : OrientedEmbedding D D}
    {Z : Set D} (hZ : IsClosed (c.1 '' Z)) (hσ : ∀ p, p ∉ Z → σ.1 p = p) :
    IsLocalDiffeomorph S.corners S.corners ∞ (extendFun c σ) := by
  intro q
  by_cases hq : q ∈ range c.1
  · obtain ⟨p, rfl⟩ := hq
    have hcp : IsLocalDiffeomorphAt D.corners S.corners ∞ c.1 p := c.2.1.2 p
    have h1 := hcp.localInverse_isLocalDiffeomorphAt
    have hp : hcp.localInverse (c.1 p) = p :=
      hcp.localInverse_left_inv hcp.localInverse_mem_target
    have h2 : IsLocalDiffeomorphAt D.corners S.corners ∞ (c.1 ∘ σ.1)
        (hcp.localInverse (c.1 p)) := by
      rw [hp]
      exact (σ.2.1.2 p).comp S.corners S (c.2.1.2 (σ.1 p))
    refine isLocalDiffeomorphAt_congr (h1.comp S.corners S h2) ?_
    filter_upwards [hcp.localInverse_eventuallyEq_right] with q' hq'
    have hq'' : c.1 (hcp.localInverse q') = q' := hq'
    change c.1 (σ.1 (hcp.localInverse q')) = extendFun c σ q'
    rw [← extendFun_apply, hq'']
  · exact isLocalDiffeomorphAt_congr
      ((Diffeomorph.refl S.corners S ∞).isLocalDiffeomorph q)
      (extendFun_eventuallyEq_id hZ hσ hq).symm

/-- If `σ` fixes the points outside `Z` and the image of `Z` under `c` is closed, the map `extendFun
c σ` preserves the orientation of `S`. -/
theorem preserves_extendFun {c : OrientedEmbedding D S} {σ : OrientedEmbedding D D}
    {Z : Set D} (hZ : IsClosed (c.1 '' Z)) (hσ : ∀ p, p ∉ Z → σ.1 p = p) :
    S.orientation.Preserves S.orientation (extendFun c σ) := by
  intro q
  by_cases hq : q ∈ range c.1
  · obtain ⟨p, rfl⟩ := hq
    refine Manifold.Orientation.PreservesAt.of_comp_right (c.2.2 p) ?_
      (((isLocalDiffeomorph_extendFun hZ hσ) (c.1 p)).mdifferentiableAt (by simp))
      (c.2.1.mdifferentiableAt p)
    rw [extendFun_comp]
    exact (c.2.2 (σ.1 p)).comp (σ.2.2 p) (c.2.1.mdifferentiableAt _) (σ.2.1.mdifferentiableAt p)
  · exact (Manifold.Orientation.preservesAt_id S.orientation q).congr_of_eventuallyEq
      (extendFun_eventuallyEq_id hZ hσ hq).symm

/-- The oriented embedding of `S` in itself that is `σ` inside the image of the embedding `c`
of `D`, read through `c`, and the identity outside of it.  Here `σ` is an oriented embedding
of `D` in itself that is the identity outside a subset `Z` whose image under `c` is closed in
`S`. -/
noncomputable def extend (c : D ⟶ S) (σ : D ⟶ D) (Z : Set D)
    (hZ : IsClosed (Hom.toContinuousMap c '' Z))
    (hσ : ∀ p, p ∉ Z → Hom.toContinuousMap σ p = p) : S ⟶ S :=
  (⟨⟨extendFun c σ, continuous_extendFun hZ hσ⟩,
    ⟨injective_extendFun c σ, isLocalDiffeomorph_extendFun hZ hσ⟩,
    preserves_extendFun hZ hσ⟩ : OrientedEmbedding S S)

/-- On the image of `c`, the extension of `σ` is `σ` read through `c`. -/
theorem extend_apply (c : D ⟶ S) (σ : D ⟶ D) (Z : Set D) (hZ hσ) (p : D) :
    Hom.toContinuousMap (extend c σ Z hZ hσ) (Hom.toContinuousMap c p) =
      Hom.toContinuousMap c (Hom.toContinuousMap σ p) :=
  extendFun_apply c σ p

/-- Outside the image of `Z`, the extension of `σ` is the identity. -/
theorem extend_of_notMem (c : D ⟶ S) (σ : D ⟶ D) (Z : Set D) (hZ hσ) {q : S}
    (hq : q ∉ Hom.toContinuousMap c '' Z) :
    Hom.toContinuousMap (extend c σ Z hZ hσ) q = q :=
  extendFun_of_notMem_image hσ hq

/-- Inside the image of `c`, the extension of `σ` is `σ` read through `c`. -/
theorem comp_extend (c : D ⟶ S) (σ : D ⟶ D) (Z : Set D) (hZ hσ) :
    c ≫ extend c σ Z hZ hσ = σ ≫ c :=
  Subtype.ext (ContinuousMap.ext fun p => extendFun_apply c σ p)

/-- The extension of a composite is the composite of the extensions. -/
theorem extend_comp (c : D ⟶ S) (σ τ : D ⟶ D) (Z : Set D) (hZ hσ hτ hστ) :
    extend c σ Z hZ hσ ≫ extend c τ Z hZ hτ = extend c (σ ≫ τ) Z hZ hστ := by
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  change extendFun c τ (extendFun c σ q) = extendFun c (σ ≫ τ) q
  by_cases hq : q ∈ range (Subtype.val c : C(D, S))
  · obtain ⟨p, rfl⟩ := hq
    rw [extendFun_apply, extendFun_apply, extendFun_apply]
    rfl
  · rw [extendFun_of_notMem_range c σ hq, extendFun_of_notMem_range c τ hq,
      extendFun_of_notMem_range c _ hq]

/-- The extension of the identity is the identity. -/
theorem extend_id (c : D ⟶ S) (Z : Set D) (hZ hσ) : extend c (𝟙 D) Z hZ hσ = 𝟙 S := by
  refine Subtype.ext (ContinuousMap.ext fun q => ?_)
  change extendFun c (𝟙 D) q = q
  by_cases hq : q ∈ range (Subtype.val c : C(D, S))
  · obtain ⟨p, rfl⟩ := hq
    rw [extendFun_apply]
    rfl
  · exact extendFun_of_notMem_range c _ hq

/-- Extensions of equal embeddings are equal. -/
theorem extend_congr (c : D ⟶ S) {σ τ : D ⟶ D} (h : σ = τ) (Z : Set D) (hZ hσ hτ) :
    extend c σ Z hZ hσ = extend c τ Z hZ hτ := by
  subst h
  rfl

/-- The underlying map of a morphism of oriented surfaces, seen through the forgetful
functor. -/
theorem forget_map_apply {M N : Surface.{u} false} (f : M ⟶ N) (x : M) :
    (Surface.forget false).map f x = Hom.toContinuousMap f x :=
  rfl

/-- The underlying map of a morphism of oriented surfaces is injective. -/
theorem injective_forget_false_map {M N : Surface.{u} false} (f : M ⟶ N) :
    Function.Injective ((Surface.forget false).map f) :=
  Hom.injective f

/-- The image of the extension: outside the image of `c` it is everything, and inside it is
the image of `σ`. -/
theorem range_extend_subset (c : D ⟶ S) (σ : D ⟶ D) (Z : Set D) (hZ hσ) :
    range ((Surface.forget false).map (extend c σ Z hZ hσ)) ⊆
      (range ((Surface.forget false).map c))ᶜ ∪
        (Surface.forget false).map c '' range ((Surface.forget false).map σ) := by
  rintro _ ⟨q, rfl⟩
  change extendFun c σ q ∈ _
  by_cases hq : q ∈ range (Subtype.val c : C(D, S))
  · obtain ⟨p, rfl⟩ := hq
    rw [extendFun_apply]
    exact Or.inr ⟨_, ⟨p, rfl⟩, rfl⟩
  · rw [extendFun_of_notMem_range c σ hq]
    exact Or.inl hq

/-- A family of extensions is continuous in a parameter as soon as the family of embeddings
of `D` is. -/
theorem continuous_extend {T : Type*} [TopologicalSpace T] (c : D ⟶ S) (σ : T → (D ⟶ D))
    (Z : Set D) (hZ : IsClosed (Hom.toContinuousMap c '' Z))
    (hσ : ∀ t p, p ∉ Z → Hom.toContinuousMap (σ t) p = p) (hc : Continuous σ) :
    Continuous fun t => extend c (σ t) Z hZ (hσ t) := by
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  change Continuous fun q : T × S => extendFun c (σ q.1) q.2
  have hce : Topology.IsOpenEmbedding (Subtype.val c : C(D, S)) := c.2.1.isOpenEmbedding
  have hσc : Continuous fun q : T × D => (Subtype.val (σ q.1) : C(D, D)) q.2 :=
    continuous_eval.comp
      (((continuous_subtype_val.comp hc).comp continuous_fst).prodMk continuous_snd)
  rw [continuous_iff_continuousAt]
  rintro ⟨t, q⟩
  by_cases hq : q ∈ range (Subtype.val c : C(D, S))
  · obtain ⟨p, rfl⟩ := hq
    have hemb : Topology.IsOpenEmbedding (Prod.map (id : T → T) (Subtype.val c : C(D, S))) :=
      Topology.IsOpenEmbedding.id.prodMap hce
    change ContinuousAt _ (Prod.map (id : T → T) (Subtype.val c : C(D, S)) (t, p))
    rw [← hemb.continuousAt_iff]
    have : (fun q : T × S => extendFun c (σ q.1) q.2) ∘
        Prod.map (id : T → T) (Subtype.val c : C(D, S)) =
        fun q : T × D => (Subtype.val c : C(D, S)) ((Subtype.val (σ q.1) : C(D, D)) q.2) :=
      funext fun q => extendFun_apply c (σ q.1) q.2
    rw [this]
    exact ((Subtype.val c : C(D, S)).continuous.comp hσc).continuousAt
  · have hq' : q ∉ (Subtype.val c : C(D, S)) '' Z := fun h => hq (image_subset_range _ _ h)
    have : (fun q : T × S => extendFun c (σ q.1) q.2) =ᶠ[𝓝 (t, q)] Prod.snd := by
      filter_upwards [(hZ.isOpen_compl.preimage continuous_snd).mem_nhds hq'] with x hx
      exact extendFun_of_notMem_image (hσ x.1) hx
    exact continuousAt_snd.congr this.symm

end Surface

end FactorizationHomology
