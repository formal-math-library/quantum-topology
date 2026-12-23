import Canon.Geometry.Manifold.GeometricStructure.Basic.Deformation
import Canon.Geometry.Manifold.GeometricStructure.Basic.Sanity
import Canon.Lemmas.AdditionalLemmas.EuclideanAnnulus
import Canon.Lemmas.Topology.CircleDegree
import Canon.Models.InvarianceOfDomain.Final
import Canon.Topology.IsotopyClasses
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Tests for equivalent deformations of a geometric structure

* The relation is an equivalence relation (`equivalence`).
* On a connected manifold without boundary, two structures are equivalent deformations exactly when
  a homeomorphism isotopic to the identity carries one to the other (`iff_exists_homeomorph`).
* On a closed manifold, isotopies that stay near the identity generate the relation, however near
  they have to stay (`iff_eqvGen_carriesNear`).
* Maps of a compact convex set, for instance a closed ball, that are near the identity are allowed
  (`of_lipschitzWith`).
* The circle: the deformations of its translation structure are told apart by the circumference
  (`circle_iff`), which its holonomy gives.
* The line with trivial group: two homeomorphisms `h` and `k` as charts give equivalent deformations
  exactly when `k⁻¹ ∘ h` is increasing (`real_iff_strictMono`). So no bound on the displacement of
  the points gives the relation (`not_exists_displacement`).
* Euclidean annuli: the plane annulus and an annulus immersed in the plane so that it runs around
  `n` times both have trivial holonomy. They are equivalent deformations only when `n = 1`
  (`annulus_iff`).
* Manifolds with boundary: a segment of length `1` and a segment of length `2` are equivalent,
  although there is no isomorphism between them (`equivalentDeformations_interval`); the closed
  annulus and its reflected copy are not equivalent for the trivial group
  (`not_equivalentDeformations_annulus`), because equivalent deformations have homotopic maps to the
  model (`homotopic_of_subsingleton`).
-/

namespace AdditionalLemmas.EquivalentDeformations

open Set Topology Filter

variable {G X M : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace M]

/-- Equivalence of deformations is an equivalence relation. -/
theorem equivalence :
    Equivalence (GXStructure.EquivalentDeformations (G := G) (X := X) (M := M)) :=
  Relation.EqvGen.is_equivalence _

/-- The map `f` carries the structure `S₁` to the structure `S₂`. Near each point, in charts
of the two structures, it is the action of an element of `G`. -/
def Carries (S₁ S₂ : GXStructure G X M) (f : M → M) : Prop :=
  ∀ x, ∀ φ ∈ S₁.atlas, ∀ ψ ∈ S₂.atlas, x ∈ φ.source → f x ∈ ψ.source →
    ∃ g : G, ∀ᶠ y in 𝓝 x, ψ (f y) = g • φ y

/-- Maps that carry one structure to the next can be composed. -/
theorem Carries.comp {S₁ S₂ S₃ : GXStructure G X M} {f f' : M → M} (h : Carries S₁ S₂ f)
    (h' : Carries S₂ S₃ f') (hf : Continuous f) : Carries S₁ S₃ (f' ∘ f) := by
  intro x φ hφ ψ hψ hx hx'
  obtain ⟨χ, hχ, hxχ⟩ := S₂.exists_mem_source (f x)
  obtain ⟨g, hg⟩ := h x φ hφ χ hχ hx hxχ
  obtain ⟨g', hg'⟩ := h' (f x) χ hχ ψ hψ hxχ hx'
  refine ⟨g' * g, ?_⟩
  filter_upwards [hg, hf.continuousAt.eventually hg'] with y hy hy'
  rw [Function.comp_apply, hy', hy, mul_smul]

/-- If a homeomorphism carries `S₁` to `S₂`, its inverse carries `S₂` to `S₁`. -/
theorem Carries.symm {S₁ S₂ : GXStructure G X M} {f : M ≃ₜ M} (h : Carries S₁ S₂ f) :
    Carries S₂ S₁ f.symm := by
  intro x φ hφ ψ hψ hx hx'
  obtain ⟨g, hg⟩ := h (f.symm x) ψ hψ φ hφ hx' (by rwa [f.apply_symm_apply])
  refine ⟨g⁻¹, ?_⟩
  filter_upwards [f.symm.continuous.continuousAt.eventually hg] with y hy
  rw [f.apply_symm_apply] at hy
  rw [hy, inv_smul_smul]

/-- A homeomorphism of `M` that is isotopic to the identity and carries `S₁` to `S₂` makes the two
structures equivalent deformations, however far it moves the points. -/
theorem of_homeomorph {S₁ S₂ : GXStructure G X M} (f : M ≃ₜ M)
    (hf : Homeomorph.IsotopicThrough ⊤ 1 f) (h : Carries S₁ S₂ f) :
    S₁.EquivalentDeformations S₂ := by
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
  refine Relation.EqvGen.rel _ _ ⟨ContinuousMap.id M, (f : C(M, M)),
    ContinuousMap.HomotopicWith.refl _ IsClosedEmbedding.id,
    ⟨{ toContinuousMap := F, map_zero_left := h0, map_one_left := h1, prop' := fun t => ?_ }⟩, h⟩
  obtain ⟨k, -, hk⟩ := hF t
  have hk' : (fun x => F (t, x)) = k := (funext hk).symm
  change IsClosedEmbedding fun x => F (t, x)
  rw [hk']
  exact k.isClosedEmbedding

/-- When every embedding of `M` onto a closed subset of `M` is onto `M`, an embedding that
is isotopic to the identity is a homeomorphism isotopic to the identity. -/
theorem exists_homeomorph_of_homotopicWith
    (hM : ∀ e : M → M, IsClosedEmbedding e → Function.Surjective e) {e : C(M, M)}
    (he : (ContinuousMap.id M).HomotopicWith e (fun h => IsClosedEmbedding h)) :
    ∃ f : M ≃ₜ M, ⇑f = e ∧ Homeomorph.IsotopicThrough ⊤ 1 f := by
  obtain ⟨F⟩ := he
  have hF : ∀ t, IsClosedEmbedding fun x => F (t, x) := fun t => F.prop t
  have h1 : (fun x => F (1, x)) = e := funext F.apply_one
  refine ⟨(hF 1).isEmbedding.toHomeomorphOfSurjective (hM _ (hF 1)), h1,
    Homeomorph.isotopicThrough_iff.2 ⟨F.toContinuousMap, F.apply_zero, fun x => rfl, fun t => ?_⟩⟩
  exact ⟨(hF t).isEmbedding.toHomeomorphOfSurjective (hM _ (hF t)), Subgroup.mem_top _,
    fun x => rfl⟩

/-- When every embedding of `M` onto a closed subset of `M` is onto `M`, two structures are
equivalent deformations exactly when a homeomorphism of `M` isotopic to the identity carries one to
the other. -/
theorem iff_exists_homeomorph_of_surjective
    (hM : ∀ e : M → M, IsClosedEmbedding e → Function.Surjective e) (S₁ S₂ : GXStructure G X M) :
    S₁.EquivalentDeformations S₂ ↔
      ∃ f : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ 1 f ∧ Carries S₁ S₂ f := by
  constructor
  · intro h
    induction h with
    | rel S T h =>
      obtain ⟨e₁, e₂, he₁, he₂, h⟩ := h
      obtain ⟨f₁, hf₁, hi₁⟩ := exists_homeomorph_of_homotopicWith hM he₁
      obtain ⟨f₂, hf₂, hi₂⟩ := exists_homeomorph_of_homotopicWith hM he₂
      refine ⟨f₂ * f₁⁻¹, by simpa using hi₂.mul hi₁.inv, fun x φ hφ ψ hψ hx hx' => ?_⟩
      obtain ⟨g, hg⟩ := h (f₁.symm x) φ hφ ψ hψ (by rwa [← hf₁, f₁.apply_symm_apply])
        (by rw [← hf₂]; exact hx')
      refine ⟨g, ?_⟩
      filter_upwards [f₁.symm.continuous.continuousAt.eventually hg] with y hy
      rw [← hf₁, ← hf₂, f₁.apply_symm_apply] at hy
      exact hy
    | refl S =>
      exact ⟨1, Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _),
        fun x φ hφ ψ hψ hx hx' => S.transition φ hφ ψ hψ x ⟨hx, hx'⟩⟩
    | symm S T _ ih =>
      obtain ⟨f, hf, h⟩ := ih
      exact ⟨f⁻¹, by simpa using hf.inv, h.symm⟩
    | trans S T U _ _ ih ih' =>
      obtain ⟨f, hf, h⟩ := ih
      obtain ⟨f', hf', h'⟩ := ih'
      exact ⟨f' * f, by simpa using hf'.mul hf, h.comp h' f.continuous⟩
  · rintro ⟨f, hf, h⟩
    exact of_homeomorph f hf h

/-- **Manifolds without boundary.** Two structures on a connected manifold without boundary are
equivalent deformations exactly when a homeomorphism of the manifold isotopic to the identity
carries one to the other. -/
theorem iff_exists_homeomorph {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M]
    (S₁ S₂ : GXStructure G X M) :
    S₁.EquivalentDeformations S₂ ↔
      ∃ f : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ 1 f ∧ Carries S₁ S₂ f := by
  refine iff_exists_homeomorph_of_surjective (fun e he => ?_) S₁ S₂
  have ho : IsOpenMap e := InvarianceOfDomain.isOpenMap_of_charted (E := E) (F := E) rfl
    he.continuous he.injective
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨he.isClosed_range, ho.isOpen_range⟩ (range_nonempty e))

/-- A homeomorphism `f` of `M` carries a structure `S` to a structure on `M`. -/
theorem exists_carries (S : GXStructure G X M) (f : M ≃ₜ M) :
    ∃ T : GXStructure G X M, Carries S T f := by
  let push : PartialHomeomorph M X → PartialHomeomorph M X := fun φ =>
    { toFun := fun x => φ (f.symm x)
      invFun := fun z => f (φ.symm z)
      source := f.symm ⁻¹' φ.source
      target := φ.target
      map_source' := fun x hx => φ.map_source hx
      map_target' := fun z hz => by simpa using φ.map_target hz
      left_inv' := fun x hx => by rw [φ.left_inv hx, f.apply_symm_apply]
      right_inv' := fun z hz => by rw [f.symm_apply_apply, φ.right_inv hz]
      continuousOn_toFun := φ.continuousOn.comp f.symm.continuous.continuousOn fun x hx => hx
      continuousOn_invFun := f.continuous.comp_continuousOn φ.continuousOn_symm }
  refine ⟨⟨push '' S.atlas, ?_, ?_, fun x => ?_, ?_⟩, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    exact (S.isOpen_source φ hφ).preimage f.symm.continuous
  · rintro _ ⟨φ, hφ, rfl⟩
    exact S.target_subset_closure_interior φ hφ
  · obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source (f.symm x)
    exact ⟨push φ, ⟨φ, hφ, rfl⟩, hx⟩
  · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
    obtain ⟨g, hg⟩ := S.transition φ hφ ψ hψ (f.symm x) hx
    exact ⟨g, f.symm.continuous.continuousAt.eventually hg⟩
  · rintro x φ hφ _ ⟨ψ, hψ, rfl⟩ hx hx'
    have hx'' : x ∈ ψ.source := by simpa [push] using hx'
    obtain ⟨g, hg⟩ := S.transition φ hφ ψ hψ x ⟨hx, hx''⟩
    refine ⟨g, hg.mono fun y hy => ?_⟩
    rw [← hy]
    exact congrArg ψ (f.symm_apply_apply y)

/-- An isotopy of `M` that takes each point `x` only to points `y` with `(x, y) ∈ V` joins
the identity to a homeomorphism that carries `S` to `T`. -/
def CarriesNear (V : Set (M × M)) (S T : GXStructure G X M) : Prop :=
  ∃ F : C(unitInterval × M, M), (∀ x, F (0, x) = x) ∧ (∀ t, ∃ k : M ≃ₜ M, ∀ x, k x = F (t, x)) ∧
    (∀ t x, (x, F (t, x)) ∈ V) ∧ Carries S T fun x => F (1, x)

/-- **Nearness.** On a closed manifold, equivalence of deformations is generated by the isotopies
that stay near the identity, however near they have to stay: each neighbourhood `V` of the diagonal
gives the same relation. -/
theorem iff_eqvGen_carriesNear {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [ConnectedSpace M]
    [CompactSpace M] {V : Set (M × M)} (hV : V ∈ 𝓝ˢ (diagonal M)) (S T : GXStructure G X M) :
    S.EquivalentDeformations T ↔ Relation.EqvGen (CarriesNear V) S T := by
  constructor
  · intro h
    obtain ⟨f, hf, hST⟩ := (iff_exists_homeomorph (E := E) S T).1 h
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
    choose k _ hk using hF
    choose A hA using fun t => exists_carries S (k t)
    have hid : ∀ S T : GXStructure G X M, Carries S T id → CarriesNear V S T := fun S T h =>
      ⟨ContinuousMap.snd, fun x => rfl, fun t => ⟨1, fun x => rfl⟩,
        fun t x => subset_of_mem_nhdsSet hV rfl, h⟩
    have hk0 : ⇑(k 0) = id := funext fun x => (hk 0 x).trans (h0 x)
    have hk1 : ⇑(k 1) = f := funext fun x => (hk 1 x).trans (h1 x)
    have hnear : ∀ t, ∀ᶠ s in 𝓝 t, Relation.EqvGen (CarriesNear V) (A t) (A s) := by
      intro t
      have hc : Continuous fun z : unitInterval × unitInterval × M =>
          (k t z.2.2, F (Icc.convexComb t z.1 z.2.1, z.2.2)) := by
        have := Icc.continuous_convexComb_prod (a := 0) (b := 1)
        fun_prop
      have hV' : ∀ᶠ s in 𝓝 t, ∀ z ∈ (univ : Set (unitInterval × M)),
          (k t z.2, F (Icc.convexComb t s z.1, z.2)) ∈ V := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
          hc.continuousAt.eventually (mem_nhdsSet_iff_forall.1 hV _ ?_)
        simpa using hk t z.2
      filter_upwards [hV'] with s hs
      refine .rel _ _ ⟨⟨fun z => F (Icc.convexComb t s z.1, (k t).symm z.2), by fun_prop⟩,
        fun x => ?_, fun u => ⟨k (Icc.convexComb t s u) * (k t)⁻¹, fun x => hk _ _⟩,
        fun u x => ?_, ?_⟩
      · simp [← hk]
      · simpa using hs (u, (k t).symm x) (mem_univ _)
      · convert (hA t).symm.comp (hA s) (k t).symm.continuous using 2
        simp [← hk]
    have hA01 : Relation.EqvGen (CarriesNear V) (A 0) (A 1) :=
      @PreconnectedSpace.induction₂ _ _ _ (fun s t => Relation.EqvGen (CarriesNear V) (A s) (A t))
        ⟨fun _ _ => .symm _ _⟩ hnear ⟨fun _ _ _ => .trans _ _ _⟩ 0 1
    have hT : Carries (A 1) T id := by
      simpa [← hk1] using (hA 1).symm.comp hST (k 1).symm.continuous
    exact .trans _ _ _ (.rel _ _ (hid _ _ (hk0 ▸ hA 0))) (.trans _ _ _ hA01 (.rel _ _ (hid _ _ hT)))
  · intro h
    refine equivalence.eqvGen_iff.1 (h.mono fun S T => ?_)
    rintro ⟨F, h0, hF, -, h⟩
    choose k hk using hF
    refine of_homeomorph (k 1) (Homeomorph.isotopicThrough_iff.2 ⟨F, h0, fun x => (hk 1 x).symm,
      fun t => ⟨k t, Subgroup.mem_top _, hk t⟩⟩) ?_
    rwa [funext (hk 1)]

/-- Let `D` embed `M` in a space `Y` so that the image lies in the closure of its interior,
and let `p : Y → X` be a local homeomorphism near the image. Then `M` has a structure, for every
group `G`, whose charts are the restrictions of `p ∘ D`. -/
theorem exists_atlas_of_isEmbedding (G : Type*) [Group G] [MulAction G X] [Nonempty M] {Y : Type*}
    [TopologicalSpace Y] {D : M → Y} (hD : IsEmbedding D)
    (hr : range D ⊆ closure (interior (range D))) {p : Y → X}
    (hp : IsLocalHomeomorphOn p (range D)) :
    ∃ S : GXStructure G X M, ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = p (D x) := by
  have hinv : ∀ y ∈ range D, D (Function.invFun D y) = y := fun y hy => Function.invFun_eq hy
  refine ⟨⟨{φ | IsOpen φ.source ∧ φ.target ⊆ closure (interior φ.target) ∧
    ∀ x ∈ φ.source, φ x = p (D x)}, fun φ h => h.1, fun φ h => h.2.1, fun x => ?_,
    fun φ h ψ h' x hx => ⟨1, ?_⟩⟩, fun φ h => h.2.2⟩
  · obtain ⟨e, hx, rfl⟩ := hp (D x) (mem_range_self x)
    refine ⟨{ toFun := fun y => e (D y)
              invFun := fun z => Function.invFun D (e.symm z)
              source := D ⁻¹' e.source
              target := e '' (e.source ∩ range D)
              map_source' := fun y hy => ⟨D y, ⟨hy, mem_range_self y⟩, rfl⟩
              map_target' := ?_
              left_inv' := ?_
              right_inv' := ?_
              continuousOn_toFun := e.continuousOn.comp hD.continuous.continuousOn fun y hy => hy
              continuousOn_invFun := ?_ },
      ⟨e.open_source.preimage hD.continuous, ?_, fun y hy => rfl⟩, hx⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_preimage, e.left_inv hw.1, hinv w hw.2]
      exact hw.1
    · intro y hy
      rw [e.left_inv hy]
      exact Function.leftInverse_invFun hD.injective y
    · rintro _ ⟨w, hw, rfl⟩
      rw [e.left_inv hw.1, hinv w hw.2]
    · rw [hD.isInducing.continuousOn_iff]
      refine (e.symm.continuousOn.mono ?_).congr ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact e.map_source hw.1
      · rintro _ ⟨w, hw, rfl⟩
        rw [Function.comp_apply, e.left_inv hw.1, hinv w hw.2]
    · rintro _ ⟨w, hw, rfl⟩
      have h1 : w ∈ closure (e.source ∩ interior (range D)) :=
        e.open_source.inter_closure ⟨hw.1, hr hw.2⟩
      have h2 : e '' (e.source ∩ interior (range D)) ⊆ interior (e '' (e.source ∩ range D)) :=
        interior_maximal (image_mono (inter_subset_inter_right _ interior_subset))
          (e.isOpen_image_of_subset_source (e.open_source.inter isOpen_interior) inter_subset_left)
      exact closure_mono h2 (mem_closure_image (e.continuousAt hw.1) h1)
  · filter_upwards [h.1.mem_nhds hx.1, h'.1.mem_nhds hx.2] with y hy hy'
    rw [one_smul, h.2.2 y hy, h'.2.2 y hy']

/-- **Invariance.** When the group is trivial, a structure is given by one continuous map to `X`, of
which its charts are the restrictions. Equivalent deformations have homotopic maps. -/
theorem homotopic_of_subsingleton [Subsingleton G] {S₁ S₂ : GXStructure G X M}
    (h : S₁.EquivalentDeformations S₂) (D₁ D₂ : C(M, X))
    (h₁ : ∀ φ ∈ S₁.atlas, ∀ x ∈ φ.source, φ x = D₁ x)
    (h₂ : ∀ φ ∈ S₂.atlas, ∀ x ∈ φ.source, φ x = D₂ x) : D₁.Homotopic D₂ := by
  induction h generalizing D₁ D₂ with
  | rel S T h =>
    obtain ⟨e₁, e₂, ⟨F₁⟩, ⟨F₂⟩, h⟩ := h
    have he : D₁.comp e₁ = D₂.comp e₂ := by
      ext x
      obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source (e₁ x)
      obtain ⟨ψ, hψ, hx'⟩ := T.exists_mem_source (e₂ x)
      obtain ⟨g, hg⟩ := h x φ hφ ψ hψ hx hx'
      have hg' := hg.self_of_nhds
      rw [Subsingleton.elim g 1, one_smul, h₁ φ hφ _ hx, h₂ ψ hψ _ hx'] at hg'
      exact hg'.symm
    have k₁ : D₁.Homotopic (D₁.comp e₁) :=
      (ContinuousMap.Homotopic.refl D₁).comp ⟨F₁.toHomotopy⟩
    have k₂ : D₂.Homotopic (D₂.comp e₂) :=
      (ContinuousMap.Homotopic.refl D₂).comp ⟨F₂.toHomotopy⟩
    exact k₁.trans (he ▸ k₂.symm)
  | refl S =>
    have he : D₁ = D₂ := by
      ext x
      obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
      rw [← h₁ φ hφ x hx, h₂ φ hφ x hx]
    exact he ▸ ContinuousMap.Homotopic.refl D₁
  | symm S T _ ih => exact (ih D₂ D₁ h₂ h₁).symm
  | trans S T U _ _ ih ih' =>
    obtain ⟨D, hD, hT⟩ := GXStructureSanity.exists_continuous_eq_chart T
    have hT' : ∀ φ ∈ T.atlas, ∀ x ∈ φ.source, φ x = (⟨D, hD⟩ : C(M, X)) x :=
      fun φ hφ x hx => ((hT φ hφ).2 x hx).symm
    exact (ih D₁ ⟨D, hD⟩ h₁ hT').trans (ih' ⟨D, hD⟩ D₂ hT' h₂)

/-- **A manifold with boundary.** For every group, the closed annulus `S¹ × [0, 1]` has two
structures modelled on `S¹ × ℝ`, one with the inclusion and one with the reflected inclusion
`(z, t) ↦ (z⁻¹, t)` as chart. When the group is trivial they are not equivalent deformations. -/
theorem not_equivalentDeformations_annulus (G : Type*) [Group G] [MulAction G (Circle × ℝ)] :
    ∃ S₁ S₂ : GXStructure G (Circle × ℝ) (Circle × unitInterval),
      (∀ φ ∈ S₁.atlas, ∀ x ∈ φ.source, φ x = (x.1, (x.2 : ℝ))) ∧
      (∀ φ ∈ S₂.atlas, ∀ x ∈ φ.source, φ x = (x.1⁻¹, (x.2 : ℝ))) ∧
      (Subsingleton G → ¬ S₁.EquivalentDeformations S₂) := by
  have hr : ∀ s : Circle ≃ₜ Circle,
      range (fun x : Circle × unitInterval => (s x.1, (x.2 : ℝ))) = univ ×ˢ Icc (0 : ℝ) 1 := by
    intro s
    ext ⟨z, t⟩
    simp only [mem_range, Prod.mk.injEq, Prod.exists, mem_prod, mem_univ, true_and]
    exact ⟨fun ⟨_, t', _, ht'⟩ => ht' ▸ t'.2,
      fun ht => ⟨s.symm z, ⟨t, ht⟩, s.apply_symm_apply z, rfl⟩⟩
  have hs : ∀ s : Circle ≃ₜ Circle, ∃ S : GXStructure G (Circle × ℝ) (Circle × unitInterval),
      ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = (s x.1, (x.2 : ℝ)) := by
    intro s
    refine exists_atlas_of_isEmbedding G (D := fun x : Circle × unitInterval => (s x.1, (x.2 : ℝ)))
      (s.isEmbedding.prodMap IsEmbedding.subtypeVal) ?_
      (Homeomorph.refl _).isLocalHomeomorph.isLocalHomeomorphOn
    rw [hr, interior_prod_eq, closure_prod_eq, interior_univ, closure_univ, interior_Icc,
      closure_Ioo zero_ne_one]
  obtain ⟨S₁, h₁⟩ := hs (Homeomorph.refl Circle)
  obtain ⟨S₂, h₂⟩ := hs (Homeomorph.inv Circle)
  refine ⟨S₁, S₂, h₁, h₂, fun _ h => ?_⟩
  let D₁ : C(Circle × unitInterval, Circle × ℝ) := ⟨fun x => (x.1, (x.2 : ℝ)), by fun_prop⟩
  let D₂ : C(Circle × unitInterval, Circle × ℝ) := ⟨fun x => (x.1⁻¹, (x.2 : ℝ)), by fun_prop⟩
  let i : C(Circle, Circle × unitInterval) := ⟨fun z => (z, 0), by fun_prop⟩
  have hD : D₁.Homotopic D₂ := homotopic_of_subsingleton h D₁ D₂ h₁ h₂
  have hi := ((ContinuousMap.Homotopic.refl (ContinuousMap.fst : C(Circle × ℝ, Circle))).comp
    (hD.comp (ContinuousMap.Homotopic.refl i)))
  have hdeg := Circle.degree_eq_of_homotopic hi
  have e₁ : (ContinuousMap.fst : C(Circle × ℝ, Circle)).comp (D₁.comp i) =
      ContinuousMap.id Circle := rfl
  have e₂ : (ContinuousMap.fst : C(Circle × ℝ, Circle)).comp (D₂.comp i) =
      ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
    ext z
    simp [D₂, i]
  rw [e₁, e₂, Circle.degree_id, Circle.degree_zpow] at hdeg
  omega

/-- For each `n ≥ 1` there is a structure on the annulus as in `annulus_iff`. -/
theorem exists_atlas_annulus (G : Type*) [Group G] [MulAction G ℂ] {n : ℕ} (hn : n ≠ 0) :
    ∃ S : GXStructure G ℂ (Circle × unitInterval),
      ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = ((1 + (x.2 : ℝ)) * x.1) ^ n := by
  let q : Circle × ℝ → ℂ := fun x => (1 + x.2) * x.1
  have hq : Continuous q := by fun_prop
  have hnorm : ∀ x : Circle × ℝ, 0 ≤ x.2 → ‖q x‖ = 1 + x.2 := fun x hx => by
    simp only [q]
    rw [norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hne : ∀ x : Circle × ℝ, 0 ≤ x.2 → q x ≠ 0 := fun x hx h => by
    have := hnorm x hx
    rw [h, norm_zero] at this
    linarith
  have hD : IsClosedEmbedding fun x : Circle × unitInterval => q (x.1, x.2) := by
    refine Continuous.isClosedEmbedding (by fun_prop) fun x y h => ?_
    have h2 : (x.2 : ℝ) = y.2 := by
      have := (hnorm (x.1, x.2) x.2.2.1).symm.trans
        ((congrArg norm h).trans (hnorm (y.1, y.2) y.2.2.1))
      exact add_left_cancel this
    refine Prod.ext (Circle.ext (mul_left_cancel₀ (left_ne_zero_of_mul (hne (x.1, x.2) x.2.2.1))
      (h.trans ?_))) (Subtype.ext h2)
    simp only [q, h2]
  refine exists_atlas_of_isEmbedding G (p := fun w : ℂ => w ^ n) hD.isEmbedding ?_
    ((isCoveringMapOn_npow n (by exact_mod_cast hn)).isLocalHomeomorphOn.mono ?_)
  · have hint : q '' (univ ×ˢ Ioo 0 1) ⊆
        interior (range fun x : Circle × unitInterval => q (x.1, x.2)) := by
      refine Subset.trans (b := {w : ℂ | 1 < ‖w‖} ∩ {w : ℂ | ‖w‖ < 2}) ?_ (interior_maximal ?_
        ((isOpen_lt continuous_const continuous_norm).inter
          (isOpen_lt continuous_norm continuous_const)))
      · rintro _ ⟨x, ⟨-, h0, h1⟩, rfl⟩
        rw [mem_inter_iff, mem_ofPred, mem_ofPred, hnorm x h0.le]
        exact ⟨by linarith, by linarith⟩
      · rintro w ⟨h1, h2⟩
        refine ⟨(Circle.exp w.arg, ⟨‖w‖ - 1, sub_nonneg.2 (le_of_lt h1), ?_⟩), ?_⟩
        · have : ‖w‖ < 2 := h2
          linarith
        · simp [q, Complex.norm_mul_exp_arg_mul_I]
    rintro _ ⟨x, rfl⟩
    refine closure_mono hint (image_closure_subset_closure_image hq ⟨(x.1, x.2), ?_, rfl⟩)
    rw [closure_prod_eq, closure_univ, closure_Ioo zero_ne_one]
    exact ⟨mem_univ _, x.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact pow_ne_zero n (hne _ x.2.2.1)

open EuclideanAnnulus in
/-- **Immersed annuli.** Let `G` be a group of isometries of the plane, for instance the group of
all isometries. For each `n ≥ 1` the immersion `(z, t) ↦ ((1 + t) z)ⁿ` of the annulus in the plane,
which runs around the origin `n` times, gives the annulus a Euclidean structure with trivial
holonomy. The structures for `m` and `n` are equivalent deformations only when `m = n`. -/
theorem annulus_iff [MulAction G ℂ] [FaithfulSMul G ℂ] [IsIsometricSMul G ℂ] {m n : ℕ} (hm : m ≠ 0)
    {S T : GXStructure G ℂ (Circle × unitInterval)}
    (hS : ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = ((1 + (x.2 : ℝ)) * x.1) ^ m)
    (hT : ∀ φ ∈ T.atlas, ∀ x ∈ φ.source, φ x = ((1 + (x.2 : ℝ)) * x.1) ^ n) :
    S.EquivalentDeformations T ↔ m = n := by
  let A := Circle × unitInterval
  let P : C(ℝ × ℝ, A) := ⟨fun p => (Circle.exp p.1, unitInterval.sigmoid p.2), by fun_prop⟩
  have hP : ∀ p q, dist p q < 1 → P p = P q → p = q := by
    intro p q hpq h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 := by
      have := (le_max_left _ _).trans_lt hpq
      rwa [Real.dist_eq, hk, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at this
    have h2 : |(k : ℝ)| < 1 := by nlinarith [Real.two_le_pi, abs_nonneg (k : ℝ)]
    have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
    exact Prod.ext (by rw [hk, h3]; simp) (unitInterval.sigmoid_injective (congrArg Prod.snd h))
  let Turns (R : GXStructure G ℂ A) (e : C(A, A)) : Prop :=
    ∃ D : ℝ × ℝ → ℂ, R.IsDevelopingMap (fun p => e (P p)) D ∧
      (∀ s u, D (s + 2 * Real.pi, u) = D (s, u)) ∧ HasTurningNumber D m
  have move : ∀ (R : GXStructure G ℂ A) (e e' : C(A, A)),
      e.HomotopicWith e' (fun h => IsClosedEmbedding h) → Turns R e → Turns R e' := by
    rintro R e e' ⟨F⟩ ⟨D, hD, hDp, hDn⟩
    let K : (ℝ × ℝ) × ℝ → A := fun x => F (projIcc 0 1 zero_le_one x.2, P x.1)
    have hK0 : (fun p => K (p, 0)) = fun p => e (P p) := by
      ext1 p
      simp [K]
    have hK1 : (fun p => K (p, 1)) = fun p => e' (P p) := by
      ext1 p
      simp [K]
    have h := exists_isDevelopingMap_of_family (S := R) (K := K) (by fun_prop)
      (fun t p q hpq h => hP p q hpq ((F.prop (projIcc 0 1 zero_le_one t)).injective h))
      (fun s u t => by simp [K, P, Circle.exp_add]) (hK0 ▸ hD) hDp hDn
    rwa [hK1] at h
  have step : ∀ R R' : GXStructure G ℂ A, R.EquivalentDeformations R' →
      (Turns R (ContinuousMap.id A) ↔ Turns R' (ContinuousMap.id A)) := by
    intro R R' h
    induction h with
    | rel R R' h =>
      obtain ⟨e₁, e₂, he₁, he₂, h⟩ := h
      have hD : ∀ D : ℝ × ℝ → ℂ, R.IsDevelopingMap (fun p => e₁ (P p)) D ↔
          R'.IsDevelopingMap (fun p => e₂ (P p)) D := by
        refine fun D => ⟨fun hD p ψ hψ hp => ?_, fun hD p φ hφ hp => ?_⟩
        · obtain ⟨φ, hφ, hp'⟩ := R.exists_mem_source (e₁ (P p))
          obtain ⟨g, hg⟩ := hD p φ hφ hp'
          obtain ⟨g', hg'⟩ := h (P p) φ hφ ψ hψ hp' hp
          refine ⟨g * g'⁻¹, ?_⟩
          filter_upwards [hg, P.continuous.continuousAt.eventually hg'] with q hq hq'
          rw [hq, hq', mul_smul, inv_smul_smul]
        · obtain ⟨ψ, hψ, hp'⟩ := R'.exists_mem_source (e₂ (P p))
          obtain ⟨g, hg⟩ := hD p ψ hψ hp'
          obtain ⟨g', hg'⟩ := h (P p) φ hφ ψ hψ hp hp'
          refine ⟨g * g', ?_⟩
          filter_upwards [hg, P.continuous.continuousAt.eventually hg'] with q hq hq'
          rw [hq, hq', mul_smul]
      constructor
      · intro hR
        obtain ⟨D, hD', hDn⟩ := move R _ e₁ he₁ hR
        exact move R' e₂ _ he₂.symm ⟨D, (hD D).1 hD', hDn⟩
      · intro hR'
        obtain ⟨D, hD', hDn⟩ := move R' _ e₂ he₂ hR'
        exact move R e₁ _ he₁.symm ⟨D, (hD D).2 hD', hDn⟩
    | refl R => exact Iff.rfl
    | symm R R' _ ih => exact ih.symm
    | trans R R' R'' _ _ ih ih' => exact ih.trans ih'
  let D : ℕ → ℝ × ℝ → ℂ := fun k p => ((1 + (unitInterval.sigmoid p.2 : ℝ)) * Circle.exp p.1) ^ k
  have hdev : ∀ (k : ℕ) (R : GXStructure G ℂ A), (∀ φ ∈ R.atlas, ∀ x ∈ φ.source,
      φ x = ((1 + (x.2 : ℝ)) * x.1) ^ k) → R.IsDevelopingMap P (D k) := by
    intro k R hR p φ hφ hp
    refine ⟨1, ?_⟩
    filter_upwards [P.continuous.continuousAt.preimage_mem_nhds
      ((R.isOpen_source φ hφ).mem_nhds hp)] with q hq
    exact ((one_smul G _).trans (hR φ hφ _ hq)).symm
  have hDexp : ∀ (k : ℕ) (s : ℝ), D k (s, 0) =
      (1 + (unitInterval.sigmoid 0 : ℝ)) ^ k * Complex.exp ((k : ℤ) * s * Complex.I) := by
    intro k s
    simp only [D]
    rw [mul_pow, Circle.coe_exp, ← Complex.exp_nat_mul, Int.cast_natCast, mul_assoc]
  have hpos : (1 + (unitInterval.sigmoid 0 : ℝ) : ℂ) ≠ 0 := by
    have := (unitInterval.sigmoid 0).2.1
    exact_mod_cast (by linarith : 1 + (unitInterval.sigmoid 0 : ℝ) ≠ 0)
  constructor
  · intro h
    obtain ⟨D', hD', -, hDn⟩ := (step S T h).1 ⟨D m, hdev m S hS, fun s u => by
      simp only [D, Circle.exp_add, Circle.exp_two_pi, mul_one], hasTurningNumber_of_exp
        (pow_ne_zero m hpos) (by exact_mod_cast hm) (hDexp m)⟩
    obtain ⟨g, hg⟩ := exists_forall_eq_smul P.continuous hP (hdev n T hT) hD'
    obtain rfl : D' = fun p => g • D n p := funext hg
    have := hDn.eq_or_eq_neg (hDexp n)
    omega
  · rintro rfl
    exact of_homeomorph 1 (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _))
      fun x φ hφ ψ hψ hx hx' => ⟨1, by
        filter_upwards [(S.isOpen_source φ hφ).mem_nhds hx,
          (T.isOpen_source ψ hψ).mem_nhds hx'] with y hy hy'
        rw [one_smul, hS φ hφ y hy]
        exact hT ψ hψ y hy'⟩

/-- **Only the boundary differs.** For the group of the translations, the interval `[0, 1]` has
structures in which it is a segment of length `1` and a segment of length `2`. They are equivalent
deformations, although no homeomorphism of the interval carries one to the other. -/
theorem equivalentDeformations_interval :
    ∃ S₁ S₂ : GXStructure (Multiplicative ℝ) ℝ unitInterval,
      (∀ φ ∈ S₁.atlas, ∀ x ∈ φ.source, φ x = x) ∧
      (∀ φ ∈ S₂.atlas, ∀ x ∈ φ.source, φ x = 2 * x) ∧
      S₁.EquivalentDeformations S₂ ∧ ¬ ∃ f : unitInterval ≃ₜ unitInterval, Carries S₁ S₂ f := by
  have hr : ∀ a : ℝ, 0 < a → range (fun x : unitInterval => a * x) = Icc 0 a := by
    intro a ha
    ext t
    refine ⟨?_, fun ht => ⟨⟨t / a, div_nonneg ht.1 ha.le, (div_le_one ha).2 ht.2⟩,
      mul_div_cancel₀ t ha.ne'⟩⟩
    rintro ⟨x, rfl⟩
    exact ⟨mul_nonneg ha.le x.2.1, mul_le_of_le_one_right ha.le x.2.2⟩
  have hs : ∀ a : ℝ, 0 < a → ∃ S : GXStructure (Multiplicative ℝ) ℝ unitInterval,
      ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = a * x := by
    intro a ha
    refine exists_atlas_of_isEmbedding _ (D := fun x : unitInterval => a * x)
      (Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_).isEmbedding ?_
      (Homeomorph.refl _).isLocalHomeomorph.isLocalHomeomorphOn
    · exact Subtype.ext (mul_left_cancel₀ ha.ne' hxy)
    · rw [hr a ha, interior_Icc, closure_Ioo ha.ne]
  obtain ⟨S₁, h₁⟩ := hs 1 one_pos
  obtain ⟨S₂, h₂⟩ := hs 2 two_pos
  refine ⟨S₁, S₂, fun φ hφ x hx => by rw [h₁ φ hφ x hx, one_mul], h₂, ?_, ?_⟩
  · have hmem : ∀ p : unitInterval × unitInterval, (1 - (p.1 : ℝ) / 2) * p.2 ∈ unitInterval := by
      intro p
      have h0 := p.1.2.1
      have h1 := p.1.2.2
      exact ⟨mul_nonneg (by linarith) p.2.2.1, mul_le_one₀ (by linarith) p.2.2.1 p.2.2.2⟩
    let F : C(unitInterval × unitInterval, unitInterval) :=
      ⟨fun p => ⟨(1 - (p.1 : ℝ) / 2) * p.2, hmem p⟩, by fun_prop⟩
    refine Relation.EqvGen.rel _ _ ⟨ContinuousMap.id _, F.comp ((ContinuousMap.const _ 1).prodMk
      (ContinuousMap.id _)), ContinuousMap.HomotopicWith.refl _ IsClosedEmbedding.id,
      ⟨{ toContinuousMap := F, map_zero_left := fun x => ?_, map_one_left := fun x => rfl,
         prop' := fun t => ?_ }⟩, fun x φ hφ ψ hψ hx hx' => ⟨1, ?_⟩⟩
    · exact Subtype.ext (by simp [F])
    · refine Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => Subtype.ext ?_
      have ht := t.2.2
      exact mul_left_cancel₀ (by linarith : 1 - (t : ℝ) / 2 ≠ 0) (congrArg Subtype.val hxy)
    · have hc : Continuous fun y => F (1, y) := by fun_prop
      filter_upwards [(S₁.isOpen_source φ hφ).mem_nhds hx,
        hc.continuousAt.preimage_mem_nhds ((S₂.isOpen_source ψ hψ).mem_nhds hx')] with y hy hy'
      refine (h₂ ψ hψ _ hy').trans (Eq.trans ?_ ((one_smul _ _).trans (h₁ φ hφ y hy)).symm)
      change 2 * ((1 - ((1 : unitInterval) : ℝ) / 2) * (y : ℝ)) = 1 * y
      rw [Icc.coe_one]
      ring
  · rintro ⟨f, hf⟩
    have hk : IsLocallyConstant fun y : unitInterval => 2 * (f y : ℝ) - y := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
      obtain ⟨φ, hφ, hx⟩ := S₁.exists_mem_source x
      obtain ⟨ψ, hψ, hx'⟩ := S₂.exists_mem_source (f x)
      obtain ⟨g, hg⟩ := hf x φ hφ ψ hψ hx hx'
      have key : ∀ y, y ∈ φ.source → f y ∈ ψ.source → ψ (f y) = g • φ y →
          2 * (f y : ℝ) - y = Multiplicative.toAdd g := by
        intro y hy hy' h
        rw [h₁ φ hφ y hy, h₂ ψ hψ _ hy'] at h
        have h' : 2 * (f y : ℝ) = Multiplicative.toAdd g + 1 * y := h
        linarith
      filter_upwards [hg, (S₁.isOpen_source φ hφ).mem_nhds hx,
        f.continuous.continuousAt.preimage_mem_nhds ((S₂.isOpen_source ψ hψ).mem_nhds hx')]
        with y h hy hy'
      rw [key y hy hy' h, key x hx hx' hg.self_of_nhds]
    have h := hk.apply_eq_of_preconnectedSpace (f.symm 0) (f.symm 1)
    simp only [Homeomorph.apply_symm_apply, Icc.coe_zero, Icc.coe_one] at h
    linarith [(f.symm 0).2.1, (f.symm 1).2.2]

/-- Near a point where it is continuous, a real function `u` whose values are multiples of
`2π` is constant. -/
theorem eventually_eq_of_exp_eq_one {Y : Type*} [TopologicalSpace Y] {u : Y → ℝ} {x : Y}
    (hu : ContinuousAt u x) (h : ∀ᶠ y in 𝓝 x, Circle.exp (u y) = 1) : ∀ᶠ y in 𝓝 x, u y = u x := by
  have hx := h.self_of_nhds
  filter_upwards [h, hu.eventually (Metric.ball_mem_nhds (u x) Real.two_pi_pos)] with y hy hy'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hy.trans hx.symm)
  rw [Real.dist_eq, hm, add_sub_cancel_left, abs_mul,
    abs_of_pos Real.two_pi_pos] at hy'
  have hm1 : |(m : ℝ)| < 1 := by
    by_contra hge
    exact absurd hy' (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le (not_lt.1 hge)))
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hm1)
  rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]

/-- **The circle.** For the group of the translations of the line, let the charts of `S` be local
inverses of `t ↦ e^{it/a}`, so that the circle has the circumference `2πa`, and let those of `T` be
local inverses of `t ↦ e^{it/b}`. Then `S` and `T` are equivalent deformations exactly when the
circumferences agree. -/
theorem circle_iff {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (S T : GXStructure (Multiplicative ℝ) ℝ Circle)
    (hS : ∀ φ ∈ S.atlas, ∀ z ∈ φ.source, Circle.exp (φ z / a) = z)
    (hT : ∀ φ ∈ T.atlas, ∀ z ∈ φ.source, Circle.exp (φ z / b) = z) :
    S.EquivalentDeformations T ↔ a = b := by
  constructor
  · intro h
    obtain ⟨f, hf, h⟩ := (iff_exists_homeomorph (E := EuclideanSpace ℝ (Fin 1)) S T).1 h
    obtain ⟨F, hF⟩ := Circle.exists_lift (f : C(Circle, Circle))
    have hd : Circle.degree (f : C(Circle, Circle)) = 1 := by
      obtain ⟨H⟩ := hf
      rw [← Circle.degree_id]
      exact (Circle.degree_eq_of_homotopic ⟨H.toHomotopy⟩).symm
    have hk : IsLocallyConstant fun t : ℝ => b * F t - a * t := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => ?_
      obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source (Circle.exp t)
      obtain ⟨ψ, hψ, hx'⟩ := T.exists_mem_source (f (Circle.exp t))
      obtain ⟨g, hg⟩ := h _ φ hφ ψ hψ hx hx'
      have hφt : ∀ᶠ s in 𝓝 t, Circle.exp s ∈ φ.source :=
        Circle.exp.continuous.continuousAt.preimage_mem_nhds ((S.isOpen_source φ hφ).mem_nhds hx)
      have hψt : ∀ᶠ s in 𝓝 t, f (Circle.exp s) ∈ ψ.source :=
        (f.continuous.comp Circle.exp.continuous).continuousAt.preimage_mem_nhds
          ((T.isOpen_source ψ hψ).mem_nhds hx')
      have h₁ : ∀ᶠ s in 𝓝 t, φ (Circle.exp s) / a - s = φ (Circle.exp t) / a - t := by
        refine eventually_eq_of_exp_eq_one (u := fun s => φ (Circle.exp s) / a - s) ?_ ?_
        · have hc : ContinuousAt (fun s => φ (Circle.exp s)) t :=
            (φ.continuousOn.continuousAt ((S.isOpen_source φ hφ).mem_nhds hx)).comp
              Circle.exp.continuous.continuousAt
          exact (hc.div_const a).sub continuousAt_id
        · filter_upwards [hφt] with s hs
          rw [Circle.exp_sub, hS φ hφ _ hs, div_self']
      have h₂ : ∀ᶠ s in 𝓝 t, ψ (f (Circle.exp s)) / b - F s = ψ (f (Circle.exp t)) / b - F t := by
        refine eventually_eq_of_exp_eq_one (u := fun s => ψ (f (Circle.exp s)) / b - F s) ?_ ?_
        · have hc : ContinuousAt (fun s => ψ (f (Circle.exp s))) t :=
            ContinuousAt.comp (f := fun s => f (Circle.exp s))
              (ψ.continuousOn.continuousAt ((T.isOpen_source ψ hψ).mem_nhds hx'))
              (f.continuous.comp Circle.exp.continuous).continuousAt
          exact (hc.div_const b).sub F.continuous.continuousAt
        · filter_upwards [hψt] with s hs
          rw [Circle.exp_sub, hT ψ hψ _ hs, hF]
          exact div_self' _
      filter_upwards [h₁, h₂, Circle.exp.continuous.continuousAt.eventually hg] with s hs₁ hs₂ hs
      have hs' : ψ (f (Circle.exp s)) = Multiplicative.toAdd g + φ (Circle.exp s) := hs
      have ht' : ψ (f (Circle.exp t)) = Multiplicative.toAdd g + φ (Circle.exp t) := hg.self_of_nhds
      rw [hs', ht'] at hs₂
      field_simp at hs₁ hs₂
      linarith
    have h0 := hk.apply_eq_of_preconnectedSpace 0 (0 + 2 * Real.pi)
    simp only [Circle.lift_add_two_pi F.continuous hF, hd] at h0
    have h1 : a * (2 * Real.pi) = b * (2 * Real.pi) := by
      push_cast at h0
      linarith
    exact mul_right_cancel₀ Real.two_pi_pos.ne' h1
  · rintro rfl
    refine of_homeomorph 1 (Homeomorph.IsotopicThrough.refl (Subgroup.mem_top _))
      fun z φ hφ ψ hψ hz hz' => ⟨Multiplicative.ofAdd (ψ z - φ z), ?_⟩
    have hφz : φ.source ∈ 𝓝 z := (S.isOpen_source φ hφ).mem_nhds hz
    have hψz : ψ.source ∈ 𝓝 z := (T.isOpen_source ψ hψ).mem_nhds hz'
    have hev := eventually_eq_of_exp_eq_one (u := fun w => ψ w / a - φ w / a)
      (((ψ.continuousOn.continuousAt hψz).div_const a).sub
        ((φ.continuousOn.continuousAt hφz).div_const a)) (by
        filter_upwards [hφz, hψz] with w hw hw'
        rw [Circle.exp_sub, hS φ hφ w hw, hT ψ hψ w hw', div_self'])
    filter_upwards [hev] with w hw
    change ψ w = ψ z - φ z + φ w
    field_simp at hw
    linarith

/-- For every number `a ≠ 0` there is a structure on the circle as in `circle_iff`. -/
theorem exists_atlas_circle {a : ℝ} (ha : a ≠ 0) : ∃ S : GXStructure (Multiplicative ℝ) ℝ Circle,
    ∀ φ ∈ S.atlas, ∀ z ∈ φ.source, Circle.exp (φ z / a) = z := by
  have he : (fun t : ℝ => Circle.exp (t / a)) =
      Circle.exp ∘ (Homeomorph.mulRight₀ a⁻¹ (inv_ne_zero ha)) := by
    ext t
    simp [div_eq_mul_inv]
  obtain ⟨S, hS, -⟩ := GXStructureSanity.exists_atlas_of_isLocalHomeomorph
    (G := Multiplicative ℝ) (fun t : ℝ => Circle.exp (t / a))
    (he ▸ isLocalHomeomorph_circleExp.comp (Homeomorph.isLocalHomeomorph _))
    (he ▸ Circle.exp_surjective.comp (Homeomorph.surjective _)) fun x y h => by
      refine ⟨Multiplicative.ofAdd (y - x), sub_add_cancel y x, ?_, fun z => ?_⟩
      · change Continuous fun z : ℝ => y - x + z
        fun_prop
      · change Circle.exp ((y - x + z) / a) = Circle.exp (z / a)
        rw [add_div, sub_div, Circle.exp_add, Circle.exp_sub, h, div_self', one_mul]
  exact ⟨S, hS⟩

/-- When the group is trivial, a homeomorphism of the line that carries the structure with
the chart `h` to the structure with the chart `k` is `k⁻¹ ∘ h`. -/
theorem carries_real_iff [MulAction G ℝ] [Subsingleton G] {h k : ℝ ≃ₜ ℝ} {S T : GXStructure G ℝ ℝ}
    (hS : ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = h x) (hT : ∀ φ ∈ T.atlas, ∀ x ∈ φ.source, φ x = k x)
    {f : ℝ → ℝ} (hf : Continuous f) : Carries S T f ↔ ∀ x, f x = k.symm (h x) := by
  constructor
  · intro hc x
    obtain ⟨φ, hφ, hx⟩ := S.exists_mem_source x
    obtain ⟨ψ, hψ, hx'⟩ := T.exists_mem_source (f x)
    obtain ⟨g, hg⟩ := hc x φ hφ ψ hψ hx hx'
    have hg' := hg.self_of_nhds
    rw [Subsingleton.elim g 1, one_smul, hS φ hφ x hx, hT ψ hψ _ hx'] at hg'
    rw [← hg', k.symm_apply_apply]
  · intro hk x φ hφ ψ hψ hx hx'
    refine ⟨1, ?_⟩
    filter_upwards [(S.isOpen_source φ hφ).mem_nhds hx,
      hf.continuousAt.preimage_mem_nhds ((T.isOpen_source ψ hψ).mem_nhds hx')] with y hy hy'
    rw [one_smul, hS φ hφ y hy, hT ψ hψ _ hy', hk, k.apply_symm_apply]

/-- **The line.** Let the group be trivial, and let `S` and `T` be the structures on the line with
the homeomorphisms `h` and `k` as charts. They are equivalent deformations exactly when `k⁻¹ ∘ h` is
increasing. -/
theorem real_iff_strictMono [MulAction G ℝ] [Subsingleton G] (h k : ℝ ≃ₜ ℝ)
    {S T : GXStructure G ℝ ℝ} (hS : ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = h x)
    (hT : ∀ φ ∈ T.atlas, ∀ x ∈ φ.source, φ x = k x) :
    S.EquivalentDeformations T ↔ StrictMono fun x => k.symm (h x) := by
  constructor
  · intro hST
    obtain ⟨f, hf, hc⟩ := (iff_exists_homeomorph (E := ℝ) S T).1 hST
    have hfk := (carries_real_iff hS hT f.continuous).1 hc
    obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hf
    intro x y hxy
    have hne : ∀ t, F (t, y) - F (t, x) ≠ 0 := fun t ht => by
      obtain ⟨e, -, he⟩ := hF t
      rw [← he, ← he, sub_eq_zero] at ht
      exact hxy.ne' (e.injective ht)
    have hpos : 0 < F (1, y) - F (1, x) := by
      by_contra hle
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge
        (f := fun t => F (t, y) - F (t, x)) (c := 0) (by fun_prop) ⟨1, not_lt.1 hle⟩
        ⟨0, by rw [h0, h0]; exact (sub_pos.2 hxy).le⟩
      exact hne t ht
    rw [h1, h1, hfk, hfk] at hpos
    exact sub_pos.1 hpos
  · intro hm
    have hmem : ∀ t : unitInterval, ∃ e : ℝ ≃ₜ ℝ, ∀ x, e x = (1 - t) * x + t * k.symm (h x) := by
      intro t
      have ht0 := t.2.1
      have ht1 := t.2.2
      have hmono : StrictMono fun x => (1 - (t : ℝ)) * x + t * k.symm (h x) := by
        intro x y hxy
        have h₂ : k.symm (h x) < k.symm (h y) := hm hxy
        rcases ht0.eq_or_lt with h' | h'
        · simpa [← h'] using hxy
        · have h₁ := mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 ht1)
          exact add_lt_add_of_le_of_lt h₁ (mul_lt_mul_of_pos_left h₂ h')
      have hsurj : Function.Surjective fun x => (1 - (t : ℝ)) * x + t * k.symm (h x) := by
        intro y
        have hinv : k.symm (h (h.symm (k y))) = y := by simp
        refine mem_range_of_exists_le_of_exists_ge (by fun_prop)
          ⟨min y (h.symm (k y)), ?_⟩ ⟨max y (h.symm (k y)), ?_⟩
        · have h₁ := mul_le_mul_of_nonneg_left (min_le_left y (h.symm (k y))) (sub_nonneg.2 ht1)
          have h₂ := mul_le_mul_of_nonneg_left (hm.monotone (min_le_right y (h.symm (k y)))) ht0
          simp only [hinv] at h₂
          linarith
        · have h₁ := mul_le_mul_of_nonneg_left (le_max_left y (h.symm (k y))) (sub_nonneg.2 ht1)
          have h₂ := mul_le_mul_of_nonneg_left (hm.monotone (le_max_right y (h.symm (k y)))) ht0
          simp only [hinv] at h₂
          linarith
      exact ⟨(hmono.orderIsoOfSurjective _ hsurj).toHomeomorph, fun x => rfl⟩
    refine of_homeomorph (h.trans k.symm) (Homeomorph.isotopicThrough_iff.2
      ⟨⟨fun p => (1 - (p.1 : ℝ)) * p.2 + p.1 * k.symm (h p.2), by fun_prop⟩, fun x => ?_,
        fun x => ?_, fun t => ?_⟩) ((carries_real_iff hS hT (by fun_prop)).2 fun x => rfl)
    · simp
    · simp
    · obtain ⟨e, he⟩ := hmem t
      exact ⟨e, Subgroup.mem_top _, he⟩

/-- **No bound on the displacement gives the relation.** For the structures on the line with trivial
group, there is no set `V` of pairs such that structures are equivalent deformations exactly when
one is carried to the other by a homeomorphism that takes each point `x` to a point `y` with
`(x, y)` in `V`. -/
theorem not_exists_displacement (G : Type*) [Group G] [MulAction G ℝ] [Subsingleton G] :
    ¬ ∃ V : Set (ℝ × ℝ), ∀ S T : GXStructure G ℝ ℝ, S.EquivalentDeformations T ↔
      ∃ f : ℝ ≃ₜ ℝ, (∀ x, (x, f x) ∈ V) ∧ Carries S T f := by
  rintro ⟨V, hV⟩
  have hs : ∀ h : ℝ ≃ₜ ℝ, ∃ S : GXStructure G ℝ ℝ, ∀ φ ∈ S.atlas, ∀ x ∈ φ.source, φ x = h x :=
    fun h => GXStructureSanity.exists_atlas_eq_of_isLocalHomeomorph h h.isLocalHomeomorph
  obtain ⟨T, hT⟩ := hs (Homeomorph.refl ℝ)
  have huniv : ∀ x y : ℝ, (x, y) ∈ V := by
    intro x y
    obtain ⟨S, hS⟩ := hs (Homeomorph.addRight (y - x))
    obtain ⟨f, hf, hc⟩ := (hV S T).1 ((real_iff_strictMono _ _ hS hT).2 fun a b hab => by simpa)
    have hfx := (carries_real_iff hS hT f.continuous).1 hc x
    have hfy : f x = y := by simpa using hfx
    exact hfy ▸ hf x
  obtain ⟨S, hS⟩ := hs (Homeomorph.neg ℝ)
  have h := (real_iff_strictMono _ _ hS hT).1 ((hV S T).2 ⟨Homeomorph.neg ℝ, fun x => huniv _ _,
    (carries_real_iff hS hT (Homeomorph.neg ℝ).continuous).2 fun x => rfl⟩)
  have h1 : -(1 : ℝ) > -0 := h one_pos
  linarith

/-- **Maps near the identity.** Let `K` be a compact convex set, for instance a closed ball. Let
`e₁` and `e₂` be maps of `K` to itself that are near the identity, in the sense that the
displacements `x ↦ eᵢ x - x` are Lipschitz with a constant less than `1`. If `e₂ ∘ e₁⁻¹` is a
`(G, X)`-map from `S₁` to `S₂`, these structures are equivalent deformations. -/
theorem of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : IsCompact K) (hc : Convex ℝ K) {S₁ S₂ : GXStructure G X K} (e₁ e₂ : C(K, K)) {L : NNReal}
    (hL : L < 1) (h₁ : LipschitzWith L fun x => (e₁ x : E) - x)
    (h₂ : LipschitzWith L fun x => (e₂ x : E) - x)
    (h : ∀ x, ∀ φ ∈ S₁.atlas, ∀ ψ ∈ S₂.atlas, e₁ x ∈ φ.source → e₂ x ∈ ψ.source →
      ∃ g : G, ∀ᶠ y in 𝓝 x, ψ (e₂ y) = g • φ (e₁ y)) : S₁.EquivalentDeformations S₂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have key : ∀ e : C(K, K), LipschitzWith L (fun x => (e x : E) - x) →
      (ContinuousMap.id K).HomotopicWith e (fun h => IsClosedEmbedding h) := by
    intro e he
    have hmem : ∀ p : unitInterval × K, (p.2 : E) + (p.1 : ℝ) • ((e p.2 : E) - p.2) ∈ K :=
      fun p => hc.add_smul_sub_mem p.2.2 (e p.2).2 p.1.2
    refine ⟨{ toFun := fun p => ⟨_, hmem p⟩, continuous_toFun := by fun_prop,
              map_zero_left := fun x => Subtype.ext (by simp),
              map_one_left := fun x => Subtype.ext (by simp), prop' := fun t => ?_ }⟩
    refine Continuous.isClosedEmbedding (by fun_prop) fun x y hxy => ?_
    have hxy' : (x : E) + (t : ℝ) • ((e x : E) - x) = y + (t : ℝ) • ((e y : E) - y) :=
      congrArg Subtype.val hxy
    have hd : (x : E) - y = (t : ℝ) • (((e y : E) - y) - ((e x : E) - x)) := by
      rw [smul_sub, sub_eq_sub_iff_add_eq_add, hxy', add_comm]
    have hn : ‖(x : E) - y‖ ≤ L * ‖(x : E) - y‖ := by
      conv_lhs => rw [hd]
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      have := he.dist_le_mul y x
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm, norm_sub_rev (y : E)] at this
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans this
    have hL' : (L : ℝ) < 1 := hL
    have h0 : ‖(x : E) - y‖ = 0 := by nlinarith [norm_nonneg ((x : E) - y)]
    exact Subtype.ext (sub_eq_zero.1 (norm_eq_zero.1 h0))
  exact Relation.EqvGen.rel _ _ ⟨e₁, e₂, key e₁ h₁, key e₂ h₂, h⟩

end AdditionalLemmas.EquivalentDeformations
