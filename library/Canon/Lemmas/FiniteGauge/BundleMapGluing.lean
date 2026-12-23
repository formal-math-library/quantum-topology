/-
Gluing morphisms of principal bundles over two closed pieces of the base.
-/
import Canon.FiniteGauge.BasedBundle
import Canon.FiniteGauge.CircleCut
import Canon.Lemmas.FiniteGauge.BundleMap
import Canon.Lemmas.FiniteGauge.Sections
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Gluing morphisms of principal bundles over two closed pieces

Let the space `X` be covered by two closed subspaces `X₁` and `X₂`, and let a principal bundle
`P` over `X` restrict to the bundles `P₁` and `P₂` over them: there are maps of bundles from `P₁`
and `P₂` to `P` over the inclusions.  These maps are closed embeddings of the total spaces, and
every point of `P` lies in the image of one of them.  So two maps of bundles from `P₁` and `P₂`
to another bundle `P'` over `X`, over the inclusions again, which agree wherever two points of
`P₁` and `P₂` are one point of `P`, come from one morphism from `P` to `P'`.

For a cut along circles, two points of the pieces which are one point of `P` lie over a circle
of the cut, and the maps agree on them as soon as they agree on the chosen points over the base
point of each circle: a morphism of bundles over a circle is determined by one value.

## Main results

* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.isClosedEmbedding_of_isClosedEmbedding`: a map
  of bundles over a closed embedding of the bases is a closed embedding.
* `FiniteGauge.PrincipalBundleB.ContinuousBundleMap.exists_hom_of_cover`: morphisms of bundles glue
  over two closed pieces of the base.
* `FiniteGauge.BasedBundle.apply_eq_apply_of_isCircleCut`: two pairs of maps of bundles out of
  the pieces of a cut which agree on the chosen points over the circles of the cut agree on all
  points over these circles.
-/

universe v w

namespace FiniteGauge

open CategoryTheory

namespace PrincipalBundleB

namespace ContinuousBundleMap

variable {Γ : Type v} [Group Γ] {X' X : Type} [TopologicalSpace X'] [TopologicalSpace X]
  {P' : PrincipalBundleB Γ X'} {P : PrincipalBundleB Γ X}

/-- A map of bundles over an injective map of the bases is injective. -/
theorem injective_of_injective (φ : ContinuousBundleMap P' P) {f : X' → X}
    (hf : ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) (hinj : Function.Injective f) :
    Function.Injective φ.toFun := by
  intro p q h
  have hpq : P'.proj p = P'.proj q := hinj (by rw [← hf, ← hf, h])
  exact (φ.bijOn_fiber (P'.proj p)).injOn rfl hpq.symm h

/-- A map of bundles over `f` reaches every point of the second bundle over the image of
`f`. -/
theorem exists_apply_eq (φ : ContinuousBundleMap P' P) {f : X' → X}
    (hf : ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) {e : P.TotalSpace} {x : X'}
    (he : P.proj e = f x) : ∃ p, φ.toFun p = e := by
  have hmem : e ∈ P.proj ⁻¹' {φ.base x} := he.trans (congrFun (φ.eq_base f hf) x)
  obtain ⟨p, -, hp⟩ := (φ.bijOn_fiber x).surjOn hmem
  exact ⟨p, hp⟩

/-- The map from the pull-back of a bundle along a closed embedding to the bundle is a closed
embedding of the total spaces. -/
theorem isClosedEmbedding_ofPullback (P : PrincipalBundleB Γ X) (f : C(X', X))
    (hf : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding (ofPullback P f).toFun := by
  have hproj : Continuous P.proj := P.isQuotientCoveringMap.toIsQuotientMap.continuous
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hg : Continuous fun e : P.TotalSpace => (P.proj e, e) := hproj.prodMk continuous_id
    refine Topology.IsInducing.of_comp (ofPullback P f).continuous_toFun hg ?_
    have h1 : (fun e : P.TotalSpace => (P.proj e, e)) ∘ (ofPullback P f).toFun =
        Prod.map f _root_.id ∘ (Subtype.val :
          {q : X' × P.TotalSpace // f q.1 = P.proj q.2} → X' × P.TotalSpace) :=
      funext fun q => Prod.ext q.2.symm rfl
    rw [h1]
    exact (hf.isInducing.prodMap Topology.IsInducing.id).comp Topology.IsInducing.subtypeVal
  · rintro ⟨⟨x, e⟩, hq⟩ ⟨⟨x', e'⟩, hq'⟩ h
    have he : e = e' := h
    subst he
    have hx : x = x' := hf.injective (hq.trans hq'.symm)
    subst hx
    rfl
  · have hr : Set.range (ofPullback P f).toFun = P.proj ⁻¹' Set.range f := by
      ext e
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨q.1.1, q.2⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨(x, e), hx⟩, rfl⟩
    rw [hr]
    exact hf.isClosed_range.preimage hproj

/-- A map of bundles over a closed embedding of the bases is a closed embedding of the total
spaces. -/
theorem isClosedEmbedding_of_isClosedEmbedding (φ : ContinuousBundleMap P' P) (f : C(X', X))
    (hf : ∀ p, P.proj (φ.toFun p) = f (P'.proj p)) (hemb : Topology.IsClosedEmbedding f) :
    Topology.IsClosedEmbedding φ.toFun := by
  have hhom : IsHomeomorph (φ.toPullback f hf).toFun :=
    P'.isQuotientCoveringMap.isHomeomorph_of_equivariant (P.pullback f).isQuotientCoveringMap
      (φ.toPullback f hf).continuous_toFun (φ.toPullback f hf).map_smul'
      (φ.toPullback f hf).proj_toFun
  exact (isClosedEmbedding_ofPullback P f hemb).comp hhom.homeomorph.isClosedEmbedding

end ContinuousBundleMap

section Cover

variable {Γ : Type v} [Group Γ] {X₁ X₂ X : Type} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace X] {P₁ : PrincipalBundleB Γ X₁} {P₂ : PrincipalBundleB Γ X₂}
  {P P' : PrincipalBundleB Γ X}

/-- Morphisms of bundles glue over two closed pieces of the base.  Let the closed embeddings
`i₁` and `i₂` cover `X`, and let `Φ₁` and `Φ₂` be maps of bundles to `P` over them.  Two maps of
bundles `Φ₁'` and `Φ₂'` to `P'` over `i₁` and `i₂` which agree wherever `Φ₁` and `Φ₂` do are the
composites of `Φ₁` and `Φ₂` with one morphism from `P` to `P'`. -/
theorem ContinuousBundleMap.exists_hom_of_cover (i₁ : C(X₁, X)) (i₂ : C(X₂, X))
    (hi₁ : Topology.IsClosedEmbedding i₁) (hi₂ : Topology.IsClosedEmbedding i₂)
    (hcover : Set.range i₁ ∪ Set.range i₂ = Set.univ) (Φ₁ : ContinuousBundleMap P₁ P)
    (Φ₂ : ContinuousBundleMap P₂ P) (Φ₁' : ContinuousBundleMap P₁ P')
    (Φ₂' : ContinuousBundleMap P₂ P')
    (h₁ : ∀ e, P.proj (Φ₁.toFun e) = i₁ (P₁.proj e))
    (h₂ : ∀ e, P.proj (Φ₂.toFun e) = i₂ (P₂.proj e))
    (h₁' : ∀ e, P'.proj (Φ₁'.toFun e) = i₁ (P₁.proj e))
    (h₂' : ∀ e, P'.proj (Φ₂'.toFun e) = i₂ (P₂.proj e))
    (hcompat : ∀ e₁ e₂, Φ₁.toFun e₁ = Φ₂.toFun e₂ → Φ₁'.toFun e₁ = Φ₂'.toFun e₂) :
    ∃ ψ : P ⟶ P', (∀ e, ψ.toFun (Φ₁.toFun e) = Φ₁'.toFun e) ∧
      ∀ e, ψ.toFun (Φ₂.toFun e) = Φ₂'.toFun e := by
  classical
  have inj₁ := Φ₁.injective_of_injective h₁ hi₁.injective
  have inj₂ := Φ₂.injective_of_injective h₂ hi₂.injective
  have hsurj : ∀ e : P.TotalSpace, (∃ e₁, Φ₁.toFun e₁ = e) ∨ ∃ e₂, Φ₂.toFun e₂ = e := by
    intro e
    rcases (Set.eq_univ_iff_forall.mp hcover) (P.proj e) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact Or.inl (Φ₁.exists_apply_eq h₁ hx.symm)
    · exact Or.inr (Φ₂.exists_apply_eq h₂ hx.symm)
  let F : P.TotalSpace → P'.TotalSpace := fun e =>
    if h : ∃ e₁, Φ₁.toFun e₁ = e then Φ₁'.toFun h.choose
    else Φ₂'.toFun ((hsurj e).resolve_left h).choose
  have hF₁ : ∀ e₁, F (Φ₁.toFun e₁) = Φ₁'.toFun e₁ := by
    intro e₁
    have h : ∃ e, Φ₁.toFun e = Φ₁.toFun e₁ := ⟨e₁, rfl⟩
    simp only [F, dif_pos h]
    rw [inj₁ h.choose_spec]
  have hF₂ : ∀ e₂, F (Φ₂.toFun e₂) = Φ₂'.toFun e₂ := by
    intro e₂
    by_cases h : ∃ e, Φ₁.toFun e = Φ₂.toFun e₂
    · simp only [F, dif_pos h]
      exact hcompat _ _ h.choose_spec
    · simp only [F, dif_neg h]
      rw [inj₂ ((hsurj (Φ₂.toFun e₂)).resolve_left h).choose_spec]
  have hcont : Continuous F := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hset : F ⁻¹' C = Φ₁.toFun '' (Φ₁'.toFun ⁻¹' C) ∪ Φ₂.toFun '' (Φ₂'.toFun ⁻¹' C) := by
      ext e
      constructor
      · intro he
        rcases hsurj e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
        · exact Or.inl ⟨e₁, by rwa [Set.mem_preimage, ← hF₁], rfl⟩
        · exact Or.inr ⟨e₂, by rwa [Set.mem_preimage, ← hF₂], rfl⟩
      · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩)
        · rw [Set.mem_preimage, hF₁]
          exact he₁
        · rw [Set.mem_preimage, hF₂]
          exact he₂
    rw [hset]
    exact ((Φ₁.isClosedEmbedding_of_isClosedEmbedding i₁ h₁ hi₁).isClosedMap _
        (hC.preimage Φ₁'.continuous_toFun)).union
      ((Φ₂.isClosedEmbedding_of_isClosedEmbedding i₂ h₂ hi₂).isClosedMap _
        (hC.preimage Φ₂'.continuous_toFun))
  refine ⟨⟨F, hcont, fun g e => ?_, fun e => ?_⟩, hF₁, hF₂⟩
  · rcases hsurj e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · rw [← Φ₁.map_smul', hF₁, hF₁, Φ₁'.map_smul']
    · rw [← Φ₂.map_smul', hF₂, hF₂, Φ₂'.map_smul']
  · rcases hsurj e with ⟨e₁, rfl⟩ | ⟨e₂, rfl⟩
    · rw [hF₁, h₁', h₁]
    · rw [hF₂, h₂', h₂]

end Cover

end PrincipalBundleB

open PrincipalBundleB

section Cut

variable {Γ : Type v} [Group Γ] {Y₁ Y₂ Y : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
  [TopologicalSpace Y] {ι₁ ι₂ ι S : Type w} {φ₁ : ι₁ → C(Circle, Y₁)} {ε₁ : ι₁ → ℤˣ}
  {φ₂ : ι₂ → C(Circle, Y₂)} {ε₂ : ι₂ → ℤˣ} {φ : ι → C(Circle, Y)} {ε : ι → ℤˣ}
  {inl : C(Y₁, Y)} {inr : C(Y₂, Y)} {left : S → ι₁} {right : S → ι₂} {index : ι → ι₁ ⊕ ι₂}

/-- Let `Φ₁`, `Φ₂` be maps of bundles from two based bundles over the pieces of a cut to a
bundle `P` over the whole space, over the inclusions, and `Φ₁'`, `Φ₂'` such maps to a bundle
`P'`; let each pair take the chosen points over the base points of the two copies of each circle
of the cut to one point.  Then two points which `Φ₁` and `Φ₂` take to one point of `P` are taken
by `Φ₁'` and `Φ₂'` to one point of `P'`: the identification of the two bundles along the circles
is determined by the chosen points. -/
theorem BasedBundle.apply_eq_apply_of_isCircleCut
    (hcut : IsCircleCut φ₁ ε₁ φ₂ ε₂ φ ε inl inr left right index)
    {Q₁ : BasedBundle Γ fun i => φ₁ i 1} {Q₂ : BasedBundle Γ fun i => φ₂ i 1}
    {P P' : PrincipalBundleB Γ Y} (Φ₁ : ContinuousBundleMap Q₁.bundle P)
    (Φ₂ : ContinuousBundleMap Q₂.bundle P)
    (Φ₁' : ContinuousBundleMap Q₁.bundle P') (Φ₂' : ContinuousBundleMap Q₂.bundle P')
    (h₁ : ∀ e, P.proj (Φ₁.toFun e) = inl (Q₁.bundle.proj e))
    (h₂ : ∀ e, P.proj (Φ₂.toFun e) = inr (Q₂.bundle.proj e))
    (h₁' : ∀ e, P'.proj (Φ₁'.toFun e) = inl (Q₁.bundle.proj e))
    (h₂' : ∀ e, P'.proj (Φ₂'.toFun e) = inr (Q₂.bundle.proj e))
    (hS : ∀ s, Φ₁.toFun (Q₁.point (left s)) = Φ₂.toFun (Q₂.point (right s)))
    (hS' : ∀ s, Φ₁'.toFun (Q₁.point (left s)) = Φ₂'.toFun (Q₂.point (right s)))
    {e₁ : Q₁.bundle.TotalSpace} {e₂ : Q₂.bundle.TotalSpace}
    (h : Φ₁.toFun e₁ = Φ₂.toFun e₂) : Φ₁'.toFun e₁ = Φ₂'.toFun e₂ := by
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : PathConnectedSpace Circle := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hp : inl (Q₁.bundle.proj e₁) = inr (Q₂.bundle.proj e₂) := by rw [← h₁, ← h₂, h]
  obtain ⟨s, z, hz₁, hz₂⟩ := (hcut.2.2.2.1 _ _).mp hp
  have hc : ∀ w, inr (φ₂ (right s) w) = inl (φ₁ (left s) w) := fun w =>
    ((hcut.2.2.2.1 _ _).mpr ⟨s, w, rfl, rfl⟩).symm
  let g₁ : Q₁.bundle.pullback (φ₁ (left s)) ⟶ P.pullback (inl.comp (φ₁ (left s))) :=
    ((ContinuousBundleMap.ofPullback Q₁.bundle (φ₁ (left s))).comp Φ₁).toPullback _ fun q =>
      (h₁ _).trans (congrArg inl q.2.symm)
  let g₂ : Q₂.bundle.pullback (φ₂ (right s)) ⟶ P.pullback (inl.comp (φ₁ (left s))) :=
    ((ContinuousBundleMap.ofPullback Q₂.bundle (φ₂ (right s))).comp Φ₂).toPullback _
      fun q => (h₂ _).trans ((congrArg inr q.2.symm).trans (hc _))
  let g₁' : Q₁.bundle.pullback (φ₁ (left s)) ⟶ P'.pullback (inl.comp (φ₁ (left s))) :=
    ((ContinuousBundleMap.ofPullback Q₁.bundle (φ₁ (left s))).comp Φ₁').toPullback _
      fun q => (h₁' _).trans (congrArg inl q.2.symm)
  let g₂' : Q₂.bundle.pullback (φ₂ (right s)) ⟶ P'.pullback (inl.comp (φ₁ (left s))) :=
    ((ContinuousBundleMap.ofPullback Q₂.bundle (φ₂ (right s))).comp Φ₂').toPullback _
      fun q => (h₂' _).trans ((congrArg inr q.2.symm).trans (hc _))
  have hg₂ : IsIso g₂ := isIso_hom g₂
  have hg₂' : IsIso g₂' := isIso_hom g₂'
  have key : ∀ (a : (Q₁.bundle.pullback (φ₁ (left s))).TotalSpace)
      (b : (Q₂.bundle.pullback (φ₂ (right s))).TotalSpace),
      g₁.toFun a = g₂.toFun b → (g₁ ≫ inv g₂).toFun a = b := fun a b hab =>
    (congrArg (inv g₂).toFun hab).trans
      (congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.hom_inv_id g₂)) b)
  have key' : ∀ (a : (Q₁.bundle.pullback (φ₁ (left s))).TotalSpace)
      (b : (Q₂.bundle.pullback (φ₂ (right s))).TotalSpace),
      g₁'.toFun a = g₂'.toFun b → (g₁' ≫ inv g₂').toFun a = b := fun a b hab =>
    (congrArg (inv g₂').toFun hab).trans
      (congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.hom_inv_id g₂')) b)
  let p₁ : (Q₁.bundle.pullback (φ₁ (left s))).TotalSpace :=
    ⟨(1, Q₁.point (left s)), (Q₁.proj_point _).symm⟩
  let p₂ : (Q₂.bundle.pullback (φ₂ (right s))).TotalSpace :=
    ⟨(1, Q₂.point (right s)), (Q₂.proj_point _).symm⟩
  have hk : g₁ ≫ inv g₂ = g₁' ≫ inv g₂' :=
    hom_ext_of_apply_eq _ _ p₁
      ((key p₁ p₂ (Subtype.ext (Prod.ext rfl (hS s)))).trans
        (key' p₁ p₂ (Subtype.ext (Prod.ext rfl (hS' s)))).symm)
  let q₁ : (Q₁.bundle.pullback (φ₁ (left s))).TotalSpace := ⟨(z, e₁), hz₁⟩
  let q₂ : (Q₂.bundle.pullback (φ₂ (right s))).TotalSpace := ⟨(z, e₂), hz₂⟩
  have hb : (g₁' ≫ inv g₂').toFun q₁ = q₂ := by
    rw [← hk]
    exact key q₁ q₂ (Subtype.ext (Prod.ext rfl h))
  have hc' : g₁'.toFun q₁ = g₂'.toFun q₂ :=
    (congrFun (congrArg PrincipalBundleB.Hom.toFun (IsIso.inv_hom_id g₂'))
      (g₁'.toFun q₁)).symm.trans (congrArg g₂'.toFun hb)
  exact congrArg
    (fun q : (P'.pullback (inl.comp (φ₁ (left s)))).TotalSpace => q.1.2) hc'

end Cut

end FiniteGauge
