/-
Complete hyperbolic structures: a covering developing map and the orbit space of the holonomy.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Lemmas.Covering.DeckLifts
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence

/-!
# Covering developing maps and orbit spaces

Let `p : E → X` be a covering map from a simply connected space onto a Hausdorff space, and let
`D : E → H³` be a map to hyperbolic 3-space with a homomorphism `hol` from the group of deck
transformations of `p` to the isometry group such that `D (T e) = hol T (D e)`, such as a developing
map of a hyperbolic structure on `X` with its holonomy.

## Main results

* `ComparisonTheorems.CompleteStructure.isCoveringMap_iff_isHomeomorph`: since `H³` is simply connected,
  `D` is a covering map exactly when it is a homeomorphism.
* `ComparisonTheorems.CompleteStructure.exists_completeStructure_of_covering`: a covering map `q` from
  `H³` onto a Hausdorff space `X` whose fibres are the orbits of a group `Γ` of isometries makes
  `X` the orbit space `H³/Γ`, and `Γ` acts freely and properly discontinuously.
* `ComparisonTheorems.CompleteStructure.exists_completeStructure_of_isCoveringMap`: if `D` is a covering
  map, then `X` is the orbit space of `H³` by the image of `hol`, and the projection composed with
  `D` is `p`.
* `ComparisonTheorems.CompleteStructure.isHomeomorph_of_proj_comp_eq`: if `X` is an orbit space `H³/Γ`
  whose projection composed with `D` is `p`, then `D` is a homeomorphism, so a covering map.
* `ComparisonTheorems.CompleteStructure.Γ_eq_range_hol`: then `Γ` is the image of `hol`.
* `ComparisonTheorems.CompleteStructure.exists_atlas_eq_localInverses`: every orbit space `H³/Γ` carries
  the hyperbolic structure whose charts are the local inverses of the projection from `H³`.
* `ComparisonTheorems.CompleteStructure.eventually_eq_localInverse`: the identity of `H³` is a developing
  map of this structure.
-/

open Set Filter Topology
open Hyperbolic

namespace ComparisonTheorems.CompleteStructure

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
  {D : E → UpperHalfSpace}

/-- A map from a simply connected space to hyperbolic 3-space is a covering map exactly when it is
a homeomorphism, because hyperbolic 3-space is simply connected. -/
theorem isCoveringMap_iff_isHomeomorph [SimplyConnectedSpace E] :
    IsCoveringMap D ↔ IsHomeomorph D := by
  refine ⟨fun h => ?_, fun h => (h.homeomorph D).isCoveringMap⟩
  have := h.locallyPathConnectedSpace
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨φ, hφ, -⟩ := h.exists_homeomorph_of_simplyConnected
    (Homeomorph.refl UpperHalfSpace).isCoveringMap e₀ (D e₀) rfl
  have e : D = φ := hφ.symm
  exact e ▸ φ.isHomeomorph

/-- Two isometries of hyperbolic 3-space that preserve the fibres of a covering map and agree at
one point are equal. -/
theorem isometry_eq_of_apply_eq {q : UpperHalfSpace → X} (hq : IsCoveringMap q)
    {g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : ∀ y, q (g y) = q y)
    (hg' : ∀ y, q (g' y) = q y) {y : UpperHalfSpace} (h : g y = g' y) : g = g' :=
  IsometryEquiv.ext fun z => congrFun (hq.eq_of_comp_eq g.continuous g'.continuous
    (funext fun z => (hg z).trans (hg' z).symm) y h) z

/-- A covering map `q` from hyperbolic 3-space onto a Hausdorff space `X` whose fibres are the
orbits of a group `Γ` of isometries presents `X` as the orbit space `H³/Γ`: the group `Γ` acts
freely and properly discontinuously, and `q` is the projection. -/
theorem exists_completeStructure_of_covering [T2Space X] {q : UpperHalfSpace → X}
    (hq : IsCoveringMap q) (hsurj : Function.Surjective q)
    (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (hΓ : ∀ a b, q a = q b ↔ ∃ g ∈ Γ, g b = a) :
    ∃ S : Hyperbolic.CompleteStructure X, S.Γ = Γ ∧ S.proj = q := by
  have hfree : ∀ g ∈ Γ, ∀ y : UpperHalfSpace, g y = y → g = 1 := fun g hg _ h =>
    isometry_eq_of_apply_eq hq (fun _ => (hΓ _ _).2 ⟨g, hg, rfl⟩) (fun _ => rfl) h
  have hsmul : ContinuousConstSMul Γ UpperHalfSpace := ⟨fun g => g.1.continuous⟩
  have hquot : IsQuotientCoveringMap q Γ :=
    (isQuotientCoveringMap_iff_isCoveringMap_and q Γ).2 ⟨hq, hsurj, hsmul,
      isCancelSMul_iff_eq_one_of_smul_eq.2 fun g y h => Subtype.ext (hfree g g.2 y h),
      fun {a b} => (hΓ a b).trans
        ⟨fun ⟨g, hg, h⟩ => ⟨⟨g, hg⟩, h⟩, fun ⟨g, h⟩ => ⟨g, g.2, h⟩⟩⟩
  -- the homeomorphism from the orbit space onto `X`
  let f : MulAction.orbitRel.Quotient Γ UpperHalfSpace ≃ₜ X :=
    (Homeomorph.Quotient.congrRight fun _ _ => hquot.apply_eq_iff_mem_orbit.symm).trans
      (Topology.IsQuotientMap.homeomorph (f := ⟨q, hq.continuous⟩) hquot.toIsQuotientMap)
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace) := f.symm.t2Space
  refine ⟨⟨Γ, hfree, fun c r => ?_, f.symm⟩, rfl, rfl⟩
  refine ((finite_setOf_image_inter_nonempty_of_isCompact hquot.disjoint
    (isCompact_closedBall c r)).image Subtype.val).subset ?_
  rintro g ⟨hg, h⟩
  exact ⟨⟨g, hg⟩, h, rfl⟩

/-- If the equivariant map `D` from the universal covering space of `X` to hyperbolic 3-space is a
covering map, then `X` is the orbit space of `H³` by the holonomy group, the image of `hol`, which
acts freely and properly discontinuously, and the projection from `H³` composed with `D` is the
universal covering `p`. -/
theorem exists_completeStructure_of_isCoveringMap [T2Space X] [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {hol : deckTransformations p →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hhol : ∀ (T : deckTransformations p) (e : E), D ((T : E ≃ₜ E) e) = hol T (D e))
    (hD : IsCoveringMap D) :
    ∃ S : Hyperbolic.CompleteStructure X, S.Γ = hol.range ∧ ∀ e, S.proj (D e) = p e := by
  have := hD.locallyPathConnectedSpace
  obtain ⟨φ, rfl⟩ : ∃ φ : E ≃ₜ UpperHalfSpace, D = φ :=
    ⟨(isCoveringMap_iff_isHomeomorph.1 hD).homeomorph D, rfl⟩
  have hΓ : ∀ a b, (p ∘ φ.symm) a = (p ∘ φ.symm) b ↔ ∃ g ∈ hol.range, g b = a := by
    refine fun a b => ⟨fun h => ?_, ?_⟩
    · obtain ⟨T, hT, -⟩ := hp.existsUnique_deck (e := φ.symm b) (e' := φ.symm a) h.symm
      refine ⟨hol T, ⟨T, rfl⟩, ?_⟩
      have h1 := hhol T (φ.symm b)
      rw [hT, φ.apply_symm_apply, φ.apply_symm_apply] at h1
      exact h1.symm
    · rintro ⟨_, ⟨T, rfl⟩, rfl⟩
      have h1 := hhol T (φ.symm b)
      rw [φ.apply_symm_apply] at h1
      rw [← h1, Function.comp_apply, φ.symm_apply_apply]
      exact congrFun T.2 _
  obtain ⟨S, hS, hproj⟩ := exists_completeStructure_of_covering (hp.comp_homeomorph φ.symm)
    (hsurj.comp φ.symm.surjective) hol.range hΓ
  exact ⟨S, hS, fun e => by rw [hproj, Function.comp_apply, φ.symm_apply_apply]⟩

/-- If `X` is the orbit space `H³/Γ` of a complete hyperbolic structure and the projection from
`H³`, composed with a continuous map `D`, is a covering map `p` with simply connected total space,
then `D` is a homeomorphism. -/
theorem isHomeomorph_of_proj_comp_eq [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    (hD : Continuous D) (S : Hyperbolic.CompleteStructure X) (hS : ∀ e, S.proj (D e) = p e) :
    IsHomeomorph D := by
  have hq := S.proj_isQuotientCoveringMap.isCoveringMap
  have := S.proj_isQuotientCoveringMap.toIsQuotientMap.locallyPathConnectedSpace
  have := hp.locallyPathConnectedSpace
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  obtain ⟨φ, hφ, h₀⟩ := hp.exists_homeomorph_of_simplyConnected hq e₀ (D e₀) (hS e₀).symm
  have e : D = φ := hq.eq_of_comp_eq hD φ.continuous ((funext hS).trans hφ.symm) e₀ h₀.symm
  exact e ▸ φ.isHomeomorph

/-- If `X` is the orbit space `H³/Γ` of a complete hyperbolic structure and the projection from
`H³`, composed with an equivariant continuous map `D`, is a covering map `p` with simply connected
total space, then `Γ` is the holonomy group, the image of `hol`. -/
theorem Γ_eq_range_hol [SimplyConnectedSpace E] (hp : IsCoveringMap p)
    {hol : deckTransformations p →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hhol : ∀ (T : deckTransformations p) (e : E), D ((T : E ≃ₜ E) e) = hol T (D e))
    (hD : Continuous D) (S : Hyperbolic.CompleteStructure X) (hS : ∀ e, S.proj (D e) = p e) :
    S.Γ = hol.range := by
  have hq := S.proj_isQuotientCoveringMap
  have hinv : ∀ g ∈ S.Γ, ∀ y, S.proj (g y) = S.proj y := fun g hg _ => hq.map_smul ⟨g, hg⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : E ≃ₜ UpperHalfSpace, D = φ :=
    ⟨(isHomeomorph_of_proj_comp_eq hp hD S hS).homeomorph D, rfl⟩
  ext g
  constructor
  · intro hg
    refine ⟨⟨φ.trans (g.toHomeomorph.trans φ.symm), funext fun e => ?_⟩,
      IsometryEquiv.ext fun y => ?_⟩
    · change p (φ.symm (g (φ e))) = p e
      rw [← hS, φ.apply_symm_apply, hinv g hg, hS]
    · rw [← φ.apply_symm_apply y, ← hhol]
      exact φ.apply_symm_apply _
  · rintro ⟨T, rfl⟩
    have hT : ∀ y, S.proj (hol T y) = S.proj y := fun y => by
      rw [← φ.apply_symm_apply y, ← hhol, hS, hS]
      exact congrFun T.2 _
    obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
    obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 (hT (φ e₀))
    rw [← isometry_eq_of_apply_eq hq.isCoveringMap (hinv g g.2) hT hg]
    exact g.2

/-- **Completeness by the developing map and by the orbit space.** Let `D` be a continuous map from
the universal covering space of the Hausdorff space `X` to hyperbolic 3-space that is equivariant
for the homomorphism `hol` from the group of deck transformations. Then `D` is a covering map
exactly when `X` is an orbit space `H³/Γ`, for a group `Γ` of isometries acting freely and properly
discontinuously, in such a way that the projection from `H³` composed with `D` is the universal
covering. -/
theorem isCoveringMap_iff_exists_completeStructure [T2Space X] [SimplyConnectedSpace E]
    (hp : IsCoveringMap p) (hsurj : Function.Surjective p)
    {hol : deckTransformations p →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    (hhol : ∀ (T : deckTransformations p) (e : E), D ((T : E ≃ₜ E) e) = hol T (D e))
    (hD : Continuous D) :
    IsCoveringMap D ↔ ∃ S : Hyperbolic.CompleteStructure X, ∀ e, S.proj (D e) = p e := by
  refine ⟨fun h => ?_, fun ⟨S, hS⟩ =>
    isCoveringMap_iff_isHomeomorph.2 (isHomeomorph_of_proj_comp_eq hp hD S hS)⟩
  obtain ⟨S, -, hS⟩ := exists_completeStructure_of_isCoveringMap hp hsurj hhol h
  exact ⟨S, hS⟩

/-- Two maps into hyperbolic 3-space that have the same composite with the projection onto an orbit
space `H³/Γ` near a point differ near this point by an element of `Γ`. -/
theorem exists_eventually_eq_of_proj_eq (S : Hyperbolic.CompleteStructure X) {Y : Type*}
    [TopologicalSpace Y] {f f' : Y → UpperHalfSpace} {y : Y} (hf : ContinuousAt f y)
    (hf' : ContinuousAt f' y) (h : ∀ᶠ z in 𝓝 y, S.proj (f' z) = S.proj (f z)) :
    ∃ g ∈ S.Γ, ∀ᶠ z in 𝓝 y, f' z = g (f z) := by
  have hq := S.proj_isQuotientCoveringMap
  obtain ⟨g, hg⟩ := hq.apply_eq_iff_mem_orbit.1 h.self_of_nhds
  obtain ⟨e, he, hSe⟩ := hq.isCoveringMap.isLocalHomeomorph (f' y)
  have hgf : ContinuousAt (fun z => g.1 (f z)) y := g.1.continuous.continuousAt.comp hf
  refine ⟨g, g.2, ?_⟩
  filter_upwards [h, hf'.eventually (e.open_source.mem_nhds he),
    hgf.eventually (e.open_source.mem_nhds (hg.symm ▸ he))] with z hz h1 h2
  refine e.injOn h1 h2 ?_
  rw [← hSe, hz]
  exact (hq.map_smul g).symm

/-- Every orbit space `H³/Γ`, for a group `Γ` of isometries acting freely and properly
discontinuously, carries the hyperbolic structure whose charts are the local inverses of the
projection from `H³`. -/
theorem exists_atlas_eq_localInverses (S : Hyperbolic.CompleteStructure X) :
    ∃ H : HyperbolicStructure X, H.atlas = {φ | ∀ x ∈ φ.source, S.proj (φ x) = x} := by
  refine ⟨⟨S.t2Space_and_secondCountableTopology.1, S.t2Space_and_secondCountableTopology.2,
    {φ | ∀ x ∈ φ.source, S.proj (φ x) = x}, fun x => ?_, fun φ hφ ψ hψ x hx => ?_⟩, rfl⟩
  · obtain ⟨y, rfl⟩ := S.proj_isQuotientCoveringMap.surjective x
    obtain ⟨e, he, hSe⟩ := S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph y
    refine ⟨e.symm, fun x hx => ?_, ?_⟩
    · rw [hSe]
      exact e.right_inv hx
    · rw [hSe]
      exact e.map_source he
  · have h : ∀ᶠ y in 𝓝 x, S.proj (ψ y) = S.proj (φ y) := by
      filter_upwards [(φ.open_source.inter ψ.open_source).mem_nhds hx] with y hy
      rw [hφ y hy.1, hψ y hy.2]
    obtain ⟨g, -, hg⟩ :=
      exists_eventually_eq_of_proj_eq S (φ.continuousAt hx.1) (ψ.continuousAt hx.2) h
    exact ⟨g, hg⟩

/-- The identity of hyperbolic 3-space is a developing map of the hyperbolic structure of an orbit
space `H³/Γ`: near each point it is a local inverse of the projection, composed with the projection
and followed by an isometry. -/
theorem eventually_eq_localInverse (S : Hyperbolic.CompleteStructure X)
    {φ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : ∀ x ∈ φ.source, S.proj (φ x) = x)
    {y : UpperHalfSpace} (hy : S.proj y ∈ φ.source) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ᶠ z in 𝓝 y, z = g (φ (S.proj z)) := by
  have hc : ContinuousAt S.proj y := S.proj_isQuotientCoveringMap.continuous.continuousAt
  have h : ∀ᶠ z in 𝓝 y, S.proj (id z) = S.proj (φ (S.proj z)) := by
    filter_upwards [hc.eventually (φ.open_source.mem_nhds hy)] with z hz
    exact (hφ _ hz).symm
  obtain ⟨g, -, hg⟩ := exists_eventually_eq_of_proj_eq S
    (ContinuousAt.comp (f := S.proj) (φ.continuousAt hy) hc) continuousAt_id h
  exact ⟨g, hg⟩

end ComparisonTheorems.CompleteStructure
