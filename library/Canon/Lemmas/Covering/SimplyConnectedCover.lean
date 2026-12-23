/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Geometry/Manifold/ChartedSpace.lean
  Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel
-/
/-
Simply connected covering spaces: uniqueness and the fibre.
-/
import Canon.Lemmas.Covering.Existence
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Simply connected covering spaces

General facts about covering maps `p : E → X` whose total space is simply connected.

## Main results

* `Homeomorph.isCoveringMap`: a homeomorphism is a covering map.
* `IsLocalHomeomorph.locallyPathConnectedSpace`: the source of a local homeomorphism onto a
  locally path-connected space is locally path-connected.
* `IsCoveringMap.range_eq_pathComponent`: the image of a covering map with path-connected total
  space is a path component of the base.
* `IsCoveringMap.exists_homeomorph_of_simplyConnected`: two covering maps onto the same space
  from simply connected, locally path-connected spaces are homeomorphic over the base, and the
  homeomorphism can be chosen to match given base points.
* `IsCoveringMap.monodromy_bijective_of_simplyConnected`: for a covering map with simply connected
  total space, the end point of the lift starting at a fixed point `e` is a bijection from the
  fundamental group of the base onto the fibre.
* `IsCoveringMap.exists_deck_mulEquiv_fundamentalGroup`: for a covering map with simply
  connected, locally path-connected total space, the group of covering transformations is
  anti-isomorphic to the fundamental group of the base, a covering transformation `φ` going to
  the class of the image of a path from `e₀` to `φ e₀`.
* `SemilocallySimplyConnected.of_loops`: semilocal simple connectedness may be checked on loops
  based at the point.
* `IsQuotientCoveringMap.simplyConnectedSpace_of_bijective`: a quotient covering map with
  bijective holonomy has simply connected total space.
* `SemilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace`: existence of the
  universal covering space of a path-connected, locally path-connected, semilocally simply
  connected space.
-/

open Set Topology

universe u

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]

/-- The source of a local homeomorphism onto a locally path-connected space is locally
path-connected. -/
theorem IsLocalHomeomorph.locallyPathConnectedSpace {f : E → X} (hf : IsLocalHomeomorph f)
    [LocallyPathConnectedSpace X] : LocallyPathConnectedSpace E := by
  refine ⟨fun x ↦ ⟨fun s ↦ ⟨fun hs ↦ ?_, fun ⟨u, hu⟩ ↦ Filter.mem_of_superset hu.1.1 hu.2⟩⟩⟩
  obtain ⟨e, hxe, -⟩ := hf x
  let t := s ∩ e.source
  have ht : t ∈ 𝓝 x := Filter.inter_mem hs (e.open_source.mem_nhds hxe)
  refine ⟨e.symm '' pathComponentIn (e '' t) (e x), ⟨?_, ?_⟩, (?_ : _ ⊆ t).trans inter_subset_left⟩
  · nth_rewrite 1 [← e.left_inv hxe]
    apply e.symm.image_mem_nhds (by simpa using e.map_source hxe)
    exact pathComponentIn_mem_nhds <| e.image_mem_nhds hxe ht
  · refine (isPathConnected_pathComponentIn <| mem_image_of_mem e (mem_of_mem_nhds ht)).image' ?_
    refine e.continuousOn_symm.mono ?_
    exact pathComponentIn_subset.trans ((image_mono inter_subset_right).trans
      e.image_source_subset)
  · exact (image_mono pathComponentIn_subset).trans
      (PartialEquiv.symm_image_image_of_subset_source _ inter_subset_right).subset

/-- A homeomorphism is a covering map. -/
theorem Homeomorph.isCoveringMap (e : E ≃ₜ X) : IsCoveringMap e := by
  intro x
  have hsub : Subsingleton (e ⁻¹' {x}) :=
    ⟨fun a b => Subtype.ext (e.injective (a.2.trans b.2.symm))⟩
  refine ⟨inferInstance, _root_.Set.univ, trivial, isOpen_univ,
    isOpen_univ.preimage e.continuous, ?_⟩
  refine ⟨⟨⟨fun a => (⟨e a, trivial⟩, ⟨e.symm x, by simp⟩), fun u => ⟨e.symm u.1, by simp⟩,
    fun a => Subtype.ext (by simp), fun u => Prod.ext (Subtype.ext (by simp))
      (Subsingleton.elim _ _)⟩, ?_, ?_⟩, fun a => rfl⟩
  · exact ((e.continuous.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const
  · exact (e.symm.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _

namespace IsCoveringMap

variable {p : E → X} {p' : E' → X}

/-- The total space of a covering map onto a locally path-connected space is locally
path-connected. -/
theorem locallyPathConnectedSpace (hp : IsCoveringMap p) [LocallyPathConnectedSpace X] :
    LocallyPathConnectedSpace E :=
  hp.isLocalHomeomorph.locallyPathConnectedSpace

/-- The image of a covering map with path-connected total space is a path component of the
base: the one containing the image of any given point. -/
theorem range_eq_pathComponent (hp : IsCoveringMap p) [PathConnectedSpace E] (e₀ : E) :
    Set.range p = pathComponent (p e₀) := by
  ext y
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨(PathConnectedSpace.somePath e₀ e).map hp.continuous⟩
  · rintro ⟨γ⟩
    refine ⟨hp.liftPath γ e₀ γ.source 1, ?_⟩
    have h := congrFun (hp.liftPath_lifts γ e₀ γ.source) 1
    exact h.trans γ.target

/-- A covering map from a path-connected space to a path-connected space is onto. -/
theorem surjective_of_pathConnectedSpace (hp : IsCoveringMap p) [PathConnectedSpace E]
    [PathConnectedSpace X] : Function.Surjective p := by
  obtain ⟨e₀⟩ := (inferInstance : Nonempty E)
  rw [← Set.range_eq_univ, hp.range_eq_pathComponent e₀]
  exact Set.eq_univ_of_forall fun y => PathConnectedSpace.joined (p e₀) y

/-- Uniqueness of simply connected covering spaces: two covering maps `p : E → X` and
`p' : E' → X` with simply connected, locally path-connected total spaces are related by a
homeomorphism `φ : E ≃ₜ E'` over `X`, which carries a given point `e₀` to a given point `e₀'`
over the same point of `X`. -/
theorem exists_homeomorph_of_simplyConnected (hp : IsCoveringMap p) (hp' : IsCoveringMap p')
    [SimplyConnectedSpace E] [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E]
    [LocallyPathConnectedSpace E'] (e₀ : E) (e₀' : E') (h : p e₀ = p' e₀') :
    ∃ φ : E ≃ₜ E', p' ∘ φ = p ∧ φ e₀ = e₀' := by
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
    hp'.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₀ e₀' h.symm
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p', hp'.continuous⟩ e₀' e₀ h
  have hF' : ∀ a, p' (F a) = p a := fun a => congrFun hF a
  have hG' : ∀ a, p (G a) = p' a := fun a => congrFun hG a
  have hGF : (fun a => G (F a)) = id := by
    refine hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ e₀ ?_
    · funext a
      simp [hG', hF']
    · simp [hF0, hG0]
  have hFG : (fun a => F (G a)) = id := by
    refine hp'.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ e₀' ?_
    · funext a
      simp [hG', hF']
    · simp [hF0, hG0]
  refine ⟨⟨⟨F, G, fun a => congrFun hGF a, fun a => congrFun hFG a⟩, F.continuous,
    G.continuous⟩, hF, hF0⟩

/-- For a covering map whose total space is simply connected, the map sending a homotopy class
of loops of the base at `x` to the end point of its lift starting at a fixed point `e` of the
fibre is injective. -/
theorem monodromy_injective_of_simplyConnected (hp : IsCoveringMap p) [SimplyConnectedSpace E]
    {x : X} (e : p ⁻¹' {x}) :
    Function.Injective fun γ : Path.Homotopic.Quotient x x => hp.monodromy γ e := by
  intro γ γ' h
  have h' : hp.monodromy γ e = hp.monodromy γ' e := h
  have h1 := hp.map_liftPathQuotient γ e
  have h2 := hp.map_liftPathQuotient γ' e
  have key : ∀ (e₁ e₂ : E) (he : e₁ = e₂) (Γ : Path.Homotopic.Quotient e.1 e₁)
      (Γ' : Path.Homotopic.Quotient e.1 e₂),
      Γ.map ⟨p, hp.continuous⟩ ≍ Γ'.map ⟨p, hp.continuous⟩ := by
    rintro e₁ _ rfl Γ Γ'
    have : Γ = Γ' := by
      induction Γ using Quotient.inductionOn with | _ a =>
      induction Γ' using Quotient.inductionOn with | _ b =>
      exact Quotient.sound (SimplyConnectedSpace.paths_homotopic a b)
    rw [this]
  have h3 := key _ _ (congrArg Subtype.val h') (hp.liftPathQuotient γ e)
    (hp.liftPathQuotient γ' e)
  rw [h1, h2] at h3
  exact eq_of_heq (((Path.Homotopic.Quotient.cast_heq _ _).symm.trans h3).trans
    (Path.Homotopic.Quotient.cast_heq _ _))

/-- For a covering map whose total space is path-connected, every point of the fibre over `x`
is the end point of the lift, starting at a fixed point `e` of the fibre, of some loop at `x`. -/
theorem monodromy_surjective_of_pathConnected (hp : IsCoveringMap p) [PathConnectedSpace E]
    {x : X} (e : p ⁻¹' {x}) :
    Function.Surjective fun γ : Path.Homotopic.Quotient x x => hp.monodromy γ e := by
  intro e'
  let Γ : Path.Homotopic.Quotient e.1 e'.1 := ⟦PathConnectedSpace.somePath e.1 e'.1⟧
  refine ⟨(Γ.map ⟨p, hp.continuous⟩).cast e.2.symm e'.2.symm, ?_⟩
  refine hp.monodromy_eq_of_map_eq Γ ?_
  exact eq_of_heq (((Path.Homotopic.Quotient.cast_heq _ _).trans
    (Path.Homotopic.Quotient.cast_heq _ _)).symm)

/-- For a covering map `p : E → X` with simply connected total space, the fundamental group of
`X` at `x` is in bijection with the fibre of `p` over `x`: a loop class corresponds to the end
point of its lift starting at a fixed point `e` of the fibre. -/
theorem monodromy_bijective_of_simplyConnected (hp : IsCoveringMap p) [SimplyConnectedSpace E]
    {x : X} (e : p ⁻¹' {x}) :
    Function.Bijective fun γ : FundamentalGroup X x => hp.monodromy γ e :=
  ⟨hp.monodromy_injective_of_simplyConnected e, hp.monodromy_surjective_of_pathConnected e⟩

/-- If a loop `ℓ` of the base at `x` is the image of a path `γ` of the total space that starts at
a point `e` of the fibre over `x`, then the lift of `ℓ` starting at `e` ends where `γ` ends. -/
theorem monodromy_mk_eq_of_forall_eq (hp : IsCoveringMap p) {x : X} (e : p ⁻¹' {x}) {e' : E}
    (γ : Path e.1 e') (ℓ : Path x x) (h : ∀ t, ℓ t = p (γ t)) :
    (hp.monodromy ⟦ℓ⟧ e : E) = e' := by
  have he' : p e' = x := by rw [← γ.target, ← h 1, ℓ.target]
  have key : hp.monodromy ⟦ℓ⟧ e = ⟨e', he'⟩ := by
    refine hp.monodromy_eq_of_map_eq (γ := ⟦ℓ⟧) (ex := e) (ey := ⟨e', he'⟩) ⟦γ⟧ ?_
    refine congrArg Path.Homotopic.Quotient.mk ?_
    ext t
    exact (h t).symm
  exact congrArg Subtype.val key

/-- The covering transformations of a covering map `p : E → X` with simply connected, locally
path-connected total space form a group anti-isomorphic to the fundamental group of `X` at
`p e₀`: a covering transformation `φ` goes to the class of the image under `p` of any path from
`e₀` to `φ e₀`.  (The opposite group appears because the product `a * b` of loop classes is
`b` followed by `a`, while `φ * ψ` is `φ ∘ ψ`.) -/
theorem exists_deck_mulEquiv_fundamentalGroup (hp : IsCoveringMap p) [SimplyConnectedSpace E]
    [LocallyPathConnectedSpace E] (e₀ : E) :
    ∃ (D : Subgroup (E ≃ₜ E)) (Φ : D ≃* (FundamentalGroup X (p e₀))ᵐᵒᵖ),
      (∀ φ : E ≃ₜ E, φ ∈ D ↔ p ∘ φ = p) ∧
      ∀ (φ : D) (γ : Path e₀ ((φ : E ≃ₜ E) e₀)) (ℓ : Path (p e₀) (p e₀)),
        (∀ t, ℓ t = p (γ t)) → (Φ φ).unop = FundamentalGroup.fromPath ⟦ℓ⟧ := by
  let D : Subgroup (E ≃ₜ E) :=
    { carrier := {φ | p ∘ φ = p}
      mul_mem' := fun {a b} ha hb => by
        funext x
        exact (congrFun ha (b x)).trans (congrFun hb x)
      one_mem' := rfl
      inv_mem' := fun {a} ha => by
        funext x
        have := congrFun ha (a.symm x)
        simpa using this.symm }
  have hD : ∀ φ : D, ∀ x, p ((φ : E ≃ₜ E) x) = p x := fun φ x => congrFun φ.2 x
  -- evaluation at `e₀` is a bijection from the covering transformations onto the fibre
  have hΨ : Function.Bijective
      (fun φ : D => (⟨(φ : E ≃ₜ E) e₀, hD φ e₀⟩ : p ⁻¹' {p e₀})) := by
    refine ⟨fun φ ψ hφψ => ?_, fun y => ?_⟩
    · refine Subtype.ext (Homeomorph.ext fun a => ?_)
      refine congrFun (hp.eq_of_comp_eq φ.1.continuous ψ.1.continuous ?_ e₀
        (congrArg Subtype.val hφψ)) a
      funext x
      exact (hD φ x).trans (hD ψ x).symm
    · obtain ⟨k, hk, hk₀⟩ := hp.exists_homeomorph_of_simplyConnected hp e₀ y.1 y.2.symm
      exact ⟨⟨k, hk⟩, Subtype.ext hk₀⟩
  have hmon := hp.monodromy_bijective_of_simplyConnected (x := p e₀) ⟨e₀, rfl⟩
  let Φ₀ : D ≃ (FundamentalGroup X (p e₀))ᵐᵒᵖ :=
    (Equiv.ofBijective _ hΨ).trans ((Equiv.ofBijective _ hmon).symm.trans MulOpposite.opEquiv)
  have hchar : ∀ (φ : D) (γ : Path e₀ ((φ : E ≃ₜ E) e₀)) (ℓ : Path (p e₀) (p e₀)),
      (∀ t, ℓ t = p (γ t)) → (Φ₀ φ).unop = FundamentalGroup.fromPath ⟦ℓ⟧ := by
    intro φ γ ℓ h
    have h1 : hp.monodromy (FundamentalGroup.fromPath ⟦ℓ⟧) ⟨e₀, rfl⟩ =
        (⟨(φ : E ≃ₜ E) e₀, hD φ e₀⟩ : p ⁻¹' {p e₀}) :=
      Subtype.ext (hp.monodromy_mk_eq_of_forall_eq ⟨e₀, rfl⟩ γ ℓ h)
    exact (Equiv.symm_apply_eq _).2 h1.symm
  refine ⟨D, ⟨Φ₀, fun φ ψ => ?_⟩, fun φ => Iff.rfl, hchar⟩
  let γφ : Path e₀ ((φ : E ≃ₜ E) e₀) := PathConnectedSpace.somePath _ _
  let γψ : Path e₀ ((ψ : E ≃ₜ E) e₀) := PathConnectedSpace.somePath _ _
  let ℓφ : Path (p e₀) (p e₀) := (γφ.map hp.continuous).cast rfl (hD φ e₀).symm
  let ℓψ : Path (p e₀) (p e₀) := (γψ.map hp.continuous).cast rfl (hD ψ e₀).symm
  have h1 := hchar φ γφ ℓφ fun t => rfl
  have h2 := hchar ψ γψ ℓψ fun t => rfl
  have hpt : ∀ t, (ℓφ.trans ℓψ) t = p ((γφ.trans (γψ.map φ.1.continuous)) t) := by
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rfl
    · exact (hD φ _).symm
  have h3 := hchar (φ * ψ) (γφ.trans (γψ.map φ.1.continuous)) (ℓφ.trans ℓψ) hpt
  refine MulOpposite.unop_injective ?_
  change (Φ₀ (φ * ψ)).unop = (Φ₀ ψ).unop * (Φ₀ φ).unop
  rw [h1, h2, h3]
  rfl

end IsCoveringMap

/-- Semilocal simple connectedness may be checked on loops at the point: in a locally
path-connected space, if every point `x` has a neighbourhood in which every loop based at `x`
is null-homotopic in the whole space, then the space is semilocally simply connected. -/
theorem SemilocallySimplyConnected.of_loops [LocallyPathConnectedSpace X]
    (h : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ γ : Path x x, (∀ t, γ t ∈ U) → γ.Homotopic (Path.refl x)) :
    SemilocallySimplyConnected X := by
  intro x
  obtain ⟨U, hU, hloop⟩ := h x
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  refine ⟨pathComponentIn O x, (hO.pathComponentIn x).mem_nhds (mem_pathComponentIn_self hxO),
    fun a b γ γ' hγ hγ' => ?_⟩
  have hsub : pathComponentIn O x ⊆ U := pathComponentIn_subset.trans hOU
  have ha : JoinedIn O x a := by
    have := hγ 0
    rwa [γ.source] at this
  obtain ⟨α, hα⟩ := ha
  have hαU : ∀ t, α t ∈ U := fun t => hOU (hα t)
  have hαU' : ∀ t, α.symm t ∈ U := fun t => hOU (hα _)
  have hγU : ∀ t, γ t ∈ U := fun t => hsub (hγ t)
  have hγU' : ∀ t, γ'.symm t ∈ U := fun t => hsub (hγ' _)
  refine Path.Homotopic.Quotient.eq.mp ?_
  have hmem : ∀ {u v w : X} (q : Path u v) (q' : Path v w), (∀ t, q t ∈ U) → (∀ t, q' t ∈ U) →
      ∀ t, q.trans q' t ∈ U := by
    intro u v w q q' hq hq' t
    rw [Path.trans_apply]
    split_ifs
    · exact hq _
    · exact hq' _
  have hL := hloop ((α.trans (γ.trans γ'.symm)).trans α.symm)
    (hmem _ _ (hmem _ _ hαU (hmem _ _ hγU hγU')) hαU')
  have hq : ((Path.Homotopic.Quotient.mk α).trans ((Path.Homotopic.Quotient.mk γ).trans
      (Path.Homotopic.Quotient.mk γ').symm)).trans (Path.Homotopic.Quotient.mk α).symm =
      Path.Homotopic.Quotient.refl x := by
    have := Path.Homotopic.Quotient.eq.mpr hL
    simpa [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] using this
  generalize Path.Homotopic.Quotient.mk α = A at hq
  generalize Path.Homotopic.Quotient.mk γ = Γ at hq ⊢
  generalize Path.Homotopic.Quotient.mk γ' = Γ' at hq ⊢
  have hAQ : A.trans (Γ.trans Γ'.symm) = A := by
    have h1 : ((A.trans (Γ.trans Γ'.symm)).trans A.symm).trans A = A.trans (Γ.trans Γ'.symm) := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    rw [← h1, hq, Path.Homotopic.Quotient.refl_trans]
  have hQ : Γ.trans Γ'.symm = Path.Homotopic.Quotient.refl a := by
    have h2 : A.symm.trans (A.trans (Γ.trans Γ'.symm)) = Γ.trans Γ'.symm := by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    rw [← h2, hAQ, Path.Homotopic.Quotient.symm_trans]
  have h3 : (Γ.trans Γ'.symm).trans Γ' = Γ := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [← h3, hQ, Path.Homotopic.Quotient.refl_trans]

namespace IsQuotientCoveringMap

variable {p : E → X} {G : Type*} [Group G] [MulAction G E]

/-- A quotient covering map over a path-connected space whose holonomy homomorphism at a point
`e` is bijective has a simply connected total space: surjectivity makes the total space
path-connected, and injectivity makes its fundamental group trivial. -/
theorem simplyConnectedSpace_of_bijective [PathConnectedSpace X] (hp : IsQuotientCoveringMap p G)
    {x : X} (e : p ⁻¹' {x}) (hb : Function.Bijective (hp.fundamentalGroupToMulOpposite e)) :
    SimplyConnectedSpace E := by
  have cov := hp.isCoveringMap
  have hj : ∀ e' : E, Joined e.1 e' := by
    intro e'
    let δ : Path.Homotopic.Quotient (p e') x := ⟦PathConnectedSpace.somePath (p e') x⟧
    obtain ⟨Δ, -⟩ := Path.Homotopic.Quotient.mk_surjective (cov.liftPathQuotient δ ⟨e', rfl⟩)
    obtain ⟨g, hg⟩ := hp.exists_toPermFiber_eq e (cov.monodromy δ ⟨e', rfl⟩)
    obtain ⟨γ, hγ⟩ := hb.2 (MulOpposite.op g)
    rw [fundamentalGroupToMulOpposite_apply_eq_Iff] at hγ
    obtain ⟨Γ, -⟩ := Path.Homotopic.Quotient.mk_surjective (cov.liftPathQuotient γ e)
    have h1 : (cov.monodromy γ e : E) = (cov.monodromy δ ⟨e', rfl⟩ : E) := by
      rw [← hγ, ← hg]
      rfl
    exact (Joined.trans ⟨Γ⟩ (h1 ▸ Joined.refl _)).trans (Joined.symm ⟨Δ⟩)
  have hpc : PathConnectedSpace E := ⟨⟨e.1⟩, fun a b => (hj a).symm.trans (hj b)⟩
  have hker : (hp.fundamentalGroupToMulOpposite e).ker = ⊥ :=
    (MonoidHom.ker_eq_bot_iff _).2 hb.1
  rw [hp.ker_fundamentalGroupToMulOpposite e, hp.ker_monodromyPerm e] at hker
  have hx : (⟨p, hp.continuous⟩ : C(E, X)) e.1 = x := e.2
  have hker' : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx).range = ⊥ := hker
  have hinj : Function.Injective (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx) := by
    intro a b hab
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply] at hab
    have h2 : Path.Homotopic.Quotient.map a ⟨p, hp.continuous⟩ ≍
        Path.Homotopic.Quotient.map b ⟨p, hp.continuous⟩ :=
      ((Path.Homotopic.Quotient.cast_heq _ _).symm.trans (heq_of_eq hab)).trans
        (Path.Homotopic.Quotient.cast_heq _ _)
    exact cov.injective_path_homotopic_map e.1 e.1 (eq_of_heq h2)
  have hsub : Subsingleton (FundamentalGroup E e.1) := by
    refine ⟨fun a b => hinj ?_⟩
    have ha : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx a ∈
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx).range := ⟨a, rfl⟩
    have hb' : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx b ∈
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ hx).range := ⟨b, rfl⟩
    rw [hker', Subgroup.mem_bot] at ha hb'
    rw [ha, hb']
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨hpc, fun y γ => ?_⟩
  have hy : Subsingleton (FundamentalGroup E y) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y e.1).toEquiv.subsingleton
  exact Quotient.exact (hy.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))

end IsQuotientCoveringMap

/-- Existence of the universal covering space: a path-connected, locally path-connected and
semilocally simply connected space is the base of a surjective covering map with simply
connected total space. -/
theorem SemilocallySimplyConnected.exists_isCoveringMap_simplyConnectedSpace {X : Type u}
    [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (hX : SemilocallySimplyConnected X) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → X),
      IsCoveringMap p ∧ Function.Surjective p ∧ SimplyConnectedSpace E := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨E, tE, act, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq
      (G := (FundamentalGroup X x₀)ᵐᵒᵖ) (MulEquiv.opOp (FundamentalGroup X x₀)).toMonoidHom hX
  refine ⟨E, tE, p, hp.isCoveringMap, hp.surjective, ?_⟩
  refine hp.simplyConnectedSpace_of_bijective e ?_
  rw [he]
  exact (MulEquiv.opOp (FundamentalGroup X x₀)).bijective
