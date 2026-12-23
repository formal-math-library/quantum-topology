/-
The transport of states along a diffeomorphism, and the amplitude of its mapping cylinder.
-/
import Canon.Bordism.Cylinder
import Canon.Lemmas.FiniteGauge.AmplitudeEquiv

/-!
# Diffeomorphisms act on the states

An orientation-preserving diffeomorphism `f` from a closed oriented surface `S` to `S'` carries
the flat bundles and the fundamental cycles of `S'` back to `S`, and so the states of `S` to
states of `S'`.  This linear isomorphism is the amplitude of the bordism attached to `f`, the
cylinder over `S` whose outgoing end is parametrised by `S'` through `f`.

## Main definitions and results

* `FiniteGauge.StateSpace₃.map α hα f hf`: the transport of states along `f`.
* `FiniteGauge.isAmplitude_ofDiffeo`: it is the amplitude of the bordism attached to `f`.
-/

open AlgebraicTopology BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FiniteGauge

variable {G : Type*} [Group G] {α : G → G → G → Circle} {hα : groupCohomology.IsMulCocycle₃B α}
  {S S' : ClosedOrientedManifold 2}

section Transport

variable {u : C(S.carrier, S'.carrier)} {v : C(S'.carrier, S.carrier)}

/-- The functions `(τ', y') ↦ φ (u^* τ') (v_* y')`, for a state `φ` of `S` and two maps `u` from
`S` to `S'` and `v` from `S'` to `S` with `u ∘ v` the identity which carry fundamental cycles to
fundamental cycles, are states of `S'`. -/
theorem StateSpace₃.comap_push_mem (huv : u.comp v = ContinuousMap.id S'.carrier)
    (hu : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush 2 u y))
    (hv : ∀ y', Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle S.orientation (singularChainPush 2 v y'))
    (φ : StateSpace₃ α hα S) :
    (fun (τ' : PathTransport S'.carrier G) (y' : singularChain S'.carrier 2) =>
      φ (τ'.comap u) (singularChainPush 2 v y')) ∈ stateSubmodule₃ α S' := by
  have huv' : ∀ (n : ℕ) (c : singularChain S'.carrier n),
      singularChainPush n u (singularChainPush n v c) = c := fun n c => by
    rw [← singularChainPush_comp, huv, singularChainPush_id]
  refine ⟨fun τ' y' hy' => φ.2.1 _ _ fun h => hy' ?_, fun τ' h y' hy' => ?_,
    fun τ' y' a' hy' => ?_⟩
  · have h' := hu _ h
    rwa [huv'] at h'
  · have e : (τ'.comap u).prism₃ α (h ∘ u) = (τ'.prism₃ α h) ∘ singularSimplexMap 2 u := rfl
    change φ ((τ'.comap u).gauge (h ∘ u)) (singularChainPush 2 v y') = _
    rw [φ.2.2.1 _ _ _ (hv y' hy'), e, ← chainPhase_singularChainPush, huv']
  · have e : (τ'.comap u).cochain₃ α = (τ'.cochain₃ α) ∘ singularSimplexMap 3 u := rfl
    have e' : singularChainPush 2 v (singularChainBoundary S'.carrier 3 a') =
        singularChainBoundary S.carrier 3 (singularChainPush 3 v a') :=
      (singularChainBoundary_singularChainPush 3 v a').symm
    change φ (τ'.comap u) (singularChainPush 2 v (y' + singularChainBoundary S'.carrier 3 a')) = _
    rw [map_add, e', φ.2.2.2 _ _ _ (hv y' hy'), e, ← chainPhase_singularChainPush, huv']

/-- Two maps `u` from `S` to `S'` and `v` from `S'` to `S`, inverse to each other, which carry
fundamental cycles to fundamental cycles give a linear isomorphism between the state spaces:
the state `φ` of `S` goes to `(τ', y') ↦ φ (u^* τ') (v_* y')`. -/
def StateSpace₃.comapPush (huv : u.comp v = ContinuousMap.id S'.carrier)
    (hvu : v.comp u = ContinuousMap.id S.carrier)
    (hu : ∀ y, Manifold.IsFundamentalCycle S.orientation y →
      Manifold.IsFundamentalCycle S'.orientation (singularChainPush 2 u y))
    (hv : ∀ y', Manifold.IsFundamentalCycle S'.orientation y' →
      Manifold.IsFundamentalCycle S.orientation (singularChainPush 2 v y')) :
    StateSpace₃ α hα S ≃ₗ[ℂ] StateSpace₃ α hα S' where
  toFun φ := ⟨_, StateSpace₃.comap_push_mem huv hu hv φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ⟨_, StateSpace₃.comap_push_mem hvu hv hu ψ⟩
  left_inv φ := Subtype.ext (funext fun τ => funext fun y => by
    change φ ((τ.comap v).comap u) (singularChainPush 2 v (singularChainPush 2 u y)) = φ τ y
    rw [PathTransport.comap_comap, hvu, PathTransport.comap_id, ← singularChainPush_comp, hvu,
      singularChainPush_id])
  right_inv ψ := Subtype.ext (funext fun τ' => funext fun y' => by
    change ψ ((τ'.comap u).comap v) (singularChainPush 2 u (singularChainPush 2 v y')) = ψ τ' y'
    rw [PathTransport.comap_comap, huv, PathTransport.comap_id, ← singularChainPush_comp, huv,
      singularChainPush_id])

end Transport

/-- A diffeomorphism followed by its inverse is the identity, as continuous maps. -/
theorem diffeomorph_comp_symm (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) :
    (⟨f, f.continuous⟩ : C(S.carrier, S'.carrier)).comp ⟨f.symm, f.symm.continuous⟩ =
      ContinuousMap.id S'.carrier :=
  ContinuousMap.ext f.apply_symm_apply

/-- The inverse of a diffeomorphism followed by the diffeomorphism is the identity, as
continuous maps. -/
theorem diffeomorph_symm_comp (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) :
    (⟨f.symm, f.symm.continuous⟩ : C(S'.carrier, S.carrier)).comp ⟨f, f.continuous⟩ =
      ContinuousMap.id S.carrier :=
  ContinuousMap.ext f.symm_apply_apply

/-- **Transport of states along a diffeomorphism.**  For an orientation-preserving
diffeomorphism `f` from `S` to `S'` there is a linear isomorphism from the states of `S` to the
states of `S'` which sends a state `φ` to the state whose value at a path transport `τ'` and a
chain `y'` of `S'` is the value of `φ` at the pull-back of `τ'` along `f` and the image of
`y'` under the inverse of `f`. -/
theorem StateSpace₃.exists_map (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    ∃ e : StateSpace₃ α hα S ≃ₗ[ℂ] StateSpace₃ α hα S',
      ∀ (φ : StateSpace₃ α hα S) (τ' : PathTransport S'.carrier G)
        (y' : singularChain S'.carrier 2),
        e φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
          (singularChainPush 2 ⟨f.symm, f.symm.continuous⟩ y') :=
  ⟨StateSpace₃.comapPush (diffeomorph_comp_symm f) (diffeomorph_symm_comp f)
      (fun _ hy => hy.push_diffeomorph f hf)
      (fun _ hy' => hy'.push_diffeomorph f.symm (preserves_symm f hf)),
    fun _ _ _ => rfl⟩

/-- The transport of the states of a surface along an orientation-preserving diffeomorphism
`f : S ≃ S'`: the state `φ` goes to the state `(τ', y') ↦ φ (f^* τ') (f⁻¹_* y')`. -/
def StateSpace₃.map (α : G → G → G → Circle) (hα : groupCohomology.IsMulCocycle₃B α)
    (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier) (hf : S.orientation.Preserves S'.orientation f) :
    StateSpace₃ α hα S ≃ₗ[ℂ] StateSpace₃ α hα S' :=
  (StateSpace₃.exists_map f hf).choose

/-- The value of a transported state. -/
theorem StateSpace₃.map_apply (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) (φ : StateSpace₃ α hα S)
    (τ' : PathTransport S'.carrier G) (y' : singularChain S'.carrier 2) :
    StateSpace₃.map α hα f hf φ τ' y' = φ (τ'.comap ⟨f, f.continuous⟩)
      (singularChainPush 2 ⟨f.symm, f.symm.continuous⟩ y') :=
  (StateSpace₃.exists_map f hf).choose_spec φ τ' y'

/-- **The path integral over the cylinder whose outgoing end is read through a
diffeomorphism.**  Let `φ` be a state of `S`, `f` a diffeomorphism from `S` to `S'` which
preserves the orientations and `τ'` a path transport on `S'`.  For a singular `3`-chain `w` of
the cylinder over `S` and fundamental cycles `y` of `S` and `y'` of `S'` with `∂w = y' - y`,
the cycle `y'` carried to the outgoing end through the inverse of `f`, the integral of the
action times the value of `φ` at the restriction to the incoming end, over the flat bundles on
the cylinder whose restriction to the outgoing end, read through `f`, is `τ'`, is the value of
`φ` at the pull-back of `τ'` along `f` and the image of `y'` under the inverse of `f`. -/
theorem bundleIntegral_cylinder_diffeo (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) (φ : StateSpace₃ α hα S)
    (τ' : PathTransport S'.carrier G) (w : singularChain (cylinder S).carrier 3)
    (y : singularChain S.carrier 2) (y' : singularChain S'.carrier 2)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S'.orientation y')
    (hw : singularChainBoundary (cylinder S).carrier 3 w =
      singularChainPush 2 ((cylinder S).outEnd.comp ⟨f.symm, f.symm.continuous⟩) y' -
        singularChainPush 2 (cylinder S).inEnd y) :
    bundleIntegral (Set.range ((cylinder S).outEnd.comp ⟨f.symm, f.symm.continuous⟩))
        {ρ | ρ.comap ((cylinder S).outEnd.comp ⟨f.symm, f.symm.continuous⟩) = τ'} (fun ρ =>
          (chainPhase (ρ.cochain₃ α) w : ℂ) * φ (ρ.comap (cylinder S).inEnd) y) =
      φ (τ'.comap ⟨f, f.continuous⟩) (singularChainPush 2 ⟨f.symm, f.symm.continuous⟩ y') := by
  have hrange : Set.range ((cylinder S).outEnd.comp ⟨f.symm, f.symm.continuous⟩) =
      Set.range (cylinder S).outEnd := by
    rw [ContinuousMap.coe_comp]
    exact f.symm.surjective.range_comp _
  have hset : {ρ : PathTransport (cylinder S).carrier G |
        ρ.comap ((cylinder S).outEnd.comp ⟨f.symm, f.symm.continuous⟩) = τ'} =
      {ρ | ρ.comap (cylinder S).outEnd = τ'.comap ⟨f, f.continuous⟩} := by
    ext ρ
    change (ρ.comap (cylinder S).outEnd).comap ⟨f.symm, f.symm.continuous⟩ = τ' ↔
      ρ.comap (cylinder S).outEnd = τ'.comap ⟨f, f.continuous⟩
    constructor
    · intro h
      rw [← h, PathTransport.comap_comap, diffeomorph_symm_comp, PathTransport.comap_id]
    · intro h
      rw [h, PathTransport.comap_comap, diffeomorph_comp_symm, PathTransport.comap_id]
  rw [singularChainPush_comp] at hw
  rw [hrange, hset]
  exact bundleIntegral_cylinder hα S φ (τ'.comap ⟨f, f.continuous⟩) w y _ hy
    (hy'.push_diffeomorph f.symm (preserves_symm f hf)) hw

/-- **The amplitude of the bordism attached to a diffeomorphism** is the transport of states
along the diffeomorphism. -/
theorem isAmplitude_ofDiffeo (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    IsAmplitude₃ α hα (ofDiffeo f hf) (StateSpace₃.map α hα f hf).toLinearMap :=
  fun φ τ' w y y' _ hy hy' hw => (StateSpace₃.map_apply f hf φ τ' y').trans
    (bundleIntegral_cylinder_diffeo f hf φ τ' w y y' hy hy' hw).symm

/-- The amplitude of the bordism attached to a diffeomorphism is the transport of states. -/
theorem amplitude_ofDiffeo [Finite G] (f : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.carrier)
    (hf : S.orientation.Preserves S'.orientation f) :
    amplitude α hα (ofDiffeo f hf) = (StateSpace₃.map α hα f hf).toLinearMap :=
  (isAmplitude_ofDiffeo f hf).eq_amplitude.symm

end FiniteGauge
