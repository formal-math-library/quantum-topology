/-
Orientation preserving homeomorphisms of oriented hyperbolic 3-manifolds of finite volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.Rigidity
import Canon.Hyperbolic.BlochInvariant.Proofs.Cusps
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Degree
import Canon.Lemmas.Hyperbolic.Orientation.Local

/-!
# Rigidity with the lift of a homeomorphism

A homeomorphism of complete hyperbolic manifolds lifts to a homeomorphism of hyperbolic space
that carries one group to the other. For oriented structures of finite volume the isomorphism of
the groups is the conjugation by an isometry, by Mostow–Prasad rigidity.

## Main results

* `Hyperbolic.CompleteStructure.exists_mulEquiv_lift`
* `Hyperbolic.CompleteStructure.exists_isometry_of_preservesOrientation`
-/

noncomputable section

open Set Topology MeasureTheory

namespace Hyperbolic.CompleteStructure

universe u v

variable {M : Type u} {M' : Type v} [TopologicalSpace M] [TopologicalSpace M']
  {S : CompleteStructure M} {S' : CompleteStructure M'}

/-- **A lift of a homeomorphism is a homeomorphism** that carries one group to the other. -/
theorem exists_mulEquiv_lift (h : M ≃ₜ M') (f : C(UpperHalfSpace, UpperHalfSpace))
    (hf : ∀ p, S'.proj (f p) = h (S.proj p)) :
    ∃ (θ : S.Γ ≃* S'.Γ) (F : UpperHalfSpace ≃ₜ UpperHalfSpace),
      (∀ p, F p = f p) ∧ ∀ (γ : S.Γ) p, F (γ.1 p) = (θ γ).1 (F p) := by
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    isOpenEmbedding_coordinates.locallyPathConnectedSpace
  have : SimplyConnectedSpace UpperHalfSpace := inferInstance
  set p₀ : UpperHalfSpace := UpperHalfSpace.mk 0 1 one_pos
  obtain ⟨G, ⟨hG₀, hG⟩, -⟩ := S.proj_isCoveringMap.existsUnique_continuousMap_lifts
    ⟨fun p => h.symm (S'.proj p), h.symm.continuous.comp S'.proj_continuous⟩ (f p₀) p₀
    (by simp [hf])
  have hG' : ∀ p, S.proj (G p) = h.symm (S'.proj p) := congrFun hG
  have hGf : ∀ p, G (f p) = p := congrFun (S.proj_isCoveringMap.eq_of_comp_eq
    (g₁ := fun p => G (f p)) (g₂ := id) (G.continuous.comp f.continuous) continuous_id
    (funext fun p => by simp [hG', hf]) p₀ hG₀)
  have hfG : ∀ p, f (G p) = p := congrFun (S'.proj_isCoveringMap.eq_of_comp_eq
    (g₁ := fun p => f (G p)) (g₂ := id) (f.continuous.comp G.continuous) continuous_id
    (funext fun p => by simp [hG', hf]) (f p₀) (by simp [hG₀]))
  have horb : ∀ (δ : S'.Γ) p, S'.proj (δ.1 p) = S'.proj p := fun δ p =>
    S'.proj_eq_iff_exists_apply_eq.2 ⟨δ.1, δ.2, rfl⟩
  have hconj : ∀ γ : S.Γ, ∃ δ : S'.Γ, ∀ p, f (γ.1 p) = δ.1 (f p) := fun γ => by
    have hγ : ∀ p, S'.proj (f (γ.1 p)) = S'.proj (f p) := fun p => by
      rw [hf, hf]
      exact congrArg h (S.proj_eq_iff_exists_apply_eq.2 ⟨γ.1, γ.2, rfl⟩)
    obtain ⟨δ, hδ, e⟩ := S'.proj_eq_iff_exists_apply_eq.1 (hγ p₀)
    exact ⟨⟨δ, hδ⟩, congrFun (S'.proj_isCoveringMap.eq_of_comp_eq
      (g₁ := fun p => f (γ.1 p)) (g₂ := fun p => δ (f p)) (f.continuous.comp γ.1.continuous)
      (δ.continuous.comp f.continuous)
      (funext fun p => (hγ p).trans (horb ⟨δ, hδ⟩ _).symm) p₀ e.symm)⟩
  choose e he using hconj
  have huniq : ∀ {T : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)},
      (∀ g ∈ T, ∀ p : UpperHalfSpace, g p = p → g = 1) →
      ∀ {a b : T} {p : UpperHalfSpace}, a.1 p = b.1 p → a = b := fun hT a b p hab => by
    refine (inv_mul_eq_one.1 (Subtype.ext (hT _ (b⁻¹ * a).2 p ?_))).symm
    show b.1.symm (a.1 p) = p
    rw [hab, IsometryEquiv.symm_apply_apply]
  let φ : S.Γ →* S'.Γ := MonoidHom.mk' e fun γ γ' => huniq S'.free (p := f p₀) <| by
    show (e (γ * γ')).1 (f p₀) = (e γ).1 ((e γ').1 (f p₀))
    rw [← he, ← he, ← he]
    rfl
  refine ⟨MulEquiv.ofBijective φ ⟨fun γ γ' hγ => huniq S.free (p := p₀) ?_, fun δ => ?_⟩,
    ⟨⟨f, G, hGf, hfG⟩, f.continuous, G.continuous⟩, fun p => rfl, he⟩
  · rw [← hGf (γ.1 p₀), ← hGf (γ'.1 p₀), he, he]
    exact congrArg (fun δ : S'.Γ => G (δ.1 (f p₀))) hγ
  · obtain ⟨γ, hγ, hγe⟩ : ∃ γ ∈ S.Γ, γ p₀ = G (δ.1 (f p₀)) := S.proj_eq_iff_exists_apply_eq.1 (by
      rw [hG', horb, hf, Homeomorph.symm_apply_apply])
    exact ⟨⟨γ, hγ⟩, huniq S'.free (p := f p₀) <| by
      show (e ⟨γ, hγ⟩).1 (f p₀) = _
      rw [← he, show (⟨γ, hγ⟩ : S.Γ).1 p₀ = G (δ.1 (f p₀)) from hγe, hfG]⟩

/-- **Rigidity of an orientation preserving homeomorphism.** A lift preserving the orientation
intertwines one group with its conjugate by an isometry, which is the other group. -/
theorem exists_isometry_of_preservesOrientation (hS : S.IsOriented) (hS' : S'.IsOriented)
    (hvol : S.volume < ⊤) (hvol' : S'.volume < ⊤) (h : M ≃ₜ M')
    (hp : S.PreservesOrientation S' h) :
    ∃ (F : UpperHalfSpace ≃ₜ UpperHalfSpace) (φ : UpperHalfSpace ≃ᵢ UpperHalfSpace),
      S'.Γ = S.Γ.map (MulAut.conj φ).toMonoidHom ∧
      (∀ γ ∈ S.Γ, ∀ x, F (γ x) = φ (γ (φ.symm (F x)))) ∧
      PreservesStandardOrientation (coordMap F) (range UpperHalfSpace.coordinates) := by
  obtain ⟨f, hf, hpos⟩ := hp
  obtain ⟨θ, F, hFf, hF⟩ := exists_mulEquiv_lift h f hf
  -- the structure of `S` on `M'`
  let T : CompleteStructure M' := { S with homeomorph := h.symm.trans S.homeomorph }
  have hTvol : T.volume = S.volume := rfl
  obtain ⟨s, -, hs, hsf⟩ := S.exists_isFundamentalDomain_ne_top hvol
  obtain ⟨D, -, hD, hDf⟩ := S'.exists_isFundamentalDomain_ne_top hvol'
  obtain ⟨κ, hκ, ⟨C⟩⟩ := S.exists_cuspCover (isOrientableManifold_of_isOriented hS) hvol
  have hle := (S.volume_eq_hyperbolicMeasure hs).symm.trans
    ((T.volume_eq_of_isOrientableManifold S' (isOrientableManifold_of_isOriented hS')
      (hTvol ▸ hvol)).symm.trans (S'.volume_eq_hyperbolicMeasure hD))
  let F₀ := UpperHalfSpace.toOther.symm.toHomeomorph.trans
    (F.trans UpperHalfSpace.toOther.toHomeomorph)
  let θ₀ := (otherGroupEquiv S.Γ).symm.trans (θ.trans (otherGroupEquiv S'.Γ))
  have hF₀ : ∀ (γ : otherGroup S.Γ) p, F₀ (γ • p) = θ₀ γ • F₀ p := fun γ p => by
    obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective γ
    obtain ⟨x, rfl⟩ := UpperHalfSpace.toOther.surjective p
    simp [F₀, θ₀, otherGroupEquiv_smul, hF]
  obtain ⟨g, hg⟩ := C.exists_conj_of_equiv S.isUniformizingGroup S'.isUniformizingGroup
    hs hsf hD hle.le hDf θ₀ F₀ hF₀
  set φ := isometryGroupEquiv.symm g with hφ
  have hθ : ∀ γ : S.Γ, (θ γ).1 = φ * γ.1 * φ⁻¹ := fun γ => isometryGroupEquiv.injective <| by
    rw [map_mul, map_mul, map_inv, hφ, MulEquiv.apply_symm_apply]
    have := hg (otherGroupEquiv S.Γ γ)
    simp only [θ₀, MulEquiv.trans_apply, MulEquiv.symm_apply_apply] at this
    exact this
  refine ⟨F, φ, ?_, fun γ hγ x => ?_, ?_⟩
  · ext δ
    rw [Subgroup.mem_map]
    refine ⟨fun hδ => ?_, ?_⟩
    · obtain ⟨γ, hγ⟩ := θ.surjective ⟨δ, hδ⟩
      exact ⟨γ.1, γ.2, (hθ γ).symm.trans (congrArg Subtype.val hγ)⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact (congrArg (· ∈ S'.Γ) (hθ ⟨γ, hγ⟩)).mp (θ ⟨γ, hγ⟩).2
  · rw [hF ⟨γ, hγ⟩ x, hθ ⟨γ, hγ⟩]
    rfl
  · refine preservesStandardOrientation_coordMap F.continuous F.injective fun p => ?_
    rw [show coordMap F = Function.extend UpperHalfSpace.coordinates
      (fun p => (f p).coordinates) id from by rw [coordMap]; congr 1; funext p; rw [hFf]]
    exact hpos p

end Hyperbolic.CompleteStructure

end
