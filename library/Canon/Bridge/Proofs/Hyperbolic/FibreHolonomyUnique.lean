/-
The holonomy of the fibre is unique up to conjugation when one structure has finite volume.
-/
import Canon.Hyperbolic.DeckHolonomy
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalDegree
import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Hyperbolic.FibreOrientation
import Canon.ThreeDIndex.Invariance.Proofs.Rigidity

/-!
# Rigidity of the holonomy of the fibre

Two oriented complete structures on a mapping torus, one of finite volume, have developing maps
that differ by a lift of the identity, of local degree one.  By Mostow–Prasad rigidity this lift
intertwines the groups as a Möbius transformation does, so the holonomies of the fibre are
conjugate.

## Main results

* `Hyperbolic.preservesStandardOrientation_coordMap_of_coordinateMap`: local degree one in the
  coordinates `(z, t)` gives preservation of the standard orientation of three-space.
* `Hyperbolic.IsDeckHolonomy.exists_eq_conj`: two holonomies on the deck group are conjugate.
-/

open Set Filter Topology FiniteTypeFoundations FiniteTypeFoundations.LocalDegree
open scoped Manifold

noncomputable section

universe u

namespace Hyperbolic

/-- An injective continuous map of hyperbolic space with local degree one in the coordinates
`(z, t)` preserves the standard orientation. -/
theorem preservesStandardOrientation_coordMap_of_coordinateMap
    {f : UpperHalfSpace → UpperHalfSpace} (hf : Continuous f) (hi : Function.Injective f)
    (h : ∀ p, IsOrientationPreservingAt (coordinateMap f) (UpperHalfSpace.coords p)) :
    PreservesStandardOrientation (coordMap f) (range UpperHalfSpace.coordinates) := by
  obtain ⟨hc, hinj⟩ := continuousOn_injOn_coordMap hf hi
  have hopen := isOpenEmbedding_coordinates.isOpen_range
  refine (preservesStandardOrientation_iff hopen hc hinj).2 ?_
  rintro _ ⟨p, rfl⟩
  let T : (ℂ × ℝ) ≃L[ℝ] E3 := ({
      toFun := fun x => !₂[x.1.re, x.1.im, x.2]
      invFun := fun v => (⟨v 0, v 1⟩, v 2)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun a x => by ext i; fin_cases i <;> simp
      left_inv := fun x => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp } : (ℂ × ℝ) ≃ₗ[ℝ] E3).toContinuousLinearEquiv
  have hT : ∀ q, T (UpperHalfSpace.coords q) = q.coordinates := fun q => rfl
  have hp : IsOrientationPreservingAt (coordMap f) p.coordinates := by
    rw [← hT]
    refine ((h p).conj T).congr ?_
    rw [hT]
    filter_upwards [hopen.mem_nhds ⟨p, rfl⟩] with v hv
    obtain ⟨q, rfl⟩ := hv
    rw [← hT, Function.comp_apply, Function.comp_apply, T.symm_apply_apply, coordinateMap_coords, hT,
      hT, coordMap_apply]
  have hs := carries_spaceClass_of_isOrientationPreservingAt hopen hc hinj ⟨p, rfl⟩ hp
  have hid : IsOpenEmbedding ((univ : Set E3).domRestrict id) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  rcases carries_or_carries_neg isFamilyOn_stdClass isFamilyOn_spaceClass isPreconnected_univ hid
    (mapsTo_univ _ _) with h' | h'
  · rwa [show stdClass = spaceClass from
      funext fun v => (Carries.self stdClass v).unique (h' v trivial)]
  · rw [show stdClass = -spaceClass from
      funext fun v => (Carries.self stdClass v).unique (h' v trivial)]
    exact hs.neg

variable {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {G : Type*} [Group G] [MulAction G E]
  {p : E → S} {o : Manifold.Orientation 𝓘(ℝ, ℂ) S} {φ : S ≃ₜ S}
  {hp : IsQuotientCoveringMap p G} {r r' : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **Rigidity of the holonomy of the fibre.** If the mapping torus has one oriented complete
structure of finite volume, any two holonomies of the fibre on the deck group are conjugate. -/
theorem IsDeckHolonomy.exists_eq_conj {K₀ : CompleteStructure (MappingTorusB φ)}
    (hK₀ : K₀.Γ ≤ orientationPreserving) (hvol : K₀.volume < ⊤) (h : IsDeckHolonomy o φ hp r)
    (h' : IsDeckHolonomy o φ hp r') : ∃ A, r' = (MulAut.conj A).toMonoidHom.comp r := by
  obtain ⟨K, D, hK, hD, hr⟩ := h
  obtain ⟨K', D', hK', hD', hr'⟩ := h'
  have hX : Canon.IsOrientableManifold 3 (MappingTorusB φ) :=
    CompleteStructure.isOrientableManifold_of_isOriented (S := K₀) hK₀
  have : LocallyPathConnectedSpace UpperHalfSpace :=
    isOpenEmbedding_coordinates.locallyPathConnectedSpace
  obtain ⟨e₀⟩ : Nonempty E := PathConnectedSpace.nonempty
  set q₀ := D (e₀, 0)
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ := K'.proj_isQuotientCoveringMap.isCoveringMap.existsUnique_continuousMap_lifts
    ⟨K.proj, K.proj_continuous⟩ q₀ (D' (e₀, 0)) ((hD' e₀ 0).trans (hD e₀ 0).symm)
  have hfp : ∀ q, K'.proj (f q) = K.proj q := congrFun hf
  have : PreconnectedSpace (E × ℝ) := inferInstance
  have hfD : (fun b => f (D b)) = D' :=
    K'.proj_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq (f.continuous.comp D.continuous)
      D'.continuous (funext fun b => (hfp _).trans ((hD b.1 b.2).trans (hD' b.1 b.2).symm))
      (e₀, 0) hf0
  obtain ⟨-, F₁, hF₁, -⟩ := CompleteStructure.exists_mulEquiv_lift (Homeomorph.refl _) f hfp
  have hfi : Function.Injective f := fun a b hab => F₁.injective (by rw [hF₁, hF₁, hab])
  have hpres : K.PreservesOrientation K' (Homeomorph.refl (MappingTorusB φ)) :=
    .intro f hfp (fun q => locally_preservesStandardOrientation
      (preservesStandardOrientation_coordMap_of_coordinateMap f.continuous hfi
        (isOrientationPreservingAt_coordinateMap_of_isOrientedFor hK hK' f hfp)) q) hK.1 hK'.1
  obtain ⟨A, F, hF, hΓ, hconj, -⟩ := SpineCalculus.exists_lift_tendsto hK.1 hK'.1
    (K₀.volume_lt_top_of_isOrientableManifold K hX hvol)
    (K₀.volume_lt_top_of_isOrientableManifold K' hX hvol) _ hpres
  -- the two lifts differ by an element of the second group
  obtain ⟨δ, hδ⟩ := K'.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
    (show K'.proj (F q₀) = K'.proj (f q₀) from (hF _).trans (hfp _).symm)
  have hFf : (fun q => F q) = fun q => δ.1 (f q) :=
    K'.proj_isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq F.continuous
      (δ.1.continuous.comp f.continuous) (funext fun q => ((hF q).trans (hfp q).symm).trans
        (K'.proj_isQuotientCoveringMap.apply_eq_iff_mem_orbit.2 ⟨δ, rfl⟩).symm) q₀ hδ.symm
  obtain ⟨B, hB⟩ := hK'.1 δ.2
  set C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ := QuotientGroup.mk (B⁻¹ * A)
  have hC : pslIsometry C = δ.1⁻¹ * moebius A := by
    show moebius (B⁻¹ * A) = _
    rw [map_mul, map_inv, hB]
  refine ⟨C, MonoidHom.ext fun g => ?_⟩
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  apply pslIsometry_injective_of_moebius
  rw [map_mul, map_mul, map_inv, hC]
  set γ := pslIsometry (r g)
  have hmem : δ.1⁻¹ * moebius A * γ * (δ.1⁻¹ * moebius A)⁻¹ ∈ K'.Γ := by
    have h1 : MulAut.conj (moebius A) γ ∈ K'.Γ := hΓ ▸ Subgroup.mem_map_of_mem _ (hr g).1
    rw [MulAut.conj_apply] at h1
    have h2 := K'.Γ.mul_mem (K'.Γ.mul_mem (K'.Γ.inv_mem δ.2) h1) δ.2
    convert h2 using 1
    group
  refine (inv_mul_eq_one.1 (K'.free _ (K'.Γ.mul_mem (K'.Γ.inv_mem (hr' g).1) hmem)
    (f q₀) ?_))
  -- both move the same point alike
  rw [IsometryEquiv.mul_apply]
  have h1 : pslIsometry (r' g) (f q₀) = f (γ q₀) := by
    rw [hf0, ← (hr' g).2 e₀ 0, ← (hr g).2 e₀ 0]
    exact (congrFun hfD _).symm
  have h2 : δ.1 (f (γ q₀)) = moebius A (γ ((moebius A)⁻¹ (δ.1 (f q₀)))) := by
    rw [← congrFun hFf q₀, ← congrFun hFf (γ q₀)]
    exact hconj γ (hr g).1 q₀
  have h3 : (δ.1⁻¹ * moebius A * γ * (δ.1⁻¹ * moebius A)⁻¹) (f q₀) = f (γ q₀) := by
    simp only [IsometryEquiv.mul_apply, mul_inv_rev, inv_inv]
    rw [← h2, IsometryEquiv.inv_apply_self]
  rw [h3, ← h1, IsometryEquiv.inv_apply_self]

end Hyperbolic

end
