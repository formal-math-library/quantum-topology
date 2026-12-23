/-
Lemmas only: holomorphic curves near a given one as surfaces are near it as bare maps.
-/
import Canon.Lemmas.BareCurves.HolomorphicParts
import Canon.Lemmas.BareCurves.Persistence
import Canon.Lemmas.BareCurves.Value.Parts

/-!
# Holomorphic curves that are moved a little

A holomorphic curve `v` that is close to `u`, with its tangent planes, in some parametrisation, is
close to `u` as a bare map.  There is a surface with complex tangent planes near `u` which is
holomorphic for the complex structure of the domain of `u` outside of small discs, and `v` is this
surface in another parametrisation.

## Main results

* `BareCurves.eventually_mem_around`: nearby curves are near in the sense of
  `BareMap.exactApproach`.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- There is a finite set with a point in each component of a compact surface. -/
theorem exists_finset_connectedComponent {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [CompactSpace S] :
    ∃ P : Finset S, ∀ p : S, ∃ q ∈ connectedComponent p, q ∈ P := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have := Fintype.ofFinite (ConnectedComponents S)
  classical
  refine ⟨Finset.univ.image (surjInv ConnectedComponents.surjective_coe), fun p => ?_⟩
  exact ⟨surjInv ConnectedComponents.surjective_coe p, ConnectedComponents.coe_eq_coe'.1
    (surjInv_eq _ _), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} (hσ : σ.IsLagrangianEmbedding (𝓡 3) i) {u : BareMap (range i)}
  (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {s : ℤˣ}

include hσ hu

/-- Holomorphic curves that are moved a little are close in the sense of `BareMap.exactApproach`. -/
theorem eventually_mem_around {J' : ℝ → EndoField E X} {t₀ : ℝ} (hJ : IsSmoothFamily J' t₀)
    (hσJ : σ.IsTamed (J' t₀)) (hs : HasSignFor (J' t₀) i closes u.toFun s)
    {F : Set (ℝ × BareMap (range i))} (hF : F ∈ around t₀ u) :
    ∀ᶠ q in 𝓝 t₀ ×ˢ nearTangent E u.toFun, ∀ (v : BareMap (range i))
      (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), v.IsHolomorphic (fun _ => J' q.1) →
        v.toFun ∘ e = q.2 → (q.1, v) ∈ F := by
  obtain ⟨P, hP⟩ := exists_finset_connectedComponent (S := u.carrier)
  have h1 : {q : ℝ × Σ v : BareMap (range i), u.carrier → v.carrier | (q.1, q.2.1) ∈ F} ∈
      𝓝 t₀ ×ˢ u.exactApproach P := mem_map.1 (mem_iSup.1 hF P)
  obtain ⟨T, hT, A, hA, hTA⟩ := mem_prod_iff.1 h1
  obtain ⟨⟨W, Γ⟩, ⟨⟨hW, hPW⟩, hΓ, huΓ⟩, hWA⟩ := (hasBasis_approach u P).mem_iff.1 hA
  obtain ⟨W', hW', hPW', hWW', -⟩ := exists_open_between_and_isCompact_closure
    P.finite_toSet.isCompact hW hPW
  obtain ⟨O, hO, w, hw₀, hw, hwO, hwu⟩ := exists_persistence hσ hu hJ hσJ hs hW' fun p =>
    (hP p).imp fun q hq => ⟨hq.1, hPW' hq.2⟩
  -- the graphs of the curves `w t` are close to that of `u`
  have h2 : ∀ᶠ t in 𝓝 t₀, ∀ p, (p, w t p) ∈ Γ := by
    have h3 : ∀ p ∈ (univ : Set u.carrier), {r : ℝ × u.carrier | (r.2, w r.1 r.2) ∈ Γ} ∈
        𝓝 t₀ ×ˢ 𝓝 p := fun p _ => by
      rw [← nhds_prod_eq]
      exact (continuousAt_snd.prodMk (hw.contMDiffAt (x := (t₀, p))
        (prod_mem_nhds hO univ_mem)).continuousAt).preimage_mem_nhds
          (hΓ.mem_nhds (hw₀ ▸ huΓ p))
    have h4 := isCompact_univ.mem_prod_nhdsSet_of_forall h3
    rwa [nhdsSet_univ, mem_prod_top] at h4
  have hJO := hJ
  obtain ⟨O', hO', hJ', -⟩ := hJO
  filter_upwards [hwu, eventually_hasComplexPlaneAt_comp hJ hs.contMDiff hu hs.1 (L := range i),
    tendsto_fst.eventually (hT : ∀ᶠ t in 𝓝 t₀, t ∈ T), tendsto_fst.eventually h2,
    tendsto_fst.eventually (hO : ∀ᶠ t in 𝓝 t₀, t ∈ O),
    tendsto_fst.eventually (hO' : ∀ᶠ t in 𝓝 t₀, t ∈ O')] with q h3 h4 h5 h6 h7 h8 v e hv he
  obtain ⟨θ, hθ⟩ := h3 (he ▸ hv.1.comp e.contMDiff) (h4 v e hv he) fun p hp => by
    rw [← he]
    exact v.mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
  let ψ := θ.symm.trans e
  have hψ : v.toFun ∘ ψ = w q.1 := by
    have h9 := congrArg (· ∘ θ.symm) (he.trans hθ.symm)
    refine h9.trans (funext fun p => ?_)
    exact congrArg (w q.1) (θ.apply_symm_apply p)
  have h9 : BareMap.IsExactOff W Γ ψ := by
    refine ⟨⟨⟨(closure W')ᶜ, isClosed_closure.isOpen_compl⟩, compl_subset_compl.2 hWW',
      ψ.toHomeomorph.isOpenEmbedding.comp isClosed_closure.isOpen_compl.isOpenEmbedding_subtypeVal,
      isHolomorphic_coe (ψ.continuous.comp continuous_subtype_val) fun p hp hpi =>
        ⟨(BorderedRiemannSurface.apply_mem_interior_iff ψ p).2 hpi,
          ψ.mdifferentiable (by simp) p, fun a => ?_⟩⟩, fun p _ => ?_, fun p hp => ?_⟩
    · let A := ψ.mfderivToContinuousLinearEquiv (by simp) p
      have h10 (b : EuclideanSpace ℝ (Fin 2)) :
          curveDeriv (E := E) v.toFun (ψ p) (A b) = curveDeriv (w q.1) p b := by
        rw [← hψ, curveDeriv_comp]
        rfl
      obtain ⟨h11, -, h12⟩ := hwO q.1 h7
      have h13 := FurtherProofs.OoguriVafa.curveDeriv_turn_of_isHolomorphic (hJ' _ h8) hv (ψ p)
        (A a)
      have h14 : A.symm (turn (A a)) = turn a := (h11 p).1 <| by
        rw [h12 p fun h => hp (subset_closure h)]
        exact (h10 _).symm.trans ((congrArg _ (A.apply_symm_apply _)).trans (h13.trans
          (congrArg₂ (fun x => structureAt (J' q.1) x) (congrFun hψ p) (h10 a))))
      exact (congrArg A h14.symm).trans (A.apply_symm_apply _)
    · exact (congrArg (fun x => (p, x) ∈ Γ) (congrFun hψ p)).mpr (h6 p)
    · refine ⟨ψ.symm p, by_contra fun h => hp ⟨_, h, ψ.apply_symm_apply p⟩, ?_⟩
      have h10 := h6 (ψ.symm p)
      rwa [← hψ, comp_apply, ψ.apply_symm_apply] at h10
  exact hTA (mk_mem_prod (b := ⟨v, ψ⟩) h5 (hWA h9))

end BareCurves
