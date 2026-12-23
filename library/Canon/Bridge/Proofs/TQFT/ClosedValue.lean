/-
The invariant of closed linked bordisms at the empty link of a closed manifold.
-/
import Canon.Bridge.Proofs.TQFT.ClosedFunctional
import Canon.Bridge.Proofs.TuraevViro.LinkPairValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MultiplicativeValue

/-!
# The value of `θ_p` on a closed manifold with the empty link

At odd levels the functional of `θ_p` on the skeins of a closed oriented 3-manifold, connected or
not, takes at the empty link the multiplicative invariant `⟨·⟩'_r` of the manifold.

## Main results

* `Canon.IsClosedFunctional.comp_map_diffeomorph`
* `Canon.IsClosedFunctional.apply_union₂_empty`
* `Canon.IsClosedFunctional.isMultiplicativeSO3RTInvariant`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- A functional of `θ` pulled back along an oriented diffeomorphism is one. -/
theorem IsClosedFunctional.comp_map_diffeomorph {X Y : ClosedOrientedManifold 3}
    {Φ : SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ p Φ)
    (e : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ X.carrier)
    (he : IsOrientationPreserving Y.orientation X.orientation e) :
    IsClosedFunctional θ p (Φ ∘ₗ SkeinModule.map ℂ a e.contMDiff e.injective he) :=
  fun W Ψ hΨ L hL => by
    rw [LinearMap.comp_apply, SkeinModule.map_mk]
    refine hΦ W (Ψ.trans e)
      (he.comp hΨ (e.mdifferentiable (by simp)) (Ψ.mdifferentiable (by simp))) _ ?_
    rw [FramedLink.support_map, ← hL, image_image]
    exact image_congr fun v _ => tangentMap_comp_at v (e.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _)

/-- The empty links of manifolds go to the empty link. -/
theorem SkeinModule.map_mk_emptyLink {X Y : ClosedOrientedManifold 3}
    {f : Y.carrier → X.carrier} (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) (hi : Injective f)
    (ho : IsOrientationPreserving Y.orientation X.orientation f) :
    SkeinModule.map ℂ a hf hi ho
        (SkeinModule.mk Y.orientation ℂ a (FramedLink.emptyLink (𝓡 3) Y.carrier)) =
      SkeinModule.mk X.orientation ℂ a (FramedLink.emptyLink (𝓡 3) X.carrier) := by
  rw [SkeinModule.map_mk]
  refine SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)
  refine (FramedLink.support_map ..).trans (Eq.trans ?_ (iUnion_eq_empty.2 fun i => i.elim0).symm)
  exact image_eq_empty.2 (iUnion_eq_empty.2 fun i => i.elim0)

/-- At the empty link the functional of a disjoint union is the product of those of the parts. -/
theorem IsClosedFunctional.apply_union₂_empty (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {A B : ClosedOrientedManifold 3}
    {ΦA : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ} {ΦB : SkeinModule B.orientation ℂ a →ₗ[ℂ] ℂ}
    {Φ : SkeinModule (A.disjointUnion B).orientation ℂ a →ₗ[ℂ] ℂ}
    (hA : IsClosedFunctional θ p ΦA) (hB : IsClosedFunctional θ p ΦB)
    (hΦ : IsClosedFunctional θ p Φ) :
    Φ (SkeinModule.mk (A.disjointUnion B).orientation ℂ a
        (FramedLink.emptyLink (𝓡 3) (A.disjointUnion B).carrier)) =
      ΦA (SkeinModule.mk A.orientation ℂ a (FramedLink.emptyLink (𝓡 3) A.carrier)) *
        ΦB (SkeinModule.mk B.orientation ℂ a (FramedLink.emptyLink (𝓡 3) B.carrier)) := by
  rw [← closedFunctional_union₂ hp ha hθ hA hB hΦ, SkeinModule.union₂_mk]
  refine congrArg Φ (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
    show (FramedLink.emptyLink (𝓡 3) A.carrier).support = ∅ from
      iUnion_eq_empty.2 fun i => i.elim0,
    show (FramedLink.emptyLink (𝓡 3) B.carrier).support = ∅ from
      iUnion_eq_empty.2 fun i => i.elim0, image_empty, image_empty, union_empty]
  exact iUnion_eq_empty.2 fun i => i.elim0

/-- The functional of a connected manifold takes at the empty link its value `⟨·⟩'_r`. -/
theorem IsClosedFunctional.isSO3RTInvariant (hodd : Odd p)
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {M : ClosedOrientedManifold 3}
    [ConnectedSpace M.carrier] {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : IsClosedFunctional θ p Φ) :
    M.IsSO3RTInvariant p a
      (Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier))) := by
  obtain ⟨W, Ψ, hΨ, hW, w⟩ :=
    exists_linkedBordism_of_link M (FramedLink.emptyLink (𝓡 3) M.carrier)
  have hL : W.link.support = tangentMap (𝓡 3) (collarModel 2) Ψ.symm ''
      (FramedLink.emptyLink (𝓡 3) M.carrier).support := by
    have he : (FramedLink.emptyLink (𝓡 3) M.carrier).support = ∅ :=
      iUnion_eq_empty.2 fun i => i.elim0
    rw [he, image_empty]
    exact image_eq_empty.1 (hW.trans he)
  obtain ⟨v, hv, hθv⟩ := (LinkedBordism.isThetaValue_iff_of_diffeomorph (φ := Ψ.symm)
    hΨ.symm_diffeomorph hL).1 (hθ W)
  rw [hΦ W Ψ hΨ _ hW, w, zpow_zero, one_mul, one_mul] at hθv
  rw [hθv]
  exact hv.isSO3RTInvariant hodd

/-- **The value at the empty link.**  At odd levels the functional of `θ_p` on the skeins of a
closed oriented manifold takes at the empty link the multiplicative value `⟨·⟩'_r`. -/
theorem IsClosedFunctional.isMultiplicativeSO3RTInvariant (hp : 3 ≤ p) (hodd : Odd p)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (M : ClosedOrientedManifold 3)
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ} (hΦ : IsClosedFunctional θ p Φ) :
    M.IsMultiplicativeSO3RTInvariant p a
      (Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier))) := by
  revert Φ
  refine ClosedOrientedManifold.induction_components (P := fun M => ∀
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}, IsClosedFunctional θ p Φ →
      M.IsMultiplicativeSO3RTInvariant p a
        (Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink (𝓡 3) M.carrier))))
    (fun X hX Φ hΦ => ?_) (fun X Y Z hY hZ e he Φ hΦ => ?_) M
  · obtain ⟨x, hx, -⟩ := X.existsUnique_isMultiplicativeSO3RTInvariant hp hodd ha
    rwa [hΦ.apply_of_isEmpty hp ha hθ, ← hx.eq_one_of_isEmpty]
  obtain ⟨ΦY, hΦY⟩ := exists_closedFunctional hp ha hθ Y
  obtain ⟨ΦZ, hΦZ⟩ := exists_closedFunctional hp ha hθ Z
  have h := IsClosedFunctional.apply_union₂_empty hp ha hθ hΦY hΦZ
    (hΦ.comp_map_diffeomorph e he)
  rw [LinearMap.comp_apply, SkeinModule.map_mk_emptyLink] at h
  rw [h]
  exact ((ClosedOrientedManifold.IsMultiplicativeSO3RTInvariant.of_isSO3RTInvariant
      (hΦY.isSO3RTInvariant hodd hθ))).disjointUnion (hZ hΦZ)
    ⟨e.toHomeomorph,
      isTopologicallyOrientationPreserving_of_mdifferentiable (e.mdifferentiable (by simp)) he⟩

end Canon

end
