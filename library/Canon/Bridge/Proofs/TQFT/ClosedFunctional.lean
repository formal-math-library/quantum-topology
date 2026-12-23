/-
The invariant of closed linked bordisms on the skeins of a closed manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBordism
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.Values
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction.Proofs

/-!
# The values of `θ_p` as a functional on the skeins of a closed manifold

The values of `θ_p` on a closed manifold, connected or not, with a framed link are one linear
functional on its skein module, up to the power of `κ` given by the weight. On a disjoint union it
is the product of the functionals of the two parts.

## Main results

* `Canon.LinkedBordism.IsThetaValue.of_diffeomorph`
* `Canon.exists_closedFunctional`
* `Canon.closedFunctional_union₂`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- A functional on the skeins of a closed manifold that gives the values of `θ` on that manifold
with a link, up to the power of `κ` of the weight. -/
def IsClosedFunctional (θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ) (p : ℕ)
    {M : ClosedOrientedManifold 3} (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ) : Prop :=
  ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (Ψ : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ M.carrier),
    IsOrientationPreserving W.bordism.orientation M.orientation Ψ →
    ∀ L : FramedLink (𝓡 3) M.carrier,
      tangentMap (collarModel 2) (𝓡 3) Ψ '' W.link.support = L.support →
        θ W = LinkDiagram.bhmvKappa p a ^ W.weight * Φ (SkeinModule.mk M.orientation ℂ a L)

/-- A diffeomorphism carrying link to link carries the values of `θ_p`, shifted by the weights. -/
theorem LinkedBordism.IsThetaValue.of_diffeomorph
    {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty} {x : ℂ}
    (hκ : LinkDiagram.bhmvKappa p a ≠ 0)
    (φ : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ W'.bordism.carrier)
    (hφ : IsOrientationPreserving W.bordism.orientation W'.bordism.orientation φ)
    (hs : tangentMap (collarModel 2) (collarModel 2) φ '' W.link.support = W'.link.support)
    (hx : W.IsThetaValue p a x) :
    W'.IsThetaValue p a (LinkDiagram.bhmvKappa p a ^ (W'.weight - W.weight) * x) := by
  obtain ⟨n, M, f, L, v, hf, hfd, hfu, hfs, hv, rfl⟩ := hx
  refine ⟨n, M, fun i => φ ∘ f i, L, v, fun i => ?_, fun i j hij => ?_, ?_, ?_, hv, ?_⟩
  · obtain ⟨hc, hi, hd, ho⟩ := hf i
    exact ⟨hc, φ.injective.comp hi, fun q => (hd q).comp _ _ (φ.isLocalDiffeomorph _),
      hφ.comp ho (φ.mdifferentiable (by simp)) (hd.mdifferentiable (by simp))⟩
  · show Disjoint (range (φ ∘ f i)) (range (φ ∘ f j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective φ.injective (hfd hij)
  · rw [iUnion_congr fun i => range_comp φ (f i), ← image_iUnion, hfu, image_univ,
      EquivLike.range_eq_univ]
  · rw [← hs, ← hfs, image_iUnion]
    refine iUnion_congr fun i => ?_
    rw [image_image]
    exact image_congr fun q _ => tangentMap_comp_at q (φ.mdifferentiable (by simp) _)
      ((hf i).2.2.1.mdifferentiable (by simp) _)
  · rw [← mul_assoc, ← zpow_add₀ hκ, sub_add_cancel]

/-- The values of `θ_p` on a closed manifold with a link are one linear functional of the skein
of the link, times the power of `κ` of the weight. -/
theorem exists_closedFunctional (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) (M : ClosedOrientedManifold 3) :
    ∃ Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ, IsClosedFunctional θ p Φ := by
  obtain ⟨-, htqft⟩ := exists_bhmv_tqft_proved p hp a ha
  obtain ⟨-, ⟨F, -, hunit, -⟩, -⟩ := htqft θ hθ
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  set x : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty := ⟨closedBordism 2 M, 0⟩
  obtain ⟨q, hq⟩ := x.exists_skeinVector (p := p) (a := a) hθ
    (fun W W' h => LinkedBordism.thetaValue_congr hp ha hθ h) fun A hA => by
      obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
      exact ⟨Φ, hΦ⟩
  set φ := closedBordismDiffeomorph 2 M
  have ho : IsOrientationPreserving M.orientation x.bordism.orientation φ :=
    isOrientationPreserving_closedBordismDiffeomorph 2 M
  refine ⟨F.unit.toLinearMap ∘ₗ q ∘ₗ SkeinModule.map ℂ a φ.contMDiff φ.injective ho,
    fun W Ψ hΨ L hL => ?_⟩
  have hint : ∀ i t, ((L.map φ.contMDiff φ.injective ho.injective_mfderiv).band i t).proj ∈
      (collarModel 2).interior x.bordism.carrier := fun i t =>
    (φ.isLocalDiffeomorph (L.band i t).proj).isInteriorPoint_iff (by simp) |>.1
      BoundarylessManifold.isInteriorPoint
  simp only [LinearMap.comp_apply, SkeinModule.map_mk, hq _ hint]
  show θ W = _ * F.unit (bhmvSpace.vector θ _)
  rw [hunit]
  have hW := LinkedBordism.IsThetaValue.of_diffeomorph
    (W := x.withLink _ hint) (W' := W) (LinkDiagram.bhmvKappa_ne_zero ha hp)
    (φ.symm.trans Ψ.symm)
    (hΨ.symm_diffeomorph.comp ho.symm_diffeomorph (Ψ.symm.mdifferentiable (by simp))
      (φ.symm.mdifferentiable (by simp))) ?_ (hθ _)
  · refine (LinkedBordism.IsThetaValue.unique (fun A hA K s t hs ht => ?_) (hθ W) hW).trans ?_
    · obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
      exact (hΦ K s hs).trans (hΦ K t ht).symm
    · simp [x, WeightedBordism.withLink]
  · have e : (Ψ.symm ∘ φ.symm) ∘ φ = (Ψ.symm : M.carrier → W.bordism.carrier) :=
      funext fun z => congrArg Ψ.symm (φ.symm_apply_apply z)
    show tangentMap (collarModel 2) (collarModel 2) (Ψ.symm ∘ φ.symm) ''
      (L.map φ.contMDiff φ.injective ho.injective_mfderiv).support = _
    rw [FramedLink.support_map, ← hL, image_image, image_image]
    conv_rhs => rw [← image_id W.link.support]
    refine image_congr fun v _ => ?_
    have h₁ := tangentMap_comp_at (tangentMap (collarModel 2) (𝓡 3) Ψ v)
      ((Ψ.symm.contMDiff.comp φ.symm.contMDiff).mdifferentiableAt (by simp))
      (φ.mdifferentiable (by simp) _)
    rw [e] at h₁
    rw [← h₁, ← tangentMap_comp_at v (Ψ.symm.mdifferentiable (by simp) _)
      (Ψ.mdifferentiable (by simp) _),
      show ⇑Ψ.symm ∘ ⇑Ψ = id from funext Ψ.symm_apply_apply, tangentMap_id]

/-- The closed bordism on a manifold, of weight zero, with a link of the manifold. -/
theorem exists_linkedBordism_of_link (M : ClosedOrientedManifold 3)
    (L : FramedLink (𝓡 3) M.carrier) :
    ∃ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
      (Ψ : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ M.carrier),
      IsOrientationPreserving W.bordism.orientation M.orientation Ψ ∧
        tangentMap (collarModel 2) (𝓡 3) Ψ '' W.link.support = L.support ∧ W.weight = 0 := by
  set φ := closedBordismDiffeomorph 2 M
  have ho := isOrientationPreserving_closedBordismDiffeomorph 2 M
  let x : WeightedBordism ExtendedSurface.empty ExtendedSurface.empty := ⟨closedBordism 2 M, 0⟩
  refine ⟨x.withLink (L.map φ.contMDiff φ.injective ho.injective_mfderiv) fun i t =>
    (φ.isLocalDiffeomorph (L.band i t).proj).isInteriorPoint_iff (by simp) |>.1
      BoundarylessManifold.isInteriorPoint, φ.symm, ho.symm_diffeomorph, ?_, rfl⟩
  show tangentMap (collarModel 2) (𝓡 3) φ.symm ''
    (L.map φ.contMDiff φ.injective ho.injective_mfderiv).support = _
  rw [FramedLink.support_map, image_image]
  conv_rhs => rw [← image_id L.support]
  refine image_congr fun v _ => ?_
  rw [← tangentMap_comp_at v (φ.symm.mdifferentiable (by simp) _) (φ.mdifferentiable (by simp) _),
    show ⇑φ.symm ∘ ⇑φ = id from funext φ.symm_apply_apply, tangentMap_id]

/-- A functional as in `exists_closedFunctional` of a disjoint union is the product of those of
the parts. -/
theorem closedFunctional_union₂ (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {A B : ClosedOrientedManifold 3}
    {ΦA : SkeinModule A.orientation ℂ a →ₗ[ℂ] ℂ} {ΦB : SkeinModule B.orientation ℂ a →ₗ[ℂ] ℂ}
    {Φ : SkeinModule (A.disjointUnion B).orientation ℂ a →ₗ[ℂ] ℂ}
    (hA : IsClosedFunctional θ p ΦA) (hB : IsClosedFunctional θ p ΦB)
    (hΦ : IsClosedFunctional θ p Φ)
    (s : SkeinModule A.orientation ℂ a) (s' : SkeinModule B.orientation ℂ a) :
    Φ (SkeinModule.union₂ (o' := (A.disjointUnion B).orientation) ℂ a
        (ContMDiff.inl (M' := B.carrier)) Sum.inl_injective
        (A.orientation.isOrientationPreserving_inl B.orientation)
        (ContMDiff.inr (M := A.carrier)) Sum.inr_injective
        (A.orientation.isOrientationPreserving_inr B.orientation)
        isCompl_range_inl_range_inr.disjoint s s') = ΦA s * ΦB s' := by
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun L' => ?_ :
    Φ ∘ₗ _ = ΦA s • ΦB) s'
  refine LinearMap.congr_fun (SkeinModule.hom_ext fun L => ?_ :
    Φ ∘ₗ (SkeinModule.union₂ (o' := (A.disjointUnion B).orientation) ℂ a
        (ContMDiff.inl (M' := B.carrier)) Sum.inl_injective
        (A.orientation.isOrientationPreserving_inl B.orientation)
        (ContMDiff.inr (M := A.carrier)) Sum.inr_injective
        (A.orientation.isOrientationPreserving_inr B.orientation)
        isCompl_range_inl_range_inr.disjoint).flip (SkeinModule.mk _ ℂ a L') =
      ΦB (SkeinModule.mk _ ℂ a L') • ΦA) s |>.trans (mul_comm _ _)
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.flip_apply, SkeinModule.union₂_mk,
    smul_eq_mul]
  set K := (L.map (ContMDiff.inl (M' := B.carrier)) Sum.inl_injective
    (A.orientation.isOrientationPreserving_inl B.orientation).injective_mfderiv).union
    (L'.map (ContMDiff.inr (M := A.carrier)) Sum.inr_injective
      (A.orientation.isOrientationPreserving_inr B.orientation).injective_mfderiv) _
  obtain ⟨U, Ψ, hΨ, hU, wU⟩ := exists_linkedBordism_of_link (A.disjointUnion B) K
  obtain ⟨X, α, hα, hX, wX⟩ := exists_linkedBordism_of_link A L
  obtain ⟨Y, β, hβ, hY, wY⟩ := exists_linkedBordism_of_link B L'
  have eU := hΦ U Ψ hΨ K hU
  have eX := hA X α hα L hX
  have eY := hB Y β hβ L' hY
  simp only [wU, wX, wY, zpow_zero, one_mul] at eU eX eY
  rw [← eU, ← eX, ← eY]
  let i : X.bordism.carrier → U.bordism.carrier := Ψ.symm ∘ Sum.inl ∘ α
  let j : Y.bordism.carrier → U.bordism.carrier := Ψ.symm ∘ Sum.inr ∘ β
  have hil : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ i := fun v =>
    ((α.isLocalDiffeomorph v).comp _ _ (isLocalDiffeomorph_inl (M' := B.carrier) _)).comp _ _
      (Ψ.symm.isLocalDiffeomorph _)
  have hjl : IsLocalDiffeomorph (collarModel 2) (collarModel 2) ∞ j := fun v =>
    ((β.isLocalDiffeomorph v).comp _ _ (isLocalDiffeomorph_inr (M' := A.carrier) _)).comp _ _
      (Ψ.symm.isLocalDiffeomorph _)
  have hunique := fun (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) x y =>
    LinkedBordism.IsThetaValue.unique (p := p) (a := a) (W := W) (x := x) (y := y)
      fun C hC K s t hs ht => by
        obtain ⟨Φ', hΦ', -⟩ := C.exists_pairFunctional hp ha
        exact (hΦ' K s hs).trans (hΦ' K t ht).symm
  rw [mul_comm (θ Y)]
  refine hunique _ _ _ (hθ U) ((hθ X).mul_of_parts hκ (i := i) (j := j)
    (Ψ.symm.injective.comp (Sum.inl_injective.comp α.injective))
    (Ψ.symm.injective.comp (Sum.inr_injective.comp β.injective)) ?_ ?_ hil hjl
    (hΨ.symm_diffeomorph.comp
      ((A.orientation.isOrientationPreserving_inl B.orientation).comp hα
        (fun _ => mdifferentiableAt_inl _) (α.mdifferentiable (by simp)))
      (Ψ.symm.mdifferentiable (by simp))
      fun v => (mdifferentiableAt_inl _).comp v (α.mdifferentiable (by simp) v))
    (hΨ.symm_diffeomorph.comp
      ((A.orientation.isOrientationPreserving_inr B.orientation).comp hβ
        (fun _ => mdifferentiableAt_inr _) (β.mdifferentiable (by simp)))
      (Ψ.symm.mdifferentiable (by simp))
      fun v => (mdifferentiableAt_inr _).comp v (β.mdifferentiable (by simp) v))
    (by rw [wU, wX, wY, add_zero]) ?_ (hθ Y))
  · exact disjoint_left.2 fun _ ⟨x, hx⟩ ⟨y, hy⟩ =>
      Sum.inr_ne_inl (Ψ.symm.injective (hy.trans hx.symm))
  · rw [range_comp, range_comp, range_comp Ψ.symm, range_comp Sum.inr, EquivLike.range_eq_univ,
      EquivLike.range_eq_univ, image_univ, image_univ, ← image_union,
      range_inl_union_range_inr, image_univ, EquivLike.range_eq_univ]
  · apply (injective_tangentMap Ψ.injective fun v =>
      (bijective_differential (Ψ.isLocalDiffeomorph v) (by simp)).injective).image_injective
    refine Eq.trans ?_ hU.symm
    rw [image_union, FramedLink.support_union, FramedLink.support_map, FramedLink.support_map,
      ← hX, ← hY, image_image, image_image, image_image, image_image]
    refine congrArg₂ _ (image_congr fun v _ => ?_) (image_congr fun v _ => ?_)
    · refine (tangentMap_comp_at v (Ψ.mdifferentiable (by simp) _)
        (hil.mdifferentiable (by simp) _)).symm.trans ?_
      refine (congrArg (fun f => tangentMap (collarModel 2) (𝓡 3) f v)
        (show ⇑Ψ ∘ i = Sum.inl ∘ ⇑α from funext fun w => Ψ.apply_symm_apply _)).trans ?_
      exact tangentMap_comp_at v (mdifferentiableAt_inl _) (α.mdifferentiable (by simp) _)
    · refine (tangentMap_comp_at v (Ψ.mdifferentiable (by simp) _)
        (hjl.mdifferentiable (by simp) _)).symm.trans ?_
      refine (congrArg (fun f => tangentMap (collarModel 2) (𝓡 3) f v)
        (show ⇑Ψ ∘ j = Sum.inr ∘ ⇑β from funext fun w => Ψ.apply_symm_apply _)).trans ?_
      exact tangentMap_comp_at v (mdifferentiableAt_inr _) (β.mdifferentiable (by simp) _)

/-- On a connected manifold the functional of pair values is such a functional. -/
theorem isClosedFunctional_of_isPairValue (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W))
    {M : ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue p a K v →
      v = Φ (SkeinModule.mk M.orientation ℂ a K)) : IsClosedFunctional θ p Φ :=
  fun W Ψ hΨ L hL => LinkedBordism.thetaValue_eq_apply_of_diffeomorph hθ hΦ W Ψ hΨ L hL

/-- The functional of a manifold without points takes the value one on the empty link. -/
theorem IsClosedFunctional.apply_of_isEmpty (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {M : ClosedOrientedManifold 3}
    [IsEmpty M.carrier] {Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : IsClosedFunctional θ p Φ) (L : FramedLink (𝓡 3) M.carrier) :
    Φ (SkeinModule.mk M.orientation ℂ a L) = 1 := by
  obtain ⟨W, Ψ, hΨ, hW, w⟩ := exists_linkedBordism_of_link M L
  have : IsEmpty W.bordism.carrier := Ψ.toEquiv.isEmpty
  have e := hΦ W Ψ hΨ L hW
  rw [w, zpow_zero, one_mul] at e
  rw [← e]
  refine LinkedBordism.IsThetaValue.unique (fun A hA K s t hs ht => ?_) (hθ W) ?_
  · obtain ⟨Φ', hΦ', -⟩ := A.exists_pairFunctional hp ha
    exact (hΦ' K s hs).trans (hΦ' K t ht).symm
  · exact ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0, Subsingleton.elim _ _, Set.ext fun v => isEmptyElim v.proj, fun i => i.elim0,
      by simp [w]⟩

end Canon

end
