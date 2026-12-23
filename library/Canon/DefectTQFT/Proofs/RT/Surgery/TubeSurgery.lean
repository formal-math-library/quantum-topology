/-
Surgery along a tube in a bordism, with the coordinates of both tubes.
-/
import Canon.Bridge.Proofs.Bordism.Gluing
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgerySymm
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryTarget

/-!
# Surgery along a tube

An oriented tube in the interior of a bordism has a surgery: a bordism of the same surfaces with
a new tube, into which the old one is carried off the core.  The old bordism is then surgery on
the new core, the disc of its tube conjugated.

## Main definitions

* `DefectTQFT.RT.TubeSurgery W τ`: a surgery of `W` along the tube `τ`.

## Main results

* `DefectTQFT.RT.exists_tubeSurgery`: every oriented interior tube has one.
-/

noncomputable section

open BordismB Set Function
open scoped Manifold ContDiff

namespace DefectTQFT.RT

variable {S T : ClosedOrientedManifold 2}

/-- A surgery of `W` along the tube `τ`, with both gluing maps. -/
structure TubeSurgery (W : BordismB S T) (τ : Circle × ℂ → W.carrier) where
  /-- The new bordism. -/
  manifold : BordismB S T
  /-- The tube of the new core. -/
  newTube : Circle × ℂ → manifold.carrier
  /-- The gluing map, to be used off the core. -/
  carry : W.carrier → manifold.carrier
  /-- Its inverse off the new core. -/
  back : manifold.carrier → W.carrier
  /-- How far the collars are shrunk before they are carried over. -/
  shrink : ℝ
  isOpenEmbedding_newTube : Topology.IsOpenEmbedding newTube
  isLocalDiffeomorph_newTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ newTube
  isLocalDiffeomorphAt_carry : ∀ x ∉ Canon.coreCircle τ,
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ carry x
  injOn_carry : InjOn carry (Canon.coreCircle τ)ᶜ
  image_carry : carry '' (Canon.coreCircle τ)ᶜ = (Canon.coreCircle newTube)ᶜ
  back_carry : ∀ x ∉ Canon.coreCircle τ, back (carry x) = x
  carry_tube : ∀ (z : Circle) (w : ℂ), w ≠ 0 →
    carry (τ (z, w)) = newTube (Canon.exchangeCircles (z, w))
  shrink_pos : 0 < shrink
  inCollar_eq : ∀ p, manifold.inCollar p =
    carry (W.inCollar (Canon.Manifold.shrinkCoord shrink p.1, p.2))
  outCollar_eq : ∀ p, manifold.outCollar p =
    carry (W.outCollar (Canon.Manifold.shrinkCoord shrink p.1, p.2))
  isSurgery : manifold.toOther.IsSurgeryAlong W.toOther
    (fun _ : Fin 1 => fun q => manifold.toOtherPoint (newTube (Canon.discConj q)))
    (fun _ => fun q => W.toOtherPoint (τ (Canon.coreReversal q)))
    (fun x => W.toOtherPoint (back (manifold.toOtherPoint.symm x)))

/-- **Surgery along an oriented tube in the interior exists.** -/
theorem exists_tubeSurgery (W : BordismB S T) {τ : Circle × ℂ → W.carrier}
    (hτ : Canon.IsFramedLinkTubes W.toOther.orientation
      fun _ : Fin 1 => fun q => W.toOtherPoint (τ q))
    (hint : ∀ q, (𝓡∂ (2 + 1)).IsInteriorPoint (τ q)) : Nonempty (TubeSurgery W τ) := by
  set τ' : Fin 1 → Circle × ℂ → W.toOther.carrier := fun _ q => W.toOtherPoint (τ q)
  have hint' : ∀ i, range (τ' i) ⊆ (Canon.collarModel 2).interior W.toOther.carrier := by
    rintro i _ ⟨q, rfl⟩
    exact (W.toOtherDiffeomorph.isLocalDiffeomorph _).isInteriorPoint_iff (by simp) |>.1 (hint q)
  obtain ⟨δ, hδ, hex⟩ := W.toOther.exists_isSurgeryAlong hτ hint'
  obtain ⟨V₀, σ₀, f₀, h₀, hin, hout⟩ := hex δ ⟨hδ, le_rfl⟩
  let V : BordismB S T := ofOther (S := S) (T := T) V₀
  have h₁ : W.toOther.IsSurgeryAlong V.toOther τ' (fun i => roundTrip V₀ ∘ σ₀ i)
      (roundTrip V₀ ∘ f₀) :=
    h₀.map_target (roundTrip V₀) (isOrientationPreserving_roundTrip V₀)
      (fun _ => Filter.Eventually.of_forall fun _ => roundTrip_inCollar V₀ _)
      (fun _ => Filter.Eventually.of_forall fun _ => roundTrip_outCollar V₀ _)
  obtain ⟨φ, hφ, hleft⟩ := h₁.symm
  let carry : W.carrier → V.carrier := fun x => ofOtherDiffeomorph V₀ (f₀ (W.toOtherPoint x))
  let σ : Circle × ℂ → V.carrier := fun q => ofOtherDiffeomorph V₀ (σ₀ 0 q)
  have hmem : ∀ x, x ∈ (Canon.coreCircle τ)ᶜ ↔
      W.toOtherPoint x ∈ (⋃ i, Canon.coreCircle (τ' i))ᶜ := fun x => by
    rw [(iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)]
    exact not_congr (exists_congr fun z => W.toOtherPoint.injective.eq_iff.symm)
  refine ⟨{
    manifold := V
    newTube := σ
    carry := carry
    back := fun y => W.toOtherPoint.symm (φ (V.toOtherPoint y))
    shrink := δ
    isOpenEmbedding_newTube :=
      (ofOtherDiffeomorph V₀).toHomeomorph.isOpenEmbedding.comp
        (h₀.gluing.newTube_isOpenEmbedding 0)
    isLocalDiffeomorph_newTube := fun q =>
      (h₀.gluing.newTube_isLocalDiffeomorph 0 q).comp _ _
        ((ofOtherDiffeomorph V₀).isLocalDiffeomorph _)
    isLocalDiffeomorphAt_carry := fun x hx =>
      ((W.toOtherDiffeomorph.isLocalDiffeomorph x).comp _ _
        (h₀.isLocalDiffeomorphAt ((hmem x).1 hx))).comp _ _
          ((ofOtherDiffeomorph V₀).isLocalDiffeomorph _)
    injOn_carry := fun x hx y hy h => W.toOtherPoint.injective
      (h₀.gluing.injOn ((hmem x).1 hx) ((hmem y).1 hy) ((ofOtherDiffeomorph V₀).injective h))
    image_carry := ?_
    back_carry := fun x hx => ?_
    carry_tube := fun z w hw => congrArg (ofOtherDiffeomorph V₀) (h₀.gluing.gluing 0 z w hw)
    shrink_pos := hδ
    inCollar_eq := fun p => congrArg (ofOtherDiffeomorph V₀) (congrFun hin p.swap)
    outCollar_eq := fun p => congrArg (ofOtherDiffeomorph V₀) (congrFun hout p.swap)
    isSurgery := ?_ }⟩
  · have e : W.toOtherPoint ⁻¹' (⋃ i, Canon.coreCircle (τ' i))ᶜ = (Canon.coreCircle τ)ᶜ :=
      Set.ext fun x => (hmem x).symm
    show (ofOtherDiffeomorph V₀ ∘ f₀ ∘ W.toOtherPoint) '' _ = _
    rw [← e, image_comp, image_comp, W.toOtherPoint.surjective.image_preimage,
      h₀.gluing.image_compl,
      image_compl_eq (f := ⇑(ofOtherDiffeomorph V₀)) (ofOtherDiffeomorph V₀).bijective,
      (iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)]
    exact congrArg compl (range_comp _ _).symm
  · exact W.toOtherPoint.symm_apply_eq.2 (hleft _ ((hmem x).1 hx))
  · have eτ : (fun _ : Fin 1 => fun q => V.toOtherPoint (σ (Canon.discConj q))) =
        fun i => (roundTrip V₀ ∘ σ₀ i) ∘ Canon.discConj :=
      funext fun i => by rw [Subsingleton.elim i 0]; rfl
    have eφ : (fun x => W.toOtherPoint (W.toOtherPoint.symm
        (φ (V.toOtherPoint (V.toOtherPoint.symm x))))) = φ := funext fun x => by simp
    rw [eτ, eφ]
    exact hφ

end DefectTQFT.RT

end
