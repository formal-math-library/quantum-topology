/-
Disjoint unions of extended bordisms with links in the other part of the library.
-/
import Canon.Bridge.Proofs.BHMV.SumCopy
import Canon.Bridge.Proofs.Bordism.LinkedGluing
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Sum

/-!
# Disjoint unions of extended bordisms with links

A disjoint union of extended surfaces has, as an extended surface of the other part of the library, the same
points as the disjoint union there, and equals it, but not by computation; so linked bordisms
between equal surfaces are moved by `cast`.  The linked bordism of a disjoint union with the union
of the links is equivalent, so moved, to the disjoint union of the linked bordisms.

## Main results

* `Canon.LinkedBordism.IsEquivalent.castSurfaces`, `Canon.LinkedBordism.isEquivalent_castSurfaces`:
  equivalence of moved linked bordisms.
* `BordismB.ExtendedBordismB.toLinked_sum_isEquivalent`: the disjoint union.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Skein Skein.OtherBridge

noncomputable section

namespace Canon.LinkedBordism

variable {S S' T T' : ExtendedSurface}

/-- Equivalent linked bordisms stay equivalent when moved to equal surfaces. -/
theorem IsEquivalent.castSurfaces (hS : S = S') (hT : T = T') {x y : LinkedBordism S T}
    (h : x.IsEquivalent y) :
    (cast (congrArg₂ LinkedBordism hS hT) x).IsEquivalent
      (cast (congrArg₂ LinkedBordism hS hT) y) := by
  subst hS hT
  exact h

/-- A linked bordism moved to equal surfaces is equivalent to another one when a diffeomorphism
which is the identity on the surfaces carries framed points to framed points. -/
theorem isEquivalent_castSurfaces (hS : S = S') (hT : T = T') {x : LinkedBordism S T}
    {y : LinkedBordism S' T'} (hw : x.weight = y.weight)
    (φ : x.bordism.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ y.bordism.carrier)
    (hφ : IsOrientationPreserving x.bordism.orientation y.bordism.orientation φ)
    {eS : S.surface.carrier → S'.surface.carrier} (heS : ∀ p, HEq (eS p) p)
    {eT : T.surface.carrier → T'.surface.carrier} (heT : ∀ p, HEq (eT p) p)
    (hin : ∀ p, ∀ᶠ q in 𝓝 (p, 0), φ (x.bordism.inCollar q) = y.bordism.inCollar (eS q.1, q.2))
    (hout : ∀ p, ∀ᶠ q in 𝓝 (p, 0), φ (x.bordism.outCollar q) = y.bordism.outCollar (eT q.1, q.2))
    (hsupp : tangentMap (collarModel 2) (collarModel 2) φ '' x.link.support = y.link.support) :
    (cast (congrArg₂ LinkedBordism hS hT) x).IsEquivalent y := by
  subst hS hT
  obtain rfl : eS = id := funext fun p => eq_of_heq (heS p)
  obtain rfl : eT = id := funext fun p => eq_of_heq (heT p)
  exact isEquivalent_of_support_eq hw φ hφ hin hout hsupp

end Canon.LinkedBordism

namespace BordismB.ExtendedBordismB

variable {M N M' N' : ExtendedSurface}

/-- **A disjoint union with the union of the links** is the disjoint union. -/
theorem toLinked_sum_isEquivalent (W : ExtendedBordismB M N) (W' : ExtendedBordismB M' N')
    {K : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier}
    {K' : FramedLink (𝓡∂ (2 + 1)) W'.toBordismB.carrier}
    {K'' : FramedLink (𝓡∂ (2 + 1)) (W.sum W').toBordismB.carrier}
    (hK : (K'' : Set (W.sum W').toBordismB.carrier) =
      Sum.inl '' (K : Set W.toBordismB.carrier) ∪ Sum.inr '' (K' : Set W'.toBordismB.carrier)) :
    (cast (congrArg₂ Canon.LinkedBordism (ExtendedSurface.toOther_sum M M')
        (ExtendedSurface.toOther_sum N N')) ((W.sum W').toLinked K'')).IsEquivalent
      ((W.toLinked K).sum (W'.toLinked K')) := by
  obtain ⟨n₁, b₁, hb₁, hbK₁, hi₁⟩ := W.toBordismB.exists_bands_interior K
  obtain ⟨n₂, b₂, hb₂, hbK₂, hi₂⟩ := W'.toBordismB.exists_bands_interior K'
  let X := (W.sum W').toBordismB
  let f₁ : W.toBordismB.carrier → X.carrier := Sum.inl
  let f₂ : W'.toBordismB.carrier → X.carrier := Sum.inr
  have hl₁ : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₁ w := fun w _ =>
    Canon.isLocalDiffeomorph_inl (M' := W'.toBordismB.carrier) w
  have hl₂ : ∀ w, (𝓡∂ (2 + 1)).IsInteriorPoint w →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ f₂ w := fun w _ =>
    Canon.isLocalDiffeomorph_inr (M' := W.toBordismB.carrier) w
  obtain ⟨hc₁, -⟩ := BordismB.isBandFamily_comp_interior Sum.inl_injective hl₁ hb₁ hi₁
  obtain ⟨hc₂, -⟩ := BordismB.isBandFamily_comp_interior Sum.inr_injective hl₂ hb₂ hi₂
  have hd : Disjoint (bandSet fun i p => f₁ (b₁ i p)) (bandSet fun i p => f₂ (b₂ i p)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨i, s, t, ht, rfl⟩ ⟨k, s', t', ht', h'⟩
    exact Sum.inr_ne_inl h'
  have hb := hc₁.append hc₂ hd
  have hbK : (K'' : Set X.carrier) =
      bandSet (Fin.append (fun i p => f₁ (b₁ i p)) fun i p => f₂ (b₂ i p)) := by
    rw [hK, hbK₁, hbK₂, bandSet_append, bandSet_comp, bandSet_comp]
    rfl
  refine ((((W.sum W').toLinkedBands_isEquivalent hb hbK).symm).castSurfaces
    (ExtendedSurface.toOther_sum M M') (ExtendedSurface.toOther_sum N N')).trans
    (Canon.LinkedBordism.IsEquivalent.trans ?_ ((W.toLinkedBands_isEquivalent hb₁ hbK₁).sum
      (W'.toLinkedBands_isEquivalent hb₂ hbK₂)))
  refine Canon.LinkedBordism.isEquivalent_castSurfaces (ExtendedSurface.toOther_sum M M')
    (ExtendedSurface.toOther_sum N N') rfl
    (W.toBordismB.sumCopyDiffeomorph W'.toBordismB)
    (W.toBordismB.isOrientationPreserving_sumCopyDiffeomorph W'.toBordismB)
    (eS := id) (fun _ => HEq.rfl) (eT := id) (fun _ => HEq.rfl)
    (fun _ => Eventually.of_forall (W.toBordismB.sumCopyDiffeomorph_inCollar W'.toBordismB))
    (fun _ => Eventually.of_forall (W.toBordismB.sumCopyDiffeomorph_outCollar W'.toBordismB)) ?_
  let φ := W.toBordismB.sumCopyDiffeomorph W'.toBordismB
  rw [Canon.LinkedBordism.support_sum, support_toLinkedBands, support_toLinkedBands,
    support_toLinkedBands, support_bandLink_append hc₁.isBandGerm hc₂.isBandGerm,
    support_bandLink_comp hb₁.isBandGerm hc₁.isBandGerm
      (fun i _ => (hl₁ _ (hi₁ i _)).mdifferentiableAt (by simp)),
    support_bandLink_comp hb₂.isBandGerm hc₂.isBandGerm
      (fun i _ => (hl₂ _ (hi₂ i _)).mdifferentiableAt (by simp)), image_union]
  refine (image_union _ _ _).trans ?_
  have hd₁ := W.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp)
  have hd₂ := W'.toBordismB.toOtherDiffeomorph.mdifferentiable (by simp)
  have hd' := (W.sum W').toBordismB.toOtherDiffeomorph.mdifferentiable (by simp)
  have hinl := (ContMDiff.inl (I := 𝓡∂ (2 + 1)) (n := 1) (M := W.toBordismB.carrier)
    (M' := W'.toBordismB.carrier)).mdifferentiable one_ne_zero
  have hinr := (ContMDiff.inr (I := 𝓡∂ (2 + 1)) (n := 1) (M := W.toBordismB.carrier)
    (M' := W'.toBordismB.carrier)).mdifferentiable one_ne_zero
  have hinl' := (ContMDiff.inl (I := Canon.collarModel 2) (n := 1)
    (M := W.toBordismB.toOther.carrier)
    (M' := W'.toBordismB.toOther.carrier)).mdifferentiable one_ne_zero
  have hinr' := (ContMDiff.inr (I := Canon.collarModel 2) (n := 1)
    (M := W.toBordismB.toOther.carrier)
    (M' := W'.toBordismB.toOther.carrier)).mdifferentiable one_ne_zero
  have hφ := φ.mdifferentiable (by simp)
  congr 1
  · refine ((congrArg (fun V => tangentMap _ _ φ '' V) (Canon.image_image_tangentMap
        (fun _ _ => hinl _) fun _ _ => hd' _)).trans
      (Canon.image_image_tangentMap (fun _ _ => (hd' _).comp _ (hinl _))
        fun _ _ => hφ _)).trans ?_
    exact (Canon.image_image_tangentMap (fun _ _ => hd₁ _) fun _ _ => hinl' _).symm
  · refine ((congrArg (fun V => tangentMap _ _ φ '' V) (Canon.image_image_tangentMap
        (fun _ _ => hinr _) fun _ _ => hd' _)).trans
      (Canon.image_image_tangentMap (fun _ _ => (hd' _).comp _ (hinr _))
        fun _ _ => hφ _)).trans ?_
    exact (Canon.image_image_tangentMap (fun _ _ => hd₂ _) fun _ _ => hinr' _).symm

end BordismB.ExtendedBordismB

end
