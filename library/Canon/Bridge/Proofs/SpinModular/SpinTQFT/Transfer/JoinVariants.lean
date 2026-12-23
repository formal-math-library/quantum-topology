/-
The spin variants of two linked bordisms from the empty surface side by side.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.Reparam
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Transfer.Relation
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join

/-!
# Spin variants of joins

Two bordisms from the empty surface side by side are their disjoint union with the incoming end
read as the empty surface.  Its spin variants are the pairs of variants of the two parts, and its
components off the end are those of the parts.  So a sum over its variants is a double sum, and
the normalised sum has the product form.

## Main definitions

* `BordismB.ExtendedSpinSurface.emptyTwo`: the isomorphism of the empty surface with two copies of it.
* `Canon.SpinLinkedBordism.side`, `Canon.LinkedBordism.sideOver`: bordisms side by side.
* `Canon.LinkedBordism.sideVariant`: the variant of two variants.

## Main results

* `Canon.LinkedBordism.bijective_sideVariant`
* `Canon.LinkedBordism.card_componentsOffEnd_sideOver`
* `Canon.LinkedBordism.inv_pow_mul_finsum_variantValue_sideOver`
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace Module Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB.ExtendedSpinSurface

instance : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
  ExtendedSurface.isEmpty_surface_empty

/-- The isomorphism of the empty spin surface with two copies of it. -/
def emptyTwo :
    SpinIso ExtendedSpinSurface.empty (ExtendedSpinSurface.empty.disjointUnion ExtendedSpinSurface.empty) where
  toDiffeomorph :=
    (Diffeomorph.sumEmpty (𝓡 2) ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier
      (M' := ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier) ∞).symm
  preserves x := isEmptyElim x
  preservesLagrangian := Canon.LinkedBordism.preservesLagrangian_of_isEmpty
    (show IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.toOther.surface.carrier from
      ExtendedSurface.isEmpty_surface_empty) _
  comap_spin := PathTransport.ext' fun {a _} _ => isEmptyElim a.1.1

end BordismB.ExtendedSpinSurface

namespace Canon

open BordismB.ExtendedSpinSurface (emptyTwo)

/-- Two spin linked bordisms from the empty surface side by side. -/
def SpinLinkedBordism.side {S T : BordismB.ExtendedSpinSurface}
    (M : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty S)
    (N : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty T) :
    SpinLinkedBordism BordismB.ExtendedSpinSurface.empty (S.disjointUnion T) :=
  (M.sum N).precomp emptyTwo

namespace LinkedBordism

open _root_.Manifold.RigidSpinStructure (isPullback_id_iff)

variable {S T : BordismB.ExtendedSpinSurface}
  (x : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    S.toExtendedSurface.toOther)
  (x' : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    T.toExtendedSurface.toOther)

/-- Two linked bordisms from the empty surface side by side. -/
def sideOver : LinkedBordism BordismB.ExtendedSpinSurface.empty.toExtendedSurface.toOther
    (S.disjointUnion T).toExtendedSurface.toOther :=
  LinkedBordism.precomp emptyTwo.toDiffeomorph emptyTwo.isOrientationPreserving
    (x.sumOver x')

/-- Two variants side by side are a variant. -/
theorem isSpinVariant_side {q : _root_.Manifold.RigidSpinStructure x.freeOrientation}
    (h : x.IsSpinVariant q) {q' : _root_.Manifold.RigidSpinStructure x'.freeOrientation}
    (h' : x'.IsSpinVariant q') :
    (x.sideOver x').IsSpinVariant ((x.withSpin h).side (x'.withSpin h')).spin :=
  ⟨((x.withSpin h).side (x'.withSpin h')).restricts_out,
    ((x.withSpin h).side (x'.withSpin h')).twisted⟩

/-- The variant of two variants side by side. -/
def sideVariant : x.SpinVariant → x'.SpinVariant → (x.sideOver x').SpinVariant :=
  Quotient.lift₂ (fun q q' => Quotient.mk _ ⟨_, x.isSpinVariant_side x' q.2 q'.2⟩)
    fun a b a' b' ha hb => Quotient.sound <| by
      refine (SpinLinkedBordism.isPullback_id_sum (M := x.withSpin a.2) (N := x'.withSpin b.2)
        (q := ((x.withSpin a'.2).sum (x'.withSpin b'.2)).spin) (SpinLinkedBordism.comap_sum_inl _ _)
        (SpinLinkedBordism.comap_sum_inr _ _) ?_ ?_).mono
          (SpinLinkedBordism.freeEndFrames_precomp emptyTwo
            ((x.withSpin a.2).sum (x'.withSpin b.2))).subset
      · exact ha.comp (_root_.Manifold.Orientation.Preserves.id _) (x.preserves_sumInlFree _)
          (x.preserves_sumInlFree _) contMDiff_id (x.contMDiff_sumInlFree _)
          (by
            have h := _root_.Manifold.RigidSpinStructure.isPullback_comap
              (x.preserves_sumInlFree x') (x.contMDiff_sumInlFree x')
              ((x.withSpin a'.2).sum (x'.withSpin b'.2)).spin
            rw [show _root_.Manifold.RigidSpinStructure.comap (x.preserves_sumInlFree x')
              (x.contMDiff_sumInlFree x') ((x.withSpin a'.2).sum (x'.withSpin b'.2)).spin = _ from
                SpinLinkedBordism.comap_sum_inl _ _] at h
            exact h) fun _ _ => mem_univ _
      · exact hb.comp (_root_.Manifold.Orientation.Preserves.id _) (x.preserves_sumInrFree _)
          (x.preserves_sumInrFree _) contMDiff_id (x.contMDiff_sumInrFree _)
          (by
            have h := _root_.Manifold.RigidSpinStructure.isPullback_comap
              (x.preserves_sumInrFree x') (x.contMDiff_sumInrFree x')
              ((x.withSpin a'.2).sum (x'.withSpin b'.2)).spin
            rw [show _root_.Manifold.RigidSpinStructure.comap (x.preserves_sumInrFree x')
              (x.contMDiff_sumInrFree x') ((x.withSpin a'.2).sum (x'.withSpin b'.2)).spin = _ from
                SpinLinkedBordism.comap_sum_inr _ _] at h
            exact h) fun _ _ => mem_univ _

/-- **The variants of bordisms side by side are the pairs of variants.** -/
theorem bijective_sideVariant :
    Bijective fun z : x.SpinVariant × x'.SpinVariant => x.sideVariant x' z.1 z.2 := by
  constructor
  · rintro ⟨v, w⟩ ⟨v', w'⟩
    induction v using Quotient.inductionOn with | _ a => ?_
    induction w using Quotient.inductionOn with | _ b => ?_
    induction v' using Quotient.inductionOn with | _ a' => ?_
    induction w' using Quotient.inductionOn with | _ b' => ?_
    intro h
    obtain ⟨k, hk, e⟩ := isPullback_id_iff.1 (Quotient.exact h)
    let M := x.withSpin a.2
    let N := x'.withSpin b.2
    let M' := x.withSpin a'.2
    let N' := x'.withSpin b'.2
    have e' : (M.sum N).spin = (M'.sum N').spin.gauge k := e
    have hk' : ∀ r, k ((x.sumOver x').outFreeFrame r) = 1 := fun r => hk _ (Or.inr ⟨r, rfl⟩)
    refine Prod.ext (Quotient.sound (isPullback_id_iff.2
      ⟨fun p => k (push (x.preserves_sumInlFree x') (x.contMDiff_sumInlFree x') p),
        fun p hp => ?_, ?_⟩)) (Quotient.sound (isPullback_id_iff.2
      ⟨fun p => k (push (x.preserves_sumInrFree x') (x.contMDiff_sumInrFree x') p),
        fun p hp => ?_, ?_⟩))
    · obtain ⟨r, rfl⟩ := mem_freeEndFrames_iff.1 hp
      exact (congrArg k (x.push_sumInlFree_outFreeFrame x' r)).trans (hk' _)
    · refine (SpinLinkedBordism.comap_sum_inl M N).symm.trans
        (Eq.trans (congrArg (fun q => _root_.Manifold.RigidSpinStructure.comap
          (x.preserves_sumInlFree x') (x.contMDiff_sumInlFree x') q) e') ?_)
      refine (_root_.Manifold.RigidSpinStructure.comap_gauge _ _ _ k).trans ?_
      exact congrArg (fun q : _root_.Manifold.RigidSpinStructure x.freeOrientation => q.gauge _)
        (SpinLinkedBordism.comap_sum_inl M' N')
    · obtain ⟨r, rfl⟩ := mem_freeEndFrames_iff.1 hp
      exact (congrArg k (x.push_sumInrFree_outFreeFrame x' r)).trans (hk' _)
    · refine (SpinLinkedBordism.comap_sum_inr M N).symm.trans
        (Eq.trans (congrArg (fun q => _root_.Manifold.RigidSpinStructure.comap
          (x.preserves_sumInrFree x') (x.contMDiff_sumInrFree x') q) e') ?_)
      refine (_root_.Manifold.RigidSpinStructure.comap_gauge _ _ _ k).trans ?_
      exact congrArg (fun q : _root_.Manifold.RigidSpinStructure x'.freeOrientation => q.gauge _)
        (SpinLinkedBordism.comap_sum_inr M' N')
  · intro V
    obtain ⟨⟨Q, hQ⟩, rfl⟩ := Quotient.exists_rep V
    let q := _root_.Manifold.RigidSpinStructure.comap (x.preserves_sumInlFree x')
      (x.contMDiff_sumInlFree x') Q
    let q' := _root_.Manifold.RigidSpinStructure.comap (x.preserves_sumInrFree x')
      (x.contMDiff_sumInrFree x') Q
    have hout : Q.transport.comap (x.sumOver x').outFreeFrame =
        (S.disjointUnion T).spin.transport := hQ.1
    have hq : x.IsSpinVariant q := by
      refine ⟨Eq.trans (Eq.trans (SpinLinkedBordism.comap_frames_sum Q.transport _ _
        (x.sumOver x').outFreeFrame fun p => (x.push_sumInlFree_outFreeFrame x' p).symm)
        (congrArg (fun τ : PathTransport (_root_.Manifold.OrientedFrameBundle
          (S.disjointUnion T).toExtendedSurface.surface.orientation) ℤˣ => τ.comap _) hout))
        (BordismB.ExtendedSpinSurface.comap_inl_disjointUnion S T), fun a ha => ?_⟩
      exact _root_.Manifold.RigidSpinStructure.IsTwistedAt.comap
        (x.bordism.preserves_sumOver_inl x'.bordism)
        (x.bordism.contMDiff_one_sumOver_inl x'.bordism) Topology.IsClosedEmbedding.inl
        (x.inl_mem_linkFree_sumOver_iff x')
        (hQ.2 _ ((x.image_sumOver x').symm.subset (Or.inl ⟨a, ha, rfl⟩)))
        isOpen_range_inl ⟨a, rfl⟩ subset_rfl
    have hq' : x'.IsSpinVariant q' := by
      refine ⟨Eq.trans (Eq.trans (SpinLinkedBordism.comap_frames_sum Q.transport _ _
        (x.sumOver x').outFreeFrame fun p => (x.push_sumInrFree_outFreeFrame x' p).symm)
        (congrArg (fun τ : PathTransport (_root_.Manifold.OrientedFrameBundle
          (S.disjointUnion T).toExtendedSurface.surface.orientation) ℤˣ => τ.comap _) hout))
        (BordismB.ExtendedSpinSurface.comap_inr_disjointUnion S T), fun a ha => ?_⟩
      exact _root_.Manifold.RigidSpinStructure.IsTwistedAt.comap
        (x.bordism.preserves_sumOver_inr x'.bordism)
        (x.bordism.contMDiff_one_sumOver_inr x'.bordism) Topology.IsClosedEmbedding.inr
        (x.inr_mem_linkFree_sumOver_iff x')
        (hQ.2 _ ((x.image_sumOver x').symm.subset (Or.inr ⟨a, ha, rfl⟩)))
        isOpen_range_inr ⟨a, rfl⟩ subset_rfl
    refine ⟨(Quotient.mk _ ⟨q, hq⟩, Quotient.mk _ ⟨q', hq'⟩), congrArg (Quotient.mk _)
      (Subtype.ext ?_)⟩
    exact (SpinLinkedBordism.existsUnique_sum (x.withSpin hq) (x'.withSpin hq')).unique
      ⟨SpinLinkedBordism.comap_sum_inl _ _, SpinLinkedBordism.comap_sum_inr _ _⟩ ⟨rfl, rfl⟩

/-- The components of bordisms side by side are those of the parts. -/
def sideComponents : ConnectedComponents x.bordism.carrier ⊕
    ConnectedComponents x'.bordism.carrier ≃
      ConnectedComponents (x.sideOver x').bordism.carrier where
  toFun := Sum.elim
    (continuous_inl : Continuous (Sum.inl : x.bordism.carrier →
      x.bordism.carrier ⊕ x'.bordism.carrier)).connectedComponentsMap
    (continuous_inr : Continuous (Sum.inr : x'.bordism.carrier →
      x.bordism.carrier ⊕ x'.bordism.carrier)).connectedComponentsMap
  invFun := (ConnectedComponents.continuous_coe.sumMap
    ConnectedComponents.continuous_coe).connectedComponentsLift
  left_inv := by
    rintro (c | c) <;> obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c <;> rfl
  right_inv c := by
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    cases a <;> rfl

/-- **The components off the end add.** -/
theorem card_componentsOffEnd_sideOver :
    Nat.card (x.sideOver x').componentsOffEnd =
      Nat.card x.componentsOffEnd + Nat.card x'.componentsOffEnd := by
  have := x.finite_connectedComponents
  have := x'.finite_connectedComponents
  have hl : ∀ c, x.sideComponents x' (Sum.inl c) ∈ (x.sideOver x').componentsOffEnd ↔
      c ∈ x.componentsOffEnd := fun c =>
    ⟨fun h p e => h (Sum.inl p) (congrArg (fun d => x.sideComponents x' (Sum.inl d)) e),
      fun h p e => by
        rcases p with p | p
        · exact h p (Sum.inl_injective ((x.sideComponents x').injective
            (a₁ := Sum.inl (ConnectedComponents.mk (x.bordism.outCollar (p, 0)))) e))
        · exact Sum.inr_ne_inl ((x.sideComponents x').injective
            (a₁ := Sum.inr (ConnectedComponents.mk (x'.bordism.outCollar (p, 0)))) e)⟩
  have hr : ∀ c, x.sideComponents x' (Sum.inr c) ∈ (x.sideOver x').componentsOffEnd ↔
      c ∈ x'.componentsOffEnd := fun c =>
    ⟨fun h p e => h (Sum.inr p) (congrArg (fun d => x.sideComponents x' (Sum.inr d)) e),
      fun h p e => by
        rcases p with p | p
        · exact Sum.inl_ne_inr ((x.sideComponents x').injective
            (a₁ := Sum.inl (ConnectedComponents.mk (x.bordism.outCollar (p, 0)))) e)
        · exact h p (Sum.inr_injective ((x.sideComponents x').injective
            (a₁ := Sum.inr (ConnectedComponents.mk (x'.bordism.outCollar (p, 0)))) e))⟩
  rw [← Nat.card_sum]
  exact Nat.card_congr (((x.sideComponents x').subtypeEquivOfSubtype (p := fun c =>
    c ∈ (x.sideOver x').componentsOffEnd)).symm.trans (Equiv.subtypeSum.trans
      (Equiv.sumCongr (Equiv.subtypeEquivRight hl) (Equiv.subtypeEquivRight hr))))

variable {Z : SpinLinkedBordism BordismB.ExtendedSpinSurface.empty BordismB.ExtendedSpinSurface.empty → ℂ}
  (hZ : ∀ M N, M.IsEquivalent N → Z M = Z N)
  (y : SpinLinkedBordism (S.disjointUnion T) BordismB.ExtendedSpinSurface.empty)

/-- The value of two variants side by side. -/
theorem variantValue_sideVariant {q : _root_.Manifold.RigidSpinStructure x.freeOrientation}
    (h : x.IsSpinVariant q) {q' : _root_.Manifold.RigidSpinStructure x'.freeOrientation}
    (h' : x'.IsSpinVariant q') :
    (x.sideOver x').variantValue y hZ
        (x.sideVariant x' (Quotient.mk _ ⟨q, h⟩) (Quotient.mk _ ⟨q', h'⟩)) =
      Z (((x.withSpin h).side (x'.withSpin h')).comp y) :=
  rfl

/-- A sum over the variants of bordisms side by side is a sum over pairs of variants. -/
theorem finsum_variantValue_sideOver :
    ∑ᶠ V, (x.sideOver x').variantValue y hZ V =
      ∑ᶠ z : x.SpinVariant × x'.SpinVariant,
        (x.sideOver x').variantValue y hZ (x.sideVariant x' z.1 z.2) :=
  (finsum_comp_equiv (Equiv.ofBijective _ (x.bijective_sideVariant x'))).symm

/-- **The normalised sum over the variants of a join has the product form.** -/
theorem inv_pow_mul_finsum_variantValue_sideOver :
    ((2 : ℂ) ^ Nat.card (x.sideOver x').componentsOffEnd)⁻¹ *
        ∑ᶠ V, (x.sideOver x').variantValue y hZ V =
      ((2 : ℂ) ^ Nat.card x.componentsOffEnd)⁻¹ * ((2 : ℂ) ^ Nat.card x'.componentsOffEnd)⁻¹ *
        ∑ᶠ z : x.SpinVariant × x'.SpinVariant,
          (x.sideOver x').variantValue y hZ (x.sideVariant x' z.1 z.2) := by
  rw [card_componentsOffEnd_sideOver, pow_add, mul_inv, finsum_variantValue_sideOver]

end LinkedBordism

end Canon

end
