/-
Disjoint unions read in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.ClassPullback
import Canon.Bridge.Proofs.CGP.State.Followed
import Canon.Bridge.Proofs.CGP.State.SurfaceSum
import Canon.Lemmas.CGP.DiffeomorphicEquivalence
import Canon.Lemmas.Manifold.Sum
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.UnionShift

/-!
# Disjoint unions read in the other part of the library

Cobordisms of the other part of the library that read two cobordisms of this library and a disjoint union of
the two are, up to diffeomorphism, two cobordisms and their disjoint union, the surfaces read
through the relabellings of unions.

## Main results

* `CGP.DecoratedCobordism.IsReading.isDiffeomorphic_union`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Set Function QuantumGroup UnrolledSl2

noncomputable section

namespace CGP

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

omit [NeZero r] in
/-- A diffeomorphism over two relabellings, the one of the incoming and the other of the outgoing
surfaces, is a diffeomorphism of the relabelled cobordisms. -/
theorem isDiffeomorphic_relabel_relabelIn {A A' B B' : Canon.DecoratedSurface r}
    (D : Canon.DecoratedCobordism A' B') (K : Canon.DecoratedCobordism A B)
    (L : Canon.DecoratedSurface.Relabelling A A') (L' : Canon.DecoratedSurface.Relabelling B B')
    (φ : D.Carrier ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ K.Carrier)
    (hw : D.weight = K.weight)
    (ho : Canon.IsOrientationPreserving D.bordism.orientation K.bordism.orientation φ)
    (hin : ∀ x, φ (D.bordism.inFace (L.toDiffeomorph x)) = K.bordism.inFace x)
    (hout : ∀ y, φ (D.bordism.outFace (L'.toDiffeomorph y)) = K.bordism.outFace y)
    (hG : Canon.EmbeddedRibbonGraph.IsCarriedBy φ D.graph K.graph)
    (hω : ∀ (f : C(D.Complement, K.Complement))
      (hf : MapsTo f (Subtype.val ⁻¹' D.basePoints) (Subtype.val ⁻¹' K.basePoints)),
      (∀ p, (f p : K.Carrier) = φ p) → Canon.RelativeCohomologyOne.map f hf K.omega = D.omega) :
    (K.relabel L').IsDiffeomorphic (D.relabelIn L) := by
  let f : C(D.Complement, K.Complement) :=
    ⟨fun p => ⟨φ p.1, fun hp => p.2 (φ.injective.mem_set_image.1 (hG.image_eq.superset hp))⟩,
      (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hf : MapsTo f (Subtype.val ⁻¹' D.basePoints) (Subtype.val ⁻¹' K.basePoints) := by
    rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · obtain ⟨x', hx', rfl⟩ := L.range_basePoint.superset hx
      exact Or.inl ⟨x', hx', ((congrArg φ e).symm.trans (hin x')).symm⟩
    · obtain ⟨y', hy', rfl⟩ := L'.range_basePoint.superset hy
      exact Or.inr ⟨y', hy', ((congrArg φ e).symm.trans (hout y')).symm⟩
  refine Canon.DecoratedCobordism.IsDiffeomorphic.symm
    ⟨hw, φ, ho, hin, fun y => ?_, hG, f, fun p hp =>
      (Canon.DecoratedCobordism.postcomp_basePoints K.bordism L').superset
        (hf ((Canon.DecoratedCobordism.precomp_basePoints D.bordism L).subset hp)), fun _ => rfl,
      Canon.RelativeCohomologyOne.map_map_id (hω f hf fun _ => rfl) _ _ _⟩
  obtain ⟨y, rfl⟩ := L'.toDiffeomorph.surjective y
  exact (hout y).trans (congrArg K.bordism.outFace (L'.toDiffeomorph.symm_apply_apply y).symm)

namespace DecoratedCobordism

variable {S S' : DecoratedSurface r} {M : DecoratedCobordism S S'}
  {W : Canon.DecoratedCobordism S.toOther S'.toOther}
  {J : M.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ W.Carrier}

variable {T T' : DecoratedSurface r} {N : DecoratedCobordism T T'}
  {V : Canon.DecoratedCobordism T.toOther T'.toOther}
  {K : N.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ V.Carrier}

variable {X : DecoratedCobordism (S.sum T) (S'.sum T')}
  {U : Canon.DecoratedCobordism (S.sum T).toOther (S'.sum T').toOther}
  {L : X.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), Canon.collarModel 2⟯ U.Carrier}

/-- **Readings take disjoint unions to disjoint unions.** -/
theorem IsReading.isDiffeomorphic_union (hM : M.IsReading W J) (hN : N.IsReading V K)
    (hX : X.IsReading U L) (h : M.IsDisjointUnion N X) :
    (U.relabel (S'.toOtherSum T')).IsDiffeomorphic
      ((W.disjointSum V).relabelIn (S.toOtherSum T)) := by
  obtain ⟨ψ, hψ, hf₁, hf₂, hc₁, hc₂, hw⟩ := h
  have hd : ∀ x, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ x :=
    ψ.mdifferentiable (by simp)
  let i₁ : M.toBordismB.carrier → X.toBordismB.carrier := ψ ∘ Sum.inl
  let i₂ : N.toBordismB.carrier → X.toBordismB.carrier := ψ ∘ Sum.inr
  have hi₁ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i₁ := fun x =>
    (hd _).comp x ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) x)
  have hi₂ : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) i₂ := fun x =>
    (hd _).comp x ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) x)
  have ho₁ : M.toBordismB.orientation.Preserves X.toBordismB.orientation i₁ := fun x =>
    (hψ.1 _).comp ((M.toBordismB.orientation.preserves_inl N.toBordismB.orientation) x) (hd _)
      ((ContMDiff.inl (n := ∞)).mdifferentiable (by simp) x)
  have ho₂ : N.toBordismB.orientation.Preserves X.toBordismB.orientation i₂ := fun x =>
    (hψ.1 _).comp ((M.toBordismB.orientation.preserves_inr N.toBordismB.orientation) x) (hd _)
      ((ContMDiff.inr (n := ∞)).mdifferentiable (by simp) x)
  let ψ' : (M.toBordismB.carrier ⊕ N.toBordismB.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier := ψ
  let Φ : (W.Carrier ⊕ V.Carrier) ≃ₘ^∞⟮Canon.collarModel 2, Canon.collarModel 2⟯ U.Carrier :=
    (J.symm.sumCongrModel K.symm).trans (ψ'.trans L)
  have hΦ₁ : ∀ x, Φ (Sum.inl (J x)) = L (i₁ x) := fun x =>
    congrArg (fun z => L (ψ (Sum.inl z))) (J.symm_apply_apply x)
  have hΦ₂ : ∀ x, Φ (Sum.inr (K x)) = L (i₂ x) := fun x =>
    congrArg (fun z => L (ψ (Sum.inr z))) (K.symm_apply_apply x)
  have hin : ∀ x, Φ ((W.disjointSum V).bordism.inFace x) = U.bordism.inFace x := by
    intro x
    refine Eq.trans ?_ ((congrArg L
      (toOtherDiffeomorph_symm_inFace X.toBordismB x).symm).trans (hX.inFace x))
    rcases x with x | x
    · refine (congrArg (fun z => Φ (Sum.inl z)) ((hM.inFace x).symm.trans
        (congrArg J (toOtherDiffeomorph_symm_inFace _ x)))).trans ((hΦ₁ _).trans ?_)
      exact congrArg L (hψ.apply_inEnd (Sum.inl x))
    · refine (congrArg (fun z => Φ (Sum.inr z)) ((hN.inFace x).symm.trans
        (congrArg K (toOtherDiffeomorph_symm_inFace _ x)))).trans ((hΦ₂ _).trans ?_)
      exact congrArg L (hψ.apply_inEnd (Sum.inr x))
  have hout : ∀ y, Φ ((W.disjointSum V).bordism.outFace y) = U.bordism.outFace y := by
    intro x
    refine Eq.trans ?_ ((congrArg L
      (toOtherDiffeomorph_symm_outFace X.toBordismB x).symm).trans (hX.outFace x))
    rcases x with x | x
    · refine (congrArg (fun z => Φ (Sum.inl z)) ((hM.outFace x).symm.trans
        (congrArg J (toOtherDiffeomorph_symm_outFace _ x)))).trans ((hΦ₁ _).trans ?_)
      exact congrArg L (hψ.apply_outEnd (Sum.inl x))
    · refine (congrArg (fun z => Φ (Sum.inr z)) ((hN.outFace x).symm.trans
        (congrArg K (toOtherDiffeomorph_symm_outFace _ x)))).trans ((hΦ₂ _).trans ?_)
      exact congrArg L (hψ.apply_outEnd (Sum.inr x))
  have himm : ∀ p, Injective (mfderiv (Canon.collarModel 2) (Canon.collarModel 2) Φ p) := fun p =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hG := CobordismGraph.IsFollowedBy.disjointSum X.graph hM.toIsFollowedBy hN.toIsFollowedBy
    hi₁ hi₂ ho₁ ho₂ hf₁ hf₂ Φ hΦ₁ hΦ₂ himm
  obtain ⟨hf, hf'⟩ := freeEndsLie_map ((W.disjointSum V).relabelIn (S.toOtherSum T))
    (U.relabel (S'.toOtherSum T')) Φ hin hout himm
  have hcarried : Canon.EmbeddedRibbonGraph.IsCarriedBy Φ (W.sumGraph V) U.graph :=
    Canon.EmbeddedRibbonGraph.IsCarriedBy.trans (g := id) Φ.contMDiff contMDiff_id
      (fun y => by rw [Canon.differential, mfderiv_id]; exact injective_id)
      (.of_tangentMap_eq (T' := (W.sumGraph V).map Φ.contMDiff Φ.injective himm)
        (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl)
      (hG.isCarriedBy hX.toIsFollowedBy hf hf')
  refine isDiffeomorphic_relabel_relabelIn (W.disjointSum V) U _ _ Φ ?_ ?_ hin hout hcarried
    fun f hf hfv => ?_
  · show W.weight + V.weight = U.weight
    rw [hM.weight, hN.weight, hX.weight, hw]
  · exact .of_sum (Φ.mdifferentiable (by simp))
      (hM.toIsPlainReading.isOrientationPreserving_of_comp_eq hX.toIsPlainReading hi₁ ho₁ hΦ₁)
      (hN.toIsPlainReading.isOrientationPreserving_of_comp_eq hX.toIsPlainReading hi₂ ho₂ hΦ₂)
  obtain ⟨j₁, hj₁, hj₁v, hω₁⟩ := hM.toIsPlainReading.exists_complementMap
  obtain ⟨j₂, hj₂, hj₂v, hω₂⟩ := hN.toIsPlainReading.exists_complementMap
  obtain ⟨j, hj, hjv, hω⟩ := hX.toIsPlainReading.exists_complementMap
  refine Canon.RelativeCohomologyOne.eq_of_restrict_parts (W.complementInl V)
    (fun _ hp => (W.inl_mem_sumBase V).2 hp) (W.complementInr V)
    (fun _ hp => (W.inr_mem_sumBase V).2 hp) (W.complementSplit V) (W.mapsTo_complementSplit V)
    (by rintro ⟨z | z, hz⟩ <;> rfl) ?_ ?_
  · refine Eq.trans ?_ (W.map_complementInl_sumClass V).symm
    refine (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    rw [hω, hω₁]
    refine relativeCohomology.map_neg_equivOther_of_isPullbackOn hc₁ j₁ hj₁ j hj _ _ fun p =>
      L.injective ((hjv _).trans ?_)
    exact (hfv _).trans ((congrArg (fun z => Φ (Sum.inl z)) (hj₁v p)).symm.trans (hΦ₁ _))
  · refine Eq.trans ?_ (W.map_complementInr_sumClass V).symm
    refine (Canon.RelativeCohomologyOne.map_map _ _ _ _ _).trans ?_
    rw [hω, hω₂]
    refine relativeCohomology.map_neg_equivOther_of_isPullbackOn hc₂ j₂ hj₂ j hj _ _ fun p =>
      L.injective ((hjv _).trans ?_)
    exact (hfv _).trans ((congrArg (fun z => Φ (Sum.inr z)) (hj₂v p)).symm.trans (hΦ₂ _))

end DecoratedCobordism

end CGP

end
