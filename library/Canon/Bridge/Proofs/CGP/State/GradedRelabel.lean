/-
Multidegrees under relabellings of decorated surfaces.
-/
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.Monoidal
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.StateMaps

/-!
# Multidegrees under relabellings

The map of a relabelling of surfaces takes the part of a multidegree to the part of the
multidegree carried along the components: a relabelling intertwines the shifts of states.

## Main results

* `Canon.IsStatePairing.map_multidegreePart_relabel_le`: for state spaces.
* `Canon.IsStatePairing.map_gradedMultidegreePart_relabel`: for graded state spaces.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

open DecoratedCobordism DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] {P : StatePairing r} {S T : DecoratedSurface r}

/-- The degree carried along the components is read at the images. -/
theorem componentDegree_relabelling (L : Relabelling S T)
    (σ : Fin T.numComponents ≃ Fin S.numComponents)
    (hσ : ∀ i, L.toDiffeomorph (S.basePoint (σ i)) = T.basePoint i)
    (ψ : Fin T.numComponents → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (x : S.surface.carrier) :
    T.componentDegree ψ (L.toDiffeomorph x) = S.componentDegree (fun j ↦ ψ (σ.symm j)) x := by
  refine S.eq_of_forall_basePoint ((T.componentDegree ψ).comap
    ⟨L.toDiffeomorph, L.toDiffeomorph.continuous⟩) _ (fun j ↦ ?_) x
  obtain ⟨i, rfl⟩ := σ.surjective j
  show T.componentDegree ψ (L.toDiffeomorph (S.basePoint (σ i))) = _
  rw [hσ, componentDegree_basePoint, componentDegree_basePoint, Equiv.symm_apply_apply]

namespace IsStatePairing

/-- An isomorphism that relabels states takes a multidegree to the carried one. -/
theorem map_multidegreePart_relabel_le (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    (L : Relabelling S T) (σ : Fin T.numComponents ≃ Fin S.numComponents)
    (hσ : ∀ i, L.toDiffeomorph (S.basePoint (σ i)) = T.basePoint i)
    {e : decoratedStateSpace P S →ₗ[ℂ] decoratedStateSpace P T}
    (he : ∀ W, e (universalSpace.vector (P S) W) = universalSpace.vector (P T) (W.relabel L))
    (k : Fin S.numComponents → ℤ) :
    (multidegreePart P S k).map e ≤ multidegreePart P T (fun i ↦ k (σ i)) := by
  have hZ := existsUnique_isZValue_of_not_dvd hr
  have hU : ∀ {S T U : DecoratedSurface r} (M : DecoratedCobordism S T)
      (N : DecoratedCobordism T U) K K',
      IsComposite M N K → IsComposite M N K' → K.IsDiffeomorphic K' :=
    fun _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  have hA : ∀ {R S T U : DecoratedSurface r} (M : DecoratedCobordism R S)
      (N : DecoratedCobordism S T) (L : DecoratedCobordism T U) MN NL K K',
      IsComposite M N MN → IsComposite MN L K → IsComposite N L NL → IsComposite M NL K' →
        K.IsDiffeomorphic K' :=
    fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ ↦
      IsComposite.isDiffeomorphic_assoc (fun h h' ↦ h.isDiffeomorphic h') h₁ h₂ h₃ h₄
  rintro _ ⟨x, hx, rfl⟩
  refine mem_multidegreePart_of_shift fun ψ g hg ↦ ?_
  obtain ⟨f, hf, hfv⟩ := hP.exists_shiftMap hU hA hZ S
    fun j ↦ QuotientAddGroup.mk (ψ (σ.symm j))
  have hcomm : g ∘ₗ e = e ∘ₗ f :=
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, he, hg, hfv, he]
      exact hP.vector_eq_of_isDiffeomorphic hZ (W.isDiffeomorphic_degreeShift_relabel L
        (componentDegree_relabelling L σ hσ fun i ↦ QuotientAddGroup.mk (ψ i))).symm
  refine (LinearMap.congr_fun hcomm x).trans ?_
  rw [LinearMap.comp_apply, hx _ _ f (S.isDegreeCylinder_degreeCylinder _) hf, map_smul]
  congr 1
  rw [degreeFactor, degreeFactor, ← Equiv.sum_comp σ]
  simp

/-- **Relabellings carry multidegrees along the components**, for graded state spaces. -/
theorem map_gradedMultidegreePart_relabel_le (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    (L : Relabelling S T) (σ : Fin T.numComponents ≃ Fin S.numComponents)
    (hσ : ∀ i, L.toDiffeomorph (S.basePoint (σ i)) = T.basePoint i)
    {F : gradedStateSpace P S →ₗ[ℂ] gradedStateSpace P T}
    (hF : IsGradedStateSpaceMap P (S.identityCylinder.relabel L) F)
    (k : Fin S.numComponents → ℤ) :
    (gradedMultidegreePart P S k).map F ≤ gradedMultidegreePart P T (fun i ↦ k (σ i)) := by
  have hZ := existsUnique_isZValue_of_not_dvd hr
  have hU : ∀ (S T : DecoratedSurface r) (W : DecoratedCobordism (empty r) S)
      (M : DecoratedCobordism S T) C C',
      IsComposite W M C → IsComposite W M C' → C.IsDiffeomorphic C' :=
    fun _ _ _ _ _ _ h h' ↦ h.isDiffeomorphic h'
  rw [gradedMultidegreePart, gradedMultidegreePart, Equiv.sum_comp σ k]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨e, -, he⟩ := hP.exists_isStateSpaceMap_relabel hZ hU
    (L.sumRight (gradingSphere r (-∑ i, k i)))
  have key : F ∘ₗ DirectSum.lof ℂ ℤ _ (∑ i, k i) = DirectSum.lof ℂ ℤ _ (∑ i, k i) ∘ₗ e :=
    LinearMap.ext_on_range universalSpace.span_vector fun W ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, he]
      refine hF.apply_relabel L (fun m I K hI hK ↦ ?_) _ W
      exact hK.isDiffeomorphic ((isDisjointUnion_identityCylinder S _).relabel L (L.sumRight _)
        (fun _ ↦ rfl) fun _ ↦ rfl) (isDiffeomorphic_refl _)
          (IsMappingCylinder.isDiffeomorphic hI (isIdentity_identityCylinder _))
  refine ⟨e x, ?_, (LinearMap.congr_fun key x).symm⟩
  let σ' : Fin (T.disjointUnion (gradingSphere r (-∑ i, k i))).numComponents ≃
      Fin (S.disjointUnion (gradingSphere r (-∑ i, k i))).numComponents :=
    finSumFinEquiv.symm.trans ((σ.sumCongr (Equiv.refl _)).trans finSumFinEquiv)
  have hσ' : ∀ x, σ' (finSumFinEquiv x) = finSumFinEquiv (Sum.map σ id x) := fun x ↦
    congrArg (fun y ↦ finSumFinEquiv (Sum.map σ id y)) (finSumFinEquiv.symm_apply_apply x)
  have h := hP.map_multidegreePart_relabel_le hr _ σ' (fun i ↦ ?_) he
    (Fin.append k fun _ ↦ -∑ i, k i) ⟨x, hx, rfl⟩
  · have e' : (fun i ↦ Fin.append k (fun _ ↦ -∑ i, k i) (σ' i)) =
        Fin.append (fun i ↦ k (σ i)) fun _ ↦ -∑ i, k i := by
      funext i
      obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i <;> rw [hσ'] <;> simp
    show e x ∈ multidegreePart P _ _
    rw [← e']
    exact h
  · obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective i
    show Sum.map L.toDiffeomorph id (Sum.map S.basePoint _ (finSumFinEquiv.symm (σ' _))) =
      Sum.map T.basePoint _ (finSumFinEquiv.symm (finSumFinEquiv y))
    rw [hσ', Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases y with a | b
    exacts [congrArg Sum.inl (hσ a), rfl]

/-- **Relabellings carry multidegrees along the components** onto. -/
theorem map_gradedMultidegreePart_relabel (hr : ¬ 4 ∣ r) (hP : IsStatePairing P)
    (L : Relabelling S T) (σ : Fin T.numComponents ≃ Fin S.numComponents)
    (hσ : ∀ i, L.toDiffeomorph (S.basePoint (σ i)) = T.basePoint i)
    {F : gradedStateSpace P S →ₗ[ℂ] gradedStateSpace P T}
    (hF : IsGradedStateSpaceMap P (S.identityCylinder.relabel L) F)
    {F' : gradedStateSpace P T →ₗ[ℂ] gradedStateSpace P S}
    (hF' : IsGradedStateSpaceMap P (T.identityCylinder.relabel L.symm) F')
    (hFF' : ∀ y, F (F' y) = y) (k : Fin S.numComponents → ℤ) :
    (gradedMultidegreePart P S k).map F = gradedMultidegreePart P T (fun i ↦ k (σ i)) := by
  refine le_antisymm (hP.map_gradedMultidegreePart_relabel_le hr L σ hσ hF k) fun y hy ↦ ?_
  have hσ' : ∀ i, L.symm.toDiffeomorph (T.basePoint (σ.symm i)) = S.basePoint i := fun i ↦ by
    show L.toDiffeomorph.symm _ = _
    rw [← hσ, Equiv.apply_symm_apply, Diffeomorph.symm_apply_apply]
  have h := hP.map_gradedMultidegreePart_relabel_le hr L.symm σ.symm hσ' hF'
    (fun i ↦ k (σ i)) ⟨y, hy, rfl⟩
  simp only [Equiv.apply_symm_apply] at h
  exact ⟨F' y, h, hFF' y⟩

end IsStatePairing

end Canon

end
