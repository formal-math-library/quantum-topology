/-
Scalar operators of mapping cylinders in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Graded
import Canon.Bridge.Proofs.CGP.State.Johnson.ShiftScalar
import Canon.Lemmas.CGP.RightUnit
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CylinderSum

/-!
# Scalar operators of mapping cylinders through a translation

Let a degree shift of a cobordism `M` be a mapping cylinder of a diffeomorphism of a connected
decorated surface, read as a relabelling `K` of the translated surface.  If the morphism `𝕍(M)`
is a scalar in one degree, then relabelling by `K` beside the grading sphere of that degree
multiplies all values of the other part of the library by one scalar: the shift of a connected surface beside
a grading sphere is a scalar itself.

## Main results

* `CGP.IsTranslation.isDiffeomorphic_degreeShift`: translation and degree shifts.
* `CGP.IsMonoidalTranslation.exists_relabel_eq_mul`: scalar operators give scalar relabellings.
-/

noncomputable section

open scoped Manifold ContDiff
open CategoryTheory
open Canon.DecoratedCobordism (IsComposite isDiffeomorphic_refl)
open Canon.DecoratedSurface (Relabelling gradingSphere)

namespace CGP

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}

/-- A translation which takes degree cylinders to the degree cylinders of the negated degrees
takes the shift of a cobordism to the negated shift of its image. -/
theorem IsTranslation.isDiffeomorphic_degreeShift (hF : IsTranslation F)
    (hD : ∀ (S : DecoratedSurface r) φ (C : DecoratedCobordism S S), C.IsDegreeCylinder φ →
      (F C).IsDiffeomorphic (S.toOther.degreeCylinder fun i => -φ i))
    {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (φ : Fin T.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    (F (M.degreeShift φ)).IsDiffeomorphic ((F M).degreeShift fun i => -φ i) := by
  obtain ⟨C, hC, hgl⟩ := DecoratedCobordism.exists_isDegreeCylinder_isGluing T φ
  exact ((hF.composite (hgl S M)).of_isDiffeomorphic (isDiffeomorphic_refl _) (hD T φ C hC)
    (isDiffeomorphic_refl _)).isDiffeomorphic
      (Canon.DecoratedCobordism.isComposite_degreeCylinder _ _)

namespace IsMonoidalTranslation

variable (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (hr : ¬ 4 ∣ r)
  {J : ∀ k : ℤ, Canon.DecoratedCobordism (sphere r k).toOther (gradingSphere r (-k))}
  (hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
    ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
        Canon.decoratedStateSpace P (B.disjointUnion (gradingSphere r (-k))),
      Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (J k)) g.toLinearMap)

include hF hP hr hJ in
/-- A morphism `𝕍(M)` which is a scalar in one degree makes relabelling beside the grading
sphere of that degree a scalar, for the relabelling of any diffeomorphism of whose mapping
cylinders a degree shift of `M` is one. -/
theorem exists_relabel_eq_mul
    (hcyl : ∀ {A B : DecoratedSurface r} (M : DecoratedCobordism A B)
      (φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier), M.IsMappingCylinder φ →
        ∀ L : Relabelling A.toOther B.toOther, L.toDiffeomorph = φ →
          (F M).IsDiffeomorphic (A.toOther.identityCylinder.relabel L))
    (hD : ∀ (S : DecoratedSurface r) φ (C : DecoratedCobordism S S), C.IsDegreeCylinder φ →
      (F C).IsDiffeomorphic (S.toOther.degreeCylinder fun i => -φ i))
    {S : DecoratedSurface r} [ConnectedSpace S.surface.carrier]
    {M : DecoratedCobordism S S} {φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hM : (M.degreeShift φ).IsMappingCylinder g) (K : Relabelling S.toOther S.toOther)
    (hK : K.toDiffeomorph = g) {L : GradedStateSpace S ⟶ GradedStateSpace S}
    (hL : IsGradedStateMap M L) (m : ℤ) {c : ℂ}
    (hc : ∀ x : StateSpace r (S.sum (sphere r (-m))), (L m).hom x = c • x) :
    ∃ c' : ℂ, ∀ (W : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
        (S.toOther.disjointUnion (gradingSphere r (- -m)))) N,
      P _ N (W.relabel (K.sumRight (gradingSphere r (- -m)))) = c' * P _ N W := by
  have hU : ∀ {S T U : Canon.DecoratedSurface r} (M : Canon.DecoratedCobordism S T)
      (N : Canon.DecoratedCobordism T U) K K', IsComposite M N K → IsComposite M N K' →
        K.IsDiffeomorphic K' := fun _ _ _ _ h h' => h.isDiffeomorphic h'
  have : Subsingleton (Fin S.numComponentsB) := ⟨fun i j => by
    obtain ⟨k, -, hk⟩ := S.existsUnique_base (S.base i)
    rw [hk i mem_connectedComponent, hk j (by
      rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _)]⟩
  obtain ⟨a, ha⟩ : ∃ a, φ = fun _ => a := by
    rcases isEmpty_or_nonempty (Fin S.numComponentsB) with h | ⟨⟨i⟩⟩
    · exact ⟨0, funext fun i => h.elim i⟩
    · exact ⟨φ i, funext fun j => congrArg φ (Subsingleton.elim j i)⟩
  subst ha
  obtain ⟨⟨I, X, hI, hX⟩, hmap⟩ := hL m
  obtain ⟨g₀, hg₀, hg₀L⟩ := hmap I X hI hX
  obtain ⟨f, hf⟩ := hP.exists_isStateSpaceMap_of_not_dvd hr
    ((F M).disjointSum (gradingSphere r (- -m)).identityCylinder)
  have hfc : ∀ y, f y = c • y := fun y => by
    obtain ⟨x, rfl⟩ := (hF.degreeEquiv hP hr hJ S m).surjective y
    refine (LinearMap.congr_fun (hF.degreeEquiv_comp hP hr hJ hI hX hg₀ hf) x).symm.trans ?_
    rw [LinearMap.comp_apply, ← hg₀L, hc, map_smul, LinearEquiv.coe_coe]
  obtain ⟨q, hq⟩ := hP.exists_vector_degreeShift_left hr (A := S.toOther) (- -m) (-a)
  let D : Canon.DecoratedCobordism S.toOther S.toOther := S.toOther.degreeCylinder fun _ => -a
  obtain ⟨d, hd, hdW⟩ := hP.exists_shiftMap hU
    (fun _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ =>
      IsComposite.isDiffeomorphic_assoc (fun h h' => h.isDiffeomorphic h') h₁ h₂ h₃ h₄)
    (Canon.DecoratedCobordism.existsUnique_isZValue_of_not_dvd hr)
    (S.toOther.disjointUnion (gradingSphere r (- -m))) (Fin.append (fun _ => -a) 0)
  have hdq : ∀ y, d y = q • y := LinearMap.congr_fun (f := d) (g := q • LinearMap.id)
    (LinearMap.ext_on_range Canon.universalSpace.span_vector fun W => by
      rw [hdW, LinearMap.smul_apply, LinearMap.id_apply, hq])
  have hKD : IsComposite (F M) D (S.toOther.identityCylinder.relabel K) :=
    (Canon.DecoratedCobordism.isComposite_degreeCylinder (F M) _).of_isDiffeomorphic
      (isDiffeomorphic_refl _) (isDiffeomorphic_refl _)
      ((hF.toIsTranslation.isDiffeomorphic_degreeShift hD M fun _ => a).symm.trans
        (hcyl _ _ hM K hK))
  obtain ⟨e, he, heW⟩ := hP.exists_isStateSpaceMap_relabel_equiv hr
    (K.sumRight (gradingSphere r (- -m)))
  have hfe : e.toLinearMap = d ∘ₗ f := hP.isStateSpaceMap_comp_of_not_dvd hr
    (hKD.disjointUnion
      (Canon.DecoratedCobordism.isComposite_identityCylinder (gradingSphere r (- -m)).identityCylinder)
      (Canon.DecoratedCobordism.isDisjointUnion_disjointSum _ _)
      ((Canon.DecoratedCobordism.degreeShift_zero (gradingSphere r (- -m)).identityCylinder) ▸
        S.toOther.isDisjointUnion_degreeCylinder (gradingSphere r (- -m)) (fun _ => -a) 0)
      ((Canon.DecoratedSurface.isDisjointUnion_identityCylinder S.toOther _).relabel K _
        (fun _ => rfl) fun _ => rfl))
    hf hd he
  refine ⟨q * c, fun W N => ?_⟩
  have h := congrArg (Canon.universalSpace.evaluate N)
    (LinearMap.congr_fun hfe (Canon.universalSpace.vector (P _) W))
  rw [LinearEquiv.coe_coe, heW, LinearMap.comp_apply, hfc, hdq, smul_smul, map_smul,
    Canon.universalSpace.evaluate_vector, Canon.universalSpace.evaluate_vector, smul_eq_mul] at h
  exact h

end IsMonoidalTranslation

end CGP

end
