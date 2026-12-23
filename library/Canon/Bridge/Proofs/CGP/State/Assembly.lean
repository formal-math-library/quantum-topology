/-
Monoidality of the graded theory from a translation of decorated cobordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Functor.Transfer
import Canon.Bridge.Proofs.CGP.State.Functor.Unit
import Canon.Bridge.Proofs.CGP.State.MonoidalTransfer
import Canon.Bridge.Proofs.CGP.State.Product.Core
import Canon.Bridge.Proofs.CGP.State.SphereAdaptor
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Functor.MonoidalAssembly

/-!
# Monoidality of the graded theory from a translation

A translation of decorated cobordisms that keeps identities, unions, mapping cylinders and degree
shifts, together with the scalars by which the images of the pants and of the unit ball act on
those of the other part of the library, carries the monoidal functor of the other part of the library to the graded
vector spaces of this one.

## Main results

* `CGP.IsMonoidalTranslation.exists_monoidal_gradedStateSpace`.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct DirectSum
open CategoryTheory MonoidalCategory GradedObject.Monoidal
open Canon.DecoratedCobordism (IsComposite ActsAs isDiffeomorphic_refl)
open Canon.DecoratedSurface (Relabelling gradingSphere)

namespace CGP.IsMonoidalTranslation

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]
  {F : ∀ ⦃S T : DecoratedSurface r⦄, DecoratedCobordism S T →
    Canon.DecoratedCobordism S.toOther T.toOther} {P : Canon.StatePairing r}
  (hF : IsMonoidalTranslation F) (hP : Canon.IsStatePairing P) (h4 : ¬ 4 ∣ r)

/-- The isomorphism in one degree is the vector of the sphere part. -/
theorem degreeEquiv_eq_spherePart (S : DecoratedSurface r) (m : ℤ)
    (hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
      ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
          Canon.decoratedStateSpace P (B.disjointUnion (gradingSphere r (-k))),
        Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (sphereAdaptor r k))
          g.toLinearMap) (x : StateSpace r (S.sum (sphere r (-m)))) :
    hF.degreeEquiv hP h4 hJ S m x = hF.spherePart hP h4 (sphereAdaptor r) S (-m) x := by
  have e₁ : (hP.exists_isStateSpaceMap_relabel_equiv h4
      (S.toOtherSum (sphere r (-m)))).choose.toLinearMap =
        hP.relabelSpace h4 (S.toOtherSum (sphere r (-m))) :=
    Canon.IsStatePairing.isStateSpaceMap_unique (isDiffeomorphic_refl _)
      (hP.exists_isStateSpaceMap_relabel_equiv h4 _).choose_spec.1
      (hP.isStateSpaceMap_inducedMap h4 _)
  have e₂ : (hJ (-m) S.toOther).choose.toLinearMap =
      hP.inducedMap h4 (S.toOther.identityCylinder.disjointSum (sphereAdaptor r (-m))) :=
    Canon.IsStatePairing.isStateSpaceMap_unique (isDiffeomorphic_refl _)
      (hJ (-m) S.toOther).choose_spec (hP.isStateSpaceMap_inducedMap h4 _)
  rw [spherePart, ← e₁, ← e₂]
  rfl

include hF h4 in
/-- **Monoidality of the graded theory**, from a translation, the negation of degree shifts and
the scalars of the pants and of the unit ball. -/
theorem exists_monoidal_gradedStateSpace
    (hcyl : ∀ {A B : DecoratedSurface r} (M : DecoratedCobordism A B)
      (φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier), M.IsMappingCylinder φ →
        ∀ L : Relabelling A.toOther B.toOther, L.toDiffeomorph = φ →
          (F M).IsDiffeomorphic (A.toOther.identityCylinder.relabel L))
    (hshift : ∀ {E U : DecoratedSurface r} [IsEmpty E.surface.carrier]
      (φ : Fin U.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (M : DecoratedCobordism E U),
      (Translation.state F (M.degreeShift φ)).IsDiffeomorphic
        ((Translation.state F M).degreeShift fun i => -φ i))
    (hscalar : ∀ P : Canon.StatePairing r, Canon.IsStatePairing P →
      ∃ (c : ℤ → ℤ → ℂ) (β : ℂ), (∀ k l, c k l ≠ 0) ∧
        (∀ k l m, c k l * c (k + l) m = c l m * c k (l + m)) ∧
        (∀ k, c k 0 = c 0 0) ∧ (∀ l, c 0 l = c 0 0) ∧ c 0 0 * β = 1 ∧
        (∀ (k l j : ℤ) (h : j = k + l)
          (p : DecoratedCobordism ((sphere r k).sum (sphere r l)) (sphere r j)),
          p.IsPants k l j h → ∀ Q : Canon.DecoratedCobordism
              ((gradingSphere r (-k)).disjointUnion (gradingSphere r (-l))) (gradingSphere r (-j)),
            Q.IsPants (-k) (-l) → ∀ K L,
              IsComposite ((F p).relabelIn ((sphere r k).toOtherSum (sphere r l)).symm)
                  (sphereAdaptor r j) K →
                IsComposite ((sphereAdaptor r k).disjointSum (sphereAdaptor r l)) Q L →
                  ActsAs P (c (-k) (-l)) K L) ∧
        ∀ B : DecoratedCobordism (DecoratedSurface.empty r) (sphere r 0), B.IsUnitBall →
          ∀ C, IsComposite (Translation.state F B) (sphereAdaptor r 0) C →
            ∀ B' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
                (gradingSphere r (-0)), B'.IsUnitBall →
              Canon.universalSpace.vector (P (gradingSphere r (-0))) C =
                β • Canon.universalSpace.vector (P (gradingSphere r (-0))) B') :
    ∃ (map : ∀ {S T : DecoratedSurface r}, DecoratedCobordism S T →
        (GradedStateSpace S ⟶ GradedStateSpace T))
      (μ : ∀ S T : DecoratedSurface r,
        GradedStateSpace S ⊗ GradedStateSpace T ≅ GradedStateSpace (S.sum T))
      (u₀ : 𝟙_ (GradedObject ℤ (ModuleCat.{1} (ULift.{1} ℂ))) ≅
        GradedStateSpace (DecoratedSurface.empty r)),
      (∀ S : DecoratedSurface r,
        GradedObject.isFiniteDimensional ℤ (ULift.{1} ℂ) (GradedStateSpace S)) ∧
      (∀ {S T : DecoratedSurface r} (M : DecoratedCobordism S T), IsGradedStateMap M (map M)) ∧
      (∀ S T : DecoratedSurface r, IsTensorMap S T (μ S T).hom) ∧
      IsUnitMap u₀.hom ∧
      IsMonoidalCobordismFunctor GradedStateSpace map μ u₀ ∧
      ∀ (S T : DecoratedSurface r) (k : Fin S.numComponentsB → ℤ)
        (k' : Fin T.numComponentsB → ℤ) (d : ℤ) (h : ∑ i, k i + ∑ i, k' i = d)
        (h' : ∑ i, Fin.append k k' i = d),
        Submodule.span ℂ
            {z : StateSpace r ((S.sum T).sum (sphere r (-d))) |
              ∃ x ∈ gradedMultidegreePart S k (∑ i, k i) rfl,
              ∃ y ∈ gradedMultidegreePart T k' (∑ i, k' i) rfl,
                (ιTensorObj (GradedStateSpace S) (GradedStateSpace T)
                  (∑ i, k i) (∑ i, k' i) d h ≫ (μ S T).hom d).hom (x ⊗ₜ[ULift.{1} ℂ] y) = z} =
          gradedMultidegreePart (S.sum T) (Fin.append k k') d h' := by
  obtain ⟨P, hP⟩ := Canon.exists_isStatePairing_of_not_dvd (r := r) h4
  obtain ⟨Pt, u, hPt, hu, hfin, hmon⟩ := hP.exists_isMonoidalFunctor_of_not_dvd h4
  obtain ⟨c, β, hc, hcc, hcr, hcl, hcβ, hpants, hball⟩ := hscalar P hP
  have hJ : ∀ (k : ℤ) (B : Canon.DecoratedSurface r),
      ∃ g : Canon.decoratedStateSpace P (B.disjointUnion (sphere r k).toOther) ≃ₗ[ℂ]
          Canon.decoratedStateSpace P (B.disjointUnion (gradingSphere r (-k))),
        Canon.IsStateSpaceMap P (B.identityCylinder.disjointSum (sphereAdaptor r k))
          g.toLinearMap :=
    fun k B ↦ exists_linearEquiv_sphereAdaptor h4 hP k B
  let E := fun S : DecoratedSurface r ↦ hF.totalEquiv hP h4 hJ S
  obtain ⟨μ, ε, hμ, hε, hfun, hfd, hspan⟩ := exists_monoidalTransfer hmon hPt E
    (fun S m x ↦ hF.exists_totalEquiv_lof hP h4 hJ m x)
    (map := fun {_ _} M ↦ hF.gradedMap hP h4 hJ M) (Φ := F)
    (fun M G hG ↦ hF.isTotal_gradedMap hP h4 hJ M hG)
    (fun _ _ _ h ↦ hF.union h) hcyl
    (fun S k m hm ↦ hF.map_gradedMultidegreePart_totalEquiv hP h4 hJ hshift k m hm)
    h4 hP hu (hF.isCobordismFunctor_gradedMap hP h4 hJ) hc hcl hcr hcβ hcc
  refine ⟨fun {_ _} M ↦ hF.gradedMap hP h4 hJ M, μ, ε, hfd,
    fun M ↦ hF.isGradedStateMap_gradedMap hP h4 hJ M, fun S T ↦ ?_, ?_, hfun, hspan⟩
  · intro m n j h
    have hJinj : ∀ B : Canon.DecoratedSurface r, Function.Injective
        (hP.inducedMap h4 (B.identityCylinder.disjointSum (sphereAdaptor r (-j)))) := fun B ↦ by
      obtain ⟨g, hg⟩ := hJ (-j) B
      rw [Canon.IsStatePairing.isStateSpaceMap_unique (isDiffeomorphic_refl _)
        (hP.isStateSpaceMap_inducedMap h4 _) hg]
      exact g.injective
    obtain ⟨p, hp, hpeq⟩ := hF.exists_isPantsProduct hP h4 (sphereAdaptor r) (S := S) (T := T)
      (c := c (- -m) (- -n)) hcyl hJinj (fun h p ↦ hpants (-m) (-n) (-j) h p)
      (by rw [← h, neg_add]) (hPt S.toOther T.toOther).1
    refine ⟨p, hp, fun x y ↦ ?_⟩
    refine DirectSum.of_injective (β := fun i : ℤ ↦ StateSpace r ((S.sum T).sum (sphere r (-i)))) j
      ((E (S.sum T)).injective ((hμ S T m n j h x y).trans ?_))
    let t := S.toOtherSum T
    obtain ⟨I, K, f, hI, hK, hf, hG⟩ :=
      (RelabelProduct.isMap_relabelMap hmon t.symm) (-j)
    have hfeq : f = hP.relabelSpace h4 (t.symm.sum (Relabelling.refl _)) :=
      Canon.IsStatePairing.isStateSpaceMap_unique
        ((hK.isDiffeomorphic_disjointSum.trans ((isDiffeomorphic_refl _).disjointSum
          ((hI.isDiffeomorphic (Canon.DecoratedSurface.isIdentity_identityCylinder _)).trans
            (Canon.DecoratedCobordism.isDiffeomorphic_relabel_of_eq _ (Relabelling.refl _)
              fun _ ↦ rfl).symm))).trans
          ((Canon.DecoratedCobordism.isDiffeomorphic_disjointSum_relabel _ _ _ _).trans
            ((Canon.DecoratedSurface.isDisjointUnion_identityCylinder _
              _).isDiffeomorphic_disjointSum.symm.relabel _)))
        hf (hP.isStateSpaceMap_inducedMap h4 _)
    have key := congrArg (RelabelProduct.relabelMap hmon t.symm) (hpeq x y)
    rw [hG, hfeq, hP.relabelSpace_relabelSpace, hP.relabelSpace_of_eq h4 _ (by
        rintro (z | z)
        exacts [congrArg Sum.inl (t.toDiffeomorph.symm_apply_apply z), rfl]),
      LinearMap.id_apply, map_smul] at key
    show _ = E (S.sum T) (DirectSum.lof ℂ ℤ _ j (p x y))
    rw [RelabelProduct.product_apply, hF.totalEquiv_lof, hF.totalEquiv_lof, hF.totalEquiv_lof,
      hF.degreeEquiv_eq_spherePart, hF.degreeEquiv_eq_spherePart, hF.degreeEquiv_eq_spherePart]
    simpa only [neg_neg] using key.symm
  · obtain ⟨B₁⟩ := UnitBall.nonempty_model
    refine ⟨⟨B₁.cobordism r 0, B₁.ι, B₁.isSpaceModel,
      ⟨1 / 8, by norm_num, fun v hv x ↦ (B₁.ι_outCollar v hv x).trans (by
        rw [spherePoint, zero_add])⟩, B₁.image_figure_graph, rfl⟩, fun I B X hI hB hX ↦ ?_⟩
    obtain ⟨B', hB'⟩ : ∃ B' : Canon.DecoratedCobordism (Canon.DecoratedSurface.empty r)
        (gradingSphere r (-0)), B'.IsUnitBall := Canon.DecoratedCobordism.exists_isUnitBall r
    obtain ⟨C, hC⟩ := Canon.DecoratedCobordism.exists_isComposite (Translation.state F B)
      (sphereAdaptor r 0)
    refine DirectSum.of_injective
      (β := fun i : ℤ ↦ StateSpace r ((DecoratedSurface.empty r).sum (sphere r (-i)))) 0
      ((E (DecoratedSurface.empty r)).injective (hε.trans ?_))
    exact (hF.totalEquiv_unit hP h4 hJ hu hI hX hC hB' (hball B hB C hC B' hB')
      (RelabelProduct.isMap_relabelMap hmon _)).symm

end CGP.IsMonoidalTranslation

end
