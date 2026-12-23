import Canon.Lemmas.Cluster.TorusGluingField

/-!
# Copies of the torus glued along automorphisms of the torus

In a scheme glued from copies of the split torus `(G_m)^I`, a copy whose coordinates are, on
the copy of the root, the images of the coordinates under a ring automorphism of the ring of
Laurent polynomials is carried to the copy of the root by the corresponding automorphism of the
torus.  If this holds for every copy, the scheme is the torus.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The map of the torus `(G_m)^I` induced by a ring homomorphism `ψ` of the ring of Laurent
polynomials pulls the rational function of a Laurent polynomial `r` back to that of `ψ r`. -/
theorem torus.functionFieldPullback_specMap_algebraMap
    (ψ : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ))
    [IsOpenImmersion (Spec.map (CommRingCat.ofHom ψ))] (r : AddMonoidAlgebra ℤ (I → ℤ)) :
    (Spec.map (CommRingCat.ofHom ψ)).functionFieldPullback.hom
        (algebraMap (AddMonoidAlgebra ℤ (I → ℤ)) (torus I).functionField r) =
      algebraMap (AddMonoidAlgebra ℤ (I → ℤ)) (torus I).functionField (ψ r) := by
  rw [MonomialGluing.algebraMap_eq_germ, MonomialGluing.algebraMap_eq_germ,
    ← MonomialGluing.appTop_germ]
  congr 1
  change ((Scheme.ΓSpecIso _).inv ≫ (Spec.map (CommRingCat.ofHom ψ)).appTop) r = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

/-- In a scheme glued from copies of the torus `(G_m)^I`, if the coordinates of the copy of `v`
are, on the copy of the root, the images of the coordinates under a ring automorphism `σ` of
the ring of Laurent polynomials (so the birational map between the two copies is an
automorphism of the torus), then the chart of `v` is the chart of the root composed with this
automorphism of the torus. -/
theorem IsTorusGluing.eq_specMap_comp_of_ringEquiv {V : Type} {root : V}
    {c : V → I → (torus I).functionField} {X : Scheme.{0}} {ι : V → (torus I ⟶ X)}
    (h : IsTorusGluing root c X ι) (v : V)
    (σ : AddMonoidAlgebra ℤ (I → ℤ) ≃+* AddMonoidAlgebra ℤ (I → ℤ))
    (hσ : ∀ i, c v i = algebraMap (AddMonoidAlgebra ℤ (I → ℤ)) (torus I).functionField
      (σ (AddMonoidAlgebra.single (Pi.single i 1) 1))) :
    ι v = Spec.map (CommRingCat.ofHom (σ.symm : AddMonoidAlgebra ℤ (I → ℤ) →+*
      AddMonoidAlgebra ℤ (I → ℤ))) ≫ ι root := by
  obtain ⟨_, _, -, hcoord, hmax⟩ := h
  have hiso : IsIso (Spec.map (CommRingCat.ofHom (σ.symm : AddMonoidAlgebra ℤ (I → ℤ) →+*
      AddMonoidAlgebra ℤ (I → ℤ)))) := by
    have : IsIso (CommRingCat.ofHom (σ.symm : AddMonoidAlgebra ℤ (I → ℤ) →+*
        AddMonoidAlgebra ℤ (I → ℤ))) :=
      (RingEquiv.toCommRingCatIso σ.symm).isIso_hom
    infer_instance
  have htop : IsIso (⊤ : (torus I).Opens).ι := (torus I).topIso.isIso_hom
  have hbij : Function.Bijective (ι v).functionFieldPullback.hom := by
    have : IsIso (ι v).functionFieldPullback := by
      unfold Scheme.Hom.functionFieldPullback
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (ι v).functionFieldPullback
  have key := hmax v root ⊤ ((⊤ : (torus I).Opens).ι ≫ Spec.map (CommRingCat.ofHom
    (σ.symm : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ)))) fun F => ?_
  · rw [← cancel_epi (⊤ : (torus I).Opens).ι, key, Category.assoc]
  · let e : X.functionField ≃+* (torus I).functionField :=
      RingEquiv.ofBijective (ι v).functionFieldPullback.hom hbij
    have hfg : (((⊤ : (torus I).Opens).ι ≫ Spec.map (CommRingCat.ofHom
        (σ.symm : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ)))
          ).functionFieldPullback.hom.comp (ι root).functionFieldPullback.hom).comp
        (e.symm : (torus I).functionField →+* X.functionField) =
        (⊤ : (torus I).Opens).ι.functionFieldPullback.hom := by
      refine torus.ringHom_ext fun i => ?_
      obtain ⟨F, hF, hF'⟩ := hcoord v i
      have hsymm : e.symm (torus.coordinate i) = F := by
        rw [RingEquiv.symm_apply_eq]
        exact hF.symm
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
      rw [hsymm, hF', hσ, GluedComparison.functionFieldPullback_comp_apply,
        torus.functionFieldPullback_specMap_algebraMap]
      simp only [RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
      rfl
    have h1 := RingHom.congr_fun hfg (e F)
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] at h1
    exact h1

/-- A scheme glued from copies of the torus `(G_m)^I` along automorphisms of the torus is the
torus: if the coordinates of every copy are, on the copy of the root, the images of the
coordinates under a ring automorphism of the ring of Laurent polynomials, then the chart of the
root is an isomorphism. -/
theorem IsTorusGluing.isIso_of_forall_ringEquiv {V : Type} {root : V}
    {c : V → I → (torus I).functionField} {X : Scheme.{0}} {ι : V → (torus I ⟶ X)}
    (h : IsTorusGluing root c X ι)
    (σ : V → AddMonoidAlgebra ℤ (I → ℤ) ≃+* AddMonoidAlgebra ℤ (I → ℤ))
    (hσ : ∀ v i, c v i = algebraMap (AddMonoidAlgebra ℤ (I → ℤ)) (torus I).functionField
      (σ v (AddMonoidAlgebra.single (Pi.single i 1) 1))) :
    IsIso (ι root) := by
  have hfac := fun v => h.eq_specMap_comp_of_ringEquiv v (σ v) (hσ v)
  obtain ⟨_, himm, hcover, -, -⟩ := h
  have := himm root
  refine isIso_of_isOpenImmersion_of_opensRange_eq_top (ι root) (top_le_iff.1 ?_)
  rw [← hcover]
  refine iSup_le fun v => ?_
  rintro x ⟨y, rfl⟩
  refine ⟨Spec.map (CommRingCat.ofHom ((σ v).symm : AddMonoidAlgebra ℤ (I → ℤ) →+*
    AddMonoidAlgebra ℤ (I → ℤ))) y, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← hfac v]

end CoordinateSeed

end Cluster
