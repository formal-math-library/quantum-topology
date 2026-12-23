import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineProduct
import Canon.Lemmas.DerivedGeometry.Laft.PolynomialSpec
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Invariance
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Lemmas.FurtherNotions.DerivedAlgebras.AffineSchemeFinite
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack

/-!
# Products of affine spaces

A prestack corepresented by an algebra is a scheme almost of finite type if the spectrum of the
algebra is locally almost of finite type.  So the product of two affine spaces is one.

## Main results

* `DerivedGeometry.Prestack.isSchemeAlmostFiniteType_of_isStronglyInitial`
* `DerivedGeometry.Prestack.isSchemeAlmostFiniteType_affineSpace_prod`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- A prestack with an initial point is a scheme almost of finite type if the spectrum of the
algebra of this point is locally almost of finite type. -/
theorem isSchemeAlmostFiniteType_of_isStronglyInitial {Z : Prestack k} {z : Z.points _⦋0⦌}
    (hz : IsStronglyInitial z) {A : (animatedAlgebras k) _⦋0⦌} (hA : Z.proj.app _ z = A)
    (h : (Spec A).IsLocallyAlmostOfFiniteType) : Z.IsSchemeAlmostFiniteType := by
  have := animatedAlgebras.quasicategory k
  have hs := AffineOpenPoints.isStronglyInitial_identityPoint A
  obtain ⟨f, hf, hfz⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial (Spec A).property
    Z.proj hz (Spec.identityPoint A) ((Spec.proj_identityPoint A).trans hA.symm)
  let e : Z ⟶ Spec A := ObjectProperty.homMk (Over.homMk f hf)
  have he : IsEquivalence (Hom.points e) := SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    Z.property (Spec A).property f hf hz (hfz.symm ▸ hs)
  obtain ⟨-, -, X₀, hX₀, hsep⟩ :=
    (FurtherNotions.DerivedAlgebras.isSchemeAlmostFiniteType_spec_iff A).2 h
  obtain ⟨e₀, he₀⟩ := (exists_isUnderlyingScheme_iff
    (FurtherTheorems.PerfectStacks.isPointwiseEquivalence_of_isEquivalence e he)).2 ⟨_, hsep.1⟩
  refine ⟨⟨FurtherNotions.isDerivedStack_of_isStronglyInitial Z.property hz, 1,
    fun _ => Set.univ, fun _ => ⟨fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩,
      ⟨z, fun _ => trivial⟩, fun n σ hσ => ?_⟩, fun x _ => ⟨0, trivial⟩⟩,
    FurtherNotions.DerivedAlgebras.isLocallyAlmostOfFiniteType_of_isEquivalence e he h,
    X₀, e₀, he₀, hsep.2⟩
  obtain ⟨τ, hτ⟩ := hz n (σ ≫ (InfinityCat.fullSubcomplex Z.points Set.univ).ι)
    (congrArg Subtype.val hσ)
  exact AffineOpens.exists_extension_of_mem σ τ hτ

/-- **The product of two affine spaces** is a scheme almost of finite type. -/
theorem isSchemeAlmostFiniteType_affineSpace_prod (m n : ℕ) :
    (fibreProduct (toPoint (Spec (discreteVertex (CommAlgCat.of k (MvPolynomial (Fin m) k)))))
      (toPoint (Spec (discreteVertex
        (CommAlgCat.of k (MvPolynomial (Fin n) k)))))).IsSchemeAlmostFiniteType :=
  let ⟨_, hz, hA⟩ := exists_isStronglyInitial_fibreProduct_toPoint
    (inferInstanceAs (Module.Flat k (MvPolynomial (Fin m) k)))
    (AffineOpenPoints.isStronglyInitial_identityPoint _) (Spec.proj_identityPoint _)
    (AffineOpenPoints.isStronglyInitial_identityPoint _) (Spec.proj_identityPoint _)
  let e : MvPolynomial (Fin (n + m)) k ≃ₐ[k]
      MvPolynomial (Fin m) k ⊗[k] MvPolynomial (Fin n) k :=
    (MvPolynomial.renameEquiv k finSumFinEquiv.symm).trans
      ((MvPolynomial.sumAlgEquiv k (Fin n) (Fin m)).trans
        ((MvPolynomial.algebraTensorAlgEquiv k (MvPolynomial (Fin m) k)).symm.restrictScalars k))
  let ⟨I⟩ := (isInvertibleEdge_edgeMk_of_isIso (CommAlgCat.isoMk e).hom).nonempty_invStruct
  isSchemeAlmostFiniteType_of_isStronglyInitial hz hA (isLocallyAlmostOfFiniteType_spec_of_invStruct
    (I.map (animatedAlgebras.ofAlgebraFunctor k))
    (Koszul.isLocallyAlmostOfFiniteType_spec_mvPolynomial k (n + m)))

end DerivedGeometry.Prestack

end
