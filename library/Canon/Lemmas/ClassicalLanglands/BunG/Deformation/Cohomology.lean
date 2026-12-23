/-
Deformations of a bundle on a curve and the first cohomology of the adjoint bundle.
-/
import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.ClassicalLanglands.BunG.Charts.RealisationCohomology
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.Classes
import Canon.Lemmas.ClassicalLanglands.BunG.Deformation.FirstOrder
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.Integral

/-!
# Deformations of a bundle and `H¹(X, ad E)`

For a connected reductive group in characteristic zero and a torsor `E` on a curve, the classes of
deformations over `k ⊕ M` are `M ⊗ H¹(X, ad E)`, naturally in the finite-dimensional space `M`.

## Main results

* `ClassicalLanglands.BunG.exists_deformationClass_equiv_cohomology`
-/

noncomputable section

universe w₁ w₂ u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open BeilinsonDrinfeldGrassmannian

namespace ClassicalLanglands.BunG

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [HasDerivedCategory.{w₁} X.left.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} (CommRingCat.of k))]

/-- **The classes of deformations of a bundle are `M ⊗ H¹(X, ad E)`, naturally in `M`.** -/
theorem exists_deformationClass_equiv_cohomology (hG : HopfAlgebra.IsReductive k (A := H))
    [ConnectedSpace (PrimeSpectrum H)]
    (E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X) :
    ∃ e : (n : ℕ) → DeformationClass (Fin n → k) Bun.toBase (Bun.ofTorsor E) ≃
        (Fin n → k) ⊗[k] Scheme.Modules.cohomologyModule X.hom E.adjointBundle 1,
      ∀ (n m : ℕ) (f : (Fin n → k) →ₗ[k] (Fin m → k))
        (d : Deformation (M := Fin n → k) Bun.toBase (Bun.ofTorsor E))
        (d' : Deformation (M := Fin m → k) Bun.toBase (Bun.ofTorsor E)),
        d'.IsPullback f d → e m d'.class = f.rTensor _ (e n d.class) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  have : Algebra.Smooth k H := hG.1
  obtain ⟨μ, hμ⟩ := hG.exists_isNormalizedIntegral
  -- charts, and the torsor over `Spec k`
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨x, -, hx⟩ := IsClosed.exists_closed_singleton (isClosed_univ (X := X.left))
    Set.univ_nonempty
  obtain ⟨C, -, -⟩ := Picard.exists_twoChartCover_notMem X.hom ⟨x, hx⟩
  obtain ⟨γ⟩ := Bun.nonempty_ofAlgebra_iso_ofTorsor E
  obtain ⟨T₀, r₀, r₁, h₀⟩ := exists_isRealisation_family C
    (E.pullback (fst X ((Spec (.of k)).asOver (Spec (.of k)))))
  let V := HopfAlgebra.adjointComodule k H
  let b := Module.finBasis k V
  let φ := h₀.curveCohomologyOneEquiv b
  let c := fun i l ↦ HopfAlgebra.antipode k (FDComod.coeff V b l i)
  let W := T₀.P.rows c ⧸ LinearMap.range (T₀.cech c 0)
  obtain ⟨κ, hκ, hκm⟩ := T₀.exists_classes (b : Module.Basis _ k (HopfAlgebra.PointDerivation k H))
    (a := FDComod.coeff V b) (fun j ↦ FDComod.coact_basis V b j) hμ
  have hiso : ∀ (M : Type u) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
      (L L' : FamilyLift T₀ M),
      (∃ d : TwoChartTorsor.Hom (AlgHom.id k _) L.family L'.family,
        (∀ a, L'.toClosed.map₀ (d.map₀ a) = L.toClosed.map₀ a) ∧
          ∀ a, L'.toClosed.map₁ (d.map₁ a) = L.toClosed.map₁ a) ↔ L.IsIsomorphic L' := by
    intro M _ _ _ _ L L'
    refine ⟨fun ⟨d, e₀, e₁⟩ ↦ ⟨d, AlgHom.ext e₀, AlgHom.ext e₁, ?_⟩,
      fun ⟨d, e₀, e₁, _⟩ ↦ ⟨d, DFunLike.congr_fun e₀, DFunLike.congr_fun e₁⟩⟩
    refine congrArg HopfAlgebra.AffineTorsor.Hom.toAlgHom (L.family.ι₀.extend_unique
      (e := (L'.toClosed.comp d).homOverlap) (e' := L.toClosed.homOverlap) ?_)
    exact (L'.toClosed.comp d).comm₀.trans
      ((congrArg _ (AlgHom.ext e₀)).trans L.toClosed.comm₀.symm)
  obtain ⟨e, he⟩ := exists_deformationClass_equiv_of_classes γ rfl h₀
    (W := W) (fun n L ↦ κ (Fin n → k) L.family L.toClosed)
    (fun n y ↦ (hκ (Fin n → k)).1 y |>.elim fun T' hT ↦ hT.elim fun q hq ↦ ⟨⟨T', q⟩, hq⟩)
    (fun n L L' ↦ ((hκ (Fin n → k)).2 _ _ _ _).trans (hiso _ L L'))
    (fun n m f L L' ⟨d, e₀, e₁, _⟩ ↦ hκm _ _ f _ _ _ _ d (DFunLike.congr_fun e₀)
      (DFunLike.congr_fun e₁))
  refine ⟨fun n ↦ (e n).trans (φ.lTensor (Fin n → k)).toEquiv, fun n m f d d' h ↦ ?_⟩
  show φ.toLinearMap.lTensor _ (e m d'.class) =
    f.rTensor _ (φ.toLinearMap.lTensor _ (e n d.class))
  refine (congrArg _ (he n m f d d' h)).trans ?_
  exact LinearMap.congr_fun ((LinearMap.lTensor_comp_rTensor _ _ _).trans
    (LinearMap.rTensor_comp_lTensor _ _ _).symm) _

end ClassicalLanglands.BunG
