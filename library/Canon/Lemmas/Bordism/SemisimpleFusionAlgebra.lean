/-
Four-dimensional field theories with a semisimple fusion algebra.
-/
import Canon.Lemmas.HandleCalculus.SemisimpleFusion

/-!
# Semisimple fusion algebras

A four-dimensional field theory `Z` makes the space `Z(S² × S¹)` an algebra, its fusion algebra,
with the pair of pants times the circle as product and `D³ × S¹` as unit.

## Main results

* `BordismB.TQFT.hasSemisimpleFusionAlgebra_iff_isSemisimpleRing`: `Z` has a semisimple fusion
  algebra exactly when this algebra is semisimple, for any manifold identified with `S² × S¹`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

universe u

noncomputable section

namespace BordismB

section Transport

variable {Y Y' : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {e' : Y'.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier} (hf : Y.orientation.Preserves Y'.orientation f)
  (h : ∀ y, e' (f y) = e y)

include h

/-- The thickened circle with its boundary identified in another way. -/
theorem IsThickenedCircle.relabelOut {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hW : IsThickenedCircle W e ι) :
    IsThickenedCircle (W.relabelOut f hf) e' ι := by
  refine ⟨hW.1, hW.2.1, fun y => (hW.2.2 (f.symm y)).trans ?_⟩
  rw [← h, f.apply_symm_apply]

/-- The pair of pants times the circle with its boundary identified in another way. -/
theorem IsPantsTimesCircle.relabel {P : BordismB (Y'.sum Y') Y'}
    {ι : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hP : IsPantsTimesCircle P e' ι) :
    IsPantsTimesCircle ((P.relabelIn (ClosedOrientedManifold.sumCongr f f)
      (ClosedOrientedManifold.preserves_sumCongr hf hf)).relabelOut f.symm hf.diffeomorph_symm)
        e ι := by
  refine ⟨hP.1, hP.2.1, fun y => (hP.2.2.1 (f y)).trans ?_, fun y => (hP.2.2.2.1 (f y)).trans ?_,
    fun y => (hP.2.2.2.2 (f y)).trans ?_⟩ <;> rw [h]

end Transport

namespace TQFT

/-- Let `A` be the fusion algebra of the theory `Z`: the space `Z(Y)` of a manifold `Y` identified
with `S² × S¹`, read through a linear bijection `ψ`, with the vector of the thickened circle `W` as
its unit and the map of the pair of pants times the circle `P` as its product.  Then the fusion
algebra of `Z` is semisimple if and only if `A` is a semisimple ring. -/
theorem hasSemisimpleFusionAlgebra_iff_isSemisimpleRing {k : Type u} [CommRing k]
    {Z : TQFT 3 (ModuleCat.{u} k)} {Y : ClosedOrientedManifold 3}
    {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e)
    {W : BordismB (𝟙_ (ClosedOrientedManifold 3)) Y}
    {ι : W.carrier → EuclideanSpace ℝ (Fin 3) × Circle} (hW : IsThickenedCircle W e ι)
    {P : BordismB (Y.sum Y) Y} {ι' : P.carrier → EuclideanSpace ℝ (Fin 3) × Circle}
    (hP : IsPantsTimesCircle P e ι') {A : Type u} [CommRing A] [Algebra k A]
    (ψ : Z.obj Y ≃ₗ[k] A)
    (one : ψ ((ε Z.toFunctor ≫
      Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y)).hom (1 : k)) = 1)
    (mul : ∀ x y : Z.obj Y,
      ψ ((μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P : Y ⊗ Y ⟶ Y)).hom (x ⊗ₜ[k] y)) = ψ x * ψ y) :
    Z.HasSemisimpleFusionAlgebra ↔ IsSemisimpleRing A := by
  refine ⟨fun h => (HandleCalculus.FusionAlgebra.iff_isSemisimpleRing ψ hW hP one mul).1
    fun V η Q η' hV hQ => h Y e V η Q η' he hV hQ, fun hA Y' e' V η Q η' he' hV hQ => ?_⟩
  let f : Y.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y'.carrier := e.trans e'.symm
  have hf : Y.orientation.Preserves Y'.orientation f :=
    he.diffeomorph_trans he'.diffeomorph_symm
  have h : ∀ y, e' (f y) = e y := fun y => e'.apply_symm_apply _
  let τ : Y ≅ Y' := ClosedOrientedManifold.isoOfDiffeo f hf
  have hVW : (Hom.mk V : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y') = Hom.mk W ≫ τ.hom :=
    (HandleCalculus.FusionAlgebra.mk_eq_mk_of_isThickenedCircle hV (hW.relabelOut hf h)).trans
      (Hom.mk_comp_ofDiffeo W f hf).symm
  have hPQ : (Hom.mk P : Y ⊗ Y ⟶ Y) = (τ.hom ⊗ₘ τ.hom) ≫ Hom.mk Q ≫ τ.inv := by
    refine (HandleCalculus.FusionAlgebra.mk_eq_mk_of_isPantsTimesCircle hP
      (hQ.relabel hf h)).trans ((Hom.mk_comp_ofDiffeo _ f.symm _).symm.trans ?_)
    refine Eq.trans (congrArg (fun g : Hom (Y.sum Y) Y' => g.comp (Hom.ofDiffeo f.symm _)) ?_)
      (Category.assoc (τ.hom ⊗ₘ τ.hom) (Hom.mk Q) τ.inv)
    exact (Hom.ofDiffeo_comp_mk Q _ _).symm.trans (congrArg
      (fun g : Hom (Y.sum Y) (Y'.sum Y') => g.comp (Hom.mk Q))
        (Hom.ofDiffeo_tensor_ofDiffeo f hf f hf).symm)
  have h1 : (ε Z.toFunctor ≫ Z.map (Hom.mk V : 𝟙_ (ClosedOrientedManifold 3) ⟶ Y')) ≫
      Z.map τ.inv = ε Z.toFunctor ≫ Z.map (Hom.mk W) := by
    rw [hVW, Category.assoc, ← Z.map_comp, Category.assoc, τ.hom_inv_id, Category.comp_id]
  have h2 : (μ Z.toFunctor Y' Y' ≫ Z.map (Hom.mk Q : Y' ⊗ Y' ⟶ Y')) ≫ Z.map τ.inv =
      (Z.map τ.inv ⊗ₘ Z.map τ.inv) ≫ μ Z.toFunctor Y Y ≫ Z.map (Hom.mk P) := by
    rw [hPQ, ← Category.assoc, μ_natural, Category.assoc, Category.assoc, ← Z.map_comp,
      ← Z.map_comp, ← Category.assoc, tensorHom_comp_tensorHom, τ.inv_hom_id, id_tensorHom_id,
      Category.id_comp]
  refine ⟨A, inferInstance, inferInstance, (Z.mapIso τ).symm.toLinearEquiv.trans ψ, ?_,
    fun x y => ?_, hA⟩
  · exact (congrArg ψ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) (1 : k))).trans one
  · exact (congrArg ψ (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h2) (x ⊗ₜ[k] y))).trans
      (mul _ _)

end TQFT

end BordismB
