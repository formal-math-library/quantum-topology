/-
The value on the punctured `S² × D²` followed by the exterior of the small tube is bijective.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Fusion
import Canon.Bordism.ProjectivePlaneStable.Proofs.Pieces
import Canon.Bordism.SemisimpleFusionAlgebra
import Canon.Lemmas.Bordism.TQFT

/-!
# Bijectivity on the three-sphere

With `P` the punctured `S² × D²` and `Q` the exterior of the small tube, `Z Q` is onto and `Z P` is
one-to-one, and `Z P ∘ Z Q` is the multiplication by the vector of `S² × D²` in the fusion algebra.
When that algebra is reduced, `Z Q ∘ Z P` is bijective.

## Main results

* `BordismB.TQFT.bijective_map_puncture_comp_exterior`.
-/

open Set Function CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u

namespace BordismB

/-- A commutative semisimple ring has no non-zero element with square zero. -/
theorem eq_zero_of_mul_self_eq_zero {R : Type*} [CommRing R] [IsSemisimpleRing R] {x : R}
    (hx : x * x = 0) : x = 0 := by
  obtain ⟨J, hJ⟩ := exists_isCompl (Ideal.span ({x} : Set R))
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1
    (hJ.sup_eq_top.symm ▸ Submodule.mem_top : (1 : R) ∈ Ideal.span {x} ⊔ J)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  have h0 : b * x = 0 := (Submodule.mem_bot R).1 (hJ.inf_eq_bot ▸
    ⟨Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self x), J.mul_mem_right x hb⟩)
  calc x = (c * x + b) * x := by rw [hab, one_mul]
    _ = c * (x * x) + b * x := by ring
    _ = 0 := by rw [hx, h0, mul_zero, add_zero]

open Manifold.CircleSurgery

namespace TQFT

variable {k : Type u} [Field k] (Z : TQFT 3 (ModuleCat.{u} k))

/-- The value on a composite, at a vector. -/
theorem map_comp_mk_apply {A B C : ClosedOrientedManifold 3} (f : A ⟶ B) (g : B ⟶ C)
    (x : Z.obj A) : (Z.map (f ≫ g)).hom x = (Z.map g).hom ((Z.map f).hom x) :=
  congrArg (fun φ : Z.obj A ⟶ Z.obj C => φ.hom x) (Z.map_comp f g)

/-- **The punctured `S² × D²` followed by the exterior of the small tube has a bijective value**
when the fusion algebra is semisimple. -/
theorem bijective_map_puncture_comp_exterior (h₂ : Z.HasSemisimpleFusionAlgebra)
    {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hR : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
      (Manifold.Orientation.euclidean 4) (smallTube R))
    {K : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hK : (Manifold.Orientation.euclidean 4).Preserves
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)) (fibreBall K))
    {W : BordismB (ClosedOrientedManifold.empty 3) SphereCircle.manifold} {ι : W.carrier → _}
    (hW : IsDiscBundle W ι) {i : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {P : BordismB (ClosedOrientedManifold.sphere 3) SphereCircle.manifold}
    (hP : W.IsPuncture i P)
    {Q : BordismB SphereCircle.manifold (ClosedOrientedManifold.sphere 3)} {ιQ : Q.carrier → _}
    (hQ : IsTubeExterior R Q ιQ) :
    Bijective (Z.map ((Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold) ≫
      (Hom.mk Q : SphereCircle.manifold ⟶ ClosedOrientedManifold.sphere 3))).hom := by
  set ZP := (Z.map (Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold)).hom
  set ZQ := (Z.map (Hom.mk Q : SphereCircle.manifold ⟶ ClosedOrientedManifold.sphere 3)).hom
  obtain ⟨U, hU⟩ := hQ.exists_leftInverse hR
  have hQs : Surjective ZQ := fun a => ⟨(Z.map (Hom.mk U :
      ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold)).hom a,
    (map_comp_mk_apply Z _ _ a).symm.trans
      ((congrArg (fun f => (Z.map f).hom a) hU).trans
        (congrArg (fun φ => φ.hom a) (Z.map_id (ClosedOrientedManifold.sphere 3))))⟩
  obtain ⟨U', hU'⟩ := hW.exists_rightInverse hP
  have hPi : Injective ZP := LeftInverse.injective
    (g := (Z.map (Hom.mk U' : SphereCircle.manifold ⟶ ClosedOrientedManifold.sphere 3)).hom)
    fun a => (map_comp_mk_apply Z _ _ a).symm.trans
      ((congrArg (fun f => (Z.map f).hom a) hU').trans
        (congrArg (fun φ => φ.hom a) (Z.map_id (ClosedOrientedManifold.sphere 3))))
  obtain ⟨C, ιC, Q', ιQ', hC, hQ', hcomp⟩ := hW.exists_discBundleTube hR hK hP
  obtain ⟨Pp, ιP, hPp, hmul⟩ := hC.exists_map_eq Z hR hK hW
  have hCE : ∀ x, (Z.map (Hom.mk C : SphereCircle.manifold ⟶ SphereCircle.manifold)).hom x =
      ZP (ZQ x) := fun x => by
    rw [← hcomp, Hom.mk_eq_mk (hQ'.1.equiv hQ.1 (hQ'.2.1.trans hQ.2.1.symm)
      (fun y => (hQ'.2.2.1 y).trans (hQ.2.2.1 y).symm)
      fun z => (hQ'.2.2.2 z).trans (hQ.2.2.2 z).symm)]
    exact map_comp_mk_apply Z _ _ x
  obtain ⟨T, ιT, h1, h2, h3, h4, h5, h6⟩ := exists_thickenedCircle
  obtain ⟨A, _, _, φ, -, hφ, hA⟩ := h₂ SphereCircle.manifold SphereCircle.prod T ιT Pp ιP
    SphereCircle.preserves_prod ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ hPp
  set u' := (ε Z.toFunctor ≫
    Z.map (Hom.mk W : 𝟙_ (ClosedOrientedManifold 3) ⟶ SphereCircle.manifold)).hom (1 : k)
  have hE : ∀ x, φ (ZP (ZQ x)) = φ u' * φ x := fun x => by
    rw [← hCE, hmul]
    exact hφ u' x
  have hi : Injective (fun a => ZQ (ZP a)) := by
    refine (injective_iff_map_eq_zero (ZQ ∘ₗ ZP)).2 fun a (ha : ZQ (ZP a) = 0) => hPi ?_
    obtain ⟨y, rfl⟩ := hQs a
    have e1 : φ u' * φ (ZP (ZQ y)) = 0 := by rw [← hE, ha, map_zero, map_zero]
    have e2 : φ (ZP (ZQ y)) * φ (ZP (ZQ y)) = 0 := by
      nth_rw 1 [hE y]
      rw [mul_comm (φ u'), mul_assoc, e1, mul_zero]
    rw [map_zero]
    exact φ.map_eq_zero_iff.1 (eq_zero_of_mul_self_eq_zero e2)
  have : Module.Finite k (Z.obj (ClosedOrientedManifold.sphere 3)) := finite_obj Z _
  have hb : Bijective (ZQ ∘ₗ ZP) := ⟨hi, (LinearMap.injective_iff_surjective).1 hi⟩
  rw [show (Z.map ((Hom.mk P : ClosedOrientedManifold.sphere 3 ⟶ SphereCircle.manifold) ≫
      (Hom.mk Q : SphereCircle.manifold ⟶ ClosedOrientedManifold.sphere 3))).hom = ZQ ∘ₗ ZP from
    LinearMap.ext fun a => map_comp_mk_apply Z _ _ a]
  exact hb

end TQFT

end BordismB
