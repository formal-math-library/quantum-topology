import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteTensor
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DegreeSign
import Canon.Lemmas.DerivedGeometry.Postnikov.ConerveImage
import Canon.Lemmas.DerivedGeometry.Postnikov.Proofs.CorepresentedMaps
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Maps out of a semifree algebra into a tensor product of resolutions

Over a field, tensoring with a commutative dg algebra keeps surjections with acyclic kernels, by
a contracting homotopy of the kernel.  So the maps out of a semifree algebra into the tensor
product of resolutions of two connective algebras are those into the tensor product of the
algebras.

## Main results

* `CommDGAlgCat.exists_primitive_tensorMap_id`;
* `DerivedGeometry.isWeakEquivalence_mapsPostcomp_tensorMap_resolutionProj`.
-/

universe u

open CategoryTheory Opposite DerivedGeometry
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry

/-- A surjection bijective on homology has an acyclic kernel. -/
theorem IsHomologyBijective.exists_kernel_primitive {k : Type u} [CommRing k]
    {X S : CommDGAlgCat.{u} k} {f : X ⟶ S} (h : IsHomologyBijective f)
    (hf : Function.Surjective f.hom.toAlgHom) (a : X.obj.carrier) (ha : f.hom.toAlgHom a = 0)
    (hda : X.obj.d a = 0) : ∃ c, f.hom.toAlgHom c = 0 ∧ X.obj.d c = a := by
  obtain ⟨c, hc⟩ := h.2 a hda ⟨0, (map_zero _).trans ha.symm⟩
  obtain ⟨e, w, he, hw⟩ := h.1 (f.hom.toAlgHom c) (by rw [← f.hom.map_d, hc, ha])
  obtain ⟨v, rfl⟩ := hf w
  refine ⟨c - e - X.obj.d v, ?_, ?_⟩
  · rw [map_sub, map_sub, f.hom.map_d, ← hw]
    abel
  · rw [map_sub, map_sub, hc, he, X.obj.d_d, sub_zero, sub_zero]

end DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [Field k] (A : CommDGAlgCat.{u} k) {X S : CommDGAlgCat.{u} k} {f : X ⟶ S}

/-- Tensor maps of surjections are surjective. -/
theorem surjective_tensorMap {A' : CommDGAlgCat.{u} k} {g : A ⟶ A'}
    (hg : Function.Surjective g.hom.toAlgHom) (hf : Function.Surjective f.hom.toAlgHom) :
    Function.Surjective (tensorMap g f).hom.toAlgHom := fun z => by
  obtain ⟨z, rfl⟩ := (GradedTensorProduct.of k A'.obj.deg S.obj.deg).surjective z
  obtain ⟨w, hw⟩ := TensorProduct.map_surjective
    (show Function.Surjective g.hom.toAlgHom.toLinearMap from hg)
    (show Function.Surjective f.hom.toAlgHom.toLinearMap from hf) z
  refine ⟨GradedTensorProduct.of k A.obj.deg X.obj.deg w, ?_⟩
  exact congrArg (GradedTensorProduct.of k A'.obj.deg S.obj.deg)
    ((congrArg _ (LinearEquiv.symm_apply_apply _ w)).trans hw)

/-- **Over a field, tensoring keeps acyclic kernels.** -/
theorem exists_primitive_tensorMap_id (hf : Function.Surjective f.hom.toAlgHom)
    (hker : ∀ a, f.hom.toAlgHom a = 0 → X.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ X.obj.d c = a)
    (a : TensorCarrier A X) (ha : (tensorMap (𝟙 A) f).hom.toAlgHom a = 0)
    (hda : tensorD A X a = 0) :
    ∃ c, (tensorMap (𝟙 A) f).hom.toAlgHom c = 0 ∧ tensorD A X c = a := by
  let F : X.obj.carrier →ₗ[k] S.obj.carrier := f.hom.toAlgHom.toLinearMap
  let K := LinearMap.ker F
  have hdK : ∀ y : K, X.obj.d y.1 ∈ K := fun y =>
    (f.hom.map_d y.1).trans ((congrArg S.obj.d y.2).trans (map_zero _))
  let dK : K →ₗ[k] K := (X.obj.d ∘ₗ K.subtype).codRestrict K hdK
  let Z := LinearMap.ker dK
  let D : K →ₗ[k] Z := dK.codRestrict Z fun y => LinearMap.mem_ker.2 (Subtype.ext (X.obj.d_d y.1))
  have hD : Function.Surjective D := fun z => by
    obtain ⟨c, hc, hdc⟩ := hker z.1.1 z.1.2 (congrArg Subtype.val (LinearMap.mem_ker.1 z.2))
    exact ⟨⟨c, hc⟩, Subtype.ext (Subtype.ext hdc)⟩
  have : Module.Projective k Z := Module.Projective.of_basis (Module.Basis.ofVectorSpace k Z)
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
  have hs' : ∀ z : Z, dK (s z) = z.1 := fun z =>
    congrArg Subtype.val (LinearMap.congr_fun hs z)
  let P : K →ₗ[k] Z := (LinearMap.id - s ∘ₗ D).codRestrict Z fun y => LinearMap.mem_ker.2 (by
    rw [LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs']
    exact sub_self _)
  let h : K →ₗ[k] K := s ∘ₗ P
  have hh : ∀ y : K, h (dK y) + dK (h y) = y := fun y => by
    have e₁ : P (dK y) = D y := Subtype.ext (by
      show dK y - s (D (dK y)) = dK y
      rw [show D (dK y) = 0 from Subtype.ext (Subtype.ext (X.obj.d_d y.1)), map_zero, sub_zero])
    show s (P (dK y)) + dK (s (P y)) = y
    rw [e₁, hs']
    exact add_sub_cancel (s (D y)) y
  let e : A.obj.carrier ⊗[k] X.obj.carrier ≃ₗ[k] TensorCarrier A X :=
    GradedTensorProduct.of k A.obj.deg X.obj.deg
  obtain ⟨z, rfl⟩ := e.surjective a
  have hz : TensorProduct.map LinearMap.id F z = 0 :=
    ((GradedTensorProduct.of k A.obj.deg S.obj.deg).map_eq_zero_iff).1
      ((congrArg (fun w => GradedTensorProduct.of k A.obj.deg S.obj.deg
        (TensorProduct.map LinearMap.id F w)) (e.symm_apply_apply z).symm).trans ha)
  have hex : Function.Exact K.subtype F := LinearMap.exact_subtype_ker_map F
  obtain ⟨w, rfl⟩ := (lTensor_exact A.obj.carrier hex hf z).1 hz
  let T : A.obj.carrier ⊗[k] K →ₗ[k] A.obj.carrier ⊗[k] K :=
    TensorProduct.map A.obj.d LinearMap.id + TensorProduct.map (degreeSign A) dK
  let H : A.obj.carrier ⊗[k] K →ₗ[k] A.obj.carrier ⊗[k] K := TensorProduct.map (degreeSign A) h
  have hT : ∀ w, tensorD A X (e (K.subtype.lTensor A.obj.carrier w)) =
      e (K.subtype.lTensor A.obj.carrier (T w)) := fun w => by
    let Ψ : A.obj.carrier ⊗[k] X.obj.carrier →ₗ[k] A.obj.carrier ⊗[k] X.obj.carrier :=
      TensorProduct.map A.obj.d LinearMap.id + TensorProduct.map (degreeSign A) X.obj.d
    change e (Ψ (e.symm (e (K.subtype.lTensor A.obj.carrier w)))) = _
    rw [e.symm_apply_apply]
    refine congrArg (fun x => e x) ?_
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul r y =>
      simp [T, Ψ]
      rfl
    | add w w' hw hw' => simp only [map_add, hw, hw']
  have hTH : ∀ w, T (H w) + H (T w) = w := fun w => by
    induction w using TensorProduct.induction_on with
    | zero => simp only [map_zero, add_zero]
    | tmul r y =>
      simp only [T, H, TensorProduct.map_tmul, LinearMap.add_apply, map_add, LinearMap.id_coe,
        id_eq, degreeSign_degreeSign, degreeSign_d, TensorProduct.neg_tmul]
      rw [show A.obj.d (degreeSign A r) ⊗ₜ[k] h y + r ⊗ₜ[k] dK (h y) +
          (-(A.obj.d (degreeSign A r) ⊗ₜ[k] h y) + r ⊗ₜ[k] h (dK y)) =
          r ⊗ₜ[k] (h (dK y)) + r ⊗ₜ[k] dK (h y) by abel, ← TensorProduct.tmul_add, hh]
    | add w w' hw hw' =>
      simp only [map_add]
      rw [add_add_add_comm, hw, hw']
  have hTw : T w = 0 := (Module.Flat.lTensor_preserves_injective_linearMap (M := A.obj.carrier)
    K.subtype K.injective_subtype) (e.injective (((hT w).symm.trans hda).trans (by simp)))
  refine ⟨e (K.subtype.lTensor A.obj.carrier (H w)), ?_, (hT _).trans ?_⟩
  · refine (congrArg (fun x => GradedTensorProduct.of k A.obj.deg S.obj.deg
      (TensorProduct.map LinearMap.id F x)) (e.symm_apply_apply _)).trans ?_
    exact (congrArg _ ((lTensor_exact A.obj.carrier hex hf _).2 ⟨H w, rfl⟩)).trans (map_zero _)
  · have := hTH w
    rw [hTw, map_zero, add_zero] at this
    rw [this]

end CommDGAlgCat

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [Field k] [Algebra ℚ k]

/-- **The maps out of a semifree algebra into a tensor product of resolutions** of connective
algebras are those into the tensor product of the algebras. -/
theorem isWeakEquivalence_mapsPostcomp_tensorMap_resolutionProj {R A B : CommDGAlgCat.{u} k}
    (hR : IsSemifree R) (hA : ∀ i < 0, A.obj.deg i = ⊥) (hB : ∀ i < 0, B.obj.deg i = ⊥) :
    HigherCat.IsWeakEquivalence
      (mapsPostcomp R (tensorMap (resolutionProj A) (resolutionProj B))) := by
  have hs : ∀ {C : CommDGAlgCat.{u} k}, (∀ i < 0, C.obj.deg i = ⊥) →
      Function.Surjective (resolutionProj C).hom.toAlgHom := fun {C} hC =>
    surjective_resolutionProj C fun i hi _ ha => (Submodule.mem_bot k).1 (hC i hi ▸ ha)
  let f := tensorMap (resolutionProj A) (resolutionProj B)
  have hsurj : Function.Surjective f.hom.toAlgHom :=
    surjective_tensorMap _ (hs hA) (hs hB)
  have hf := isHomologyBijective_resolutionProj hA
  have h₁ : IsHomologyBijective (tensorMap (resolutionProj A) (𝟙 (semifreeResolution B))) :=
    isHomologyBijective_of_bijective_homologyModuleMap _ fun n => by
      have h := bijective_homologyModuleMap_tensor (fun _ : Unit => resolutionProj A)
        (isSemifree_semifreeResolution B) (fun m =>
          ⟨fun x y e => (bijective_homologyModuleMap_of_isHomologyBijective hf m).1
              (congrFun e ()),
            fun z => ((bijective_homologyModuleMap_of_isHomologyBijective hf m).2 (z ())).imp
              fun x hx => funext fun _ => hx⟩) n
      exact ⟨fun x y e => h.1 (funext fun _ => e),
        fun z => (h.2 fun _ => z).imp fun x hx => congrFun hx ()⟩
  have h₂ : IsHomologyBijective (tensorMap (𝟙 A) (resolutionProj B)) :=
    isHomologyBijective_of_surjective _ (surjective_tensorMap _ Function.surjective_id (hs hB))
      (exists_primitive_tensorMap_id A (hs hB) (resolutionProj_exists_primitive B))
  have hb : IsHomologyBijective f := by
    have h := h₁.trans h₂
    rwa [← tensorMap_comp, Category.comp_id, Category.id_comp] at h
  obtain ⟨σ, hσ, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    (mapsPostcomp R f) fun m => hasLiftingProperty_mapsPostcomp _ hsurj
      (hb.exists_kernel_primitive hsurj) hR m
  exact HigherCat.isWeakEquivalence_of_homotopyInverse _ σ
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (congrArg HigherCat.HomotopyClass.mk hσ)

end DerivedGeometry

end
