/-
The projective representation of a mapping class group by mapping cylinders.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Operator
import Canon.Surface.MappingClassGroup
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Mapping classes act projectively

In a symmetric monoidal functor on decorated cobordisms the mapping cylinders of the
orientation-preserving diffeomorphisms of a surface without marked points define a homomorphism of
its mapping class group to the automorphisms of its space modulo their centre.

## Main results

* `DefectTQFT.MappingCylinder.mk_eq_mk_of_smul`: automorphisms equal up to a scalar.
* `DefectTQFT.MappingCylinder.exists_projectiveHom`: the homomorphism.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR

noncomputable section

universe w v u

namespace DefectTQFT.MappingCylinder

/-- Automorphisms of a vector space which differ by a scalar are equal modulo the centre. -/
theorem mk_eq_mk_of_smul {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
    {e e' : V ≃ₗ[k] V} (a : kˣ) (h : ∀ x, e x = (a : k) • e' x) :
    (QuotientGroup.mk e : (V ≃ₗ[k] V) ⧸ Subgroup.center (V ≃ₗ[k] V)) = QuotientGroup.mk e' := by
  refine (QuotientGroup.eq.2 ?_).symm
  have hs : e'⁻¹ * e = LinearEquiv.smulOfUnit a := LinearEquiv.ext fun x => by
    show e'.symm (e x) = (a : k) • x
    rw [h, map_smul, LinearEquiv.symm_apply_apply]
  rw [hs, Subgroup.mem_center_iff]
  exact fun g => LinearEquiv.ext fun x => map_smul g (a : k) x

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {S : DecoratedSurface C}

include hZ

/-- **The projective representation**: one homomorphism of the mapping class group carries the
class of each diffeomorphism to the class of an automorphism given by a mapping cylinder of it. -/
theorem exists_projectiveHom (hS : S.marks = ∅) :
    ∃ ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (obj S ≃ₗ[k] obj S) ⧸ Subgroup.center (obj S ≃ₗ[k] obj S),
      ∀ (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
        (hf : f.toHomeomorph ∈
          Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)),
        ∃ e : obj S ≃ₗ[k] obj S,
          (∃ M : DecoratedCobordism S S,
            M.IsMappingCylinder f ∧ map M = ModuleCat.ofHom e.toLinearMap) ∧
          ρ (QuotientGroup.mk ⟨f.toHomeomorph, hf⟩) = QuotientGroup.mk e := by
  let D := Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier)
  let d : D → (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) := fun f =>
    { toEquiv := f.1.toEquiv, contMDiff_toFun := f.2.1.1.1, contMDiff_invFun := f.2.1.1.2.1 }
  have hd : ∀ f, S.surface.orientation.Preserves S.surface.orientation (d f) := fun f =>
    f.2.1.1.2.2
  have hm : ∀ f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier,
      MarkedPoint.map f '' S.marks = S.marks := fun f => by rw [hS, Set.image_empty]
  choose A hA using fun f : D => exists_cylinder (d f) (hd f) (hm (d f))
  have hiso : ∀ f : D, IsIso (map (A f)) := fun f => isIso_map hZ (hd f) (hm _) (hA f)
  let E : D → (obj S ≃ₗ[k] obj S) := fun f => (asIso (map (A f))).toLinearEquiv
  let φ : D →* (obj S ≃ₗ[k] obj S) ⧸ Subgroup.center (obj S ≃ₗ[k] obj S) :=
    MonoidHom.mk' (fun f => QuotientGroup.mk (E f)) fun f g => by
      obtain ⟨a, ha⟩ := exists_smul_eq_comp hZ (hd g) (hd f) (hm _) (hm _) (hA g) (hA f)
        (Y := A (f * g)) (by
          convert hA (f * g) using 1
          exact Diffeomorph.ext fun x => rfl)
      rw [← QuotientGroup.mk_mul]
      refine (mk_eq_mk_of_smul a fun x => ?_).symm
      show ((map (A g) ≫ map (A f)).hom) x = (a : k) • (map (A (f * g))).hom x
      rw [ha]
      rfl
  have hker : Surface.smoothIsotopicToOne S.surface.orientation (∅ : Set S.surface.carrier) ≤
      φ.ker := by
    intro f hf
    obtain ⟨F, hF, hFs, hF0, hF1⟩ := (Surface.mem_smoothIsotopicToOne.1 hf).symm
    let G : ℝ → (S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier) := fun t => d ⟨F t, hF t⟩
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
    have hG0 : G 0 = Diffeomorph.refl (𝓡 2) S.surface.carrier ∞ := Diffeomorph.ext fun x =>
      congrArg (fun e : S.surface.carrier ≃ₜ S.surface.carrier => e x) hF0
    have hG1 : G 1 = d f := Diffeomorph.ext fun x =>
      congrArg (fun e : S.surface.carrier ≃ₜ S.surface.carrier => e x) hF1
    have hI' : I.IsMappingCylinder (d f) := hG1 ▸ of_isotopy G (hG0 ▸ hI) hFs (hm _)
      (fun t p hp => absurd hp (hS ▸ Set.notMem_empty p))
      (fun t p hp => absurd hp (hS ▸ Set.notMem_empty p))
    have hE : E f = 1 := LinearEquiv.ext fun x => by
      show (map (A f)).hom x = x
      rw [map_eq_of_isMappingCylinder hZ (hA f) hI', hZ.map_id S I hI]
      rfl
    rw [MonoidHom.mem_ker]
    show QuotientGroup.mk (E f) = _
    rw [hE]
    rfl
  refine ⟨QuotientGroup.lift _ φ hker, fun f hf => ?_⟩
  have hdf : d ⟨f.toHomeomorph, hf⟩ = f := Diffeomorph.ext fun x => rfl
  refine ⟨E ⟨f.toHomeomorph, hf⟩, ⟨A ⟨f.toHomeomorph, hf⟩, ?_, rfl⟩, rfl⟩
  have h := hA ⟨f.toHomeomorph, hf⟩
  rwa [hdf] at h

end DefectTQFT.MappingCylinder

end
