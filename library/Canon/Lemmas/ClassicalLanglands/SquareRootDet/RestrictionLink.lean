import Canon.ClassicalLanglands.SquareRootDet
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Invertible
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedBun
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints

/-!
# The restriction of `det_G` to `Bun_T`

Where a `G`-torsor is induced from a `T`-torsor along `T → G`, the value of `detRestriction` at
the `T`-torsor is the value of `det_G` at the `G`-torsor.

## Main results

* `HopfAlgebra.BorelTorus.nonempty_detAdjoint_iso_detRestriction`.
* `HopfAlgebra.BorelTorus.nonempty_detAdjoint_iso_detRestriction_trivial`: the case of trivial
  torsors.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
open scoped MonObj

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : BorelTorus k H X) {C : Over (Spec (CommRingCat.of k))}

/-- For a family of `T`-torsors with a `G`-torsor induced from it, `detRestriction` has the value
of `det_G` at the induced torsor. -/
theorem nonempty_detAdjoint_iso_detRestriction (a : Bun C P.torusGroup)
    (Fg : SchemeTorsor P.ambientGroup (C ⊗ a.base)) (h : a.torsor.tot ⟶ Fg.tot)
    (hproj : h ≫ Fg.proj = a.torsor.proj)
    (hact : a.torsor.act ≫ h = lift (fst _ _ ≫ h)
      (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) ≫ Fg.act) :
    Nonempty ((Bun.detAdjoint H C).obj ⟨a.base, Fg⟩ ≅ (P.detRestriction C).obj a) := by
  have hea := a.torsor.changeFactor_comp_schemeAct Fg (𝟙 _) h
    (hproj.trans (Category.comp_id _).symm) (AlgHom.id k _) (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
    (by rw [algHomEquivSpec_id, Category.comp_id, lift_fst_snd, Category.id_comp]; exact hact)
  refine ⟨Scheme.Modules.tensorMapIso ?_ (Iso.refl _)⟩
  let e := Bun.inducedTwistedIso (a := a) (AlgHom.id k _) (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
    h (hproj.trans (Category.comp_id _).symm) hea
    (V := adjointComodule k H) (V' := (adjointComodule k H).restrict P.torus.toCoalgHom)
    (LinearEquiv.refl k (adjointComodule k H)) (fun v => by
      refine (LinearMap.congr_fun (LinearMap.lTensor_id _ _) _).trans ?_
      refine Eq.trans ?_ (LinearMap.congr_fun (LinearMap.rTensor_id _ _) _).symm
      rfl)
    Function.injective_id (Bun.perfectTwist (Scheme.Modules.structureModule C.left))
  exact DetCohomology.detCohomologyIso e

/-- At trivial bundles `detRestriction` has the value of `det_G`. -/
theorem nonempty_detAdjoint_iso_detRestriction_trivial
    [Flat P.torusGroup.hom] [LocallyOfFinitePresentation P.torusGroup.hom]
    [Flat P.ambientGroup.hom] [LocallyOfFinitePresentation P.ambientGroup.hom]
    (S : Over (Spec (CommRingCat.of k))) :
    Nonempty ((Bun.detAdjoint H C).obj ⟨S, SchemeTorsor.trivial P.ambientGroup (C ⊗ S)⟩ ≅
      (P.detRestriction C).obj ⟨S, SchemeTorsor.trivial P.torusGroup (C ⊗ S)⟩) := by
  have : IsMonHom (algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) :=
    isMonHom_algHomEquivSpec P.torus
  refine P.nonempty_detAdjoint_iso_detRestriction ⟨S, SchemeTorsor.trivial P.torusGroup (C ⊗ S)⟩ _
    (lift (fst _ _) (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)))
    (lift_fst _ _) ?_
  show lift (fst ((C ⊗ S) ⊗ P.torusGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
      lift (fst (C ⊗ S) P.torusGroup)
        (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) =
    lift (fst ((C ⊗ S) ⊗ P.torusGroup) P.torusGroup ≫
        lift (fst (C ⊗ S) _) (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)))
      (snd _ _ ≫ algHomEquivSpec (P.torus : H →ₐ[k] AddMonoidAlgebra k X)) ≫
      lift (fst ((C ⊗ S) ⊗ P.ambientGroup) _ ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
  apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, MonObj.mul_comp]

end HopfAlgebra.BorelTorus
