import Canon.Lemmas.ClassicalLanglands.SquareRoot.AssociatedTorsor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle

/-!
# The determinant of the bundle of `V ⊕ V^∨` on families

For families of `G`-bundles `P` and a decomposition `W = V ⊕ V'` with an invariant perfect pairing
of `V'` with `V`, the volume trivialises `det W_P`, compatibly with the comparison maps along maps
of families.

## Main results

* `ClassicalLanglands.Bun.isIso_detVolumeMap`.
* `ClassicalLanglands.Bun.detVolumeMap_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))}
  {W V V' : FDComod.{u, u} k H} (B : V' →ₗ[k] V →ₗ[k] k)
  (hB : ∀ v' v, SquareRoot.pairTensor B H (TensorProduct.comm k V' H (V'.coact v'))
    (TensorProduct.comm k V H (V.coact v)) = algebraMap k H (B v' v))
  (p : W ⟶ V) (p' : W ⟶ V')

/-- The volume `det W_P → O` of a family `P`. -/
def detVolumeMap (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    Scheme.Modules.det (a.torsor.associatedBundle W)
        (Module.finrank k V + Module.finrank k V) ⟶
      Scheme.Modules.structureModule (DetCohomology.Total C.hom a.base) :=
  SquareRoot.detVolume (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
    a.torsor.schemeAct_proj (isTorsorAction a).existsUnique_toTotal B hB p p'

/-- For `W = V ⊕ V'` in characteristic zero the volume is an isomorphism. -/
theorem isIso_detVolumeMap [CharZero k] (hperf : Function.Bijective B) (i : V ⟶ W) (i' : V' ⟶ W)
    (hip : i ≫ p = 𝟙 V) (hip' : i ≫ p' = 0) (hi'p : i' ≫ p = 0) (hi'p' : i' ≫ p' = 𝟙 V')
    (hsum : p ≫ i + p' ≫ i' = 𝟙 W)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :
    IsIso (detVolumeMap B hB p p' a) :=
  (isTorsorAction a).isIso_detVolume B hB hperf p p' i i' hip hip' hi'p hi'p' hsum

variable {a b : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- The volume commutes with the comparison maps of families. -/
theorem detVolumeMap_natural (φ : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map (detVolumeMap B hB p p' b) ≫
        Scheme.Modules.unitPullback (totalMap C.hom φ.base) =
      Scheme.Modules.detPullback (totalMap C.hom φ.base) _ _ ≫
        Scheme.Modules.detMap (associatedBundleMap W φ) _ ≫ detVolumeMap B hB p p' a := by
  let c := ((Scheme.Modules.pullbackPushforwardAdjunction (C ◁ φ.base).left).homEquiv _ _).symm
      ((associatedBundleComparison (C ⊗ b.base).hom (C ⊗ a.base).hom b.torsor.proj.left
        a.torsor.proj.left b.torsor.schemeAct b.torsor.schemeAct_proj a.torsor.schemeAct
        a.torsor.schemeAct_proj (C ◁ φ.base).left (Over.w _) φ.map.hom.left
        (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)).app W)
  have key : ∀ {q : (C ⊗ a.base).left ⟶ (C ⊗ b.base).left} (e : (C ◁ φ.base).left = q),
      (Scheme.Modules.pullback q).map (detVolumeMap B hB p p' b) ≫ Scheme.Modules.unitPullback q =
        Scheme.Modules.detPullback q _ _ ≫
          Scheme.Modules.detMap ((Scheme.Modules.pullbackCongr e).inv.app _ ≫ c) _ ≫
            detVolumeMap B hB p p' a := by
    rintro q rfl
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app]
    erw [Category.id_comp]
    exact SquareRoot.detVolume_comparison (C ⊗ b.base).hom b.torsor.proj.left b.torsor.schemeAct
      b.torsor.schemeAct_proj (isTorsorAction b).existsUnique_toTotal B hB p p'
      (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct a.torsor.schemeAct_proj
      (isTorsorAction a).existsUnique_toTotal (C ◁ φ.base).left (Over.w _) φ.map.hom.left
      (congrArg CommaMorphism.left φ.map.isPullback.w) (schemeAct_comp_hom φ)
  exact key (whiskerLeft_left_eq_totalMap φ.base)

end ClassicalLanglands.Bun
