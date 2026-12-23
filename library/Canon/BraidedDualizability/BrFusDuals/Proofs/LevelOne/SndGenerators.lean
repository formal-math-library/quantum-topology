/-
The second factor and the centre generate a composite with a free first factor.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CentredLineators
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.CounitFree
import Canon.Lemmas.BraidedDualizability.BopDual.Frames
import Canon.Lemmas.BraidedDualizability.VectHComposite

/-!
# Generators along the second inclusion

Let `ED` be a composite over the vector spaces of `Cq` and `D`, with the left central functor of
`Cq` an equivalence. The objects `j d ⊗ F_ED (y, 𝟙)`, `j` the inclusion of `D`, are then dense.

* `BraidedDualizability.LevelOne.isCocontDense_generators_snd`: the density.
* `BraidedDualizability.LevelOne.exists_tensor_sectR_sectL`: every pair splits into its parts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace BraidedDualizability.LevelOne

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction
  CentralAlg.Composite.monoidal

/-- A pair is the product of its two parts. -/
def splitPairIso {C D T Q : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
    [MonoidalCategory D] [Category.{u} T] [MonoidalCategory T] [Category.{u} Q]
    (U : C × D ⥤ T) [U.Monoidal] (L : Q ⥤ C) {r : D} (e : 𝟙_ D ≅ r) {j : D ⥤ T} {a : Q ⥤ T}
    (hj : Canon.inclRight C D ⋙ U ≅ j) (ha : L ⋙ Prod.sectL C r ⋙ U ≅ a) :
    (CategoryTheory.Prod.swap D Q ⋙ L.prod (𝟭 D)) ⋙ U ≅
      j.prod a ⋙ MonoidalCategory.tensor T :=
  let i : CategoryTheory.Prod.swap D Q ⋙ L.prod (𝟭 D) ≅
      (Canon.inclRight C D).prod (L ⋙ Prod.sectL C r) ⋙ MonoidalCategory.tensor (C × D) :=
    NatIso.ofComponents
      (fun g => Iso.prod (λ_ (L.obj g.2)).symm ((ρ_ g.1).symm ≪≫ whiskerLeftIso g.1 e))
      fun {g g'} f => by
        ext
        · change L.map f.2 ≫ (λ_ (L.obj g'.2)).inv =
            (λ_ (L.obj g.2)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ L.map f.2)
          simp
        · change f.1 ≫ (ρ_ g'.1).inv ≫ g'.1 ◁ e.hom =
            ((ρ_ g.1).inv ≫ g.1 ◁ e.hom) ≫ (f.1 ⊗ₘ 𝟙 r)
          simp [whisker_exchange]
  Functor.isoWhiskerRight i U ≪≫
    NatIso.ofComponents (fun g => (Functor.Monoidal.μIso U _ _).symm ≪≫
      tensorIso (hj.app g.1) (ha.app g.2)) fun {g g'} f => by
        change U.map ((Canon.inclRight C D).map f.1 ⊗ₘ (L ⋙ Prod.sectL C r).map f.2) ≫
            δ U _ _ ≫ (hj.hom.app _ ⊗ₘ ha.hom.app _) =
          (δ U _ _ ≫ (hj.hom.app _ ⊗ₘ ha.hom.app _)) ≫ (j.map f.1 ⊗ₘ a.map f.2)
        rw [← δ_natural_assoc, Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
          MonoidalCategory.tensorHom_comp_tensorHom]
        congr 2
        · exact hj.hom.naturality f.1
        · exact ha.hom.naturality f.2

variable {k : Type u} [Field k] {A₁ A₃ : BrTensCat k} {Cq : CentralAlg A₁ (BrTensCat.vect k)}
  {D : CentralAlg (BrTensCat.vect k) A₃} {E : CentralAlg A₁ A₃}
  (cD : CentralAlg.Composite Cq D E)

/-- A generator is the pair of its two parts. -/
def sndGeneratorsIso :
    (CategoryTheory.Prod.swap D.carrier A₁.carrier ⋙
        (Cq.left ⋙ Center.forget Cq.carrier).prod (𝟭 D.carrier)) ⋙
        Functor.uncurry.obj cD.balanced.functor ≅
      generators (sndInclusion cD) (central E) (Prod.sectL A₁.carrier (𝟙_ A₃.bop.carrier)) :=
  splitPairIso (Functor.uncurry.obj cD.balanced.functor) (Cq.left ⋙ Center.forget Cq.carrier)
    ((Center.forget D.carrier).mapIso
      (Functor.Monoidal.εIso D.functor : 𝟙_ (Center D.carrier) ≅
        D.functor.obj (𝟙_ (BrTensCat.vect k).carrier, 𝟙_ A₃.bop.carrier)))
    (Iso.refl _) (NatIso.ofComponents (fun q => cD.centralIso.app (q, 𝟙_ _)) fun {q q'} f => by
      refine Eq.trans ?_ (cD.centralIso.hom.naturality (Prod.mkHom f (𝟙 (𝟙_ A₃.bop.carrier))))
      change (Functor.uncurry.obj cD.balanced.functor).map
          (Prod.mkHom ((Cq.left ⋙ Center.forget Cq.carrier).map f)
            (𝟙 ((D.right ⋙ Center.forget D.carrier).obj (𝟙_ A₃.bop.carrier)))) ≫ _ =
        (Functor.uncurry.obj cD.balanced.functor).map
          (Prod.mkHom ((Cq.left ⋙ Center.forget Cq.carrier).map f)
            ((D.right ⋙ Center.forget D.carrier).map (𝟙 (𝟙_ A₃.bop.carrier)))) ≫ _
      exact congrArg (fun d => (Functor.uncurry.obj cD.balanced.functor).map
          (Prod.mkHom ((Cq.left ⋙ Center.forget Cq.carrier).map f) d) ≫ _)
        ((D.right ⋙ Center.forget D.carrier).map_id _).symm)

/-- When the left central functor of the first factor is an equivalence, the second factor and
the centre generate the composite. -/
theorem isCocontDense_generators_snd (hq : (Cq.left ⋙ Center.forget Cq.carrier).IsEquivalence) :
    TensDual.IsCocontDense k
      (generators (sndInclusion cD) (central E) (Prod.sectL A₁.carrier (𝟙_ A₃.bop.carrier))) := by
  have : (CategoryTheory.Prod.swap D.carrier A₁.carrier).IsEquivalence :=
    (CategoryTheory.Prod.braiding D.carrier A₁.carrier).isEquivalence_functor
  have := hq
  have : ((Cq.left ⋙ Center.forget Cq.carrier).prod (𝟭 D.carrier)).IsEquivalence :=
    ((Cq.left ⋙ Center.forget Cq.carrier).asEquivalence.prod
      (CategoryTheory.Equivalence.refl (C := D.carrier))).isEquivalence_functor
  exact (BrDual.isCocontDense_equivalence_comp
    (TensDual.isCocontDense_product (isDeligneKellyProduct_composite cD)) _).of_iso
      (sndGeneratorsIso cD)

/-- Every pair is, up to isomorphism, the product of a pair `(𝟙, b)` and a pair `(a, 𝟙)`, with
`b` in the image of an essentially surjective functor. -/
theorem exists_tensor_sectR_sectL {X Y Z : Type (u + 1)} [Category.{u} X] [MonoidalCategory X]
    [Category.{u} Y] [MonoidalCategory Y] [Category.{u} Z] (R : Z ⥤ Y) [R.EssSurj] (p : X × Y) :
    ∃ d q, Nonempty ((R ⋙ Prod.sectR (𝟙_ X) Y).obj d ⊗ (Prod.sectL X (𝟙_ Y)).obj q ≅ p) :=
  ⟨R.objPreimage p.2, p.1, ⟨Iso.prod (λ_ p.1) (ρ_ _ ≪≫ R.objObjPreimageIso p.2)⟩⟩

end BraidedDualizability.LevelOne

end
