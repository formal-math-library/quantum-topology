import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackMultiplicative
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorExact

/-!
# Classes of determinants and exact sequences of representations

A short exact sequence of representations gives short exact sequences of the bundles `V_P ⊗ L`,
so with natural multiplicativity isomorphisms the classes of their determinants of cohomology
multiply; isomorphic representations give equal classes.

## Main results

* `ClassicalLanglands.Bun.repClass_eq_mul`, `ClassicalLanglands.Bun.repClass_congr`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  AlgebraicGeometry.DetCohomology

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M M' N : X.Modules}

/-- A product with the zero map is zero. -/
theorem tensorMap_zero_left (ψ : N ⟶ N) : tensorMap (0 : M ⟶ M') ψ = 0 :=
  tensorObj_hom_ext fun _ m n =>
    (ClassicalLanglands.CurveBridge.tensorMap_app_tmul _ _ m n).trans (map_zero (tmulRight _))

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

open ClassicalLanglands.CurveBridge (hasFrames_of_isVectorBundle)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} {L : C.left.Modules}

/-- The map of twisted bundles of a map of representations. -/
def twistMapHom (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (L : C.left.Modules) {V W : FDComod.{u, u} k H} (g : V ⟶ W) :
    twistedBundle V L a ⟶ twistedBundle W L a :=
  Scheme.Modules.tensorMap ((associatedBundleFunctor (C ⊗ a.base).hom a.torsor.proj.left
    a.torsor.schemeAct a.torsor.schemeAct_proj).map g) (𝟙 (fromCurve C.hom a.base L))

theorem twistMapHom_id (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (V : FDComod.{u, u} k H) : twistMapHom a L (𝟙 V) = 𝟙 _ :=
  (congrArg (fun t => Scheme.Modules.tensorMap t _)
    (CategoryTheory.Functor.map_id _ _)).trans (Scheme.Modules.tensorMap_id _ _)

theorem twistMapHom_comp (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    {U V W : FDComod.{u, u} k H} (g : U ⟶ V) (g' : V ⟶ W) :
    twistMapHom a L (g ≫ g') = twistMapHom a L g ≫ twistMapHom a L g' :=
  (congrArg₂ Scheme.Modules.tensorMap (Functor.map_comp _ _ _) (Category.comp_id _).symm).trans
    (Scheme.Modules.tensorMap_comp _ _ _ _)

theorem twistMapHom_comp_eq_zero
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (S : ShortComplex (FDComod.{u, u} k H)) :
    twistMapHom a L S.f ≫ twistMapHom a L S.g = 0 :=
  (Scheme.Modules.tensorMap_comp _ _ _ _).symm.trans
    ((congrArg (fun t => Scheme.Modules.tensorMap t _)
      (S.map (associatedBundleFunctor (C ⊗ a.base).hom a.torsor.proj.left a.torsor.schemeAct
        a.torsor.schemeAct_proj)).zero).trans (Scheme.Modules.tensorMap_zero_left _))

/-- A short exact sequence of representations gives one of twisted bundles of a family. -/
theorem shortExact_twistedBundle (hL : L.IsVectorBundle)
    (a : Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (S : ShortComplex (FDComod.{u, u} k H)) (hS : S.ShortExact) :
    (ShortComplex.mk (twistMapHom a L S.f) (twistMapHom a L S.g)
      (twistMapHom_comp_eq_zero a S)).ShortExact :=
  Scheme.Modules.shortExact_tensorObj (shortExact_associatedBundle a S hS)
    (hasFrames_of_isVectorBundle (isVectorBundle_associatedBundle a S.X₁))
    (hasFrames_of_isVectorBundle (isVectorBundle_associatedBundle a S.X₂))
    (hasFrames_of_isVectorBundle (isVectorBundle_associatedBundle a S.X₃))
    (hasFrames_of_isVectorBundle (hL.pullback _)) (twistMapHom_comp_eq_zero a S)

variable [IsSmoothProjectiveCurve C.hom]

/-- A short exact sequence of representations multiplies the classes of determinants. -/
theorem repClass_eq_mul (hL : L.IsVectorBundle) {μ}
    (hμ : IsNaturalMultiplicativity C.hom μ) (S : ShortComplex (FDComod.{u, u} k H))
    (hS : S.ShortExact) :
    repClass C hL S.X₂ = repClass C hL S.X₁ * repClass C hL S.X₃ :=
  StackFamily.detClass_eq_mul_of_isNaturalMultiplicativity (detBaseChangeData C.hom) hμ
    (fun _ _ h => h) (fun φ _ hE _ hβ => eq_detBaseChangeData_map φ hE hβ)
    (repFamily S.X₂ hL) (repFamily S.X₁ hL) (repFamily S.X₃ hL)
    (fun a => twistMapHom a L S.f) (fun a => twistMapHom a L S.g)
    (fun a => twistMapHom_comp_eq_zero a S)
    (fun a => shortExact_twistedBundle hL a S hS)
    (fun g => twistedBundleComparison_natural L S.f g)
    fun g => twistedBundleComparison_natural L S.g g

/-- Isomorphic representations give equal classes. -/
theorem repClass_congr (hL : L.IsVectorBundle) {V W : FDComod.{u, u} k H} (e : V ≅ W) :
    repClass C hL V = repClass C hL W :=
  StackFamily.detClass_eq_of_iso (detBaseChangeData C.hom) (repFamily V hL) (repFamily W hL)
    (fun a =>
      { hom := twistMapHom a L e.hom
        inv := twistMapHom a L e.inv
        hom_inv_id := (twistMapHom_comp a e.hom e.inv).symm.trans
          ((congrArg _ e.hom_inv_id).trans (twistMapHom_id a V))
        inv_hom_id := (twistMapHom_comp a e.inv e.hom).symm.trans
          ((congrArg _ e.inv_hom_id).trans (twistMapHom_id a W)) })
    fun g => Iso.ext (twistedBundleComparison_natural L e.hom g)

end ClassicalLanglands.Bun
