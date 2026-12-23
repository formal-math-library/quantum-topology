import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunBundle
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedTorsor
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackTwist

/-!
# Bundles of families of torsors and of torsors induced from them

The bundle `V_P ⊗ L` of a family of torsors that is induced along a homomorphism is that of the
restricted representation, and the isomorphism commutes with the comparison maps along arrows.

## Main definitions

* `ClassicalLanglands.Bun.inducedBundleIso`, `ClassicalLanglands.Bun.inducedTwistedIso`.

## Main results

* `ClassicalLanglands.Bun.inducedBundleIso_natural`,
  `ClassicalLanglands.Bun.inducedTwistedIso_natural`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

/-- A square of tensor products from squares of their two factors. The objects and maps are
variables, equal to the standard ones by hypothesis. -/
theorem isPullbackSquare_tensorMap {X Y : Scheme.{u}} (g : X ⟶ Y) {M N L : Y.Modules}
    {M' N' L' : X.Modules} {u : M ⟶ N} {u' : M' ⟶ N'} {l : (pullback g).obj M ⟶ M'}
    {r : (pullback g).obj N ⟶ N'} (h : (pullback g).map u ≫ r = l ≫ u')
    (b : (pullback g).obj L ⟶ L') {S T : Y.Modules} {S' T' : X.Modules} (hS : S = tensorObj M L)
    (hT : T = tensorObj N L) (hS' : S' = tensorObj M' L') (hT' : T' = tensorObj N' L') {f : S ⟶ T}
    (hf : HEq f (tensorMap u (𝟙 L))) {f' : S' ⟶ T'} (hf' : HEq f' (tensorMap u' (𝟙 L')))
    {s : (pullback g).obj S ⟶ S'} (hs : HEq s (tensorPullback g M L ≫ tensorMap l b))
    {t : (pullback g).obj T ⟶ T'} (ht : HEq t (tensorPullback g N L ≫ tensorMap r b)) :
    IsPullbackSquare g f f' s t := by
  subst hS hT hS' hT'
  rw [IsPullbackSquare, eq_of_heq hf, eq_of_heq hf', eq_of_heq hs, eq_of_heq ht, ← Category.assoc,
    tensorPullback_natural, Category.assoc, Category.assoc, ← tensorMap_comp, ← tensorMap_comp, h,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Bun

section Induced

variable {k : Type u} [Field k] {H H' A : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing A] [Algebra k A] {C : Over (Spec (CommRingCat.of k))}
  (μ : H' →ₐ[k] A) (ν : H →ₐ[k] A)
  {a b : Bun C ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))}
  {Fa : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ a.base)}
  {Fb : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ b.base)}
  (ha : a.torsor.tot ⟶ Fa.tot) (hha : ha ≫ Fa.proj = a.torsor.proj ≫ 𝟙 _)
  (hea : changeFactor (a.torsor.proj.left ≫ (C ⊗ a.base).hom) μ ≫ a.torsor.schemeAct ≫ ha.left =
    inducedProductMap (C ⊗ a.base).hom (C ⊗ a.base).hom Fa.proj.left a.torsor.proj.left
      (𝟙 (C ⊗ a.base).left) (Category.id_comp _) ha.left (congrArg CommaMorphism.left hha) ν ≫
        Fa.schemeAct)
  (hb : b.torsor.tot ⟶ Fb.tot) (hhb : hb ≫ Fb.proj = b.torsor.proj ≫ 𝟙 _)
  (heb : changeFactor (b.torsor.proj.left ≫ (C ⊗ b.base).hom) μ ≫ b.torsor.schemeAct ≫ hb.left =
    inducedProductMap (C ⊗ b.base).hom (C ⊗ b.base).hom Fb.proj.left b.torsor.proj.left
      (𝟙 (C ⊗ b.base).left) (Category.id_comp _) hb.left (congrArg CommaMorphism.left hhb) ν ≫
        Fb.schemeAct)
  {V : FDComod.{u, u} k H} {V' : FDComod.{u, u} k H'} (e : V ≃ₗ[k] V')
  (he : ∀ v, μ.toLinearMap.lTensor V' (V'.coact (e v)) =
    e.toLinearMap.rTensor A (ν.toLinearMap.lTensor V (V.coact v)))
  (hμ : Function.Injective μ) (L : C.left.Modules)

/-- The bundle of an induced family of torsors is that of the restricted representation. -/
def inducedBundleIso : Fa.associatedBundle V ≅ a.torsor.associatedBundle V' :=
  @asIso _ _ _ _ (inducedHom (C ⊗ a.base).hom Fa.proj.left a.torsor.proj.left Fa.schemeAct
      Fa.schemeAct_proj a.torsor.schemeAct a.torsor.schemeAct_proj ha.left
      (congrArg CommaMorphism.left hha) μ ν hea e he hμ)
    (isIso_inducedHom (C ⊗ a.base).hom Fa.proj.left a.torsor.proj.left Fa.schemeAct
      Fa.schemeAct_proj a.torsor.schemeAct a.torsor.schemeAct_proj ha.left
      (congrArg CommaMorphism.left hha) μ ν hea e he hμ (isTorsorAction ⟨a.base, Fa⟩)
      (isTorsorAction a))

/-- The twisted bundle of an induced family of torsors is that of the restricted
representation. -/
def inducedTwistedIso : twistedBundle V L ⟨a.base, Fa⟩ ≅ twistedBundle V' L a :=
  Scheme.Modules.tensorMapIso (inducedBundleIso μ ν ha hha hea e he hμ) (Iso.refl _)

/-- The isomorphism of twisted bundles as a map. -/
theorem inducedTwistedIso_hom :
    (inducedTwistedIso μ ν ha hha hea e he hμ L).hom =
      Scheme.Modules.tensorMap (inducedBundleIso μ ν ha hha hea e he hμ).hom
        (𝟙 (fromCurve C.hom a.base L)) :=
  Scheme.Modules.tensorMapIso_hom (inducedBundleIso μ ν ha hha hea e he hμ) (Iso.refl _)

variable (φ : a ⟶ b) (ψ : SchemeTorsor.MapOver (C ◁ φ.base) Fa Fb)
  (hcomm : φ.map.hom ≫ hb = ha ≫ ψ.hom)

include hcomm in
/-- The isomorphisms of bundles commute with the comparison maps along arrows. -/
theorem inducedBundleIso_natural :
    (Scheme.Modules.pullback (totalMap C.hom φ.base)).map
          (inducedBundleIso μ ν hb hhb heb e he hμ).hom ≫ associatedBundleMap V' φ =
      associatedBundleMap V (a := ⟨a.base, Fa⟩) (b := ⟨b.base, Fb⟩) ⟨φ.base, ψ⟩ ≫
        (inducedBundleIso μ ν ha hha hea e he hμ).hom := by
  have h := inducedHom_comparison (C ⊗ b.base).hom Fb.proj.left b.torsor.proj.left Fb.schemeAct
    Fb.schemeAct_proj b.torsor.schemeAct b.torsor.schemeAct_proj hb.left
    (congrArg CommaMorphism.left hhb) μ ν heb e he hμ (C ⊗ a.base).hom Fa.proj.left
    a.torsor.proj.left Fa.schemeAct Fa.schemeAct_proj a.torsor.schemeAct
    a.torsor.schemeAct_proj ha.left (congrArg CommaMorphism.left hha) hea (C ◁ φ.base).left
    (Over.w _) ψ.hom.left (congrArg CommaMorphism.left ψ.isPullback.w) φ.map.hom.left
    (congrArg CommaMorphism.left φ.map.isPullback.w) (congrArg CommaMorphism.left hcomm).symm
    (schemeAct_comp_hom (a := ⟨a.base, Fa⟩) (b := ⟨b.base, Fb⟩) ⟨φ.base, ψ⟩) (schemeAct_comp_hom φ)
  refine (NatTrans.naturality_assoc _ _ _).trans ?_
  exact (congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm

include hcomm in
/-- The isomorphisms of twisted bundles commute with the comparison maps along arrows. -/
theorem inducedTwistedIso_natural :
    Scheme.Modules.IsPullbackSquare (totalMap C.hom φ.base)
      (inducedTwistedIso μ ν hb hhb heb e he hμ L).hom
      (inducedTwistedIso μ ν ha hha hea e he hμ L).hom
      (twistedBundleComparison V L (a := ⟨a.base, Fa⟩) (b := ⟨b.base, Fb⟩) ⟨φ.base, ψ⟩)
      (twistedBundleComparison V' L φ) := by
  exact Scheme.Modules.isPullbackSquare_tensorMap (X := DetCohomology.Total C.hom a.base)
    (Y := DetCohomology.Total C.hom b.base) (M := Fb.associatedBundle V)
    (N := b.torsor.associatedBundle V') (L := fromCurve C.hom b.base L)
    (M' := Fa.associatedBundle V) (N' := a.torsor.associatedBundle V')
    (L' := fromCurve C.hom a.base L) (S := twistedBundle V L ⟨b.base, Fb⟩)
    (T := twistedBundle V' L b) (S' := twistedBundle V L ⟨a.base, Fa⟩) (T' := twistedBundle V' L a)
    (totalMap C.hom φ.base)
    (inducedBundleIso_natural μ ν ha hha hea hb hhb heb e he hμ φ ψ hcomm)
    (Scheme.Modules.pullbackCompCongrIso (totalMap_fst φ.base) L).hom rfl rfl rfl rfl
    (heq_of_eq (inducedTwistedIso_hom μ ν hb hhb heb e he hμ L))
    (heq_of_eq (inducedTwistedIso_hom μ ν ha hha hea e he hμ L))
    (heq_twistedBundleComparison L (a := ⟨a.base, Fa⟩) (b := ⟨b.base, Fb⟩) (φ := ⟨φ.base, ψ⟩)
      (S := b.base) (S' := a.base) (f := φ.base) rfl rfl HEq.rfl (M := Fb.associatedBundle V)
      HEq.rfl (M' := Fa.associatedBundle V) HEq.rfl HEq.rfl)
    (heq_twistedBundleComparison L (φ := φ) rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl)

end Induced

end ClassicalLanglands.Bun

end
