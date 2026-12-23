import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Cat

/-!
# Direct images of affine schemes on derived categories of modules

An affine scheme `Spec R` has the derived category of `R`-modules, and a map `Spec S ⟶ Spec R`,
given by a ring homomorphism `R ⟶ S`, has the direct image from `S`-modules to `R`-modules, which
is restriction of scalars. It is exact, so no resolution is needed. The direct images form a
pseudofunctor on affine schemes.

## Main definitions

* `ComplementaryLemmas.AffineBaseChange.push`: the direct image on derived categories.
* `ComplementaryLemmas.AffineBaseChange.pushPseudofunctor`: the pseudofunctor of direct images.
-/

universe w u

open CategoryTheory Limits Opposite Bicategory

noncomputable section

namespace ComplementaryLemmas.AffineBaseChange

/-- The direct image along `Spec S ⟶ Spec R` on complexes of modules: restriction of scalars along
`R ⟶ S` in each degree. -/
abbrev pushComplex {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    CochainComplex (ModuleCat.{u} S) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
  (ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex _

/-- The direct image of a complex along the identity is the complex. -/
def pushComplexId (R : CommRingCat.{u}) : pushComplex (𝟙 R) ≅ 𝟭 _ :=
  NatIso.ofComponents fun K => HomologicalComplex.Hom.isoOfComponents
    fun i => (ModuleCat.restrictScalarsId R).app (K.X i)

/-- The comparison of the direct image of a complex along the identity with the complex. -/
def idMap (R : CommRingCat.{u}) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (pushComplex (𝟙 R)).obj K ⟶ K :=
  (pushComplexId R).hom.app K

/-- The direct image of a complex along a composite is the direct image of the direct image. -/
def pushComplexComp {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    pushComplex (φ ≫ ψ) ≅ pushComplex ψ ⋙ pushComplex φ :=
  NatIso.ofComponents fun K => HomologicalComplex.Hom.isoOfComponents
    fun i => (ModuleCat.restrictScalarsComp φ.hom ψ.hom).app (K.X i)

/-- Coherence of three direct images of complexes. -/
theorem pushComplexComp_assoc {R S T U : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) (χ : T ⟶ U)
    (K : CochainComplex (ModuleCat.{u} U) ℤ) :
    (pushComplexComp φ (ψ ≫ χ)).hom.app K ≫ (pushComplex φ).map ((pushComplexComp ψ χ).hom.app K) =
      (pushComplexComp (φ ≫ ψ) χ).hom.app K ≫
        (pushComplexComp φ ψ).hom.app ((pushComplex χ).obj K) :=
  rfl

variable [∀ R : CommRingCat.{u}, HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The direct image along `Spec S ⟶ Spec R` on derived categories of modules. -/
abbrev push {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    DerivedCategory (ModuleCat.{u} S) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory

/-- The direct image of the class of a complex is the class of its direct image. -/
abbrev pushQ {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    DerivedCategory.Q ⋙ push φ ≅ pushComplex φ ⋙ DerivedCategory.Q :=
  (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors

/-- The direct image along the identity is the identity. -/
def pushId (R : CommRingCat.{u}) : push (𝟙 R) ≅ 𝟭 (DerivedCategory (ModuleCat.{u} R)) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (pushComplex (𝟙 R) ⋙ DerivedCategory.Q) DerivedCategory.Q _ _
    (Functor.isoWhiskerRight (pushComplexId R) DerivedCategory.Q ≪≫ Functor.leftUnitor _)

/-- The direct image along the identity, on the class of a complex. -/
theorem pushId_hom_app (R : CommRingCat.{u}) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (pushId R).hom.app (DerivedCategory.Q.obj K) =
      (pushQ (𝟙 R)).hom.app K ≫
        DerivedCategory.Q.map (X := (pushComplex (𝟙 R)).obj K) (Y := K) (idMap R K) := by
  refine (Localization.liftNatTrans_app ..).trans ?_
  simp
  rfl

/-- Two direct images of the class of a complex in succession. -/
def pushQComp {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    DerivedCategory.Q ⋙ push ψ ⋙ push φ ≅ (pushComplex ψ ⋙ pushComplex φ) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pushQ ψ) (push φ) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (pushQ φ) ≪≫
      (Functor.associator _ _ _).symm

/-- Two direct images in succession are induced by those of complexes. -/
@[implicit_reducible]
def liftingComp {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    Localization.Lifting DerivedCategory.Q
      (HomologicalComplex.quasiIso (ModuleCat.{u} T) (ComplexShape.up ℤ))
      ((pushComplex ψ ⋙ pushComplex φ) ⋙ DerivedCategory.Q) (push ψ ⋙ push φ) :=
  ⟨pushQComp φ ψ⟩

attribute [local instance] liftingComp

/-- The direct image along a composite is the composite of the direct images. -/
def pushComp {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) :
    push (φ ≫ ψ) ≅ push ψ ⋙ push φ :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} T) (ComplexShape.up ℤ))
    (pushComplex (φ ≫ ψ) ⋙ DerivedCategory.Q)
    ((pushComplex ψ ⋙ pushComplex φ) ⋙ DerivedCategory.Q) _ _
    (Functor.isoWhiskerRight (pushComplexComp φ ψ) DerivedCategory.Q)

/-- The direct image along a composite, on the class of a complex. -/
theorem pushComp_hom_app {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T)
    (K : CochainComplex (ModuleCat.{u} T) ℤ) :
    (pushComp φ ψ).hom.app (DerivedCategory.Q.obj K) =
      (pushQ (φ ≫ ψ)).hom.app K ≫ DerivedCategory.Q.map ((pushComplexComp φ ψ).hom.app K) ≫
        (pushQ φ).inv.app ((pushComplex ψ).obj K) ≫ (push φ).map ((pushQ ψ).inv.app K) := by
  refine (Localization.liftNatTrans_app ..).trans ?_
  change (pushQ (φ ≫ ψ)).hom.app K ≫ DerivedCategory.Q.map ((pushComplexComp φ ψ).hom.app K) ≫
    (pushQComp φ ψ).inv.app K = _
  simp [pushQComp]

/-- Coherence of three direct images. -/
theorem pushComp_assoc {R S T U : CommRingCat.{u}} (φ : R ⟶ S) (ψ : S ⟶ T) (χ : T ⟶ U)
    (X : DerivedCategory (ModuleCat.{u} U)) :
    (pushComp φ (ψ ≫ χ)).hom.app X ≫ (push φ).map ((pushComp ψ χ).hom.app X) =
      (pushComp (φ ≫ ψ) χ).hom.app X ≫ (pushComp φ ψ).hom.app ((push χ).obj X) := by
  let τ : push (φ ≫ ψ ≫ χ) ⟶ push χ ⋙ push ψ ⋙ push φ :=
    (pushComp φ (ψ ≫ χ)).hom ≫ Functor.whiskerRight (pushComp ψ χ).hom (push φ)
  let τ' : push (φ ≫ ψ ≫ χ) ⟶ push χ ⋙ push ψ ⋙ push φ :=
    (pushComp (φ ≫ ψ) χ).hom ≫ Functor.whiskerLeft (push χ) (pushComp φ ψ).hom
  refine congr_app (?_ : τ = τ') X
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} U) (ComplexShape.up ℤ)) fun K => ?_
  have hn : (push (φ ≫ ψ)).map ((pushQ χ).inv.app K) ≫
      (pushComp φ ψ).hom.app ((push χ).obj (DerivedCategory.Q.obj K)) =
      (pushComp φ ψ).hom.app (DerivedCategory.Q.obj ((pushComplex χ).obj K)) ≫
        (push φ).map ((push ψ).map ((pushQ χ).inv.app K)) :=
    (pushComp φ ψ).hom.naturality ((pushQ χ).inv.app K)
  have hc : DerivedCategory.Q.map ((pushComplexComp φ (ψ ≫ χ)).hom.app K) ≫
      DerivedCategory.Q.map ((pushComplex φ).map ((pushComplexComp ψ χ).hom.app K)) =
      DerivedCategory.Q.map ((pushComplexComp (φ ≫ ψ) χ).hom.app K) ≫
        DerivedCategory.Q.map ((pushComplexComp φ ψ).hom.app ((pushComplex χ).obj K)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pushComplexComp_assoc]
  have hq : DerivedCategory.Q.map ((pushComplex φ).map ((pushComplexComp ψ χ).hom.app K)) ≫
      (pushQ φ).inv.app ((pushComplex ψ).obj ((pushComplex χ).obj K)) =
      (pushQ φ).inv.app ((pushComplex (ψ ≫ χ)).obj K) ≫
        (push φ).map (DerivedCategory.Q.map ((pushComplexComp ψ χ).hom.app K)) :=
    (pushQ φ).inv.naturality ((pushComplexComp ψ χ).hom.app K)
  change (pushComp φ (ψ ≫ χ)).hom.app (DerivedCategory.Q.obj K) ≫
      (push φ).map ((pushComp ψ χ).hom.app (DerivedCategory.Q.obj K)) =
    (pushComp (φ ≫ ψ) χ).hom.app (DerivedCategory.Q.obj K) ≫
      (pushComp φ ψ).hom.app ((push χ).obj (DerivedCategory.Q.obj K))
  rw [pushComp_hom_app, pushComp_hom_app, pushComp_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [hn, pushComp_hom_app]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc (push φ) ((pushQ (ψ ≫ χ)).inv.app K), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id_app_assoc, ← reassoc_of% hc,
    reassoc_of% hq]
  rfl

/-- Coherence of a direct image with the identity of its source. -/
theorem pushComp_id_right {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (X : DerivedCategory (ModuleCat.{u} S)) :
    (pushComp φ (𝟙 S)).hom.app X ≫ (push φ).map ((pushId S).hom.app X) = 𝟙 ((push φ).obj X) := by
  let τ : push φ ⟶ push φ := (pushComp φ (𝟙 S)).hom ≫ Functor.whiskerRight (pushId S).hom (push φ)
  refine congr_app (?_ : τ = 𝟙 _) X
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) fun K => ?_
  have hq : DerivedCategory.Q.map ((pushComplex φ).map (idMap S K)) ≫
      (pushQ φ).inv.app K = (pushQ φ).inv.app ((pushComplex (𝟙 S)).obj K) ≫
        (push φ).map (DerivedCategory.Q.map (idMap S K)) :=
    (pushQ φ).inv.naturality (idMap S K)
  have hc : DerivedCategory.Q.map ((pushComplexComp φ (𝟙 S)).hom.app K) ≫
      DerivedCategory.Q.map ((pushComplex φ).map (idMap S K)) = 𝟙 _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans (DerivedCategory.Q.map_id ((pushComplex φ).obj K))
  change (pushComp φ (𝟙 S)).hom.app (DerivedCategory.Q.obj K) ≫
    (push φ).map ((pushId S).hom.app (DerivedCategory.Q.obj K)) = 𝟙 _
  rw [pushComp_hom_app, pushId_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (push φ) ((pushQ (𝟙 S)).inv.app K), Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, ← hq]
  refine (congrArg ((pushQ φ).hom.app K ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (pushQ φ).inv.app K) hc).trans (Category.id_comp _)))).trans ?_
  exact (pushQ φ).hom_inv_id_app K

/-- Coherence of a direct image with the identity of its target. -/
theorem pushComp_id_left {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (X : DerivedCategory (ModuleCat.{u} S)) :
    (pushComp (𝟙 R) φ).hom.app X ≫ (pushId R).hom.app ((push φ).obj X) = 𝟙 ((push φ).obj X) := by
  let τ : push φ ⟶ push φ := (pushComp (𝟙 R) φ).hom ≫ Functor.whiskerLeft (push φ) (pushId R).hom
  refine congr_app (?_ : τ = 𝟙 _) X
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} S) (ComplexShape.up ℤ)) fun K => ?_
  have hn : (push (𝟙 R)).map ((pushQ φ).inv.app K) ≫
      (pushId R).hom.app ((push φ).obj (DerivedCategory.Q.obj K)) =
      (pushId R).hom.app (DerivedCategory.Q.obj ((pushComplex φ).obj K)) ≫ (pushQ φ).inv.app K :=
    (pushId R).hom.naturality ((pushQ φ).inv.app K)
  have hc : DerivedCategory.Q.map ((pushComplexComp (𝟙 R) φ).hom.app K) ≫
      DerivedCategory.Q.map (idMap R ((pushComplex φ).obj K)) = 𝟙 _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans (DerivedCategory.Q.map_id ((pushComplex φ).obj K))
  change (pushComp (𝟙 R) φ).hom.app (DerivedCategory.Q.obj K) ≫
    (pushId R).hom.app ((push φ).obj (DerivedCategory.Q.obj K)) = 𝟙 _
  rw [pushComp_hom_app]
  simp only [Category.assoc]
  rw [hn, pushId_hom_app, Category.assoc, Iso.inv_hom_id_app_assoc, reassoc_of% hc]
  exact (pushQ φ).hom_inv_id_app K

/-- The pseudofunctor that takes an affine scheme to the derived category of modules over its ring
and a map to the direct image. -/
def pushPseudofunctor : LocallyDiscrete CommRingCat.{u}ᵒᵖ ⥤ᵖ Cat.{w, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun R => Cat.of (DerivedCategory (ModuleCat.{u} R.unop)))
    (fun f => (push f.unop).toCatHom)
    (fun R => Cat.Hom.isoMk (pushId R.unop))
    (fun f g => Cat.Hom.isoMk (pushComp g.unop f.unop))
    (fun f g h => by
      ext X
      have h₁ := pushComp_assoc h.unop g.unop f.unop X
      change (pushComp h.unop (g.unop ≫ f.unop)).hom.app X ≫
        (push h.unop).map ((pushComp g.unop f.unop).hom.app X) ≫ 𝟙 _ ≫
          (pushComp h.unop g.unop).inv.app ((push f.unop).obj X) ≫
            (pushComp (h.unop ≫ g.unop) f.unop).inv.app X = 𝟙 _
      rw [Category.id_comp, reassoc_of% h₁, Iso.hom_inv_id_app_assoc]
      exact (pushComp (h.unop ≫ g.unop) f.unop).hom_inv_id_app X)
    (fun f => by
      ext X
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (pushComp_id_right f.unop X))
    (fun f => by
      ext X
      exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (pushComp_id_left f.unop X))

end ComplementaryLemmas.AffineBaseChange

end
