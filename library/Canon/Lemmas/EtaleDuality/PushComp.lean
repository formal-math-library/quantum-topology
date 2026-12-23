import Canon.Lemmas.ComplementaryLemmas.EtalePush.Comp
import Canon.Lemmas.EtaleDuality.Basic
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardAssoc

/-!
# Direct images of étale sheaves along compositions

The direct image along a composition of morphisms of schemes is the composition of the direct
images, for étale sheaves of modules and for their complexes. These isomorphisms satisfy the
associativity law.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open ComparisonTheorems.GeometricCanonicalBasis

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X Y Z W : Scheme.{u}} {h : W ⟶ Z} {g : Z ⟶ Y} {f : Y ⟶ X}
  {hg : W ⟶ Y} {gf : Z ⟶ X} {k : W ⟶ X}

section BaseChange

/-- Morphisms to a threefold base change agree if their compositions with the projections do. -/
theorem etaleBaseChange_hom_ext₃ {U : X.Etale} {V : W.Etale}
    {a b : V ⟶ h.etaleBaseChange.obj (g.etaleBaseChange.obj (f.etaleBaseChange.obj U))}
    (e : ((a.left ≫ pullback.fst _ h) ≫ pullback.fst _ g) ≫ pullback.fst U.hom f =
      ((b.left ≫ pullback.fst _ h) ≫ pullback.fst _ g) ≫ pullback.fst U.hom f) : a = b := by
  have h₁ {S T : Scheme.{u}} {t : S ⟶ T} {V : S.Etale} {U : T.Etale}
      (a : V ⟶ t.etaleBaseChange.obj U) : (a.left ≫ pullback.fst U.hom t) ≫ U.hom = V.hom ≫ t :=
    (Category.assoc _ _ _).trans ((congrArg (a.left ≫ ·) pullback.condition).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) (Over.w a.hom))))
  have h₂ (a : V ⟶ h.etaleBaseChange.obj (g.etaleBaseChange.obj (f.etaleBaseChange.obj U))) :
      ((a.left ≫ pullback.fst _ h) ≫ pullback.fst _ g) ≫ (f.etaleBaseChange.obj U).hom =
        (V.hom ≫ h) ≫ g :=
    (Category.assoc _ _ _).trans ((congrArg ((a.left ≫ pullback.fst _ h) ≫ ·)
      pullback.condition).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (h₁ a))))
  exact MorphismProperty.Over.Hom.ext (pullback.hom_ext (pullback.hom_ext (pullback.hom_ext e
    ((h₂ a).trans (h₂ b).symm)) ((h₁ a).trans (h₁ b).symm)) ((Over.w a.hom).trans
      (Over.w b.hom).symm))

/-- The associativity law for base changes. -/
theorem etaleBaseChangeComp_assoc (w₁ : h ≫ g = hg) (w₂ : g ≫ f = gf) (w₃ : hg ≫ f = k)
    (w₄ : h ≫ gf = k) (U : X.Etale) : (etaleBaseChangeComp hg f k w₃).inv.app U ≫
        (etaleBaseChangeComp h g hg w₁).inv.app (f.etaleBaseChange.obj U) =
      (etaleBaseChangeComp h gf k w₄).inv.app U ≫
        h.etaleBaseChange.map ((etaleBaseChangeComp g f gf w₂).inv.app U) := by
  subst w₁ w₂ w₃
  exact etaleBaseChange_hom_ext₃ (comp_eq_of_comp_eq
    (MorphismProperty.Over.pullbackComp_left_fst_fst h g (f.etaleBaseChange.obj U))
    (MorphismProperty.Over.pullbackComp_left_fst_fst (h ≫ g) f U) (pullback.lift_fst _ _ _)
    (MorphismProperty.Over.pullbackComp_left_fst_fst g f U)
    (MorphismProperty.Over.pullbackComp_left_fst_fst h (g ≫ f) U))

end BaseChange

namespace EtaleSheaf

variable (κ) in
/-- The direct image along the identity is the identity. -/
def pushId : push κ (𝟙 X) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (etaleBaseChangeId X) (ModuleCat.{u} κ) _

/-- The direct image along a composition `gf` of `g` and `f` is the composition of the direct
images. -/
def pushComp (w : g ≫ f = gf) : push κ g ⋙ push κ f ≅ push κ gf :=
  Functor.sheafPushforwardContinuousComp' (etaleBaseChangeComp g f gf w) (ModuleCat.{u} κ) _ _ _

/-- The associativity law for the direct images of sheaves. -/
theorem pushComp_assoc (w₁ : h ≫ g = hg) (w₂ : g ≫ f = gf) (w₃ : hg ≫ f = k) (w₄ : h ≫ gf = k)
    (M : EtaleSheaf κ W) : (push κ f).map ((pushComp w₁).hom.app M) ≫ (pushComp w₃).hom.app M =
      (pushComp w₂).hom.app ((push κ h).obj M) ≫ (pushComp w₄).hom.app M :=
  Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦
    congrArg (fun φ ↦ φ.hom m) (map_op_comp_map_op M.obj
      (etaleBaseChangeComp_assoc w₁ w₂ w₃ w₄ U.unop)))))

end EtaleSheaf

namespace EtaleComplex

variable (κ) in
/-- The derived direct image along the identity is the identity. -/
def pushId : push κ (𝟙 X) ≅ 𝟭 _ :=
  rightDerivedFunctorPlusCongr (EtaleSheaf.pushId κ) ≪≫ rightDerivedFunctorPlusId _

/-- The derived direct image along a composition `gf` of `g` and `f` is the composition of the
derived direct images. -/
def pushComp (w : g ≫ f = gf) : push κ g ⋙ push κ f ≅ push κ gf :=
  rightDerivedFunctorPlusComp (EtaleSheaf.pushComp w)

/-- The associativity law for the derived direct images. -/
theorem pushComp_assoc (w₁ : h ≫ g = hg) (w₂ : g ≫ f = gf) (w₃ : hg ≫ f = k) (w₄ : h ≫ gf = k)
    (K : EtaleComplex κ W) : (push κ f).map ((pushComp w₁).hom.app K) ≫ (pushComp w₃).hom.app K =
      (pushComp w₂).hom.app ((push κ h).obj K) ≫ (pushComp w₄).hom.app K :=
  rightDerivedFunctorPlusComp_assoc (EtaleSheaf.pushComp w₁) (EtaleSheaf.pushComp w₂)
    (EtaleSheaf.pushComp w₃) (EtaleSheaf.pushComp w₄) (EtaleSheaf.pushComp_assoc w₁ w₂ w₃ w₄) K

end EtaleComplex

end EtaleDuality
