import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Basic

/-!
# Direct image along the inclusion of a union of components

Along the inclusion of a full subcategory which is closed under sources and targets, the right and
the left Kan extension are both the extension by zero. Hence direct image with compact support is
left adjoint to restriction for a functor which is an equivalence on such a subcategory.
-/

open CategoryTheory Limits

universe w w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

variable (k : Type w) [Field k] {X Y Z : Cat.{w, w}} (φ : X ⥤ Y) [φ.Full] [φ.Faithful]
  (hφ : ∀ {x : X} {y : Y}, (φ.obj x ⟶ y) → φ.essImage y)
  (hφ' : ∀ {x : X} {y : Y}, (y ⟶ φ.obj x) → φ.essImage y)

include hφ hφ' in
/-- The extension by zero of the restriction of a right Kan extension is that extension. -/
lemma isIso_counit_ran (F : X ⥤ ModuleCat.{w} k) :
    IsIso ((φ.lanAdjunction (ModuleCat.{w} k)).counit.app (φ.ran.obj F)) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun y => ?_
  by_cases hy : φ.essImage y
  · obtain ⟨x, ⟨e⟩⟩ := hy
    have := IsIso.of_isIso_fac_left ((φ.lanAdjunction (ModuleCat.{w} k)).right_triangle_components
      (φ.ran.obj F))
    exact (NatTrans.isIso_app_iff_of_iso _ e).1 ((NatTrans.isIso_iff_isIso_app _).1 this x)
  · have h₁ : IsEmpty (CostructuredArrow φ y) := ⟨fun f => hy (hφ f.hom)⟩
    have h₂ : IsEmpty (StructuredArrow y φ) := ⟨fun f => hy (hφ' f.hom)⟩
    have h₃ : IsZero ((φ.lan.obj (φ ⋙ φ.ran.obj F)).obj y) := ((IsZero.iff_id_eq_zero _).2
      (colimit.hom_ext fun j => isEmptyElim j)).of_iso (φ.leftKanExtensionObjIsoColimit _ y)
    have h₄ : IsZero ((φ.ran.obj F).obj y) := ((IsZero.iff_id_eq_zero _).2
      (limit.hom_ext fun j => isEmptyElim j)).of_iso (φ.ranObjObjIsoLimit F y)
    exact ⟨(h₃.iso h₄).inv, h₃.eq_of_src _ _, h₄.eq_of_src _ _⟩

/-- The right Kan extension is the extension by zero. -/
def ranIsoLan : φ.ran ≅ (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _) :=
  have (F : X ⥤ ModuleCat.{w} k) : IsIso ((Functor.whiskerLeft φ.ran
      (φ.lanAdjunction (ModuleCat.{w} k)).counit).app F) := isIso_counit_ran k φ hφ hφ' F
  have := NatIso.isIso_of_isIso_app
    (Functor.whiskerLeft φ.ran (φ.lanAdjunction (ModuleCat.{w} k)).counit)
  (asIso (Functor.whiskerLeft φ.ran (φ.lanAdjunction (ModuleCat.{w} k)).counit)).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso (φ.ranAdjunction (ModuleCat.{w} k)).counit) φ.lan ≪≫
        φ.lan.leftUnitor

variable [∀ X : Cat.{w, w}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{w} k)]
  [PreservesFiniteLimits (φ.lan : (X ⥤ ModuleCat.{w} k) ⥤ _)]

/-- The derived direct image is the extension by zero. -/
def lowerStarIso : lowerStar k φ ≅ lowerShriek k φ :=
  (lowerStarAdj k φ).rightAdjointUniq
    ((φ.ranAdjunction (ModuleCat.{w} k)).ofNatIsoRight (ranIsoLan k φ hφ hφ')).mapDerived

/-- If `p` restricts to an equivalence `g` on a union of components, then extension by zero followed
by the derived direct image along `p` is left adjoint to restriction along `g`. -/
def componentAdj (p : Y ⥤ Z) (g : X ⥤ Z) [g.IsEquivalence] (e : φ ⋙ p ≅ g) :
    lowerShriek k φ ⋙ lowerStar k p ⊣ restrict k g :=
  have := isEquivalence_restrict k g
  let E := (restrict k g).asEquivalence
  E.symm.toAdjunction.ofNatIsoLeft <|
    E.toAdjunction.rightAdjointUniq (((lowerStarAdj k p).comp (lowerStarAdj k φ)).ofNatIsoLeft
      (restrictComp k φ p g e).symm) ≪≫ Functor.isoWhiskerRight (lowerStarIso k φ hφ hφ') _

end ComplementaryLemmas.DerivedFunctors
