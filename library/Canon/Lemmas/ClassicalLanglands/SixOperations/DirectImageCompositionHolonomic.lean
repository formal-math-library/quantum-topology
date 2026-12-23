import Canon.Lemmas.ClassicalLanglands.SixOperations.BoundedAboveComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionMap
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageCompositionTor
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferFormCompositionStalk
import Canon.Lemmas.ClassicalLanglands.SixOperations.TransferLeftSheaf

/-!
# Direct images compose along a closed immersion

For a closed immersion `g : X ⟶ Z` and a map `p : Z ⟶ Y` of smooth schemes, a map of bimodules
`g⁻¹D_{Y←Z} ⊗ D_{Z←X} ⟶ D_{Y←X}` bijective on stalks, together with the vanishing of the higher
Tor of the two factors, identifies `p_* g_*` with `(g ≫ p)_*` on objects bounded above. The
composition map of the transfer bimodules is such a map, so direct images compose on holonomic
complexes.

## Main results

* `ClassicalLanglands.closedDirectImageCompIso`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holPush_comp`
-/

noncomputable section

universe w w₁ w₂ w₃ u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Z Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Z.hom] [Smooth Y.hom] (g : X ⟶ Z) (p : Z ⟶ Y)
  (hT : TopCat.Presheaf.IsSheaf (transferBimoduleLeft p).carrier.presheaf)
  (θ : RelativeBimodule.SquareHom (RelativeBimodule.idRingHom (differentialOperatorSheaf X)).hom
    (inverseImageRingCompHom g.left.base p.left.base (differentialOperatorSheaf Y)).hom
    (rfl : 𝟙 X.left.toTopCat ≫ 𝟙 X.left.toTopCat = 𝟙 X.left.toTopCat ≫ 𝟙 X.left.toTopCat)
    (RelativeBimodule.inverseImageComp g.left.base (transferBimoduleLeft p) hT
      (transferBimoduleLeft g))
    (transferBimoduleLeft (g ≫ p)))
  (hg : Topology.IsClosedEmbedding g.left.base)
  (hTor : ∀ x, ((transferBimoduleLeft p).inverseImage g.left.base hT).IsTorAcyclicAt x
    (DerivedTensor.stalkObj (transferBimoduleLeft g).carrier
      ((𝟙 X.left.toTopCat : X.left.toTopCat ⟶ X.left.toTopCat) x)))
  (hθ : ∀ x, Function.Bijective (θ.stalkMap x))
  [HasDerivedCategory.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

omit hg hTor hθ in
/-- The comparison `p_* g_* ⟶ (g ≫ p)_*` given by the map of transfer bimodules. -/
def closedDirectImageCompHom : directImage g ⋙ directImage p ⟶ directImage (g ≫ p) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing (g.left.base ≫ p.left.base)
      (differentialOperatorSheaf Y).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj)
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj)
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj)
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing (g.left.base ≫ p.left.base) (differentialOperatorSheaf Y).obj)
  RelativeBimodule.compositionHom g.left.base p.left.base (differentialOperatorSheaf Y)
    (constantsHom Z) (constantsHom X) (transferBimoduleLeft p) hT (transferBimoduleLeft g)
    (transferBimoduleLeft (g ≫ p)) θ

include hg hTor hθ in
/-- The comparison is invertible on complexes bounded above. -/
theorem isIso_closedDirectImageCompHom_app
    (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ) {b : ℤ}
    (hL : ∀ n, b < n → IsZero (L.X n)) :
    IsIso ((closedDirectImageCompHom g p hT θ).app (DerivedCategory.Q.obj L)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (inverseImageRing (g.left.base ≫ p.left.base)
      (differentialOperatorSheaf Y).obj))
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing g.left.base (differentialOperatorSheaf Z).obj)
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj)
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing g.left.base
      (inverseImageRing p.left.base (differentialOperatorSheaf Y).obj).obj)
  haveI := isLeftAdjoint_Qh_sheafOfModules
    (inverseImageRing (g.left.base ≫ p.left.base) (differentialOperatorSheaf Y).obj)
  RelativeBimodule.isIso_compositionHom_app (g := g.left.base)
    p.left.base (differentialOperatorSheaf Y) (constantsHom Z) (constantsHom X)
    (transferBimoduleLeft p) hT (transferBimoduleLeft g) (transferBimoduleLeft (g ≫ p)) θ hg
    hTor hθ L hL

/-- **`p_* g_* ≅ (g ≫ p)_*`** on objects bounded above, from the map of transfer bimodules. -/
def closedDirectImageCompIso :
    (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        directImage g ⋙ directImage p ≅
      (DerivedCategory.TStructure.t
        (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι ⋙
        directImage (g ≫ p) :=
  haveI : IsIso (Functor.whiskerLeft (DerivedCategory.TStructure.t
      (C := SheafOfModules.{u} (differentialOperatorSheaf X))).minus.ι
      (closedDirectImageCompHom g p hT θ)) := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
    rw [Functor.whiskerLeft_app]
    obtain ⟨L, ⟨b, hL⟩, ⟨i⟩⟩ := DerivedCategory.exists_isStrictlyLE_iso K
    exact (NatTrans.isIso_app_iff_of_iso _ i).1 (isIso_closedDirectImageCompHom_app g p hT θ hg
      hTor hθ L
      fun n hn => L.isZero_of_isStrictlyLE b n hn)
  asIso (Functor.whiskerLeft _ (closedDirectImageCompHom g p hT θ))

/-- An isomorphism of composites on the objects of `M` gives one of the restrictions to smaller
properties. -/
theorem nonempty_lift_comp_lift_iso {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {PA M : ObjectProperty A} {PB : ObjectProperty B} {PC : ObjectProperty C} {F : A ⥤ B}
    {G : B ⥤ C} {H : A ⥤ C} (hM : PA ≤ M) {hF : ∀ K : PA.FullSubcategory, PB (F.obj K.obj)}
    {hG : ∀ K : PB.FullSubcategory, PC (G.obj K.obj)}
    {hH : ∀ K : PA.FullSubcategory, PC (H.obj K.obj)} (e : M.ι ⋙ F ⋙ G ≅ M.ι ⋙ H) :
    Nonempty (PB.lift (PA.ι ⋙ F) hF ⋙ PC.lift (PB.ι ⋙ G) hG ≅ PC.lift (PA.ι ⋙ H) hH) :=
  ⟨(PC.fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE hM) e)⟩

end ClassicalLanglands

namespace ClassicalLanglands.ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k) {X Z Y : SmoothVariety k} (g : X ⟶ Z)
  [IsClosedImmersion (toSchemeHom g)] (p : Z ⟶ Y)

/-- **Direct images compose along a closed immersion** on holonomic complexes. -/
theorem nonempty_holPush_comp : Nonempty (P.holPush g ⋙ P.holPush p ≅ P.holPush (g ≫ p)) :=
  haveI : IsClosedImmersion g.hom.left := inferInstanceAs (IsClosedImmersion (toSchemeHom g))
  nonempty_lift_comp_lift_iso (fun _ h => h.1.2)
    (closedDirectImageCompIso g.hom p.hom _ (formCompositionHom g.hom p.hom)
      (toSchemeHom g).isClosedEmbedding
      (isTorAcyclicAt_inverseImage_transferBimoduleLeft g.hom p.hom)
      (bijective_stalkMap_formCompositionHom g.hom p.hom))

end ClassicalLanglands.ProperComparison.HolonomicPreservation

end
