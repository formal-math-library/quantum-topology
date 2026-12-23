import Canon.Lemmas.ClassicalLanglands.WeilPairing.FibreLine
import Canon.Lemmas.LanglandsStatement.RankOne.PicardPoints.SectionMaps

/-!
# Sections of line bundles and their inverse images

The inverse images of a family of line bundles on `X × S` along sections `S ⟶ X × S` form a line.
A section of a line bundle over an open set that contains the image of `S` has a value in it.  The
values are natural, semilinear, and generate when the open set is affine.

## Main definitions

* `ClassicalLanglands.sectionLine`: the line, with the values `ClassicalLanglands.sectionValue`.
* `ClassicalLanglands.pairSections X`, `ClassicalLanglands.pairFamily X`: the sections and the line
  bundles of the points of `Pic × X`.

## Main results

* `ClassicalLanglands.sectionLine_map`: the values are natural.
* `ClassicalLanglands.sectionValue_smul`: they are semilinear.
* `ClassicalLanglands.span_range_sectionValue`: they generate.
* `ClassicalLanglands.fibreLine_eq`: the universal fibres are of this kind.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite DerivedGeometry AlgebraicGeometry LanglandsStatement
open AlgebraicGeometry.LineBundleTensor (sectionMap)
open AlgebraicGeometry.Scheme.Modules (pullbackSectionHom)
open DetCohomology LanglandsStatement.StackLine

namespace ClassicalLanglands

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z : ClassicalPrestack k}
  (s : StackSection X.hom (spectra Z)) (E : BundleFamily X.hom (spectra Z))
  (hE : ∀ y, (E.obj y).IsInvertible) {a b : Z.obj}

/-- The line of the inverse images of a family of line bundles along sections. -/
def sectionLine : StackLine Z :=
  .ofBundle (StackSection.isLineBundle_fibre s E hE)

variable (a) in
/-- The value of a section over an open set that contains the image. -/
def sectionValue {U : (Total X.hom ((spectra Z).obj (op a))).Opens}
    (hU : ⊤ ≤ s.obj (op a) ⁻¹ᵁ U) : Γ(E.obj (op a), U) →+ (sectionLine s E hE).module a :=
  pullbackSectionHom (s.obj (op a)) (E.obj (op a)) hU

/-- The map of sections of a family of bundles. -/
def familyMap (φ : a ⟶ b) {U : (Total X.hom ((spectra Z).obj (op a))).Opens}
    {V : (Total X.hom ((spectra Z).obj (op b))).Opens}
    (h : V ≤ totalMap X.hom ((spectra Z).map φ.op) ⁻¹ᵁ U) :
    Γ(E.obj (op a), U) →+ Γ(E.obj (op b), V) :=
  ((E.map φ.op).hom.app V).hom.comp
    (pullbackSectionHom (totalMap X.hom ((spectra Z).map φ.op)) (E.obj (op a)) h)

/-- The values of sections are natural. -/
theorem sectionLine_map (φ : a ⟶ b) {U : (Total X.hom ((spectra Z).obj (op a))).Opens}
    {V : (Total X.hom ((spectra Z).obj (op b))).Opens} (hU : ⊤ ≤ s.obj (op a) ⁻¹ᵁ U)
    (hV : ⊤ ≤ s.obj (op b) ⁻¹ᵁ V) (h : V ≤ totalMap X.hom ((spectra Z).map φ.op) ⁻¹ᵁ U)
    (t : Γ(E.obj (op a), U)) :
    (sectionLine s E hE).map φ (sectionValue s E hE a hU t) =
      sectionValue s E hE b hV (familyMap E φ h t) := by
  have e : (s.fibre E).map φ.op =
      Scheme.Modules.squareMap (s.comp_totalMap φ.op).symm (E.map φ.op).hom := rfl
  refine (ofBundle_map (StackSection.isLineBundle_fibre s E hE) φ e _).trans ?_
  exact Scheme.Modules.squareMap_app (s.comp_totalMap φ.op).symm (E.map φ.op).hom hU le_top h hV t

/-- The values of sections are semilinear. -/
theorem sectionValue_smul {U : (Total X.hom ((spectra Z).obj (op a))).Opens}
    (hU : ⊤ ≤ s.obj (op a) ⁻¹ᵁ U) {r : Γ(Total X.hom ((spectra Z).obj (op a)), U)} {c : Z.p.obj a}
    (h : (s.obj (op a)).appLE U ⊤ hU r = functions a c) (t : Γ(E.obj (op a), U)) :
    sectionValue s E hE a hU (r • t) = c • sectionValue s E hE a hU t :=
  (Scheme.Modules.pullbackSection_smul _ hU r t).trans (congrArg (· • _) h)

/-- The values of sections over an affine open set generate. -/
theorem span_range_sectionValue {U : (Total X.hom ((spectra Z).obj (op a))).Opens}
    (hU : ⊤ ≤ s.obj (op a) ⁻¹ᵁ U) (h : IsAffineOpen U) :
    Submodule.span (Z.p.obj a) (Set.range (sectionValue s E hE a hU)) = ⊤ := by
  have : IsAffine ((spectra Z).obj (op a)).left := inferInstanceAs (IsAffine (Spec _))
  have := (hE (op a)).isQuasicoherent
  exact span_compHom (M := Γ((Scheme.Modules.pullback (s.obj (op a))).obj (E.obj (op a)), ⊤))
    (functions a) (bijective_functions a).2 _
    (Scheme.Modules.isBaseChangeMap_pullbackSection (s.obj (op a)) (E.obj (op a)) h
      (isAffineOpen_top _) hU).span_range

variable {E₁ E₂ : (picardPrestack X).obj}

/-- The map of sections of the universal family is that of the morphism of points. -/
theorem familyMap_picardFamily (φ : E₁ ⟶ E₂)
    {U : (Total X.hom ((spectra (picardPrestack X)).obj (op E₁))).Opens}
    {V : (Total X.hom ((spectra (picardPrestack X)).obj (op E₂))).Opens}
    (h : V ≤ totalMap X.hom ((spectra (picardPrestack X)).map φ.op) ⁻¹ᵁ U)
    (h' : V ≤ LineBundleTensor.baseMap
      (F := MonoidalCategory.tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (H := (algSpec (CommRingCat.of k)).rightOp) φ.base ⁻¹ᵁ U) (t : Γ(bundleAt E₁, U)) :
    familyMap (picardFamily X) φ h t = sectionMap
      (F := MonoidalCategory.tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (H := (algSpec (CommRingCat.of k)).rightOp) φ h' t :=
  congrArg ((LineBundleTensor.pointHom φ).app V)
    (Scheme.Modules.pullbackCongr_hom_pullbackSection _ (Autoduality.totalMap_eq_whiskerLeft
      (X := X) ((spectra (picardPrestack X)).map φ.op)) (bundleAt E₁) h t)

variable (X)

/-- The prestack of line bundles and points of `X`. -/
def pairPrestack : ClassicalPrestack k :=
  (picardPrestack X).prod (schemePrestack X)

/-- The sections `S ⟶ X × S` of the points of `Pic × X`. -/
def pairSections : StackSection X.hom (spectra (pairPrestack X)) :=
  .ofPoints (eqToHom (comp_spectra (ClassicalPrestack.fiberProductSnd (picardPrestack X).toFinal
    (schemePrestack X).toFinal)).symm ≫ Functor.whiskerLeft _ (schemePrestackPoint X))

/-- The line bundles of the points of `Pic × X`. -/
def pairFamily : BundleFamily X.hom (spectra (pairPrestack X)) :=
  (picardFamily X).pullback (ClassicalPrestack.fiberProductFst (picardPrestack X).toFinal
    (schemePrestack X).toFinal).toFunctor.op

variable {X}

/-- The line bundles of the points of `Pic × X` are invertible. -/
theorem isInvertible_pairFamily (d) : ((pairFamily X).obj d).IsInvertible :=
  isInvertible_picardFamily X (ClassicalPrestack.fiberProductFst (picardPrestack X).toFinal
    (schemePrestack X).toFinal) d

variable (X) in
/-- The universal fibres are the inverse images of the universal line bundle along the sections. -/
theorem fibreLine_eq :
    fibreLine X = sectionLine (pairSections X) (pairFamily X) isInvertible_pairFamily :=
  rfl

variable {d e : (pairPrestack X).obj}

/-- The map of sections of the line bundles of points of `Pic × X`. -/
theorem familyMap_pairFamily (ψ : d ⟶ e)
    {U : (Total X.hom ((spectra (pairPrestack X)).obj (op d))).Opens}
    {V : (Total X.hom ((spectra (pairPrestack X)).obj (op e))).Opens}
    (h : V ≤ totalMap X.hom ((spectra (pairPrestack X)).map ψ.op) ⁻¹ᵁ U)
    (h' : V ≤ LineBundleTensor.baseMap
      (F := MonoidalCategory.tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (H := (algSpec (CommRingCat.of k)).rightOp) ψ.fst.base ⁻¹ᵁ U) (t : Γ(bundleAt d.fst, U)) :
    familyMap (pairFamily X) ψ h t = sectionMap
      (F := MonoidalCategory.tensorLeft X ⋙ Over.forget (Spec (CommRingCat.of k)))
      (H := (algSpec (CommRingCat.of k)).rightOp) ψ.fst h' t :=
  familyMap_picardFamily ψ.fst h h' t

end ClassicalLanglands

end
