import Canon.Lemmas.ClassicalLanglands.ChernClass.DLog
import Canon.Lemmas.ClassicalLanglands.ChernClass.LogSequenceMap
import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.FormClasses

/-!
# The first Chern class in the hypercohomology of the de Rham complex

The first Chern class of a line bundle `L` on a smooth scheme `X` lies in `Ext²(O_X, O_X)`. In the
hypercohomology of the de Rham complex it is the image under `dlog` of the class of `L`.

It is the product of the extensions `0 → N → D_X → O_X → 0` and `0 → O_X → E_L → N → 0`. The
connecting map of the first takes the class of the function `1` to that of the form `v ↦ v` with
values in `N`. That of the second takes this one to the image of the class of `L`, because the
extension of the constant sheaf by closed one-forms that `L` defines maps to the second sequence.

## Main definitions

* `ClassicalLanglands.dlogClass`: the image of the class of a line bundle under `dlog`.

## Main results

* `ClassicalLanglands.hypercohomologyδ_oneSection`,
  `ClassicalLanglands.hypercohomologyδ_fieldSection`: the two connecting maps.
* `ClassicalLanglands.deRhamComparison_chernClass`: the first Chern class is this image.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
  DerivedGeometry TopCat.SheafComplex ComplementaryLemmas.Hypercohomology

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing hasExt_differentialOperatorSheaf

variable (X) in
/-- The form `v ↦ v` as a closed global section. -/
def fieldSection : LinearMap.ker (diff ((deRhamSheaf X).obj (augmentationIdeal X)).obj (1 : ℕ)
    ((1 : ℕ) + 1) ⊤) :=
  ⟨formSection (fieldForm X ⊤), LinearMap.mem_ker.2 ((diff_formSection _).trans
    ((congrArg formSection dForm_fieldForm).trans (map_zero _)))⟩

/-- The unit of the constant sheaf on the whole space. -/
theorem constantSheafAdj_unit_app {R : Type u} [CommRing R] {Y : TopCat.{u}}
    (A : ModuleCat.{u} R) :
    (constantSheafAdj (Opens.grothendieckTopology Y) (ModuleCat.{u} R)
      (Limits.isTerminalTop (α := Opens Y))).unit.app A =
        (toSheafify (Opens.grothendieckTopology Y)
          ((Functor.const (Opens Y)ᵒᵖ).obj A)).app (op ⊤) := by
  refine (Adjunction.comp_unit_app _ _ _).trans ?_
  exact Category.id_comp _

/-- The map from the constant sheaf given by the form `v ↦ v`. -/
theorem evalOne_constantSheafToForms :
    evalOne ((formsSheaf X 1).obj (augmentationIdeal X)) (constantSheafToForms X) =
      fieldForm X ⊤ := by
  have h := congrArg (fun f : (Functor.const (Opens X.left)ᵒᵖ).obj (ModuleCat.of k k) ⟶
      ((formsSheaf X 1).obj (augmentationIdeal X)).obj => (f.app (op ⊤)).hom (1 : k))
    (toSheafify_sheafifyLift (Opens.grothendieckTopology X.left) (constantsToForms X)
      ((formsSheaf X 1).obj (augmentationIdeal X)).property)
  have h1 : ((constantsToForms X).app (op ⊤)).hom (1 : k) =
      (show ((formsSheaf X 1).obj (augmentationIdeal X)).obj.obj (op ⊤) from fieldForm X ⊤) :=
    one_smul k _
  refine Eq.trans ?_ (h.trans h1)
  exact congrArg (fun t : ModuleCat.of k k ⟶ (unitSheaf k X.left.toTopCat).obj.obj (op ⊤) =>
    ((constantSheafToForms X).hom.app (op ⊤)).hom (t.hom (1 : k)))
      (constantSheafAdj_unit_app (ModuleCat.of k k))

/-- The map of complexes given by the form `v ↦ v`. -/
theorem ofClosedSection_fieldSection :
    ofClosedSection ((deRhamSheaf X).obj (augmentationIdeal X)) 1 (fieldSection X) =
      closedFormMap (constantSheafToForms_d (X := X)) := by
  have h : ofSection (F := ((deRhamSheaf X).obj (augmentationIdeal X)).obj.X (1 : ℕ))
      (fieldSection X).1 =
        constantSheafToForms X ≫ (deRhamSheafXIso (augmentationIdeal X) 1).inv :=
    (bijective_evalOne _).1 ((evalOne_ofSection _).trans (congrArg
      (fun η => ((deRhamSheafXIso (augmentationIdeal X) 1).inv.hom.app (op ⊤)).hom η)
        evalOne_constantSheafToForms).symm)
  refine ObjectProperty.hom_ext _ (HomologicalComplex.from_single_hom_ext ?_)
  refine (ofClosedSection_f _ 1 (fieldSection X)).trans ?_
  exact (congrArg (_ ≫ ·) h).trans (closedFormMap_f constantSheafToForms_d).symm

/-- The function `1` is the value of the operator `1`. -/
theorem mapValues_operatorOne :
    RelativeForm.mapValues ((forgetAction X).map (evaluationAtOne X)) (operatorOne X ⊤) =
      homForm (𝟙 (structureModule X)) :=
  RelativeForm.ext fun D _ => (map_one (restrictSections X D.le)).symm

variable (X) in
/-- The function `1` as a closed global section. -/
def oneSection : LinearMap.ker (diff ((deRhamSheaf X).obj (structureModule X)).obj (0 : ℕ)
    ((0 : ℕ) + 1) ⊤) :=
  ⟨formSection (homForm (𝟙 (structureModule X))), LinearMap.mem_ker.2 ((diff_formSection _).trans
    ((congrArg formSection (dForm_homForm (𝟙 (structureModule X)))).trans (map_zero _)))⟩

/-- The values of the logarithmic derivative of a unit. -/
theorem oneFormValue_dlog (U : X.left.Opens) (g : Γ(X.left, U)ˣ) (v : vectorFields X U) :
    oneFormValue (oneFormOf (closedOneForms.ι X) U ((dlog X).app U (.ofMul g))) v =
      ↑g⁻¹ * vectorFieldApply v g := by
  have h (f : Γ(X.left, U)) : X.left.presheaf.map (homOfLE (selfDomain U).le).op f = f :=
    ConcreteCategory.congr_hom (X.left.presheaf.map_id (op U)) f
  refine (eval_logForm g (selfDomain U) fun _ => v).trans ?_
  exact congrArg₂ (fun a b => a * vectorFieldApply v b) (h _) (h _)

/-- The class of the logarithmic derivatives `dlog g` of the changes of frame of a line bundle in
the hypercohomology of the de Rham complex: the image of the class of the line bundle in
`H¹(X, O_X^×)` under `dlog`, which takes units to closed one-forms. -/
def dlogClass {L : X.left.Modules} (hL : HasFrames L) :
    (hypercohomology k X.left.toTopCat 2).obj ((deRhamSheaf X).obj (structureModule X)) :=
  ((hypercohomology k X.left.toTopCat 2).map (closedFormMap (closedOneForms.ι_comp X))).hom
    ((dlog X).lineClass hL)

variable [CharZero k] [Smooth X.hom]

/-- The connecting map of the augmentation takes the class of the function `1` to that of the form
`v ↦ v`. -/
theorem hypercohomologyδ_oneSection :
    (hypercohomologyδ k X.left.toTopCat (S := (augmentationSequence X).map (deRhamSheaf X))
      (shortExact_map_deRhamSheaf (augmentationSequence_shortExact X)) (0 : ℕ) (0 + 1 : ℕ) rfl).hom
        (sectionClass _ 0 (oneSection X)) = sectionClass _ 1 (fieldSection X) :=
  hypercohomologyδ_sectionClass (S := (augmentationSequence X).map (deRhamSheaf X))
    (shortExact_map_deRhamSheaf (augmentationSequence_shortExact X))
    (formSection (operatorOne X ⊤))
    ((sectionsHom_formSection _ _).trans (congrArg formSection mapValues_operatorOne))
    ((sectionsHom_formSection _ _).trans ((congrArg formSection dForm_operatorOne.symm).trans
      (diff_formSection _).symm))

variable {F : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat}
  {ι : F ⟶ (formsSheaf X 1).obj (structureModule X)} {θ : UnitsHom F} {L : X.left.Modules}
  (hθ : ∀ (U : X.left.Opens) (g : Γ(X.left, U)ˣ) (v : vectorFields X U),
    oneFormValue (oneFormOf ι U (θ.app U (.ofMul g))) v = ↑g⁻¹ * vectorFieldApply v g)
  (hι : ι ≫ (formsSheafD X 1).app (structureModule X) = 0)

include hθ in
/-- The connecting map of the logarithmic sequence takes the class of the form `v ↦ v` to the image
of the class of the line bundle. -/
theorem hypercohomologyδ_fieldSection (hL : HasFrames L) :
    (hypercohomologyδ k X.left.toTopCat (S := (logSequence X L).map (deRhamSheaf X))
      (shortExact_map_deRhamSheaf (logSequence_shortExact X L hL)) (1 : ℕ) (1 + 1 : ℕ) rfl).hom
        (sectionClass _ 1 (fieldSection X)) =
      ((hypercohomology k X.left.toTopCat 2).map (closedFormMap hι)).hom (θ.lineClass hL) := by
  have h := ConcreteCategory.congr_hom (hypercohomologyδ_naturality k X.left.toTopCat
    (shortExact_map_sheafInDegree k X.left.toTopCat (θ.extension_shortExact hL) 1)
    (shortExact_map_deRhamSheaf (logSequence_shortExact X L hL)) (extensionToDeRham L hθ hι) 1 2
      rfl) (oneClass k X.left.toTopCat 1)
  refine Eq.trans ?_ h.symm
  exact congrArg (fun f => (hypercohomologyδ k X.left.toTopCat
    (S := (logSequence X L).map (deRhamSheaf X))
      (shortExact_map_deRhamSheaf (logSequence_shortExact X L hL)) (1 : ℕ) (1 + 1 : ℕ) rfl).hom
        (((hypercohomology k X.left.toTopCat (1 : ℕ)).map f).hom (oneClass k X.left.toTopCat 1)))
          ofClosedSection_fieldSection

omit [CharZero k] [Smooth X.hom] in
variable (X) in
/-- The class of the function `1`. -/
theorem hypercohomologyOne_eq_oneSection :
    hypercohomologyOne X = sectionClass _ 0 (oneSection X) :=
  hypercohomologyOne_eq _ (ConcreteCategory.congr_hom (congrArg (fun f :
    (formsSheaf X 0).obj (structureModule X) ⟶ _ => f.hom.app (op ⊤))
      (deRhamSheafXIso (structureModule X) 0).inv_hom_id) (homForm (𝟙 (structureModule X))))

/-- **The first Chern class of a line bundle is the class of the logarithmic derivatives** `dlog g`
of its changes of frame, in the hypercohomology of the de Rham complex. -/
theorem deRhamComparison_chernClass (hL : HasFrames L) :
    ((deRhamComparison X 2).hom.app (structureModule X)).hom (chernClass X L hL) =
      dlogClass hL := by
  obtain ⟨⟨h₀, h⟩, -⟩ := (existsUnique_deRhamCohomology_iso_hypercohomology X).choose_spec
  have h₁ := h (augmentationSequence_shortExact X) 0 (Ext.mk₀ (𝟙 (structureModule X)))
  have h₂ := h (logSequence_shortExact X L hL) 1 (augmentationSequence_shortExact X).extClass
  have h₃ : ((deRhamComparison X 1).hom.app (augmentationIdeal X)).hom
      (augmentationSequence_shortExact X).extClass = sectionClass _ 1 (fieldSection X) := by
    refine (congrArg ((deRhamComparison X 1).hom.app (augmentationIdeal X)).hom
      (Ext.mk₀_id_comp _).symm).trans (h₁.trans (Eq.trans ?_ hypercohomologyδ_oneSection))
    exact congrArg _ (h₀.trans (hypercohomologyOne_eq_oneSection X))
  refine h₂.trans (Eq.trans ?_
    (hypercohomologyδ_fieldSection oneFormValue_dlog (closedOneForms.ι_comp X) hL))
  exact congrArg _ h₃

end ClassicalLanglands

end
