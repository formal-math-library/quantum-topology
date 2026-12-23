import Canon.Lemmas.ClassicalLanglands.ChernClass.ExtensionForms
import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedFormMap

/-!
# The extension of a line bundle and the logarithmic sequence

A line bundle `L` gives an extension of the constant sheaf by the closed one-forms, with the
transition functions `g⁻¹ dg`. In degree one this sequence maps to the de Rham complexes of the
logarithmic sequence `0 → O_X → E_L → N → 0`, where `N` consists of the operators that kill `1`. The
constant `1` goes to the form `v ↦ v` with values in `N`.

## Main definitions

* `ClassicalLanglands.extensionToDeRham`: the map of short exact sequences of complexes.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing

/-- A presheaf of vector spaces made a sheaf on the space. -/
abbrev toSheafOn (P : (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k) :
    TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat :=
  (presheafToSheaf (Opens.grothendieckTopology X.left) _).obj P

/-- The extension of a line bundle, as a sequence of sheaves on the space. -/
abbrev UnitsHom.sequence {F : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat} (θ : UnitsHom F)
    (L : X.left.Modules) : ShortComplex (TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat) :=
  θ.extension L

variable {F : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat}
  (ι : F ⟶ (formsSheaf X 1).obj (structureModule X)) {θ : UnitsHom F} {L : X.left.Modules}
  (hθ : ∀ (U : X.left.Opens) (g : Γ(X.left, U)ˣ) (v : vectorFields X U),
    oneFormValue (oneFormOf ι U (θ.app U (.ofMul g))) v = ↑g⁻¹ * vectorFieldApply v g)

/-- The forms of the sections of the extension, on the sheaf. -/
def extensionSheafToForms (L : X.left.Modules) :
    (θ.sequence L).X₂ ⟶ (formsSheaf X 1).obj (logExtension X L) :=
  ⟨sheafifyLift _ (extensionPresheafToForms ι L hθ)
    ((formsSheaf X 1).obj (logExtension X L)).property⟩

omit [CharZero k] in
variable (X) in
/-- The constant multiples of the form `v ↦ v`, on the constant sheaf. -/
def constantSheafToForms :
    toSheafOn ((Functor.const _).obj (ModuleCat.of k k)) ⟶
      (formsSheaf X 1).obj (augmentationIdeal X) :=
  ⟨sheafifyLift _ (constantsToForms X) ((formsSheaf X 1).obj (augmentationIdeal X)).property⟩

/-- On the one-forms it is the inclusion of the functions into the logarithmic extension. -/
theorem extension_f_comp :
    (θ.sequence L).f ≫ extensionSheafToForms ι hθ L =
      ι ≫ (formsSheaf X 1).map (functionsToLogExtension X L) := by
  have h := (sheafifyMap_sheafifyLift (Opens.grothendieckTopology X.left)
    (θ.constantsToExtension L) (extensionPresheafToForms ι L hθ)
      ((formsSheaf X 1).obj (logExtension X L)).property)
  refine ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans ((congrArg (toSheafify _ _ ≫ ·)
    h).trans ((toSheafify_sheafifyLift _ _ _).trans (constantsToExtension_comp ι hθ))))

/-- The image in the operators that kill `1` is the constant multiple of `v ↦ v`. -/
theorem extension_g_comp :
    (θ.sequence L).g ≫ constantSheafToForms X =
      extensionSheafToForms ι hθ L ≫ (formsSheaf X 1).map (logExtensionToAugmentation X L) := by
  have hN := ((formsSheaf X 1).obj (augmentationIdeal X)).property
  refine ObjectProperty.hom_ext _ ?_
  refine (sheafifyMap_sheafifyLift (Opens.grothendieckTopology X.left)
    (θ.extensionToConstants L) (constantsToForms X) hN).trans ?_
  refine Eq.trans ?_ (sheafifyLift_comp (Opens.grothendieckTopology X.left) _ _ _ hN)
  exact congrArg (fun f => sheafifyLift _ f hN) (extensionPresheafToForms_comp ι hθ).symm

omit [CharZero k] in
/-- A map out of a sheafification vanishes if it does on the presheaf. -/
private theorem sheafifyLift_comp_eq_zero {P : (Opens X.left)ᵒᵖ ⥤ ModuleCat.{u} k}
    {G H : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat} (a : P ⟶ G.obj) (d : G ⟶ H)
    (h : a ≫ d.hom = 0) :
    (⟨sheafifyLift _ a G.property⟩ : toSheafOn P ⟶ G) ≫ d = 0 := by
  refine ObjectProperty.hom_ext _ (sheafify_hom_ext _ _ _ H.property ?_)
  exact (toSheafify_sheafifyLift_assoc _ _ _ _).trans (h.trans Limits.comp_zero.symm)

variable {ι} (hι : ι ≫ (formsSheafD X 1).app (structureModule X) = 0)

include hι in
/-- The forms of the extension are closed. -/
theorem extensionSheafToForms_d :
    extensionSheafToForms ι hθ L ≫ (formsSheafD X 1).app (logExtension X L) = 0 :=
  sheafifyLift_comp_eq_zero _ _ (NatTrans.ext (funext fun _ => ModuleCat.hom_ext (LinearMap.ext
    fun p => dForm_extensionForm ι hθ (fun V s => congrArg (fun f : F ⟶ _ =>
      (f.hom.app (op V)).hom s) hι) p)))

omit [CharZero k] in
/-- The form `v ↦ v` is closed. -/
theorem constantSheafToForms_d :
    constantSheafToForms X ≫ (formsSheafD X 1).app (augmentationIdeal X) = 0 :=
  sheafifyLift_comp_eq_zero _ _ (NatTrans.ext (funext fun U => ModuleCat.hom_ext
    (LinearMap.ext_ring ((congrArg (dForm (augmentationIdeal X) 1 U.unop) (one_smul k (show
      ((formsSheaf X 1).obj (augmentationIdeal X)).obj.obj U from fieldForm X U.unop))).trans
        dForm_fieldForm))))

variable (L) in
/-- **The extension of a line bundle by closed one-forms**, in degree one, maps to the de Rham
complexes of the logarithmic sequence. -/
def extensionToDeRham : (θ.sequence L).map (sheafInDegree k X.left.toTopCat (1 : ℕ)) ⟶
    (logSequence X L).map (deRhamSheaf X) where
  τ₁ := closedFormMap hι
  τ₂ := closedFormMap (extensionSheafToForms_d hθ hι)
  τ₃ := closedFormMap constantSheafToForms_d
  comm₁₂ := (closedFormMap_comp hι (extensionSheafToForms_d hθ hι) _ _
    (extension_f_comp ι hθ)).symm
  comm₂₃ := (closedFormMap_comp (extensionSheafToForms_d hθ hι) constantSheafToForms_d _ _
    (extension_g_comp ι hθ)).symm

end ClassicalLanglands

end
