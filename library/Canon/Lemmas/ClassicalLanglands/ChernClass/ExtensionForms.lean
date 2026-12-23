import Canon.Lemmas.ClassicalLanglands.ChernClass.FrameForms
import Canon.Lemmas.ClassicalLanglands.ChernClass.TwoCharts
import Canon.Lemmas.ClassicalLanglands.ChernClass.UnitExtension
import Canon.Lemmas.ClassicalLanglands.DModule.DirectImageHolonomic
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafFunctor

/-!
# Forms with values in the logarithmic extension

Let `θ : O_X^× → F` be a homomorphism to a sheaf that maps to the one-forms, with `θ(g)` going to
`g⁻¹ dg`. A section of the extension given by `θ` and a line bundle `L` is a constant `r` with a
one-form `φ(e)` for every frame `e` of `L`, where `φ(g e) = φ(e) + r g⁻¹ dg`. It gives a one-form
with values in the logarithmic extension of `L`: its value on a vector field `v` consists of the
functions `φ(e)(v)` and the operator `r v`.

## Main definitions

* `ClassicalLanglands.oneFormValue`: the values of a one-form on vector fields.
* `ClassicalLanglands.extensionForm`: the one-form of a section of the extension.
* `ClassicalLanglands.extensionPresheafToForms`: the map of presheaves.

## Main results

* `ClassicalLanglands.dForm_extensionForm`: the form is closed if the one-forms `φ(e)` are.
* `ClassicalLanglands.constantsToExtension_comp`,
  `ClassicalLanglands.extensionPresheafToForms_comp`: the map commutes with those of the extensions.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra sectionOperatorsRing isFlatConnection_functions

section Value

variable {B B' : X.left.Opens}

/-- The values of a one-form on the vector fields of its open. -/
def oneFormValue (η : RelativeForm (𝟙 X) (structureValues X) 1 B) :
    vectorFields X B →ₗ[Γ(X.left, B)] Γ(X.left, B) :=
  (AlternatingMap.ofSubsingleton Γ(X.left, B) (vectorFields X B) Γ(X.left, B) (0 : Fin 1)).symm
    (functionForm η)

theorem oneFormValue_add (η η' : RelativeForm (𝟙 X) (structureValues X) 1 B)
    (v : vectorFields X B) : oneFormValue (η + η') v = oneFormValue η v + oneFormValue η' v :=
  DFunLike.congr_fun (functionForm_add η η') fun _ => v

theorem oneFormValue_smul (a : Γ(X.left, B)) (η : RelativeForm (𝟙 X) (structureValues X) 1 B)
    (v : vectorFields X B) : oneFormValue (a • η) v = a * oneFormValue η v :=
  DFunLike.congr_fun (functionForm_smul a η) fun _ => v

theorem oneFormValue_restrict (h : B' ≤ B) (η : RelativeForm (𝟙 X) (structureValues X) 1 B)
    (v : vectorFields X B) :
    oneFormValue (RelativeForm.restrict h η) (restrictVectorField h v) =
      restrictSections X h (oneFormValue η v) :=
  functionForm_restrict h η fun _ => v

/-- A closed one-form on a commutator. -/
theorem oneFormValue_lie (η : RelativeForm (𝟙 X) (structureValues X) 1 B)
    (hη : dForm (structureModule X) 1 B η = 0) (v w : vectorFields X B) :
    oneFormValue η ⁅v, w⁆ =
      vectorFieldApply v (oneFormValue η w) - vectorFieldApply w (oneFormValue η v) := by
  have h := (congrArg functionForm hη).symm.trans (functionForm_dForm η)
  have h0 : functionForm (0 : RelativeForm (𝟙 X) (structureValues X) 2 B) = 0 := by
    simpa using functionForm_add (0 : RelativeForm (𝟙 X) (structureValues X) 2 B) 0
  have e := (DFunLike.congr_fun (h0.symm.trans h) ![v, w]).trans
    (DeRhamForm.diff_one (functionForm η) ![v, w])
  exact (sub_eq_zero.1 e.symm).symm

end Value

variable {F : Sheaf (Opens.grothendieckTopology X.left) (ModuleCat.{u} k)}
  (ι : F ⟶ (formsSheaf X 1).obj (structureModule X)) {θ : UnitsHom F} {L : X.left.Modules}
  {W : X.left.Opens}

/-- The one-form of a section. -/
def oneFormOf (U : X.left.Opens) (s : F.obj.obj (op U)) :
    RelativeForm (𝟙 X) (structureValues X) 1 U :=
  (ι.hom.app (op U)).hom s

theorem oneFormOf_add (U : X.left.Opens) (s t : F.obj.obj (op U)) :
    oneFormOf ι U (s + t) = oneFormOf ι U s + oneFormOf ι U t :=
  map_add (ι.hom.app (op U)).hom s t

theorem oneFormOf_smul (U : X.left.Opens) (r : k) (s : F.obj.obj (op U)) :
    oneFormOf ι U (r • s) = algebraMap k Γ(X.left, U) r • oneFormOf ι U s :=
  map_smul (ι.hom.app (op U)).hom r s

theorem oneFormOf_restrict {U V : X.left.Opens} (h : V ≤ U) (s : F.obj.obj (op U)) :
    oneFormOf ι V ((F.obj.map (homOfLE h).op).hom s) =
      RelativeForm.restrict h (oneFormOf ι U s) :=
  ConcreteCategory.congr_hom (ι.hom.naturality (homOfLE h).op) s

variable (hθ : ∀ (U : X.left.Opens) (g : Γ(X.left, U)ˣ) (v : vectorFields X U),
    oneFormValue (oneFormOf ι U (θ.app U (.ofMul g))) v = ↑g⁻¹ * vectorFieldApply v g)

include hθ in
/-- The value of a one-form after a change of frame. -/
theorem oneFormValue_transition {B B' : X.left.Opens} (h : B' ≤ B) (s : F.obj.obj (op B)) (r : k)
    (g : Γ(X.left, B')ˣ) (v : vectorFields X B) :
    oneFormValue (oneFormOf ι B' ((F.obj.map (homOfLE h).op).hom s + r • θ.app B' (.ofMul g)))
        (restrictVectorField h v) =
      restrictSections X h (oneFormValue (oneFormOf ι B s) v) +
        r • (↑g⁻¹ * vectorFieldApply (restrictVectorField h v) g) := by
  let ev (η : RelativeForm (𝟙 X) (structureValues X) 1 B') : Γ(X.left, B') :=
    oneFormValue η (restrictVectorField h v)
  refine (congrArg ev (oneFormOf_add ι B' _ _)).trans ((oneFormValue_add _ _ _).trans
    (congrArg₂ (· + ·) ?_ ?_))
  · exact (congrArg ev (oneFormOf_restrict ι h s)).trans (oneFormValue_restrict h _ v)
  · refine (congrArg ev (oneFormOf_smul ι B' r _)).trans ((oneFormValue_smul _ _ _).trans ?_)
    exact (congrArg (_ * ·) (hθ B' g _)).trans (Algebra.smul_def r _).symm

variable [CharZero k]

/-- The logarithmic derivative by a multiple of a vector field. -/
theorem logDerivative_operatorAt_smul {V : X.left.Opens} (B : X.left.affineOpens) (h : B.1 ≤ V)
    (g : Γ(X.left, B.1)ˣ) (r : k) (v : vectorFields X V) :
    logDerivative g (operatorAt (r • v.1) B h) =
      r • (↑g⁻¹ * vectorFieldApply (restrictVectorField h v) g) := by
  refine (map_smul (logDerivative g) r (operatorAt v.1 B h)).trans (congrArg (r • ·) ?_)
  exact logDerivative_of_leibniz g _ (v.2 ⟨B.1, h⟩)

include hθ in
/-- A section of the extension by forms, a family of one-forms at the frames, has values on the
vector fields in the logarithmic extension. -/
theorem mem_logExtensionSections (p : θ.extensionSections L W) {V : X.left.Opens} (hV : V ≤ W)
    (v : vectorFields X V) :
    ((fun c => oneFormValue (oneFormOf ι _ (p.1.2 (c.widen hV))) (restrictVectorField c.le v),
      p.1.1 • v.1) : (∀ c : Frame L V, FrameValue c) × differentialOperatorsOn X V) ∈
        logExtensionSections X L V := by
  refine ⟨fun U => ?_, fun c d h g hg => ?_⟩
  · exact (congrArg (p.1.1 • ·) (vectorField_apply_one v U)).trans (smul_zero p.1.1)
  · refine (congrArg (fun s => oneFormValue (oneFormOf ι d.support.1 s)
      (restrictVectorField d.le v)) (p.2 (c.widen hV) (d.widen hV) h g hg)).trans ?_
    refine (oneFormValue_transition ι hθ h (p.1.2 (c.widen hV)) p.1.1 g
      (restrictVectorField c.le v)).trans ?_
    exact congrArg (_ + ·) (logDerivative_operatorAt_smul d.support d.le g p.1.1 v).symm

/-- The values of a section of the extension by forms on the vector fields of an open. -/
def extensionValue (p : θ.extensionSections L W) {V : X.left.Opens} (hV : V ≤ W) :
    vectorFields X V →+ DSections (logExtension X L) V :=
  AddMonoidHom.mk' (fun v => (⟨_, mem_logExtensionSections ι hθ p hV v⟩ :
      logExtensionSections X L V)) fun v w => Subtype.ext (Prod.ext (funext fun c => by
        refine (congrArg (oneFormValue (oneFormOf ι _ (p.1.2 (c.widen hV)))) (Subtype.ext (map_add
          (restrictOperators X c.le) v.1 w.1))).trans (map_add _ _ _)) (smul_add p.1.1 v.1 w.1))

theorem extensionValue_smul (p : θ.extensionSections L W) {V : X.left.Opens} (hV : V ≤ W)
    (a : Γ(X.left, V)) (v : vectorFields X V) :
    extensionValue ι hθ p hV (a • v) =
      functionSMul (logExtension X L) a (extensionValue ι hθ p hV v) :=
  Subtype.ext (Prod.ext (funext fun c => (congrArg
    (oneFormValue (oneFormOf ι _ (p.1.2 (c.widen hV))))
      (ConnectionAlong.restrictVectorField_smul c.le a v)).trans
        ((oneFormValue (oneFormOf ι _ (p.1.2 (c.widen hV)))).map_smul (restrictSections X c.le a)
          (restrictVectorField c.le v)))
    (mul_smul_comm p.1.1 (mulOn X V a) v.1).symm)

/-- The one-form with values in the logarithmic extension. -/
def extensionForm (p : θ.extensionSections L W) :
    RelativeForm (𝟙 X) ((forgetAction X).obj (logExtension X L)) 1 W :=
  valuesForm (fun _ hV => extensionValue ι hθ p hV) (fun _ hV => extensionValue_smul ι hθ p hV)
    fun _ _ _ _ _ => Subtype.ext (Prod.ext (funext fun _ => rfl) rfl)

theorem dForm_extensionForm
    (hι : ∀ (U : X.left.Opens) s, dForm (structureModule X) 1 U (oneFormOf ι U s) = 0)
    (p : θ.extensionSections L W) :
    dForm (logExtension X L) 1 W (extensionForm ι hθ p) = 0 :=
  dForm_valuesForm _ _ _ fun V hV v w => Subtype.ext (Prod.ext (funext fun c => by
    refine (congrArg (oneFormValue (oneFormOf ι _ (p.1.2 (c.widen hV))))
      (restrictVectorField_lie c.le v w)).trans ?_
    exact oneFormValue_lie _ (hι _ _) (restrictVectorField c.le v)
      (restrictVectorField c.le w)) <| by
    refine (smul_sub p.1.1 (v.1 * w.1) (w.1 * v.1)).trans ?_
    exact congrArg₂ (· - ·) (mul_smul_comm p.1.1 v.1 w.1).symm (mul_smul_comm p.1.1 w.1 v.1).symm)

theorem extensionValue_add_left (p q : θ.extensionSections L W) {V : X.left.Opens} (hV : V ≤ W)
    (v : vectorFields X V) : extensionValue ι hθ (p + q) hV v =
      extensionValue ι hθ p hV v + extensionValue ι hθ q hV v :=
  Subtype.ext (Prod.ext (funext fun c =>
    (congrArg (fun η : RelativeForm (𝟙 X) (structureValues X) 1 c.support.1 =>
      oneFormValue η (restrictVectorField c.le v))
        (oneFormOf_add ι _ (p.1.2 (c.widen hV)) (q.1.2 (c.widen hV)))).trans
          (oneFormValue_add _ _ _)) (add_smul p.1.1 q.1.1 v.1))

theorem extensionValue_smul_left (r : k) (p : θ.extensionSections L W) {V : X.left.Opens}
    (hV : V ≤ W) (v : vectorFields X V) : extensionValue ι hθ (r • p) hV v =
      functionSMul (logExtension X L) (algebraMap k Γ(X.left, V) r) (extensionValue ι hθ p hV v) :=
  Subtype.ext (Prod.ext (funext fun c => by
    refine (congrArg (fun η : RelativeForm (𝟙 X) (structureValues X) 1 c.support.1 =>
      oneFormValue η (restrictVectorField c.le v))
        (oneFormOf_smul ι _ r (p.1.2 (c.widen hV)))).trans ((oneFormValue_smul _ _ _).trans ?_)
    exact congrArg (fun a : Γ(X.left, c.support.1) => a *
      oneFormValue (oneFormOf ι c.support.1 (p.1.2 (c.widen hV))) (restrictVectorField c.le v))
        ((restrictSections X c.le).commutes r).symm) (by
    refine (mul_smul r p.1.1 v.1).trans ?_
    exact (Algebra.smul_def r (p.1.1 • v.1)).trans
      (congrArg (· * (p.1.1 • v.1)) (mulOn_algebraMap V r).symm)))

/-- The forms of the sections of the extension over an open. -/
def extensionToForms (W : X.left.Opens) :
    θ.extensionSections L W →ₗ[k] ((formsSheaf X 1).obj (logExtension X L)).obj.obj (op W) where
  toFun p := extensionForm ι hθ p
  map_add' p q := RelativeForm.ext fun _ _ => extensionValue_add_left ι hθ p q _ _
  map_smul' r p := RelativeForm.ext fun D v => by
    refine (extensionValue_smul_left ι hθ r p _ _).trans ?_
    exact congrArg (fun a : Γ(X.left, D.dom) => functionSMul (logExtension X L) a
      (extensionValue ι hθ p D.le (restrictVectorField D.le_preimage (v 0))))
        ((restrictSections X D.le).commutes r).symm

variable (L) in
/-- The forms of the sections of the extension. -/
def extensionPresheafToForms :
    θ.extensionPresheaf L ⟶ ((formsSheaf X 1).obj (logExtension X L)).obj where
  app U := ModuleCat.ofHom (X := (θ.extensionPresheaf L).obj U)
    (Y := ((formsSheaf X 1).obj (logExtension X L)).obj.obj U) (extensionToForms ι hθ U.unop)
  naturality _ _ _ := rfl

/-- On the forms themselves they are the forms with values in the functions. -/
theorem constantsToExtension_comp :
    θ.constantsToExtension L ≫ extensionPresheafToForms ι L hθ =
      ι.hom ≫ ((formsSheaf X 1).map (functionsToLogExtension X L)).hom := by
  refine NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
  refine RelativeForm.ext fun D v => Subtype.ext (Prod.ext (funext fun c => ?_) (zero_smul k _))
  have h : c.support.1 ≤ U.unop := c.le.trans D.le
  have hD : c.support.1 ≤ D.base := c.le.trans D.le_preimage
  refine (congrArg (fun η : RelativeForm (𝟙 X) (structureValues X) 1 c.support.1 =>
    oneFormValue η (restrictVectorField hD (v 0))) (oneFormOf_restrict ι h s)).trans ?_
  have e := (oneFormOf ι U.unop s).res_eval D ((selfDomain c.support.1).map h) hD c.le v
  refine Eq.trans ?_ e.symm
  exact congrArg ((oneFormOf ι U.unop s).eval ((selfDomain c.support.1).map h))
    (funext fun j => congrArg (fun i => restrictVectorField hD (v i)) (Subsingleton.elim 0 j))

omit [CharZero k] in
variable (X) in
/-- The constant multiples of the form `v ↦ v`. -/
def constantsToForms : (Functor.const (Opens X.left)ᵒᵖ).obj (ModuleCat.of k k) ⟶
    ((formsSheaf X 1).obj (augmentationIdeal X)).obj where
  app U := ModuleCat.ofHom (X := ModuleCat.of k k)
    (Y := ((formsSheaf X 1).obj (augmentationIdeal X)).obj.obj U)
    (LinearMap.toSpanSingleton k _ (fieldForm X U.unop))
  naturality U _ i := ModuleCat.hom_ext (LinearMap.ext_ring ((one_smul k _).trans
    (congrArg (((formsSheaf X 1).obj (augmentationIdeal X)).obj.map i).hom
      (one_smul k (show ((formsSheaf X 1).obj (augmentationIdeal X)).obj.obj U from
        fieldForm X U.unop))).symm))

/-- In the operators that kill `1` they are the multiples of `v ↦ v`. -/
theorem extensionPresheafToForms_comp :
    extensionPresheafToForms ι L hθ ≫ ((formsSheaf X 1).map (logExtensionToAugmentation X L)).hom =
      θ.extensionToConstants L ≫ constantsToForms X := by
  refine NatTrans.ext (funext fun U => ModuleCat.hom_ext (LinearMap.ext fun p => ?_))
  refine RelativeForm.ext fun D v => Subtype.ext ?_
  let P : differentialOperatorsOn X D.dom := (restrictVectorField D.le_preimage (v 0)).1
  change p.1.1 • P = mulOn X D.dom (restrictSections X D.le (algebraMap k _ p.1.1)) * P
  rw [AlgHom.commutes, mulOn_algebraMap, Algebra.smul_def]

end ClassicalLanglands

end
