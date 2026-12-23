/-
The extension of the augmentation ideal by functions that a line bundle defines.
-/
import Canon.DerivedGeometry.DModules
import Canon.Lemmas.ClassicalLanglands.LogDerivative
import Canon.Lemmas.DerivedGeometry.OperatorOrder

/-!
# The logarithmic extension of a line bundle

Let `X` be a scheme over a field `k` of characteristic zero. The differential operators that kill
`1` form the left ideal `augmentationIdeal X`, the kernel of `D_X → O_X`, `P ↦ P 1`. For an
`O_X`-module `L` a section of `logExtension X L` over `U` is an operator `P` in this ideal with a
function `f(V, e)` for every frame `e` of `L` on an affine open `V ⊆ U`, such that
`f(W, g e) = f(V, e) + P (log g)` on `W ⊆ V`. For a line bundle it is an extension of the ideal by
`O_X`, split where `L` is trivial, with transition functions the logarithmic derivatives.

## Main definitions

* `ClassicalLanglands.IsFrame`: a frame of a module on an open.
* `ClassicalLanglands.augmentationIdeal`: the operators that kill `1`.
* `ClassicalLanglands.logExtension`: the extension.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The ring of operators on an open, named for the instance search. -/
@[reducible]
def sectionOperatorsRing (U : X.left.Opens) : Ring (differentialOperatorsOn X U) :=
  inferInstance

attribute [local instance] sectionOperatorsRing

section Frames

variable {X} (L : X.left.Modules)

/-- A section `e` of `L` on `V` is a frame: on every smaller open it is a basis. -/
def IsFrame {V : X.left.Opens} (e : Γ(L, V)) : Prop :=
  ∀ (W : X.left.Opens) (h : W ≤ V),
    Function.Bijective fun a : Γ(X.left, W) => a • L.presheaf.map (homOfLE h).op e

/-- A frame of `L` on an affine open inside `U`: the open and the section. -/
def Frame (U : X.left.Opens) : Type u :=
  {c : Σ V : X.left.affineOpens, Γ(L, V.1) // c.1.1 ≤ U ∧ IsFrame L c.2}

variable {L}

/-- The frame given by an affine open and a section. -/
def Frame.mk {U : X.left.Opens} (V : X.left.affineOpens) (h : V.1 ≤ U) (e : Γ(L, V.1))
    (he : IsFrame L e) : Frame L U :=
  ⟨⟨V, e⟩, h, he⟩

/-- The affine open of a frame. -/
def Frame.support {U : X.left.Opens} (c : Frame L U) : X.left.affineOpens := c.1.1

/-- The affine open of a frame lies in the given open. -/
theorem Frame.le {U : X.left.Opens} (c : Frame L U) : c.support.1 ≤ U := c.2.1

/-- The section of a frame. -/
def Frame.vec {U : X.left.Opens} (c : Frame L U) : Γ(L, c.support.1) := c.1.2

/-- The section of a frame is a frame. -/
theorem Frame.isFrame {U : X.left.Opens} (c : Frame L U) : IsFrame L c.vec := c.2.2

/-- A frame restricts to a frame. -/
theorem IsFrame.map {V : X.left.Opens} {e : Γ(L, V)} (he : IsFrame L e) {W : X.left.Opens}
    (h : W ≤ V) : IsFrame L (L.presheaf.map (homOfLE h).op e) := by
  intro T hT
  have := he T (hT.trans h)
  rw [show (homOfLE (hT.trans h)).op = (homOfLE h).op ≫ (homOfLE hT).op from rfl,
    L.presheaf.map_comp] at this
  exact this

/-- Restriction twice is restriction once. -/
theorem map_map_sections {V W T : X.left.Opens} (h : W ≤ V) (h' : T ≤ W) (e : Γ(L, V)) :
    L.presheaf.map (homOfLE h').op (L.presheaf.map (homOfLE h).op e) =
      L.presheaf.map (homOfLE (h'.trans h)).op e := by
  rw [show (homOfLE (h'.trans h)).op = (homOfLE h).op ≫ (homOfLE h').op from rfl,
    L.presheaf.map_comp]
  rfl

/-- The restriction of a frame to an affine open inside its support and inside `U'`. -/
def Frame.restrict {U U' : X.left.Opens} (c : Frame L U) (W : X.left.affineOpens)
    (hW : W.1 ≤ c.support.1) (hU : W.1 ≤ U') : Frame L U' :=
  Frame.mk W hU (L.presheaf.map (homOfLE hW).op c.vec) (c.isFrame.map hW)

/-- A change of frame restricts to a change of frame. -/
theorem Frame.restrict_transition {U U' : X.left.Opens} (c d : Frame L U)
    (h : d.support.1 ≤ c.support.1) (g : Γ(X.left, d.support.1)ˣ)
    (hg : d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE h).op c.vec)
    (W : X.left.affineOpens) (hW : W.1 ≤ d.support.1) (hU : W.1 ≤ U') :
    (d.restrict W hW hU).vec =
      ((Units.map (restrictSections X hW : Γ(X.left, d.support.1) →* Γ(X.left, W.1)) g :
          Γ(X.left, W.1)ˣ) : Γ(X.left, W.1)) •
        L.presheaf.map (homOfLE (le_refl W.1)).op (c.restrict W (hW.trans h) hU).vec := by
  show L.presheaf.map (homOfLE hW).op d.vec = _
  rw [hg, Scheme.Modules.map_smul, map_map_sections h hW]
  exact congrArg _ (map_map_sections (hW.trans h) le_rfl c.vec).symm

/-- A frame inside `U'` as a frame inside a larger open. -/
def Frame.widen {U U' : X.left.Opens} (c : Frame L U') (h : U' ≤ U) : Frame L U :=
  Frame.mk c.support (c.le.trans h) c.vec c.isFrame

end Frames

section Values

variable {X} {L : X.left.Modules}

/-- The functions on the support of a frame, where the value of a section at the frame lies. -/
def FrameValue {U : X.left.Opens} (c : Frame L U) : Type u :=
  Γ(X.left, c.support.1)

variable {U : X.left.Opens}

instance (c : Frame L U) : AddCommGroup (FrameValue c) :=
  inferInstanceAs (AddCommGroup Γ(X.left, c.support.1))

/-- Evaluation of the operators on `U` at the support of a frame. -/
def evalAt (c : Frame L U) : differentialOperatorsOn X U →+* Module.End k Γ(X.left, c.support.1) :=
  (Pi.evalRingHom (fun V : {V : X.left.Opens // V ≤ U} => Module.End k Γ(X.left, V.1))
    ⟨c.support.1, c.le⟩).comp (differentialOperatorsOn X U).val.toRingHom

/-- The operators on `U` act on the values at a frame inside `U`. -/
instance (c : Frame L U) : Module (differentialOperatorsOn X U) (FrameValue c) :=
  Module.compHom Γ(X.left, c.support.1) (evalAt c)

/-- The function of a value. -/
def FrameValue.fn {c : Frame L U} (v : FrameValue c) : Γ(X.left, c.support.1) := v

/-- The action on a value is the application of the operator. -/
theorem FrameValue.fn_smul {c : Frame L U} (P : differentialOperatorsOn X U) (v : FrameValue c) :
    (P • v).fn = P.1 ⟨c.support.1, c.le⟩ v.fn :=
  rfl

@[simp]
theorem FrameValue.fn_add {c : Frame L U} (v w : FrameValue c) : (v + w).fn = v.fn + w.fn := rfl

@[simp]
theorem FrameValue.fn_zero {c : Frame L U} : (0 : FrameValue c).fn = 0 := rfl

end Values

variable {X}

/-- An operator on `U` at an affine open inside `U`, where its order is finite. -/
def operatorAt {U : X.left.Opens} (P : differentialOperatorsOn X U) (V : X.left.affineOpens)
    (h : V.1 ≤ U) : differentialOperators k Γ(X.left, V.1) :=
  ⟨P.1 ⟨V.1, h⟩, exists_isDifferentialOperatorLE_of_isCompact X P ⟨V.1, h⟩ V.2.isCompact⟩

@[simp]
theorem coe_operatorAt {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (V : X.left.affineOpens) (h : V.1 ≤ U) :
    (operatorAt P V h : Module.End k Γ(X.left, V.1)) = P.1 ⟨V.1, h⟩ :=
  rfl

variable (X)

/-- The operators on `U` that kill the function `1`, a left ideal of `D_X(U)`. -/
def augmentationSections (U : X.left.Opens) :
    Submodule (differentialOperatorsOn X U) (differentialOperatorsOn X U) where
  carrier := {P | ∀ V, P.1 V 1 = 0}
  zero_mem' V := rfl
  add_mem' {P Q} hP hQ V := by
    show P.1 V 1 + Q.1 V 1 = 0
    rw [hP V, hQ V, add_zero]
  smul_mem' Q P hP V := by
    show Q.1 V (P.1 V 1) = 0
    rw [hP V, map_zero]

theorem mem_augmentationSections {U : X.left.Opens} {P : differentialOperatorsOn X U} :
    P ∈ augmentationSections X U ↔ ∀ V, P.1 V 1 = 0 :=
  Iff.rfl

variable [CharZero k] (L : X.left.Modules)

/-- The sections of the logarithmic extension of `L` over `U`: an operator that kills `1` and
functions on the supports of the frames that change by its logarithmic derivative. -/
def logExtensionSections (U : X.left.Opens) :
    Submodule (differentialOperatorsOn X U)
      ((∀ c : Frame L U, FrameValue c) × differentialOperatorsOn X U) where
  carrier := {p | p.2 ∈ augmentationSections X U ∧
    ∀ (c d : Frame L U) (h : d.support.1 ≤ c.support.1) (g : Γ(X.left, d.support.1)ˣ),
      d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE h).op c.vec →
        (p.1 d).fn = restrictSections X h (p.1 c).fn +
          logDerivative g (operatorAt p.2 d.support d.le)}
  zero_mem' := by
    refine ⟨zero_mem _, fun c d h g _ => ?_⟩
    have e : operatorAt (0 : differentialOperatorsOn X U) d.support d.le = 0 := rfl
    simp [e]
  add_mem' := by
    rintro p q ⟨hp, hp'⟩ ⟨hq, hq'⟩
    refine ⟨add_mem hp hq, fun c d h g hg => ?_⟩
    have e : operatorAt (p.2 + q.2) d.support d.le =
        operatorAt p.2 d.support d.le + operatorAt q.2 d.support d.le := rfl
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, FrameValue.fn_add, map_add, e,
      hp' c d h g hg, hq' c d h g hg]
    abel
  smul_mem' := by
    rintro Q p ⟨hp, hp'⟩
    refine ⟨Submodule.smul_mem _ Q hp, fun c d h g hg => ?_⟩
    have e : operatorAt (Q * p.2) d.support d.le =
        operatorAt Q d.support d.le * operatorAt p.2 d.support d.le := rfl
    have h1 := logDerivative_mul_of_apply_one_eq_zero g (operatorAt Q d.support d.le)
      (operatorAt p.2 d.support d.le) (hp ⟨d.support.1, d.le⟩)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Pi.smul_apply, FrameValue.fn_smul, e,
      h1, coe_operatorAt, hp' c d h g hg, map_add]
    rw [Q.2.1 ⟨c.support.1, c.le⟩ ⟨d.support.1, d.le⟩ h]

variable {X L}

/-- The change of frame in a section of the extension. -/
theorem logExtensionSections_transition {U : X.left.Opens} {p} (hp : p ∈ logExtensionSections X L U)
    (c d : Frame L U) (h : d.support.1 ≤ c.support.1) (g : Γ(X.left, d.support.1)ˣ)
    (hg : d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE h).op c.vec) :
    (p.1 d).fn = restrictSections X h (p.1 c).fn +
      logDerivative g (operatorAt p.2 d.support d.le) :=
  hp.2 c d h g hg

/-- The value at a restricted frame is the restriction of the value. -/
theorem logExtensionSections_restrict {U : X.left.Opens} {p} (hp : p ∈ logExtensionSections X L U)
    (c d : Frame L U) (h : d.support.1 ≤ c.support.1)
    (hd : d.vec = L.presheaf.map (homOfLE h).op c.vec) :
    (p.1 d).fn = restrictSections X h (p.1 c).fn := by
  rw [logExtensionSections_transition hp c d h 1 (by rw [Units.val_one, one_smul]; exact hd),
    logDerivative_one_eq_zero, add_zero]

variable (X L)

/-- Restriction of sections of the extension. -/
def restrictLogExtension {U U' : X.left.Opens} (h : U' ≤ U) (p : logExtensionSections X L U) :
    logExtensionSections X L U' :=
  ⟨(fun c => p.1.1 (c.widen h), restrictOperators X h p.1.2),
    fun V => p.2.1 ⟨V.1, V.2.trans h⟩,
    fun c d hcd g hg => p.2.2 (c.widen h) (d.widen h) hcd g hg⟩

/-- The action of `D_X(U)`, as a section ring of the sheaf, on the sections of the extension. -/
@[implicit_reducible]
def logExtensionAction (U : X.left.Opens) :
    Module ((differentialOperatorSheaf X).obj.obj (op U)) (logExtensionSections X L U) :=
  inferInstanceAs (Module (differentialOperatorsOn X U) (logExtensionSections X L U))

/-- The action of `D_X(U)`, as a section ring of the sheaf, on the augmentation ideal. -/
@[implicit_reducible]
def augmentationAction (U : X.left.Opens) :
    Module ((differentialOperatorSheaf X).obj.obj (op U)) (augmentationSections X U) :=
  inferInstanceAs (Module (differentialOperatorsOn X U) (augmentationSections X U))

/-- The sections of the logarithmic extension over `U` as a module. -/
private def logExtensionModule (U : (Opens X.left)ᵒᵖ) :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj U) :=
  letI := logExtensionAction X L U.unop
  ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) (logExtensionSections X L U.unop)

/-- Restriction of sections as a map of modules. -/
private def logExtensionRestriction {U V : (Opens X.left)ᵒᵖ} (i : U ⟶ V) :
    logExtensionModule X L U ⟶
      (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
        (logExtensionModule X L V) :=
  ModuleCat.homEquiv.symm
    { toFun := restrictLogExtension X L i.unop.le
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem logExtensionRestriction_id (U : (Opens X.left)ᵒᵖ) :
    logExtensionRestriction X L (𝟙 U) =
      (ModuleCat.restrictScalarsId' ((differentialOperatorSheaf X).obj.map (𝟙 U)).hom
        (congrArg RingCat.Hom.hom ((differentialOperatorSheaf X).obj.map_id U))).inv.app
          (logExtensionModule X L U) :=
  rfl

private theorem logExtensionRestriction_comp {U V W : (Opens X.left)ᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    logExtensionRestriction X L (i ≫ j) = logExtensionRestriction X L i ≫
      (ModuleCat.restrictScalars _).map (logExtensionRestriction X L j) ≫
        (ModuleCat.restrictScalarsComp' ((differentialOperatorSheaf X).obj.map i).hom
          ((differentialOperatorSheaf X).obj.map j).hom
          ((differentialOperatorSheaf X).obj.map (i ≫ j)).hom
          (congrArg RingCat.Hom.hom ((differentialOperatorSheaf X).obj.map_comp i j))).inv.app
            (logExtensionModule X L W) :=
  rfl

/-- The logarithmic extension as a presheaf of `D_X`-modules. -/
def logExtensionPresheaf : PresheafOfModules.{u} (differentialOperatorSheaf X).obj where
  obj U :=
    letI := logExtensionAction X L U.unop
    ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) (logExtensionSections X L U.unop)
  map {U V} i :=
    letI := logExtensionAction X L U.unop
    letI := logExtensionAction X L V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
        (ModuleCat.of ((differentialOperatorSheaf X).obj.obj V)
          (logExtensionSections X L V.unop)))
      { toFun := restrictLogExtension X L i.unop.le
        map_add' := (logExtensionRestriction X L i).hom.map_add
        map_smul' := (logExtensionRestriction X L i).hom.map_smul }
  map_id := logExtensionRestriction_id X L
  map_comp := @logExtensionRestriction_comp k _ X _ L

omit [CharZero k] in
/-- The operators on `U` that kill `1` as a module. -/
private def augmentationModule (U : (Opens X.left)ᵒᵖ) :
    ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj U) :=
  letI := augmentationAction X U.unop
  ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) (augmentationSections X U.unop)

omit [CharZero k] in
/-- Restriction of operators that kill `1` as a map of modules. -/
private def augmentationRestriction {U V : (Opens X.left)ᵒᵖ} (i : U ⟶ V) : augmentationModule X U ⟶
    (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
      (augmentationModule X V) :=
  ModuleCat.homEquiv.symm
    { toFun := fun P => (⟨restrictOperators X i.unop.le P.1,
        fun W => P.2 ⟨W.1, W.2.trans i.unop.le⟩⟩ : augmentationSections X V.unop)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [CharZero k] in
private theorem augmentationRestriction_id (U : (Opens X.left)ᵒᵖ) :
    augmentationRestriction X (𝟙 U) =
      (ModuleCat.restrictScalarsId' ((differentialOperatorSheaf X).obj.map (𝟙 U)).hom
        (congrArg RingCat.Hom.hom ((differentialOperatorSheaf X).obj.map_id U))).inv.app
          (augmentationModule X U) :=
  rfl

omit [CharZero k] in
private theorem augmentationRestriction_comp {U V W : (Opens X.left)ᵒᵖ} (i : U ⟶ V) (j : V ⟶ W) :
    augmentationRestriction X (i ≫ j) = augmentationRestriction X i ≫
      (ModuleCat.restrictScalars _).map (augmentationRestriction X j) ≫
        (ModuleCat.restrictScalarsComp' ((differentialOperatorSheaf X).obj.map i).hom
          ((differentialOperatorSheaf X).obj.map j).hom
          ((differentialOperatorSheaf X).obj.map (i ≫ j)).hom
          (congrArg RingCat.Hom.hom ((differentialOperatorSheaf X).obj.map_comp i j))).inv.app
            (augmentationModule X W) :=
  rfl

/-- Operators that kill `1`, as a presheaf of `D_X`-modules. -/
def augmentationPresheaf : PresheafOfModules.{u} (differentialOperatorSheaf X).obj where
  obj U :=
    letI := augmentationAction X U.unop
    ModuleCat.of ((differentialOperatorSheaf X).obj.obj U) (augmentationSections X U.unop)
  map {U V} i :=
    letI := augmentationAction X U.unop
    letI := augmentationAction X V.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars ((differentialOperatorSheaf X).obj.map i).hom).obj
        (ModuleCat.of ((differentialOperatorSheaf X).obj.obj V) (augmentationSections X V.unop)))
      { toFun := fun P => (⟨restrictOperators X i.unop.le P.1,
          fun W => P.2 ⟨W.1, W.2.trans i.unop.le⟩⟩ : augmentationSections X V.unop)
        map_add' := (augmentationRestriction X i).hom.map_add
        map_smul' := (augmentationRestriction X i).hom.map_smul }
  map_id := augmentationRestriction_id X
  map_comp := @augmentationRestriction_comp k _ X

omit [CharZero k] in
/-- Operators that kill `1` form a sheaf. -/
theorem augmentationPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (augmentationPresheaf X).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨P, hP, huniq⟩ := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).1
    (differentialOperatorPresheaf_isSheaf X) U (fun i => (sf i).1)
    (fun i j => congrArg Subtype.val (hsf i j))
  refine ⟨⟨P, fun V => ?_⟩, fun i => Subtype.ext (hP i), fun Q hQ =>
    Subtype.ext (huniq Q.1 fun i => congrArg Subtype.val (hQ i))⟩
  refine eq_of_restrictSections_eq X (fun i => V.1 ⊓ U i) (fun _ => inf_le_left) ?_ _ _ fun i => ?_
  · rw [← inf_iSup_eq]; exact le_inf le_rfl V.2
  · rw [P.2.1 V ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩ inf_le_left, map_one, map_zero]
    have h1 : (P.1 ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩) =
        (sf i).1.1 ⟨V.1 ⊓ U i, inf_le_right⟩ :=
      congrArg (fun R : differentialOperatorsOn X (U i) => R.1 ⟨V.1 ⊓ U i, inf_le_right⟩) (hP i)
    rw [h1]
    exact (sf i).2 _

/-- The logarithmic extension is a sheaf. -/
theorem logExtensionPresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (logExtensionPresheaf X L).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  obtain ⟨P, hP, hPuniq⟩ := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).1
    (differentialOperatorPresheaf_isSheaf X) U (fun i => (sf i).1.2)
    (fun i j => congrArg (fun q : logExtensionSections X L (U i ⊓ U j) => q.1.2) (hsf i j))
  -- two local sections agree at a frame lying in both opens
  have hagree : ∀ i j (d : Frame L (U i)) (hj : d.support.1 ≤ U j),
      ((sf i).1.1 d).fn = ((sf j).1.1 (Frame.mk d.support hj d.vec d.isFrame)).fn := fun i j d hj =>
    congrArg (fun q : logExtensionSections X L (U i ⊓ U j) =>
      (q.1.1 (Frame.mk d.support (le_inf d.le hj) d.vec d.isFrame)).fn) (hsf i j)
  let I : Frame L (iSup U) → Type u := fun c =>
    {x : ι × X.left.affineOpens // x.2.1 ≤ c.support.1 ∧ x.2.1 ≤ U x.1}
  let piece : ∀ (c : Frame L (iSup U)) (x : I c), Frame L (U x.1.1) := fun c x =>
    c.restrict x.1.2 x.2.1 x.2.2
  have hcov : ∀ c : Frame L (iSup U), c.support.1 ≤ iSup fun x : I c => x.1.2.1 := by
    intro c y hy
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (c.le hy)
    obtain ⟨W, hW, hyW, hWU⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := c.support.1 ⊓ U i) (x := y) ⟨hy, hi⟩
    exact Opens.mem_iSup.2 ⟨⟨(i, ⟨W, hW⟩), hWU.trans inf_le_left, hWU.trans inf_le_right⟩, hyW⟩
  have hcompat : ∀ (c : Frame L (iSup U)) (x y : I c),
      restrictSections X (inf_le_left : x.1.2.1 ⊓ y.1.2.1 ≤ x.1.2.1) ((sf x.1.1).1.1 (piece c x)).fn
        = restrictSections X (inf_le_right : x.1.2.1 ⊓ y.1.2.1 ≤ y.1.2.1)
            ((sf y.1.1).1.1 (piece c y)).fn := by
    intro c x y
    let K := {T : X.left.affineOpens // T.1 ≤ x.1.2.1 ⊓ y.1.2.1}
    refine eq_of_restrictSections_eq X (fun T : K => T.1.1) (fun T => T.2) ?_ _ _ fun T => ?_
    · intro z hz
      obtain ⟨W, hW, hzW, hWle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hz
      exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hWle⟩, hzW⟩
    · have hx : T.1.1 ≤ x.1.2.1 := T.2.trans inf_le_left
      have hy : T.1.1 ≤ y.1.2.1 := T.2.trans inf_le_right
      have e : ∀ (z : I c) (hz : T.1.1 ≤ z.1.2.1),
          restrictSections X hz ((sf z.1.1).1.1 (piece c z)).fn =
            ((sf z.1.1).1.1 (c.restrict T.1 (hz.trans z.2.1) (hz.trans z.2.2))).fn := by
        intro z hz
        refine (logExtensionSections_restrict (sf z.1.1).2 (piece c z)
          (c.restrict T.1 (hz.trans z.2.1) (hz.trans z.2.2)) hz ?_).symm
        exact (map_map_sections z.2.1 hz c.vec).symm
      refine (restrictSections_restrictSections X _ T.2 _).trans
        (Eq.trans ?_ (restrictSections_restrictSections X _ T.2 _).symm)
      exact ((e x hx).trans (hagree x.1.1 y.1.1
        (c.restrict T.1 (hx.trans x.2.1) (hx.trans x.2.2)) (hy.trans y.2.2))).trans (e y hy).symm
  have hglue : ∀ c : Frame L (iSup U), ∃! t : Γ(X.left, c.support.1), ∀ x : I c,
      restrictSections X x.2.1 t = ((sf x.1.1).1.1 (piece c x)).fn := fun c =>
    X.left.sheaf.existsUnique_gluing' (fun x : I c => x.1.2.1) c.support.1
      (fun x => homOfLE x.2.1) (hcov c) _ (hcompat c)
  choose f hf hfuniq using hglue
  have haug : P ∈ augmentationSections X (iSup U) := by
    intro V
    refine eq_of_restrictSections_eq X (fun i => V.1 ⊓ U i) (fun _ => inf_le_left) ?_ _ _
      fun i => ?_
    · rw [← inf_iSup_eq]; exact le_inf le_rfl V.2
    · rw [P.2.1 V ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩ inf_le_left, map_one, map_zero]
      have h1 : (P.1 ⟨V.1 ⊓ U i, inf_le_left.trans V.2⟩) =
          (sf i).1.2.1 ⟨V.1 ⊓ U i, inf_le_right⟩ :=
        congrArg (fun R : differentialOperatorsOn X (U i) => R.1 ⟨V.1 ⊓ U i, inf_le_right⟩) (hP i)
      rw [h1]
      exact (sf i).2.1 _
  have hmem : ((f, P) : (∀ c : Frame L (iSup U), FrameValue c) × _) ∈
      logExtensionSections X L (iSup U) := by
    refine ⟨haug, fun c d h g hg => ?_⟩
    refine eq_of_restrictSections_eq X (fun x : I d => x.1.2.1) (fun x => x.2.1) (hcov d) _ _
      fun x => ?_
    let y : I c := ⟨x.1, x.2.1.trans h, x.2.2⟩
    have hop : operatorAt P x.1.2 (x.2.1.trans d.le) =
        operatorAt (sf x.1.1).1.2 x.1.2 x.2.2 := Subtype.ext (congrArg
      (fun R : differentialOperatorsOn X (U x.1.1) => R.1 ⟨x.1.2.1, x.2.2⟩) (hP x.1.1))
    have hlog := map_logDerivative (restrictSections X x.2.1) g (operatorAt P d.support d.le)
      (operatorAt P x.1.2 (x.2.1.trans d.le))
      (fun s => P.2.1 ⟨d.support.1, d.le⟩ ⟨x.1.2.1, x.2.1.trans d.le⟩ x.2.1 s)
    have h1 := logExtensionSections_transition (sf x.1.1).2 (piece c y) (piece d x) le_rfl _
      (Frame.restrict_transition c d h g hg x.1.2 x.2.1 x.2.2)
    have h2 : restrictSections X (le_refl x.1.2.1) ((sf x.1.1).1.1 (piece c y)).fn =
        restrictSections X (x.2.1.trans h) (f c) :=
      (restrictSections_self X _ _).trans (hf c y).symm
    refine (hf d x).trans (h1.trans ?_)
    refine Eq.trans ?_ (map_add (restrictSections X x.2.1) _ _).symm
    refine congrArg₂ (· + ·) (h2.trans (restrictSections_restrictSections X h x.2.1 _).symm) ?_
    rw [hlog, hop]
    rfl
  refine ⟨⟨(f, P), hmem⟩, fun i => ?_, fun Q hQ => ?_⟩
  · refine Subtype.ext (Prod.ext (funext fun c => ?_) (hP i))
    show f (c.widen (le_iSup U i)) = (sf i).1.1 c
    refine (hfuniq (c.widen (le_iSup U i)) ((sf i).1.1 c).fn fun x => ?_).symm
    have h1 := hagree i x.1.1 (c.restrict x.1.2 x.2.1 (x.2.1.trans c.le)) x.2.2
    exact (logExtensionSections_restrict (sf i).2 c
      (c.restrict x.1.2 x.2.1 (x.2.1.trans c.le)) x.2.1 rfl).symm.trans h1
  · refine Subtype.ext (Prod.ext (funext fun c => ?_)
      (hPuniq Q.1.2 fun i => congrArg (fun q : logExtensionSections X L (U i) => q.1.2) (hQ i)))
    refine hfuniq c (Q.1.1 c).fn fun x => ?_
    exact (logExtensionSections_restrict Q.2 c (c.restrict x.1.2 x.2.1 (x.2.1.trans c.le)) x.2.1
      rfl).symm.trans (congrArg (fun q : logExtensionSections X L (U x.1.1) =>
        (q.1.1 (piece c x)).fn) (hQ x.1.1))

/-- The sheaf of left `D_X`-modules of differential operators that kill `1`, the kernel of
`D_X → O_X`, `P ↦ P 1`. -/
def augmentationIdeal : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := augmentationPresheaf X
  isSheaf := augmentationPresheaf_isSheaf X

/-- The logarithmic extension of `L`, a sheaf of left `D_X`-modules. -/
def logExtension : SheafOfModules.{u} (differentialOperatorSheaf X) where
  val := logExtensionPresheaf X L
  isSheaf := logExtensionPresheaf_isSheaf X L

end ClassicalLanglands
