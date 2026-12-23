/-
The first Chern class of a line bundle in de Rham cohomology.
-/
import Canon.ClassicalLanglands.ChernClass.LogExtension
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.ClassicalLanglands.SheafOfModules.ShortExact
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass

/-!
# The first Chern class of a line bundle

For a scheme `X` over a field `k` of characteristic zero, `H²_dR(X) = Ext²(O_X, O_X)` in left
`D_X`-modules. The class of a line bundle `L` there is the Yoneda product of two extensions,
`0 → N → D_X → O_X → 0` with `N` the operators that kill `1`, and the logarithmic extension
`0 → O_X → E_L → N → 0`, whose transition functions are `P ↦ P (log g)`; this is the image of
the class of `L` under `dlog`.

## Main definitions

* `ClassicalLanglands.HasFrames`: a module is locally free of rank one.
* `ClassicalLanglands.augmentationSequence`, `ClassicalLanglands.logSequence`: the two extensions.
* `ClassicalLanglands.chernClass`: the class.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

section Frames

variable {X} (L : X.left.Modules)

/-- A module has frames when every point has a neighbourhood on which it has one: it is a line
bundle. -/
def HasFrames : Prop :=
  ∀ x : X.left, ∃ (U : X.left.Opens) (_ : x ∈ U) (e : Γ(L, U)), IsFrame L e

variable {L}

/-- A line bundle has frames on a basis of affine opens. -/
theorem HasFrames.exists_frame (hL : HasFrames L) {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    ∃ c : Frame L U, x ∈ c.support.1 := by
  obtain ⟨V, hxV, e, he⟩ := hL x
  obtain ⟨W, hW, hxW, hle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := U ⊓ V) (x := x) ⟨hx, hxV⟩
  exact ⟨Frame.mk ⟨W, hW⟩ (hle.trans inf_le_left)
    (L.presheaf.map (homOfLE (hle.trans inf_le_right)).op e) (he.map (hle.trans inf_le_right)), hxW⟩

/-- Two frames on the same open differ by a unit. -/
theorem IsFrame.exists_unit {V : X.left.Opens} {e e' : Γ(L, V)} (he : IsFrame L e)
    (he' : IsFrame L e') : ∃ g : Γ(X.left, V)ˣ, e' = (g : Γ(X.left, V)) • e := by
  have hid : ∀ z : Γ(L, V), L.presheaf.map (homOfLE (le_refl V)).op z = z := fun z => by
    rw [show (homOfLE (le_refl V)).op = 𝟙 _ from rfl, L.presheaf.map_id]
    rfl
  have hb := he V le_rfl
  have hb' := he' V le_rfl
  simp only [hid] at hb hb'
  obtain ⟨a, ha⟩ := hb.2 e'
  obtain ⟨b, hb2⟩ := hb'.2 e
  have h1 : a * b = 1 := hb'.1 (show (a * b) • e' = (1 : Γ(X.left, V)) • e' by
    rw [mul_smul, show b • e' = e from hb2, show a • e = e' from ha, one_smul])
  exact ⟨⟨a, b, h1, by rw [mul_comm, h1]⟩, ha.symm⟩

end Frames

/-- The inclusion over an open. -/
private def inclusionOn (U : X.left.Opensᵒᵖ) : (augmentationPresheaf X).obj U ⟶
    (PresheafOfModules.unit (differentialOperatorSheaf X).obj).obj U :=
  ModuleCat.homEquiv.symm
    { toFun := fun P => P.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma inclusionOn_naturality {U V : X.left.Opensᵒᵖ} (i : U ⟶ V) :
    (augmentationPresheaf X).map i ≫ (ModuleCat.restrictScalars
        ((differentialOperatorSheaf X).obj.map i).hom).map (inclusionOn X V) =
      inclusionOn X U ≫ (PresheafOfModules.unit (differentialOperatorSheaf X).obj).map i :=
  rfl

/-- The inclusion of the operators that kill `1` in `D_X`. -/
def augmentationInclusion :
    augmentationIdeal X ⟶ SheafOfModules.unit (differentialOperatorSheaf X) :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (augmentationPresheaf X).obj U)
      (Y := (PresheafOfModules.unit (differentialOperatorSheaf X).obj).obj U)
      { toFun := fun P => P.1
        map_add' := fun _ _ => rfl
        map_smul' := (inclusionOn X U).hom.map_smul }
     naturality := @inclusionOn_naturality k _ X }⟩

/-- `P ↦ P 1` over an open. -/
private def evaluationOn (U : X.left.Opensᵒᵖ) :
    (PresheafOfModules.unit (differentialOperatorSheaf X).obj).obj U ⟶
      (structurePresheafModule X).obj U :=
  ModuleCat.homEquiv.symm
    { toFun := fun P => (P : differentialOperatorsOn X U.unop).1 ⟨U.unop, le_rfl⟩ 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma evaluationOn_naturality {U V : X.left.Opensᵒᵖ} (i : U ⟶ V) :
    (PresheafOfModules.unit (differentialOperatorSheaf X).obj).map i ≫ (ModuleCat.restrictScalars
        ((differentialOperatorSheaf X).obj.map i).hom).map (evaluationOn X V) =
      evaluationOn X U ≫ (structurePresheafModule X).map i :=
  ModuleCat.hom_ext (LinearMap.ext fun P =>
    (((P : differentialOperatorsOn X U.unop).2.1 ⟨U.unop, le_rfl⟩ ⟨V.unop, i.unop.le⟩ i.unop.le
      1).trans (congrArg _ (map_one (restrictSections X i.unop.le)))).symm)

/-- The map `D_X → O_X`, `P ↦ P 1`. -/
def evaluationAtOne :
    SheafOfModules.unit (differentialOperatorSheaf X) ⟶ structureModule X :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (PresheafOfModules.unit (differentialOperatorSheaf X).obj).obj U)
      (Y := (structurePresheafModule X).obj U)
      { toFun := fun P => (P : differentialOperatorsOn X U.unop).1 ⟨U.unop, le_rfl⟩ 1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
     naturality := @evaluationOn_naturality k _ X }⟩

/-- An operator that kills `1` on an open kills it on every smaller open. -/
theorem mem_augmentationSections_of_apply_one {U : X.left.Opens} (P : differentialOperatorsOn X U)
    (h : P.1 ⟨U, le_rfl⟩ 1 = 0) : P ∈ augmentationSections X U := fun V => by
  rw [← map_one (restrictSections X V.2), ← P.2.1 ⟨U, le_rfl⟩ V V.2, h, map_zero]

/-- `0 → N → D_X → O_X → 0`. -/
def augmentationSequence : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ShortComplex.mk (augmentationInclusion X) (evaluationAtOne X)
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun P => P.2 ⟨U.unop, le_rfl⟩)))

/-- `0 → N → D_X → O_X → 0` is short exact. -/
theorem augmentationSequence_shortExact : (augmentationSequence X).ShortExact :=
  SheafOfModules.shortExact_of_sections (augmentationSequence X)
    (fun _ _ _ h => Subtype.ext h)
    (fun _ P hP => ⟨⟨P, mem_augmentationSections_of_apply_one X P hP⟩, rfl⟩)
    (fun U s x hx => ⟨U, le_rfl, hx, mulOn X U s, by
      show restrictSections X le_rfl s * 1 = restrictSections X le_rfl s
      rw [mul_one]⟩)

variable [CharZero k] (L : X.left.Modules)

/-- A function as a section of the logarithmic extension, with operator zero. -/
def functionSection (U : X.left.Opens) (a : Γ(X.left, U)) : logExtensionSections X L U :=
  ⟨(fun c => restrictSections X c.le a, 0), zero_mem _, fun c d h g _ => by
    have e : operatorAt (0 : differentialOperatorsOn X U) d.support d.le = 0 := rfl
    rw [e, map_zero, add_zero]
    exact (restrictSections_restrictSections X c.le h a).symm⟩

/-- `O_X → E_L` over an open. -/
private def functionsOn (U : X.left.Opensᵒᵖ) :
    (structurePresheafModule X).obj U ⟶ (logExtensionPresheaf X L).obj U :=
  ModuleCat.homEquiv.symm
    { toFun := functionSection X L U.unop
      map_add' := fun a b => Subtype.ext (Prod.ext (funext fun c =>
        map_add (restrictSections X c.le) a b) (zero_add 0).symm)
      map_smul' := fun P a => Subtype.ext (Prod.ext (funext fun c =>
        (P : differentialOperatorsOn X U.unop).2.1 ⟨U.unop, le_rfl⟩ ⟨c.support.1, c.le⟩ c.le a)
        (mul_zero (P : differentialOperatorsOn X U.unop)).symm) }

private lemma functionsOn_naturality {U V : X.left.Opensᵒᵖ} (i : U ⟶ V) :
    (structurePresheafModule X).map i ≫ (ModuleCat.restrictScalars
        ((differentialOperatorSheaf X).obj.map i).hom).map (functionsOn X L V) =
      functionsOn X L U ≫ (logExtensionPresheaf X L).map i :=
  ModuleCat.hom_ext (LinearMap.ext fun a =>
    Subtype.ext (Prod.ext (funext fun c => restrictSections_restrictSections X i.unop.le c.le a)
      (map_zero (restrictOperators X i.unop.le)).symm))

/-- `O_X → E_L`. -/
def functionsToLogExtension : structureModule X ⟶ logExtension X L :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (structurePresheafModule X).obj U)
      (Y := (logExtensionPresheaf X L).obj U)
      { toFun := functionSection X L U.unop
        map_add' := fun a b => Subtype.ext (Prod.ext (funext fun c =>
          map_add (restrictSections X c.le) a b) (zero_add 0).symm)
        map_smul' := (functionsOn X L U).hom.map_smul }
     naturality := @functionsOn_naturality k _ X _ L }⟩

/-- `E_L → N` over an open. -/
private def operatorOn (U : X.left.Opensᵒᵖ) :
    (logExtensionPresheaf X L).obj U ⟶ (augmentationPresheaf X).obj U :=
  ModuleCat.homEquiv.symm
    { toFun := fun p => (⟨p.1.2, p.2.1⟩ : augmentationSections X U.unop)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma operatorOn_naturality {U V : X.left.Opensᵒᵖ} (i : U ⟶ V) :
    (logExtensionPresheaf X L).map i ≫ (ModuleCat.restrictScalars
        ((differentialOperatorSheaf X).obj.map i).hom).map (operatorOn X L V) =
      operatorOn X L U ≫ (augmentationPresheaf X).map i :=
  rfl

/-- `E_L → N`. -/
def logExtensionToAugmentation : logExtension X L ⟶ augmentationIdeal X :=
  ⟨{ app := fun U => ModuleCat.ofHom
      (X := (logExtensionPresheaf X L).obj U)
      (Y := (augmentationPresheaf X).obj U)
      { toFun := fun p => (⟨p.1.2, p.2.1⟩ : augmentationSections X U.unop)
        map_add' := (operatorOn X L U).hom.map_add
        map_smul' := (operatorOn X L U).hom.map_smul }
     naturality := @operatorOn_naturality k _ X _ L }⟩

/-- `0 → O_X → E_L → N → 0`. -/
def logSequence : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  ShortComplex.mk (functionsToLogExtension X L) (logExtensionToAugmentation X L)
    (SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun _ =>
      ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

variable {X L}

/-- A section of the extension with operator zero comes from a unique function. -/
theorem exists_functionSection_eq (hL : HasFrames L) {U : X.left.Opens}
    (p : logExtensionSections X L U) (hp : p.1.2 = 0) :
    ∃ a, functionSection X L U a = p := by
  have key : ∀ (c d : Frame L U) (T : X.left.Opens) (hc : T ≤ c.support.1) (hd : T ≤ d.support.1),
      restrictSections X hc (p.1.1 c).fn = restrictSections X hd (p.1.1 d).fn := by
    intro c d T hc hd
    refine eq_of_restrictSections_eq X
      (fun W : {W : X.left.affineOpens // W.1 ≤ T} => W.1.1) (fun W => W.2) ?_ _ _ fun W => ?_
    · intro z hz
      obtain ⟨W, hW, hzW, hWle⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens hz
      exact Opens.mem_iSup.2 ⟨⟨⟨W, hW⟩, hWle⟩, hzW⟩
    · refine (restrictSections_restrictSections X hc W.2 _).trans
        (Eq.trans ?_ (restrictSections_restrictSections X hd W.2 _).symm)
      let c' : Frame L U := c.restrict W.1 (W.2.trans hc) ((W.2.trans hc).trans c.le)
      let d' : Frame L U := d.restrict W.1 (W.2.trans hd) ((W.2.trans hd).trans d.le)
      obtain ⟨g, hg⟩ := IsFrame.exists_unit c'.isFrame d'.isFrame
      have h1 := logExtensionSections_transition p.2 c' d' le_rfl g (hg.trans (congrArg _
        (map_map_sections (W.2.trans hc) le_rfl c.vec).symm))
      have e0 : operatorAt p.1.2 d'.support d'.le = 0 := Subtype.ext (by rw [coe_operatorAt, hp]; rfl)
      have h2 := logExtensionSections_restrict p.2 c c' (W.2.trans hc) rfl
      have h3 := logExtensionSections_restrict p.2 d d' (W.2.trans hd) rfl
      refine h2.symm.trans (Eq.trans ?_ h3)
      rw [h1, e0, map_zero, add_zero]
      exact (restrictSections_self X _ _).symm
  obtain ⟨a, ha, -⟩ := X.left.sheaf.existsUnique_gluing' (fun c : Frame L U => c.support.1) U
    (fun c => homOfLE c.le) (fun x hx => by
      obtain ⟨c, hc⟩ := hL.exists_frame hx
      exact Opens.mem_iSup.2 ⟨c, hc⟩)
    (fun c => (p.1.1 c).fn) (fun c d => key c d _ inf_le_left inf_le_right)
  exact ⟨a, Subtype.ext (Prod.ext (funext fun c => ha c) hp.symm)⟩

/-- A lift to the extension of an operator that kills `1`, over a frame. -/
theorem exists_logExtension_lift {U : X.left.Opens} (c : Frame L U)
    (P : differentialOperatorsOn X U) (hP : P ∈ augmentationSections X U) :
    ∃ p : logExtensionSections X L c.support.1, p.1.2 = restrictOperators X c.le P := by
  classical
  let Q := restrictOperators X c.le P
  have hQ : Q ∈ augmentationSections X c.support.1 := fun V => hP ⟨V.1, V.2.trans c.le⟩
  have hu : ∀ d : Frame L c.support.1, ∃ g : Γ(X.left, d.support.1)ˣ,
      d.vec = (g : Γ(X.left, d.support.1)) • L.presheaf.map (homOfLE d.le).op c.vec :=
    fun d => IsFrame.exists_unit (c.isFrame.map d.le) d.isFrame
  choose g hg using hu
  refine ⟨⟨(fun d => logDerivative (g d) (operatorAt Q d.support d.le), Q), hQ,
    fun a b h u hab => ?_⟩, rfl⟩
  show logDerivative (g b) _ = restrictSections X h (logDerivative (g a) _) + _
  have e : g b = u * Units.map (restrictSections X h : Γ(X.left, a.support.1) →* _) (g a) := by
    refine Units.ext ((c.isFrame.map b.le b.support.1 le_rfl).1 ?_)
    show (g b : Γ(X.left, b.support.1)) • _ = (_ * _ : Γ(X.left, b.support.1)) • _
    rw [map_map_sections b.le le_rfl, ← hg b, hab, hg a, Scheme.Modules.map_smul,
      map_map_sections a.le h, mul_smul]
    rfl
  rw [e, logDerivative_mul, add_comm,
    map_logDerivative (restrictSections X h) (g a) (operatorAt Q a.support a.le)
      (operatorAt Q b.support b.le) fun s => Q.2.1 ⟨a.support.1, a.le⟩ ⟨b.support.1, b.le⟩ h s]

variable (X L)

/-- For a line bundle `0 → O_X → E_L → N → 0` is short exact. -/
theorem logSequence_shortExact (hL : HasFrames L) : (logSequence X L).ShortExact :=
  SheafOfModules.shortExact_of_sections (logSequence X L)
    (fun U a b h => by
      refine eq_of_restrictSections_eq X (fun c : Frame L U.unop => c.support.1) (fun c => c.le)
        (fun x hx => ?_) a b fun c => congrArg (fun p : logExtensionSections X L U.unop => p.1.1 c) h
      obtain ⟨c, hc⟩ := hL.exists_frame hx
      exact Opens.mem_iSup.2 ⟨c, hc⟩)
    (fun U p hp => exists_functionSection_eq hL p (congrArg Subtype.val hp))
    (fun U P x hx => by
      obtain ⟨c, hc⟩ := hL.exists_frame hx
      obtain ⟨p, hp⟩ := exists_logExtension_lift c P.1 P.2
      exact ⟨c.support.1, c.le, hc, p, Subtype.ext hp⟩)

/-- **The first Chern class** of a line bundle `L` on a scheme `X` over a field `k` of
characteristic zero, in `H²_dR(X) = Ext²(O_X, O_X)` of left `D_X`-modules. For smooth `X` it is the
class of the logarithmic derivatives `dlog g` of the changes of frame in the hypercohomology of the
de Rham complex, the image of the class of `L` under `dlog`
(`ClassicalLanglands.deRhamComparison_chernClass`). In terms of extensions it is the product of the
class in `Ext¹(O_X, N)` of `0 → N → D_X → O_X → 0`, `N` the operators that kill `1`, and the class
in `Ext¹(N, O_X)` of the extension of `N` by `O_X` that is trivial where `L` is, with transition
function `P ↦ P (log g)`, on vector fields `v ↦ v g / g`, for a change of frame `e' = g e`.

See more: standard textbooks
Convention: sign fixed by this product, the value at `e' = g e` being that at `e` plus `P (log g)`: the class of `dlog g` up to a universal sign. De Rham cohomology of a smooth scheme is read as these Ext groups; for other schemes the value is only this Ext class. -/
def chernClass (hL : HasFrames L) :
    letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
    Abelian.Ext (structureModule X) (structureModule X) 2 :=
  letI := SheafOfModules.hasExt (differentialOperatorSheaf X)
  (augmentationSequence_shortExact X).extClass.comp (logSequence_shortExact X L hL).extClass rfl

end ClassicalLanglands
