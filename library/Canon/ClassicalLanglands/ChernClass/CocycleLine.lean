/-
The line bundle of a cocycle of functions.
-/
import Canon.ClassicalLanglands.ChernClass

/-!
# The line bundle of a cocycle

For open subsets `U i` of a scheme and functions `g i j` on `U i ⊓ U j`, the module whose sections
over `V` are the families of functions `s i` on `V ⊓ U i` with `s j = g i j * s i`. When the
`U i` cover and `g` is a cocycle it is a line bundle, with frame `j ↦ g i j` on `U i`.

## Main definitions

* `ClassicalLanglands.cocycleLine`: the module.

## Main results

* `ClassicalLanglands.hasFrames_cocycleLine`: it is a line bundle.
-/

universe u

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

variable {Y : Scheme.{u}} {ι : Type u} (U : ι → Y.Opens) (g : ∀ i j, Γ(Y, U i ⊓ U j))

/-- Restriction of functions, as a ring map. -/
abbrev restrictFun {V W : Y.Opens} (h : W ≤ V) : Γ(Y, V) →+* Γ(Y, W) :=
  (Y.presheaf.map (homOfLE h).op).hom

/-- Restriction twice is restriction once. -/
theorem restrictFun_restrictFun {V W T : Y.Opens} (h : W ≤ V) (h' : T ≤ W) (s : Γ(Y, V)) :
    restrictFun h' (restrictFun h s) = restrictFun (h'.trans h) s := by
  show (Y.presheaf.map (homOfLE h).op ≫ Y.presheaf.map (homOfLE h').op).hom s = _
  rw [← Y.presheaf.map_comp]
  rfl

/-- Restriction to the same open does nothing. -/
theorem restrictFun_self {V : Y.Opens} (s : Γ(Y, V)) : restrictFun (le_refl V) s = s := by
  show (Y.presheaf.map (homOfLE (le_refl V)).op).hom s = s
  rw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from rfl, Y.presheaf.map_id]
  rfl

/-- The functions on `V` act on those on `V ⊓ W` by restriction. -/
@[implicit_reducible]
def componentModule (V W : Y.Opens) : Module Γ(Y, V) Γ(Y, V ⊓ W) :=
  Module.compHom _ (restrictFun (inf_le_left : V ⊓ W ≤ V))

attribute [local instance] componentModule

/-- Families of functions that change by the cocycle. -/
def cocycleSections (V : Y.Opens) : Submodule Γ(Y, V) (∀ i, Γ(Y, V ⊓ U i)) :=
  { carrier := {s | ∀ (i j : ι) (T : Y.Opens) (hV : T ≤ V) (hi : T ≤ U i) (hj : T ≤ U j),
      restrictFun (le_inf hV hj) (s j) =
        restrictFun (le_inf hi hj) (g i j) * restrictFun (le_inf hV hi) (s i)}
    zero_mem' := fun i j T hV hi hj => by simp
    add_mem' := fun {s t} hs ht i j T hV hi hj => by
      simp only [Pi.add_apply, map_add, hs i j T hV hi hj, ht i j T hV hi hj, mul_add]
    smul_mem' := fun a s hs i j T hV hi hj => by
      show restrictFun _ (restrictFun _ a * s j) = _ * restrictFun _ (restrictFun _ a * s i)
      rw [map_mul, map_mul, hs i j T hV hi hj, restrictFun_restrictFun, restrictFun_restrictFun]
      ring }

/-- The functions on `V` act on the sections over `V`. -/
@[implicit_reducible]
def cocycleAction (V : Y.Opens) :
    Module (Y.ringCatSheaf.obj.obj (op V)) (cocycleSections U g V) :=
  inferInstanceAs (Module Γ(Y, V) (cocycleSections U g V))

/-- The module of the sections over `V`. -/
private def cocycleModule (V : Y.Opensᵒᵖ) : ModuleCat.{u} (Y.ringCatSheaf.obj.obj V) :=
  letI := cocycleAction U g V.unop
  ModuleCat.of (Y.ringCatSheaf.obj.obj V) (cocycleSections U g V.unop)

/-- Restriction of sections. -/
private def cocycleRestriction {V W : Y.Opensᵒᵖ} (h : V ⟶ W) : cocycleModule U g V ⟶
    (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map h).hom).obj (cocycleModule U g W) :=
  ModuleCat.homEquiv.symm
    { toFun := fun s => (⟨fun i => restrictFun (inf_le_inf_right (U i) h.unop.le) (s.1 i),
        fun i j T hV hi hj => by
          rw [restrictFun_restrictFun, restrictFun_restrictFun]
          exact s.2 i j T (hV.trans h.unop.le) hi hj⟩ : cocycleSections U g W.unop)
      map_add' := fun s t => Subtype.ext (funext fun i => map_add _ (s.1 i) (t.1 i))
      map_smul' := fun a s => Subtype.ext (funext fun i => by
        show restrictFun _ (restrictFun _ (a : Γ(Y, V.unop)) * s.1 i) =
          restrictFun _ (restrictFun h.unop.le (a : Γ(Y, V.unop))) * restrictFun _ (s.1 i)
        exact (map_mul _ _ _).trans (congrArg (· * _)
          ((restrictFun_restrictFun _ _ _).trans (restrictFun_restrictFun _ _ _).symm))) }

private theorem cocycleRestriction_id (V : Y.Opensᵒᵖ) : cocycleRestriction U g (𝟙 V) =
    (ModuleCat.restrictScalarsId' (Y.ringCatSheaf.obj.map (𝟙 V)).hom
      (congrArg RingCat.Hom.hom (Y.ringCatSheaf.obj.map_id V))).inv.app (cocycleModule U g V) :=
  ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (funext fun i => restrictFun_self (s.1 i)))

private theorem cocycleRestriction_comp {V W T : Y.Opensᵒᵖ} (h : V ⟶ W) (h' : W ⟶ T) :
    cocycleRestriction U g (h ≫ h') = cocycleRestriction U g h ≫
      (ModuleCat.restrictScalars _).map (cocycleRestriction U g h') ≫
        (ModuleCat.restrictScalarsComp' (Y.ringCatSheaf.obj.map h).hom
          (Y.ringCatSheaf.obj.map h').hom (Y.ringCatSheaf.obj.map (h ≫ h')).hom
          (congrArg RingCat.Hom.hom (Y.ringCatSheaf.obj.map_comp h h'))).inv.app
            (cocycleModule U g T) :=
  ModuleCat.hom_ext (LinearMap.ext fun s =>
    Subtype.ext (funext fun i => (restrictFun_restrictFun _ _ (s.1 i)).symm))

/-- The sections as a presheaf of modules. -/
def cocyclePresheaf : PresheafOfModules.{u} Y.ringCatSheaf.obj where
  obj V :=
    letI := cocycleAction U g V.unop
    ModuleCat.of (Y.ringCatSheaf.obj.obj V) (cocycleSections U g V.unop)
  map {V W} h :=
    letI := cocycleAction U g V.unop
    letI := cocycleAction U g W.unop
    ModuleCat.ofHom
      (Y := (ModuleCat.restrictScalars (Y.ringCatSheaf.obj.map h).hom).obj
        (ModuleCat.of (Y.ringCatSheaf.obj.obj W) (cocycleSections U g W.unop)))
      { toFun := fun s => (⟨fun i => restrictFun (inf_le_inf_right (U i) h.unop.le) (s.1 i),
          fun i j T hV hi hj => by
            rw [restrictFun_restrictFun, restrictFun_restrictFun]
            exact s.2 i j T (hV.trans h.unop.le) hi hj⟩ : cocycleSections U g W.unop)
        map_add' := fun s t => Subtype.ext (funext fun i => map_add _ (s.1 i) (t.1 i))
        map_smul' := fun a s => Subtype.ext (funext fun i => by
          show restrictFun _ (restrictFun _ (a : Γ(Y, V.unop)) * s.1 i) =
            restrictFun _ (restrictFun h.unop.le (a : Γ(Y, V.unop))) * restrictFun _ (s.1 i)
          exact (map_mul _ _ _).trans (congrArg (· * _)
            ((restrictFun_restrictFun _ _ _).trans (restrictFun_restrictFun _ _ _).symm))) }
  map_id := cocycleRestriction_id U g
  map_comp := @cocycleRestriction_comp Y ι U g

/-- The sections form a sheaf. -/
theorem cocyclePresheaf_isSheaf : TopCat.Presheaf.IsSheaf (cocyclePresheaf U g).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro κ V sf hsf
  have hglue : ∀ i, ∃! t : Γ(Y, iSup V ⊓ U i), ∀ a,
      restrictFun (inf_le_inf_right (U i) (le_iSup V a)) t = (sf a).1 i := fun i =>
    Y.sheaf.existsUnique_gluing' (fun a => V a ⊓ U i) (iSup V ⊓ U i)
      (fun a => homOfLE (inf_le_inf_right (U i) (le_iSup V a)))
      (iSup_inf_eq V (U i)).le (fun a => (sf a).1 i) fun a b => by
        have e := congrArg (fun q : cocycleSections U g (V a ⊓ V b) => restrictFun
          (show (V a ⊓ U i) ⊓ (V b ⊓ U i) ≤ (V a ⊓ V b) ⊓ U i from
            le_inf (inf_le_inf inf_le_left inf_le_left) (inf_le_left.trans inf_le_right))
          (q.1 i)) (hsf a b)
        exact (restrictFun_restrictFun _ _ _).symm.trans (e.trans (restrictFun_restrictFun _ _ _))
  choose t ht htu using hglue
  refine ⟨⟨t, fun i j T hV hi hj => ?_⟩, fun a => Subtype.ext (funext fun i => ht i a),
    fun q hq => Subtype.ext (funext fun i => htu i (q.1 i) fun a =>
      congrArg (fun z : cocycleSections U g (V a) => z.1 i) (hq a))⟩
  refine Y.sheaf.eq_of_locally_eq' (fun a => T ⊓ V a) T (fun a => homOfLE inf_le_left)
    (by rw [← inf_iSup_eq]; exact le_inf le_rfl hV) _ _ fun a => ?_
  show restrictFun _ _ = restrictFun _ _
  rw [map_mul, restrictFun_restrictFun, restrictFun_restrictFun, restrictFun_restrictFun]
  have e := (sf a).2 i j (T ⊓ V a) inf_le_right (inf_le_left.trans hi) (inf_le_left.trans hj)
  rw [← ht i a, ← ht j a, restrictFun_restrictFun, restrictFun_restrictFun] at e
  exact e

/-- The module of a cocycle of functions. -/
def cocycleLine : Y.Modules where
  val := cocyclePresheaf U g
  isSheaf := cocyclePresheaf_isSheaf U g

variable {U g}

/-- The frame of the cocycle line on one of the opens. -/
def cocycleFrame (hcocycle : ∀ (i j l : ι) (T : Y.Opens) (hi : T ≤ U i) (hj : T ≤ U j)
      (hl : T ≤ U l), restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j)) (i : ι) :
    Γ(cocycleLine U g, U i) :=
  (⟨fun j => g i j, fun j l T hV hj hl => hcocycle i j l T hV hj hl⟩ :
    cocycleSections U g (U i))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {U : ι → X.left.Opens} {g : ∀ i j, Γ(X.left, U i ⊓ U j)}

/-- The frame of the cocycle line is a frame. -/
theorem isFrame_cocycleFrame (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j)) (i : ι) :
    IsFrame (cocycleLine U g) (cocycleFrame hcocycle i) := by
  intro W h
  let lower : W ≤ W ⊓ U i := le_inf le_rfl h
  refine ⟨fun a b hab => ?_, fun z => ?_⟩
  · have e := congrArg (fun q : cocycleSections U g W => restrictFun lower (q.1 i)) hab
    change restrictFun lower (restrictFun _ a * restrictFun _ (g i i)) =
      restrictFun lower (restrictFun _ b * restrictFun _ (g i i)) at e
    rw [hone, map_one, mul_one, mul_one, restrictFun_restrictFun, restrictFun_restrictFun,
      restrictFun_self, restrictFun_self] at e
    exact e
  · let z' : cocycleSections U g W := z
    refine ⟨restrictFun lower (z'.1 i), Subtype.ext (funext fun j => ?_)⟩
    show restrictFun _ (restrictFun lower (z'.1 i)) * restrictFun _ (g i j) = z'.1 j
    have e := z'.2 i j (W ⊓ U j) inf_le_left (inf_le_left.trans h) inf_le_right
    rw [restrictFun_self] at e
    rw [e, restrictFun_restrictFun, mul_comm]

/-- The cocycle line of a cover is a line bundle. -/
theorem hasFrames_cocycleLine (hU : iSup U = ⊤) (hone : ∀ i, g i i = 1)
    (hcocycle : ∀ (i j l : ι) (T : X.left.Opens) (hi : T ≤ U i) (hj : T ≤ U j) (hl : T ≤ U l),
      restrictFun (le_inf hi hl) (g i l) =
        restrictFun (le_inf hj hl) (g j l) * restrictFun (le_inf hi hj) (g i j)) :
    HasFrames (cocycleLine U g) := fun x => by
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (show x ∈ (⊤ : X.left.Opens) from trivial))
  exact ⟨U i, hi, cocycleFrame hcocycle i, isFrame_cocycleFrame hone hcocycle i⟩

end ClassicalLanglands
