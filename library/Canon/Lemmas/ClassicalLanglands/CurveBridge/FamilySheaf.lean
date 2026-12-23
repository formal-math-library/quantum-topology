/-
Sheaves of modules of families in modules over the local rings.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Sheaves of families

For modules `Q x` over the local rings of a scheme, the families `(x : U) → Q x` form a sheaf of
modules, and so do any submodules of them which are stable under restriction and local on `U`.
Flasque resolutions by generic and by punctual values are built in this way.

## Main definitions

* `CurveBridge.FamilySections`, `CurveBridge.LocalFamily`, `CurveBridge.LocalFamily.sheaf`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {X : Scheme.{u}} (Q : X → Type u) [∀ x, AddCommGroup (Q x)]
  [∀ x, Module (X.presheaf.stalk x) (Q x)]

/-- The families of values at the points of an open. -/
def FamilySections (U : X.Opens) : Type u :=
  (x : U) → Q x.1

instance (U : X.Opens) : AddCommGroup (FamilySections Q U) :=
  inferInstanceAs (AddCommGroup ((x : U) → Q x.1))

instance (U : X.Opens) : Module Γ(X, U) (FamilySections Q U) where
  smul a s x := X.presheaf.germ U x.1 x.2 a • s x
  one_smul s := funext fun x ↦ by
    change X.presheaf.germ U x.1 x.2 1 • s x = s x
    rw [map_one, one_smul]
  mul_smul a b s := funext fun x ↦ by
    change X.presheaf.germ U x.1 x.2 (a * b) • s x = _
    rw [map_mul, mul_smul]
    rfl
  smul_zero a := funext fun x ↦ smul_zero _
  smul_add a s t := funext fun x ↦ smul_add _ _ _
  add_smul a b s := funext fun x ↦ by
    change X.presheaf.germ U x.1 x.2 (a + b) • s x = _
    rw [map_add, add_smul]
    rfl
  zero_smul s := funext fun x ↦ by
    change X.presheaf.germ U x.1 x.2 0 • s x = (0 : Q x.1)
    rw [map_zero, zero_smul]

variable {Q}

/-- Restriction of families. -/
def FamilySections.res {U V : X.Opens} (h : V ≤ U) (s : FamilySections Q U) : FamilySections Q V :=
  fun x ↦ s ⟨x.1, h x.2⟩

/-- Restriction is semilinear. -/
theorem FamilySections.res_smul {U V : X.Opens} (h : V ≤ U) (a : Γ(X, U))
    (s : FamilySections Q U) :
    (a • s).res h = X.presheaf.map (homOfLE h).op a • s.res h :=
  funext fun x ↦ (congrArg (· • s ⟨x.1, h x.2⟩)
    (TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE h) x.1 x.2 a)).symm

variable (Q)

/-- A local condition on families: submodules stable under restriction and local on the open. -/
structure LocalFamily where
  /-- The allowed families on an open. -/
  sections (U : X.Opens) : Submodule Γ(X, U) (FamilySections Q U)
  /-- A restriction of an allowed family is allowed. -/
  res_mem {U V : X.Opens} (h : V ≤ U) {s : FamilySections Q U} :
    s ∈ sections U → s.res h ∈ sections V
  /-- A family allowed near each point is allowed. -/
  mem_of_local {U : X.Opens} {s : FamilySections Q U} :
    (∀ x ∈ U, ∃ (V : X.Opens) (h : V ≤ U), x ∈ V ∧ s.res h ∈ sections V) → s ∈ sections U

namespace LocalFamily

variable {Q} (S : LocalFamily Q)

/-- The presheaf of groups of allowed families. -/
def groupPresheaf : X.Opensᵒᵖ ⥤ Ab.{u} where
  obj U := .of (S.sections U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun s := ⟨s.1.res i.unop.le, S.res_mem _ s.2⟩
      map_zero' := rfl
      map_add' _ _ := rfl }

instance (U : X.Opensᵒᵖ) : Module ((X.presheaf ⋙ forget₂ CommRingCat RingCat).obj U)
    (S.groupPresheaf.obj U) :=
  inferInstanceAs (Module Γ(X, U.unop) (S.sections U.unop))

/-- The presheaf of allowed families. -/
def presheaf : _root_.PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat RingCat) :=
  .ofPresheaf S.groupPresheaf fun _ _ i a s ↦ Subtype.ext (s.1.res_smul i.unop.le a)

/-- The families satisfy the sheaf condition. -/
theorem isSheaf : TopCat.Presheaf.IsSheaf S.presheaf.presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hsf
  have hmem (x : ↥(iSup U)) : ∃ i, x.1 ∈ U i := Opens.mem_iSup.mp x.2
  choose j hj using hmem
  let s : FamilySections Q (iSup U) := fun x ↦ (sf (j x)).1 ⟨x.1, hj x⟩
  have hval (i : ι) (x : U i) : s ⟨x.1, le_iSup U i x.2⟩ = (sf i).1 x :=
    congrArg (fun t : S.sections (U (j ⟨x.1, le_iSup U i x.2⟩) ⊓ U i) ↦
      t.1 ⟨x.1, hj ⟨x.1, le_iSup U i x.2⟩, x.2⟩) (hsf (j ⟨x.1, le_iSup U i x.2⟩) i)
  have hres (i : ι) : s.res (le_iSup U i) = (sf i).1 := funext fun x ↦ hval i x
  refine ⟨⟨s, S.mem_of_local fun x hx ↦ ?_⟩, fun i ↦ Subtype.ext (hres i), fun t ht ↦ ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨U i, le_iSup U i, hi, (hres i).symm ▸ (sf i).2⟩
  · exact Subtype.ext <| funext fun x ↦
      congrArg (fun r : S.sections (U (j x)) ↦ r.1 ⟨x.1, hj x⟩) (ht (j x))

/-- The sheaf of modules of allowed families. -/
def sheaf : X.Modules :=
  ⟨S.presheaf, S.isSheaf⟩

/-- The sections of the sheaf of allowed families. -/
theorem sheaf_res {U V : X.Opens} (h : V ≤ U) (s : S.sections U) :
    (S.sheaf.presheaf.map (homOfLE h).op s : S.sections V) = ⟨s.1.res h, S.res_mem h s.2⟩ :=
  rfl

end LocalFamily

end ClassicalLanglands.CurveBridge
