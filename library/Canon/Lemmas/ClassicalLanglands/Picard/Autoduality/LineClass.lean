import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# The group of classes of line bundles

Isomorphism classes of invertible modules on a scheme form a commutative group under the tensor
product, with inverse the dual, and inverse images are homomorphisms.

## Main results

* `AlgebraicGeometry.Scheme.LineClass` with its `CommGroup` instance and
  `AlgebraicGeometry.Scheme.LineClass.pullback`.
-/

universe u

open CategoryTheory ClassicalLanglands.CurveBridge

noncomputable section

namespace AlgebraicGeometry.Scheme

open Modules

/-- Line bundles up to isomorphism of the underlying modules. -/
def lineBundleSetoid (X : Scheme.{u}) : Setoid X.LineBundle where
  r L M := Nonempty (L.1 ≅ M.1)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ ↦ ⟨e ≪≫ e'⟩⟩

/-- The set of classes of line bundles on a scheme. -/
def LineClass (X : Scheme.{u}) : Type (u + 1) :=
  Quotient X.lineBundleSetoid

namespace LineClass

variable {X Y Z : Scheme.{u}}

/-- The class of an invertible module. -/
def mk (L : X.Modules) (hL : L.IsInvertible) : X.LineClass :=
  Quotient.mk X.lineBundleSetoid ⟨L, hL⟩

theorem mk_eq_mk_iff {L M : X.Modules} {hL : L.IsInvertible} {hM : M.IsInvertible} :
    mk L hL = mk M hM ↔ Nonempty (L ≅ M) :=
  Quotient.eq (r := X.lineBundleSetoid)

theorem mk_surjective (a : X.LineClass) : ∃ L hL, mk L hL = a := by
  obtain ⟨⟨L, hL⟩, rfl⟩ := Quotient.exists_rep a
  exact ⟨L, hL, rfl⟩

instance : One X.LineClass :=
  ⟨mk _ (isInvertible_unit X)⟩

instance : Mul X.LineClass :=
  ⟨Quotient.map₂ (fun L M ↦ ⟨tensorObj L.1 M.1, L.2.tensorObj M.2⟩)
    fun _ _ ⟨e⟩ _ _ ⟨e'⟩ ↦ ⟨tensorMapIso e e'⟩⟩

theorem mk_mul_mk {L M : X.Modules} (hL : L.IsInvertible) (hM : M.IsInvertible) :
    mk L hL * mk M hM = mk (tensorObj L M) (hL.tensorObj hM) :=
  rfl

theorem mk_eq_one_iff {L : X.Modules} {hL : L.IsInvertible} :
    mk L hL = 1 ↔ Nonempty (L ≅ SheafOfModules.unit X.ringCatSheaf) :=
  mk_eq_mk_iff

instance : CommMonoid X.LineClass where
  mul_assoc a b c := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    obtain ⟨M, hM, rfl⟩ := mk_surjective b
    obtain ⟨N, hN, rfl⟩ := mk_surjective c
    exact mk_eq_mk_iff.2 ⟨tensorAssocOfFrames hL.hasFrames hM.hasFrames hN.hasFrames⟩
  one_mul a := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    exact mk_eq_mk_iff.2 ⟨tensorUnitIso L⟩
  mul_one a := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    exact mk_eq_mk_iff.2 ⟨tensorSwap _ _ ≪≫ tensorUnitIso L⟩
  mul_comm a b := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    obtain ⟨M, hM, rfl⟩ := mk_surjective b
    exact mk_eq_mk_iff.2 ⟨tensorSwap _ _⟩

theorem mk_mul_mk_dual {L : X.Modules} (hL : L.IsInvertible) : mk L hL * mk _ hL.dual = 1 := by
  have := isIso_dualEval (M := L) hL.exists_frame
  exact mk_eq_mk_iff.2 ⟨asIso (dualEval L)⟩

instance : CommGroup X.LineClass :=
  commGroupOfIsUnit fun a ↦ by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    exact IsUnit.of_mul_eq_one _ (mk_mul_mk_dual hL)

/-- The inverse of a class is the class of the dual. -/
theorem inv_mk {L : X.Modules} (hL : L.IsInvertible) : (mk L hL)⁻¹ = mk _ hL.dual :=
  inv_eq_of_mul_eq_one_right (mk_mul_mk_dual hL)

/-- Inverse image of classes. -/
def pullback (g : X ⟶ Y) : Y.LineClass →* X.LineClass where
  toFun := Quotient.map (fun L ↦ ⟨(Modules.pullback g).obj L.1, L.2.pullback g⟩)
    fun _ _ ⟨e⟩ ↦ ⟨(Modules.pullback g).mapIso e⟩
  map_one' := mk_eq_mk_iff.2 ⟨pullbackUnitIso g⟩
  map_mul' a b := by
    obtain ⟨L, hL, rfl⟩ := mk_surjective a
    obtain ⟨M, hM, rfl⟩ := mk_surjective b
    exact mk_eq_mk_iff.2 (nonempty_pullback_tensorObj_iso g hL hM)

theorem pullback_mk (g : X ⟶ Y) {L : Y.Modules} (hL : L.IsInvertible) :
    pullback g (mk L hL) = mk _ (hL.pullback g) :=
  rfl

@[simp]
theorem pullback_pullback (g : X ⟶ Y) (h : Y ⟶ Z) (a : Z.LineClass) :
    pullback g (pullback h a) = pullback (g ≫ h) a := by
  obtain ⟨L, hL, rfl⟩ := mk_surjective a
  exact mk_eq_mk_iff.2 ⟨(pullbackComp g h).app L⟩

@[simp]
theorem pullback_id (a : X.LineClass) : pullback (𝟙 X) a = a := by
  obtain ⟨L, hL, rfl⟩ := mk_surjective a
  exact mk_eq_mk_iff.2 ⟨(Modules.pullbackId X).app L⟩

section Over

variable {B : Scheme.{u}} {R S P : Over B}

/-- The value of a class at a point with values in a scheme over `B`. -/
abbrev along (a : S ⟶ P) (c : P.left.LineClass) : S.left.LineClass :=
  pullback a.left c

theorem along_along (g : R ⟶ S) (a : S ⟶ P) (c : P.left.LineClass) :
    along g (along a c) = along (g ≫ a) c :=
  pullback_pullback _ _ c

@[simp]
theorem along_one (a : S ⟶ P) : along a (1 : P.left.LineClass) = 1 :=
  map_one _

@[simp]
theorem along_mul (a : S ⟶ P) (c d : P.left.LineClass) : along a (c * d) = along a c * along a d :=
  map_mul _ c d

@[simp]
theorem along_div (a : S ⟶ P) (c d : P.left.LineClass) : along a (c / d) = along a c / along a d :=
  map_div _ c d

/-- Every line bundle on a scheme with at most one point is trivial. -/
theorem eq_one_of_subsingleton [Subsingleton X] (c : X.LineClass) : c = 1 := by
  obtain ⟨L, hL, rfl⟩ := mk_surjective c
  refine mk_eq_one_iff.2 ?_
  cases isEmpty_or_nonempty X with
  | inl h =>
    exact ⟨((isGenerator_of_locally (z := (0 : Γ(L, ⊤))) fun x ↦ h.elim x).exists_iso_unit).choose⟩
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨U, hxU, e, he⟩ := hL.exists_isGenerator x
    obtain rfl : U = ⊤ := top_le_iff.1 fun y _ ↦ by rwa [Subsingleton.elim y x]
    exact ⟨he.exists_iso_unit.choose⟩

end Over

end LineClass

end AlgebraicGeometry.Scheme
