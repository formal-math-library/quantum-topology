import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# Trivial torsors under a presheaf of groups

For a presheaf `F` of abelian groups on a category, the trivial `F`-torsors form a category over
it: it has one object over each object of the base, and a map over `f : T' ⟶ T` is an element of
`F T'`. For the additive group on schemes over `B` this is the prestack whose stackification is
the classifying stack of `𝔾ₐ`.

## Main definitions

* `CategoryTheory.TrivialTorsor F`, `CategoryTheory.TrivialTorsor.proj`: the category and its
  projection.
* `AlgebraicGeometry.Scheme.additiveGroup B`: the presheaf of global functions.
-/

noncomputable section

universe w v u

open CategoryTheory Opposite

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The trivial `F`-torsors: one over every object of the base. -/
@[ext, nolint unusedArguments]
structure TrivialTorsor (F : Cᵒᵖ ⥤ AddCommGrpCat.{w}) where
  /-- The object below. -/
  base : C

namespace TrivialTorsor

variable {F : Cᵒᵖ ⥤ AddCommGrpCat.{w}}

/-- A map of trivial torsors: a map below and an element of the group over its source. -/
@[ext]
structure Hom (a b : TrivialTorsor F) : Type (max v w) where
  /-- The map below. -/
  base : a.base ⟶ b.base
  /-- The element of the group. -/
  val : F.obj (op a.base)

instance : Category.{max v w} (TrivialTorsor F) where
  Hom := Hom
  id a := ⟨𝟙 _, 0⟩
  comp φ ψ := ⟨φ.base ≫ ψ.base, φ.val + F.map φ.base.op ψ.val⟩
  id_comp φ := Hom.ext (Category.id_comp _) (by simp)
  comp_id φ := Hom.ext (Category.comp_id _) (by simp)
  assoc φ ψ χ := Hom.ext (Category.assoc _ _ _) (by simp [map_add, add_assoc])

@[ext]
theorem hom_ext {a b : TrivialTorsor F} {φ ψ : a ⟶ b} (h₁ : φ.base = ψ.base)
    (h₂ : φ.val = ψ.val) : φ = ψ :=
  Hom.ext h₁ h₂

@[simp] theorem id_base (a : TrivialTorsor F) : Hom.base (𝟙 a) = 𝟙 a.base := rfl

@[simp] theorem id_val (a : TrivialTorsor F) : Hom.val (𝟙 a) = 0 := rfl

@[simp] theorem comp_base {a b c : TrivialTorsor F} (φ : a ⟶ b) (ψ : b ⟶ c) :
    (φ ≫ ψ).base = φ.base ≫ ψ.base := rfl

@[simp] theorem comp_val {a b c : TrivialTorsor F} (φ : a ⟶ b) (ψ : b ⟶ c) :
    (φ ≫ ψ).val = φ.val + F.map φ.base.op ψ.val := rfl

/-- The map of trivial torsors over a map below with a given element of the group. -/
abbrev homMk {a b : TrivialTorsor F} (f : a.base ⟶ b.base) (x : F.obj (op a.base)) : a ⟶ b :=
  ⟨f, x⟩

variable (F)

/-- The projection to the base. -/
@[simps]
def proj : TrivialTorsor F ⥤ C where
  obj a := a.base
  map φ := φ.base

end TrivialTorsor

end CategoryTheory

namespace AlgebraicGeometry

variable (B : Scheme.{u})

/-- The additive group on schemes over `B`: the global functions. -/
def Scheme.additiveGroup : (Over B)ᵒᵖ ⥤ AddCommGrpCat.{u} where
  obj T := AddCommGrpCat.of Γ(T.unop.left, ⊤)
  map f := AddCommGrpCat.ofHom f.unop.left.appTop.hom.toAddMonoidHom
  map_id T := by ext; simp
  map_comp f g := by
    ext x
    exact congrArg (fun φ : Γ(_, ⊤) ⟶ Γ(_, ⊤) => φ x)
      (Scheme.Hom.comp_appTop g.unop.left f.unop.left)

namespace Scheme.additiveGroup

open AffineSpace

variable {B}

/-- The affine line over a scheme over `B`, as a scheme over `B`. -/
abbrev line (T : Over B) : Over B :=
  Over.mk (𝔸(PUnit.{u + 1}; T.left) ↘ T.left ≫ T.hom)

/-- The projection of the affine line. -/
abbrev lineProj (T : Over B) : line T ⟶ T :=
  Over.homMk (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)

/-- The coordinate on the affine line. -/
abbrev coordinate (T : Over B) : (additiveGroup B).obj (op (line T)) :=
  (AffineSpace.coord T.left PUnit.unit : Γ(𝔸(PUnit.{u + 1}; T.left), ⊤))

/-- A map into the affine line is a map below and a function. -/
theorem existsUnique_lift {Z T : Over B} (h : Z ⟶ T) (s : (additiveGroup B).obj (op Z)) :
    ∃! k : Z ⟶ line T, k ≫ lineProj T = h ∧
      (additiveGroup B).map k.op (coordinate T) = s := by
  refine ⟨Over.homMk (homOfVector h.left fun _ => s)
      ((homOfVector_over_assoc (n := PUnit.{u + 1}) h.left (fun _ => s) T.hom).trans (Over.w h)),
    ⟨Over.OverMorphism.ext (homOfVector_over (n := PUnit.{u + 1}) h.left fun _ => s),
      homOfVector_appTop_coord _ _ _⟩, fun k ⟨hk, hs⟩ => ?_⟩
  refine Over.OverMorphism.ext (AffineSpace.hom_ext ?_ fun i => ?_)
  · exact (congrArg CommaMorphism.left hk).trans
      (homOfVector_over (n := PUnit.{u + 1}) h.left fun _ => s).symm
  · exact hs.trans (homOfVector_appTop_coord (n := PUnit.{u + 1}) h.left (fun _ => s) i).symm

/-- The affine line is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_lineProj (T : Over B) :
    SmoothOfRelativeDimension 1 (lineProj T).left := by
  simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} T.left

/-- The affine line maps onto the scheme. -/
theorem surjective_lineProj (T : Over B) : Surjective (lineProj T).left :=
  ⟨fun x => ⟨(homOfVector (𝟙 T.left) fun _ => (0 : Γ(T.left, ⊤))) x, by
    rw [← Scheme.Hom.comp_apply]
    simp⟩⟩

end Scheme.additiveGroup

end AlgebraicGeometry

end
