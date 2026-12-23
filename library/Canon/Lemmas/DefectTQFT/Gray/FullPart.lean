/-
Full parts of linear Gray categories.
-/
import Canon.Lemmas.FurtherTheory.Gray.RealisationLaws

/-!
# Full parts of linear Gray categories

A set of 2-morphisms that contains the identities and is closed under both compositions gives a
full part of the operations of a linear Gray category, with the same objects, 1-morphisms and
3-morphisms. It is a linear Gray category too.

## Main definitions

* `DefectTQFT.GrayOperations.FullPart`: such a set of 2-morphisms.
* `DefectTQFT.GrayOperations.FullPart.operations`: the operations on it.

## Main results

* `DefectTQFT.GrayOperations.FullPart.isLinearGrayCategory`: it is a linear Gray category.
-/

universe w v u u₀ uk

namespace DefectTQFT.GrayOperations

variable {k : Type uk} [Field k] (O : GrayOperations.{w, v, u, u₀} k False)

/-- A set of 2-morphisms that contains the identities and is closed under the horizontal composition
and the Gray product. -/
structure FullPart where
  /-- The 2-morphisms that belong to the part. -/
  mem : ∀ {a b : O.Obj} {f g : O.Hom₁ a b}, O.Hom₂ f g → Prop
  id₂_mem : ∀ {a b : O.Obj} (f : O.Hom₁ a b), mem (O.id₂ f)
  comp₂_mem : ∀ {a b : O.Obj} {f g h : O.Hom₁ a b} {X : O.Hom₂ f g} {Y : O.Hom₂ g h},
    mem X → mem Y → mem (O.comp₂ X Y)
  box₂_mem : ∀ {a b c : O.Obj} {f f' : O.Hom₁ a b} {g g' : O.Hom₁ b c} {X : O.Hom₂ f f'}
    {Y : O.Hom₂ g g'}, mem X → mem Y → mem (O.box₂ X Y)

namespace FullPart

variable {O} (S : O.FullPart)

/-- The operations on a full part: the objects, 1-morphisms and 3-morphisms are the same, and so are
all identities, compositions and tensorators. -/
def operations : GrayOperations.{w, v, u, u₀} k False where
  Obj := O.Obj
  Hom₁ := O.Hom₁
  Hom₂ f g := {X : O.Hom₂ f g // S.mem X}
  Hom₃ X Y := O.Hom₃ X.1 Y.1
  id₁ := O.id₁
  comp₁ := O.comp₁
  id₂ f := ⟨O.id₂ f, S.id₂_mem f⟩
  comp₂ X Y := ⟨O.comp₂ X.1 Y.1, S.comp₂_mem X.2 Y.2⟩
  box₂ X Y := ⟨O.box₂ X.1 Y.1, S.box₂_mem X.2 Y.2⟩
  id₃ X := O.id₃ X.1
  comp₃ := O.comp₃
  hcomp₃ := O.hcomp₃
  box₃ := O.box₃
  tensorator X Y := O.tensorator X.1 Y.1

/-- 2-morphisms of the part between equal 1-morphisms are the same if they are so in the whole. -/
theorem heq {a b : O.Obj} {f f' g g' : O.Hom₁ a b} (hf : f = f') (hg : g = g')
    {X : {X : O.Hom₂ f g // S.mem X}} {Y : {X : O.Hom₂ f' g' // S.mem X}} (h : HEq X.1 Y.1) :
    HEq X Y := by
  subst hf hg
  exact heq_of_eq (Subtype.ext (eq_of_heq h))

/-- A 3-morphism whose source is rewritten in the part is rewritten in the whole. -/
theorem castSource_eq {a b : O.Obj} {f g : O.Hom₁ a b} {X X' Y : S.operations.Hom₂ f g}
    (h : X = X') (φ : S.operations.Hom₃ X Y) :
    S.operations.castSource h φ = O.castSource (congrArg Subtype.val h) φ := by
  subst h
  rfl

/-- A full part of coherent operations is coherent. -/
theorem isCoherent (h : O.IsCoherent) : S.operations.IsCoherent where
  id_comp₁ := h.id_comp₁
  comp₁_id := h.comp₁_id
  comp₁_assoc := h.comp₁_assoc
  id_comp₂ X := Subtype.ext (h.id_comp₂ X.1)
  comp₂_id X := Subtype.ext (h.comp₂_id X.1)
  comp₂_assoc X Y W := Subtype.ext (h.comp₂_assoc X.1 Y.1 W.1)
  box₂_eq X Y := Subtype.ext (h.box₂_eq X.1 Y.1)
  box₂_id f g := Subtype.ext (h.box₂_id f g)
  box₂_comp_id X X' g := Subtype.ext (h.box₂_comp_id X.1 X'.1 g)
  box₂_id_comp f _ _ _ Y Y' := Subtype.ext (h.box₂_id_comp f Y.1 Y'.1)
  box₂_assoc X Y Z := S.heq (h.comp₁_assoc _ _ _) (h.comp₁_assoc _ _ _)
    (h.box₂_assoc X.1 Y.1 Z.1)
  id_box₂ X := S.heq (h.id_comp₁ _) (h.id_comp₁ _) (h.id_box₂ X.1)
  box₂_id₁ X := S.heq (h.comp₁_id _) (h.comp₁_id _) (h.box₂_id₁ X.1)
  id_comp₃ := h.id_comp₃
  comp₃_id := h.comp₃_id
  comp₃_assoc := h.comp₃_assoc
  hcomp₃_assoc := h.hcomp₃_assoc
  id_hcomp₃ := h.id_hcomp₃
  hcomp₃_id := h.hcomp₃_id
  hcomp₃_id_id X Y := h.hcomp₃_id_id X.1 Y.1
  interchange := h.interchange
  box₃_eq := h.box₃_eq
  box₃_id_id X Y := h.box₃_id_id X.1 Y.1
  box₃_comp := h.box₃_comp
  box₃_hcomp_id := h.box₃_hcomp_id
  box₃_id_hcomp f _ _ _ _ _ _ _ := h.box₃_id_hcomp f
  box₃_assoc := h.box₃_assoc
  id_box₃ := h.id_box₃
  box₃_id₁ := h.box₃_id₁
  tensorator_invertible X Y := h.tensorator_invertible X.1 Y.1
  tensorator_natural := h.tensorator_natural
  tensorator_id_left f _ _ Y := h.tensorator_id_left f Y.1
  tensorator_id_right X g := h.tensorator_id_right X.1 g
  tensorator_comp_left X X' Y := (h.tensorator_comp_left X.1 X'.1 Y.1).trans
    (heq_of_eq (congrArg (O.comp₃ _) (Eq.symm (by exact S.castSource_eq _ _))))
  tensorator_comp_right X Y Y' := (h.tensorator_comp_right X.1 Y.1 Y'.1).trans
    (heq_of_eq (congrArg (O.comp₃ _) (Eq.symm (by exact S.castSource_eq _ _))))
  tensorator_box_left X g _ _ Z := h.tensorator_box_left X.1 g Z.1
  tensorator_box_middle f _ _ Y _ _ Z := h.tensorator_box_middle f Y.1 Z.1
  tensorator_box_right X _ _ Y i := h.tensorator_box_right X.1 Y.1 i

/-- A full part of a linear Gray category is a linear Gray category. -/
theorem isLinearGrayCategory (h : O.IsLinearGrayCategory) : S.operations.IsLinearGrayCategory :=
  (FurtherTheory.GrayRealisation.isLinearGrayCategory_iff_isCoherent _).2
    (S.isCoherent ((FurtherTheory.GrayRealisation.isLinearGrayCategory_iff_isCoherent _).1 h))

end FullPart

end DefectTQFT.GrayOperations
