import Canon.AlgebraicGeometry.Stack.Fibration
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.PUnit

universe u v

open CategoryTheory Bicategory Opposite

namespace CategoryTheory.Pseudofunctor.StrongTrans.FibrationSanity

variable {C : Type u} [Category.{v} C]

/-- The constant prestack on `C` with fibre `G`. -/
abbrev constStack (C : Type u) [Category.{v} C] (G : Cat.{0, 0}) :
    LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const Cᵒᵖ).obj G).toPseudofunctor'

/-- The fibres of a constant prestack on a groupoid are groupoids. -/
instance (G : Type) [Category.{0} G] [IsGroupoid G] (S : C) :
    IsGroupoid ((constStack C (Cat.of G)).obj (.mk (op S))) :=
  inferInstanceAs (IsGroupoid G)

/-- The codiscrete category is a groupoid: all its morphisms are invertible. -/
instance (A : Type) : IsGroupoid (Codiscrete A) where
  all_isIso _ := ⟨⟨(), rfl, rfl⟩⟩

/-- Morphisms in `Discrete PUnit` are unique. -/
theorem punitHom_ext (a b : Discrete PUnit.{1}) (f g : a ⟶ b) : f = g := by
  rcases f with ⟨⟨⟩⟩; rcases g with ⟨⟨⟩⟩; rfl

/-- Morphisms in a codiscrete category are unique. -/
theorem codiscreteHom_ext (a b : Codiscrete Bool) (f g : a ⟶ b) : f = g := rfl

/-- The constant morphism of constant prestacks induced by a functor `F : G ⥤ H`, when the
morphisms of `H` are unique (so all coherence laws hold). -/
def constTrans {G H : Cat.{0, 0}} (hH : ∀ (a b : H) (f g : a ⟶ b), f = g) (F : G ⥤ H) :
    StrongTrans (constStack C G) (constStack C H) where
  app _ := F.toCatHom
  naturality _ := Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => hH _ _ _ _))
  naturality_naturality _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hH _ _ _ _))
  naturality_id _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hH _ _ _ _))
  naturality_comp _ _ := Cat.Hom₂.ext (NatTrans.ext (funext fun _ => hH _ _ _ _))

/-- Identity: the identity of any groupoid-valued pseudofunctor, on any site (including the empty
one), is a fibration; the lift of `φ` is `φ` itself.
Catalogue: ht-def-fibration-of-stacks. -/
theorem isFibration_id (M : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 0})
    [∀ S : C, IsGroupoid (M.obj (.mk (op S)))] : (StrongTrans.id M).IsFibration := by
  intro S y x φ
  exact ⟨x, φ, rfl, by
    simp only [StrongTrans.id, Cat.Hom.id_toFunctor, Functor.id_obj, eqToHom_refl,
      Category.id_comp]; rfl⟩

/-- Degenerate case: every morphism `const G → pt` to the point stack is a fibration, for every
groupoid `G`, including the empty one (so no surjectivity, fullness or faithfulness is asked).
Catalogue: ht-def-fibration-of-stacks. -/
theorem isFibration_toPoint (G : Type) [Category.{0} G] [IsGroupoid G] :
    (constTrans (C := C) (H := Cat.of (Discrete PUnit.{1})) punitHom_ext
      (Functor.star (Cat.of G))).IsFibration := by
  intro S y x φ
  exact ⟨y, 𝟙 y, Discrete.ext (Subsingleton.elim _ _), punitHom_ext _ _ _ _⟩

/-- The inclusion `Discrete Bool → Codiscrete Bool` of the points into the codiscrete
groupoid on two objects, the identity on objects. -/
def boolToCodiscrete : Cat.of (Discrete Bool) ⥤ Cat.of (Codiscrete Bool) :=
  Discrete.functor fun b => (⟨b⟩ : Codiscrete Bool)

/-- Non-instance: on any non-empty site, `const (Discrete Bool) → const (Codiscrete Bool)`
(bijective on objects of every fibre) is not a fibration: `false ⟶ true` has no lift, because the
discrete groupoid has no morphism `false ⟶ true`.
Catalogue: ht-def-fibration-of-stacks. -/
theorem not_isFibration_boolToCodiscrete (S : C) :
    ¬ (constTrans (C := C) codiscreteHom_ext boolToCodiscrete).IsFibration := by
  intro h
  obtain ⟨x', ψ, hx, -⟩ := h S (Discrete.mk true) (⟨false⟩ : Codiscrete Bool) ()
  have hx' : x' = Discrete.mk false := Discrete.ext (congrArg Codiscrete.as hx).symm
  subst hx'
  exact Bool.false_ne_true (Discrete.eq_of_hom ψ)

end CategoryTheory.Pseudofunctor.StrongTrans.FibrationSanity
