/-
A small linear category with finite colimits embeds, with its finite colimits, in an abelian
category.
-/
import Canon.Lemmas.TensorCat.Finite.Opposite
import Canon.Lemmas.TensorCat.RightExactLinear
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits

/-!
# Right exact embeddings in abelian categories

An essentially small linear category `E` over a field `k` embeds in the opposite of the
category of copresheaves of `k`-modules on a small model of `E`, which is abelian, by
`X ↦ Hom(X, -)`. The embedding `toCopresheafOp k E` is fully faithful, linear and preserves
finite colimits.

So a universal property that a linear category has for all abelian targets can be compared
with the same property for all targets with finite colimits:

* `isRightExactLinear_of_comp`: being right exact and linear is reflected by a fully faithful
  right exact linear functor `Y`.
* `essImage_of_cokernel`: a right exact functor takes values in the essential image of `Y` as
  soon as it does so on objects of which all others are cokernels.
-/

namespace ComparisonTheorems.TCPresentation

open CategoryTheory CategoryTheory.Limits Opposite TensorCat

universe w v u

section Embedding

variable (k : Type w) [Field k] (E : Type (w + 1)) [Category.{w} E] [EssentiallySmall.{w} E]
  [Preadditive E] [Linear k E]

attribute [local instance] opLinear

/-- The copresheaves of modules on a small model of a linear category `E`, with the morphisms
reversed: an abelian category in which `E` embeds with its finite colimits. -/
abbrev CopresheafOp : Type (w + 1) :=
  (SmallModel.{w} E ⥤ ModuleCat.{w} k)ᵒᵖ

/-- The embedding of a linear category `E` in the opposite of the category of copresheaves of
modules on a small model of `E`: an object `X` is sent to the copresheaf `Hom(X, -)`. -/
noncomputable def toCopresheafOp : E ⥤ CopresheafOp k E :=
  (linearCoyoneda k E ⋙
    (Functor.whiskeringLeft _ _ (ModuleCat.{w} k)).obj (equivSmallModel.{w} E).inverse).rightOp

instance : (toCopresheafOp k E).Full := by
  unfold toCopresheafOp
  infer_instance

instance : (toCopresheafOp k E).Faithful := by
  unfold toCopresheafOp
  infer_instance

instance : (toCopresheafOp k E).Additive where
  map_add {X Y f g} := by
    refine Quiver.Hom.unop_inj ?_
    ext s x
    exact Preadditive.add_comp _ _ _ f g x

instance : (toCopresheafOp k E).Linear k where
  map_smul {X Y} f r := by
    refine Quiver.Hom.unop_inj ?_
    ext s x
    exact Linear.smul_comp _ _ _ r f x

instance : PreservesFiniteColimits (toCopresheafOp k E) := by
  have h : ∀ X : E, PreservesFiniteLimits ((linearCoyoneda k E).flip.obj X) := fun X => by
    have : PreservesFiniteLimits ((linearCoyoneda k E).flip.obj X ⋙ forget (ModuleCat.{w} k)) :=
      inferInstanceAs (PreservesFiniteLimits (yoneda.obj X))
    exact preservesFiniteLimits_of_reflects_of_preserves _ (forget (ModuleCat.{w} k))
  have : PreservesFiniteLimits (linearCoyoneda k E ⋙
      (Functor.whiskeringLeft _ _ (ModuleCat.{w} k)).obj (equivSmallModel.{w} E).inverse) :=
    preservesFiniteLimits_of_evaluation _ fun s => h ((equivSmallModel.{w} E).inverse.obj s)
  exact preservesFiniteColimits_rightOp _

/-- The embedding of a linear category in the opposite of the category of copresheaves is
right exact and linear. -/
theorem isRightExactLinear_toCopresheafOp : IsRightExactLinear k (toCopresheafOp k E) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Embedding

section Reflect

variable {k : Type w} [Field k]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- A functor whose composite with a fully faithful right exact linear functor is right exact
linear is itself right exact linear. -/
theorem isRightExactLinear_of_comp {G : P ⥤ E} {Y : E ⥤ L} [Y.Full] [Y.Faithful]
    (hY : IsRightExactLinear k Y) (h : IsRightExactLinear k (G ⋙ Y)) :
    IsRightExactLinear k G := by
  obtain ⟨hY₁, hY₂, -⟩ := hY
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨⟨fun {X X' f g} => Y.map_injective ?_⟩, ⟨fun {X X'} f r => Y.map_injective ?_⟩,
    preservesFiniteColimits_of_reflects_of_preserves G Y⟩
  · rw [Y.map_add]
    exact (G ⋙ Y).map_add
  · rw [Y.map_smul]
    exact (G ⋙ Y).map_smul r f

/-- Let `Y` be a fully faithful right exact linear functor. If `G` is right exact linear and
`p` is the cokernel of a morphism between two objects that `G` sends to the essential image
of `Y`, then `G` sends `p` to the essential image of `Y`. -/
theorem essImage_of_cokernel [HasFiniteColimits E] {G : P ⥤ L} {Y : E ⥤ L} [Y.Full] [Y.Faithful]
    (hY : IsRightExactLinear k Y) (hG : IsRightExactLinear k G) {x y p : P} {f : x ⟶ y}
    {π : y ⟶ p} {w : f ≫ π = 0} (hc : IsColimit (CokernelCofork.ofπ π w))
    (hx : Y.essImage (G.obj x)) (hy : Y.essImage (G.obj y)) : Y.essImage (G.obj p) := by
  obtain ⟨hY₁, hY₂, hY₃⟩ := hY
  obtain ⟨hG₁, hG₂, hG₃⟩ := hG
  obtain ⟨a, ⟨i⟩⟩ := hx
  obtain ⟨b, ⟨j⟩⟩ := hy
  let g : a ⟶ b := Y.preimage (i.hom ≫ G.map f ≫ j.inv)
  have hg : Y.map g = i.hom ≫ G.map f ≫ j.inv := Y.map_preimage _
  refine ⟨cokernel g, ⟨?_⟩⟩
  have h₁ := (CokernelCofork.ofπ π w).mapIsColimit hc G
  have h₂ := (CokernelCofork.ofπ (cokernel.π g) (cokernel.condition g)).mapIsColimit
    (cokernelIsCokernel g) Y
  refine IsColimit.coconePointsIsoOfNatIso h₂ h₁ (parallelPair.ext i j ?_ ?_)
  · simp [hg]
  · simp

end Reflect

end ComparisonTheorems.TCPresentation
