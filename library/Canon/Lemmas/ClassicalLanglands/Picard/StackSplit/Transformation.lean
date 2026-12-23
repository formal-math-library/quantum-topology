import Canon.ClassicalLanglands.Picard.Stack
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.ClassOfBundle
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.PointLift
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.TransLift
import Canon.Lemmas.ClassicalLanglands.Picard.StackSplit.Whisker

/-!
# The Picard stack splits

Let `W` represent the rigidified Picard functor of a pointed scheme `(X, x)` over `B` on which
functions on opens of the base give all functions over their preimages. Sending a line bundle on
`X ×_B S` to the point of `W` given by its class and to its restriction along `x` is an
equivalence of the Picard stack with the product of `W` and the classifying stack of `𝔾ₘ`.

## Main results

* `AlgebraicGeometry.lineBundleStackPullback`: inverse images between stacks of line bundles.
* `AlgebraicGeometry.picardStack_isEquivalentTo_discreteProd`.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped CategoryTheory.Bicategory

noncomputable section

namespace AlgebraicGeometry

/-- Inverse image along a natural transformation, between stacks of line bundles. -/
def lineBundleStackPullback {C : Type w} [Category.{v} C] {F F' : C ⥤ Scheme.{u}} (τ : F' ⟶ F) :
    Pseudofunctor.StrongTrans (lineBundleStack F) (lineBundleStack F') :=
  ((Pseudofunctor.natTransComp (NatTrans.op τ) moduleInverseImage).restrictProperty
    (P := invertibleProperty F) (Q := invertibleProperty F')
    fun c _ hM => hM.pullback (τ.app c.as.unop)).mapCore

variable {B : Scheme.{u}} {X : Over B} (x : 𝟙_ (Over B) ⟶ X)

/-- The sections given by `x`, as a natural transformation. -/
def sectionAlongTrans : Over.forget B ⟶ tensorLeft X ⋙ Over.forget B where
  app S := (sectionAlong x S).left
  naturality _ _ f := (sectionAlong_naturality x f).symm

variable (hS : ∀ (S : Over B) (V : S.left.Opens), Function.Surjective ((snd X S).left.app V))
  {W : Over B} (ρ : (rigidifiedPicard x).RepresentableBy W)

/-- The point of `W` of a line bundle. -/
def classPoint (c : (Over B)ᵒᵖ) (L : (picardStack X).obj ⟨c⟩) : (yoneda.obj W).obj c :=
  ρ.homEquiv.symm (classOf x hS L.of)

lemma classPoint_eq_of_hom (c : (Over B)ᵒᵖ) {L L' : (picardStack X).obj ⟨c⟩} (φ : L ⟶ L') :
    classPoint x hS ρ c L = classPoint x hS ρ c L' :=
  congrArg ρ.homEquiv.symm ((classOf_eq_classOf_iff x hS L.of L'.of).2
    (.of_iso ((ObjectProperty.ι _).mapIso φ.iso)))

lemma classPoint_map {c d : (Over B)ᵒᵖ} (f : c ⟶ d) (L : (picardStack X).obj ⟨c⟩) :
    classPoint x hS ρ d (((picardStack X).map f.toLoc).toFunctor.obj L) =
      (yoneda.obj W).map f (classPoint x hS ρ c L) := by
  refine ρ.homEquiv.injective ?_
  change ρ.homEquiv (ρ.homEquiv.symm _) = ρ.homEquiv (f.unop ≫ ρ.homEquiv.symm _)
  rw [ρ.homEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact classOf_pullback x hS f.unop L.of

/-- The splitting of the Picard stack. -/
def splitTrans : Pseudofunctor.StrongTrans (picardStack X)
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm B)) :=
  Pseudofunctor.pointLift (lineBundleStackPullback (sectionAlongTrans x)) (classPoint x hS ρ)
    (classPoint_eq_of_hom x hS ρ) (classPoint_map x hS ρ)

include x hS ρ in
/-- The Picard stack is the product of a scheme representing the rigidified Picard functor and
the classifying stack of `𝔾ₘ`. -/
theorem picardStack_isEquivalentTo_discreteProd :
    (picardStack X).IsEquivalentTo
      (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm B)) :=
  ⟨splitTrans x hS ρ, fun c ↦
    { faithful := ⟨fun {L L'} {φ ψ} h ↦ by
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        refine (bijective_pullback_sectionAlong_map x hS L.of.2 L'.of.2
          (.of_iso ((ObjectProperty.ι _).mapIso φ.iso))).1 ?_
        exact congrArg (fun t ↦ t.2.iso.hom.hom) h⟩
      full := ⟨fun {L L'} t ↦ by
        have hc : classOf x hS L.of = classOf x hS L'.of :=
          ρ.homEquiv.symm.injective (Discrete.eq_of_hom t.1)
        obtain ⟨e, he⟩ := exists_iso_map_eq x hS L.of.2 L'.of.2
          ((classOf_eq_classOf_iff x hS L.of L'.of).1 hc) ((ObjectProperty.ι _).mapIso t.2.iso)
        refine ⟨⟨ObjectProperty.isoMk _ e⟩, Prod.ext (Subsingleton.elim _ _) ?_⟩
        apply Core.hom_ext
        apply ObjectProperty.hom_ext
        exact he⟩
      essSurj := ⟨fun ⟨⟨a⟩, N⟩ ↦ by
        obtain ⟨L, hL, ⟨e⟩⟩ := exists_lineBundle_classOf_eq x hS (ρ.homEquiv a) N.of
        refine ⟨⟨L⟩, ⟨Iso.prod (Discrete.eqToIso ?_) (Core.isoMk (ObjectProperty.isoMk _ e))⟩⟩
        exact (congrArg ρ.homEquiv.symm hL).trans (ρ.homEquiv.symm_apply_apply a)⟩ }⟩

end AlgebraicGeometry

end
