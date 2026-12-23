import Canon.Lemmas.Categorification.ClassGroup
import Canon.Lemmas.Grothendieck.Multiplicity

/-!
# The additive group of the Grothendieck ring

`TensorCat.GrothendieckRing C` is the quotient of a ring by the ideal of the relations of short
exact sequences.  If tensoring with an object on either side preserves short exact sequences, then
its additive group is the Grothendieck group of `C`, the abelian group with the objects as
generators and the same relations.

* `Checks.exists_addEquiv_grothendieckRing`
-/

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory TensorCat

universe v u

namespace Checks

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- If the tensor product is exact in each variable, then the additive group of the Grothendieck
ring is the Grothendieck group, with the same classes of objects. -/
theorem exists_addEquiv_grothendieckRing
    (hl : ∀ (X : C) (S : ShortComplex C), S.ShortExact → (S.map (tensorLeft X)).ShortExact)
    (hr : ∀ (X : C) (S : ShortComplex C), S.ShortExact → (S.map (tensorRight X)).ShortExact) :
    ∃ e : GrothendieckClassGroup C ≃+ GrothendieckRing C,
      ∀ X : C, e (grothendieckClass X) = GrothendieckRing.mk X := by
  let f := GrothendieckClassGroup.lift (GrothendieckRing.mk (C := C))
    fun S hS => GrothendieckRing.mk_shortExact hS
  have hf (X : C) : f (grothendieckClass X) = GrothendieckRing.mk X :=
    GrothendieckClassGroup.lift_grothendieckClass ..
  obtain ⟨g, hg⟩ := GrothendieckRing.exists_addMonoidHom_of_shortExact
    (grothendieckClass : C → GrothendieckClassGroup C) (fun X Y ⟨e⟩ => grothendieckClass_of_iso e)
    fun S hS U V => grothendieckClass_of_shortExact (hr V _ (hl U S hS))
  exact ⟨f.toAddEquiv g
    (GrothendieckClassGroup.hom_ext fun X => (congrArg g (hf X)).trans (hg X))
    (GrothendieckRing.addMonoidHom_ext fun X => (congrArg f (hg X)).trans (hf X)), hf⟩

end Checks
