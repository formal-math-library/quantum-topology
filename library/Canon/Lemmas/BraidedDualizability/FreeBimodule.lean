/-
Bimodule categories that are free of rank one on the right, and the map on objects that the
left action then gives.
-/
import Canon.Lemmas.BraidedDualizability.FreeRelativeProduct
import Canon.PrTensor.Bimodule
import Mathlib.CategoryTheory.Monoidal.Skeleton

/-!
# Free bimodule categories of rank one

A generator of a bimodule category `M` from `C` to `D` is an object `g` for which
`d ↦ g ⊙ᵣ d` is an equivalence `D ≌ M`. The left action then has a type on objects: a map
`f : C → D` with `a ⊙ₗ g ≅ g ⊙ᵣ f a`.

* `BraidedDualizability.IsFreeOfType M g f`: `g` is a generator and `f` is its type.
* `IsFreeOfType.composite`: composites are free, the types compose.
* `IsFreeOfType.exists_conjugation`: two types of one bimodule category differ by the
  conjugation with an invertible object.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.LaxLeftLinear
  Functor.OplaxLeftLinear

universe u

variable {k : Type u} [Field k] {A B C D E : TensCat k}

/-- A functor that commutes with right actions carries the multiples of `g` to those of its
value at `g`. -/
def actionLeftCompIso {X : Type*} [Category X] {Y : Type*} [Category Y] {W : Type*} [Category W]
    [MonoidalCategory W] [MonoidalRightAction W X] [MonoidalRightAction W Y] (G : X ⥤ Y)
    [G.RightLinear W] (g : X) :
    (MonoidalRightAction.curriedAction W X).flip.obj g ⋙ G ≅
      (MonoidalRightAction.curriedAction W Y).flip.obj (G.obj g) :=
  NatIso.ofComponents (fun d => (Functor.RightLinear.μᵣIso G g d).symm)
    fun φ => δᵣ_naturality_right G g φ

/-- The object `g` generates the bimodule category `M` freely as a right module category, and
the left action of an object `a` on it is the right action of `f a`. -/
structure IsFreeOfType (M : BimodCatB C D) (g : M.carrier) (f : C.carrier → D.carrier) :
    Prop where
  /-- The functor `d ↦ g ⊙ᵣ d` is an equivalence. -/
  generator : ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).IsEquivalence
  /-- The left action on the generator is the right action through the type. -/
  left_iso (a : C.carrier) : Nonempty (a ⊙ₗ g ≅ g ⊙ᵣ f a)

/-- A generator of the underlying right module category gives a type. -/
theorem exists_isFreeOfType (M : BimodCatB C D) (g : M.carrier)
    (h : ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).IsEquivalence) :
    ∃ f, IsFreeOfType M g f :=
  ⟨fun a => ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).objPreimage
      (a ⊙ₗ g), h, fun a =>
    ⟨(((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).objObjPreimageIso
      (a ⊙ₗ g)).symm⟩⟩

/-- The unit object generates the regular bimodule category, with the identity as type. -/
theorem isFreeOfType_regular (C : TensCat k) :
    IsFreeOfType (BimodCatB.regular C) (𝟙_ C.carrier) id where
  generator := Functor.isEquivalence_of_iso (leftUnitorNatIso C.carrier).symm
  left_iso a := ⟨ρ_ a ≪≫ (λ_ a).symm⟩

namespace IsFreeOfType

variable {M : BimodCatB C D} {g : M.carrier} {f : C.carrier → D.carrier}

/-- Equal multiples of the generator come from isomorphic objects. -/
theorem cancel (h : IsFreeOfType M g f) {x y : D.carrier} (e : g ⊙ᵣ x ≅ g ⊙ᵣ y) :
    Nonempty (x ≅ y) :=
  have := h.generator
  ⟨((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).preimageIso e⟩

/-- Every object is a multiple of the generator. -/
theorem surjective (h : IsFreeOfType M g f) (m : M.carrier) :
    ∃ x : D.carrier, Nonempty (g ⊙ᵣ x ≅ m) :=
  have := h.generator
  ⟨_, ⟨((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).objObjPreimageIso m⟩⟩

/-- The type respects isomorphisms. -/
theorem map_iso (h : IsFreeOfType M g f) {a b : C.carrier} (e : a ≅ b) :
    Nonempty (f a ≅ f b) := by
  obtain ⟨ea⟩ := h.left_iso a
  obtain ⟨eb⟩ := h.left_iso b
  exact h.cancel (ea.symm ≪≫ (MonoidalLeftAction.actionRight C.carrier g).mapIso e ≪≫ eb)

/-- A cocontinuous bimodule functor that is an equivalence of categories carries a free
bimodule category to one of the same type. -/
theorem map (h : IsFreeOfType M g f) {N : BimodCatB C D} (F : M ⟶ N)
    [F.toBimoduleFunctor.toFunctor.IsEquivalence] :
    IsFreeOfType N (F.toBimoduleFunctor.toFunctor.obj g) f := by
  have := h.generator
  let F' := F.toBimoduleFunctor.toFunctor
  refine ⟨Functor.isEquivalence_of_iso (actionLeftCompIso F' g), fun a => ?_⟩
  obtain ⟨e⟩ := h.left_iso a
  exact ⟨Functor.LeftLinear.μₗIso F' a g ≪≫ F'.mapIso e ≪≫
    (Functor.RightLinear.μᵣIso F' g (f a)).symm⟩

/-- A composite of free bimodule categories is free, of the composite type. -/
theorem composite {M : BimodCatB A B} {g : M.carrier} {f : A.carrier → B.carrier}
    (hg : IsFreeOfType M g f) {N : BimodCatB B D} {n : N.carrier}
    {f' : B.carrier → D.carrier} (hn : IsFreeOfType N n f') {Q : BimodCatB A D}
    (c : BimodCatB.Composite M N Q) :
    IsFreeOfType Q ((c.functor.functor.obj g).obj n) (f' ∘ f) := by
  have := hg.generator
  have := hn.generator
  have := N.isLocallyPresentable
  have := isEquivalence_obj_generator c.isRelativeDeligneKellyProduct M.rightAction_bilinear
    N.leftAction_bilinear g
  let L := c.functor.functor.obj g
  refine ⟨Functor.isEquivalence_of_iso (actionLeftCompIso L n), fun a => ?_⟩
  obtain ⟨ea⟩ := hg.left_iso a
  obtain ⟨eb⟩ := hn.left_iso (f a)
  exact ⟨Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n) a g ≪≫
    (c.functor.functor.flip.obj n).mapIso ea ≪≫ c.functor.balancing g (f a) n ≪≫ L.mapIso eb ≪≫
    (Functor.RightLinear.μᵣIso L n (f' (f a))).symm⟩

/-- A generator of a composite comes with one of the second factor when the first factor is
free. -/
theorem generator_of_composite {M : BimodCatB A B} {g : M.carrier} {f : A.carrier → B.carrier}
    (hg : IsFreeOfType M g f) {N : BimodCatB B D} {Q : BimodCatB A D}
    (c : BimodCatB.Composite M N Q) {q : Q.carrier} {f' : A.carrier → D.carrier}
    (hq : IsFreeOfType Q q f') :
    ∃ n : N.carrier,
      ((MonoidalRightAction.curriedAction D.carrier N.carrier).flip.obj n).IsEquivalence := by
  have := hg.generator
  have := hq.generator
  have := N.isLocallyPresentable
  have := isEquivalence_obj_generator c.isRelativeDeligneKellyProduct M.rightAction_bilinear
    N.leftAction_bilinear g
  let L := c.functor.functor.obj g
  let n := L.objPreimage q
  let i : (MonoidalRightAction.curriedAction D.carrier N.carrier).flip.obj n ⋙ L ≅
      (MonoidalRightAction.curriedAction D.carrier Q.carrier).flip.obj q :=
    actionLeftCompIso L n ≪≫
      (MonoidalRightAction.curriedAction D.carrier Q.carrier).flip.mapIso (L.objObjPreimageIso q)
  have := Functor.isEquivalence_of_iso i.symm
  exact ⟨n, Functor.isEquivalence_of_comp_right _ L⟩

/-- Two types of a free bimodule category differ by the conjugation with an invertible
object. -/
theorem exists_conjugation (h : IsFreeOfType M g f) {g' : M.carrier}
    {f' : C.carrier → D.carrier} (h' : IsFreeOfType M g' f') :
    ∃ v : D.carrier, IsUnit (toSkeleton v) ∧ ∀ a, Nonempty (f a ⊗ v ≅ v ⊗ f' a) := by
  obtain ⟨v, ⟨ev⟩⟩ := h.surjective g'
  obtain ⟨w, ⟨ew⟩⟩ := h'.surjective g
  obtain ⟨e₁⟩ := h.cancel (αᵣ g v w ≪≫ (MonoidalRightAction.actionRight M.carrier w).mapIso ev ≪≫
    ew ≪≫ (ρᵣ g).symm)
  obtain ⟨e₂⟩ := h'.cancel (αᵣ g' w v ≪≫
    (MonoidalRightAction.actionRight M.carrier v).mapIso ew ≪≫ ev ≪≫ (ρᵣ g').symm)
  refine ⟨v, ⟨⟨toSkeleton v, toSkeleton w, ?_, ?_⟩, rfl⟩, fun a => ?_⟩
  · rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso e₁
  · rw [← Skeleton.toSkeleton_tensorObj]
    exact congr_toSkeleton_of_iso e₂
  obtain ⟨ea⟩ := h.left_iso a
  obtain ⟨ea'⟩ := h'.left_iso a
  exact h.cancel (αᵣ g (f a) v ≪≫
    (MonoidalRightAction.actionRight M.carrier v).mapIso ea.symm ≪≫
    BimoduleCategory.middleAssocIso a g v ≪≫
    (MonoidalLeftAction.actionLeft M.carrier a).mapIso ev ≪≫ ea' ≪≫
    (MonoidalRightAction.actionRight M.carrier (f' a)).mapIso ev.symm ≪≫ (αᵣ g v (f' a)).symm)

end IsFreeOfType

end BraidedDualizability
