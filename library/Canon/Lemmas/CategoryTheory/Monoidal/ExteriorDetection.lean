import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Tensor products of images detect zero objects

Let `P : A ⥤ W` and `Q : B ⥤ W` be monoidal functors, `P` with a right adjoint, and let `m` and `n`
be families detecting zero objects in `A` and in `B`, those of `n` dualisable.  The products
`P mᵢ ⊗ Q nⱼ` detect zero objects in `W` provided a family of monoidal functors `g : W ⥤ Wₛ` does,
the right adjoint of `P` commutes with each far enough to preserve vanishing, and each composite
`Q ⋙ g` has a right adjoint reflecting zero objects.  This is the categorical part of the proof
that fibre products of perfect stacks are perfect (Ben-Zvi, Francis and Nadler, Proposition 3.24).

## Main results

* `CategoryTheory.MonoidalCategory.isZero_of_tensor_map_detection`: the criterion.
-/

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

namespace CategoryTheory.MonoidalCategory

open Limits

variable {A : Type u₁} [Category.{v₁} A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {W : Type u₃} [Category.{v₃} W] [MonoidalCategory W]
  {P : A ⥤ W} (Q : B ⥤ W) [Q.Monoidal] {r : W ⥤ A} (adj : P ⊣ r)
  {S : Type*} {U : S → Type u₄} [∀ s, Category.{v₄} (U s)] [∀ s, MonoidalCategory (U s)]
  {V : S → Type u₅} [∀ s, Category.{v₅} (V s)] [∀ s, MonoidalCategory (V s)]
  (g : ∀ s, W ⥤ V s) [∀ s, (g s).Monoidal]
  {P' : ∀ s, U s ⥤ V s} [∀ s, (P' s).Monoidal] {r' : ∀ s, V s ⥤ U s}
  (adj' : ∀ s, P' s ⊣ r' s) {R : ∀ s, V s ⥤ B} (adjR : ∀ s, Q ⋙ g s ⊣ R s)

include adj adj' adjR in
/-- **Tensor products of images of generators detect zero objects.** -/
theorem isZero_of_tensor_map_detection
    (hr : ∀ s c, IsZero (r.obj c) → IsZero ((r' s).obj ((g s).obj c)))
    (hR : ∀ s c, IsZero ((R s).obj c) → IsZero c)
    (hg : ∀ c, (∀ s, IsZero ((g s).obj c)) → IsZero c)
    {ι κ : Type*} (m : ι → A) (n : κ → B) (hn : ∀ j, ∃ d, Nonempty (ExactPairing (n j) d))
    (hmdet : ∀ Z, (∀ i, Subsingleton (m i ⟶ Z)) → IsZero Z)
    (hndet : ∀ Z, (∀ j, Subsingleton (n j ⟶ Z)) → IsZero Z)
    (Z : W) (hZ : ∀ i j, Subsingleton (P.obj (m i) ⊗ Q.obj (n j) ⟶ Z)) : IsZero Z := by
  choose d hd using hn
  let _ := fun j => (hd j).some
  let _ := fun j => Functor.Monoidal.mapExactPairing Q (n j) (d j)
  refine hg Z fun s => hR s _ (hndet _ fun j => ?_)
  let _ := Functor.Monoidal.mapExactPairing (g s) (Q.obj (n j)) (Q.obj (d j))
  have h : IsZero (r.obj (Z ⊗ Q.obj (d j))) := hmdet _ fun i =>
    @Equiv.subsingleton _ _ ((tensorRightHomEquiv (P.obj (m i)) (Q.obj (n j)) (Q.obj (d j)) Z).trans
      (adj.homEquiv (m i) (Z ⊗ Q.obj (d j)))).symm (hZ i j)
  have h₁ : Subsingleton (𝟙_ (V s) ⟶ (g s).obj Z ⊗ (g s).obj (Q.obj (d j))) :=
    @Equiv.subsingleton _ _ (((Functor.Monoidal.εIso (P' s)).homCongr
      (Functor.Monoidal.μIso (g s) Z (Q.obj (d j)))).trans
        ((adj' s).homEquiv (𝟙_ (U s)) ((g s).obj (Z ⊗ Q.obj (d j)))))
      ⟨fun x y => (hr s _ h).eq_of_tgt x y⟩
  have h₂ : Subsingleton ((g s).obj (Q.obj (n j)) ⟶ (g s).obj Z) :=
    @Equiv.subsingleton _ _ (((λ_ ((g s).obj (Q.obj (n j)))).symm.homCongr (Iso.refl _)).trans
      (tensorRightHomEquiv (𝟙_ (V s)) ((g s).obj (Q.obj (n j))) ((g s).obj (Q.obj (d j)))
        ((g s).obj Z))) h₁
  exact @Equiv.subsingleton _ _ ((adjR s).homEquiv (n j) ((g s).obj Z)).symm h₂

end CategoryTheory.MonoidalCategory
