import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.SliceFinality
import Canon.Bridge.Proofs.FactorizationHomology.Finality.WideParts

/-!
# Siftedness of slices in parts over a class of arrows

Where a map over the nerve of a category is an equivalence on maps out of some vertices and meets
every class of those downstairs, the parts of slices in the parts over a class of arrows with all
split monomorphisms have the diagonal property together.

## Main results

* `SSet.isDiagonalEquivalence_widePart_iff`
-/

open CategoryTheory Simplicial Opposite

namespace SSet

variable {I : Type} [SmallCategory I] {X Z : SSet.{0}} {p : X ⟶ CategoryTheory.nerve I}
  {r : Z ⟶ CategoryTheory.nerve I} {W : MorphismProperty I} [W.IsMultiplicative]
  {P : X _⦋0⦌ → Prop} {Q : Z _⦋0⦌ → Prop}

omit [W.IsMultiplicative] in
/-- A vertex in a part over a class of arrows, seen in the whole. -/
theorem yonedaEquiv_symm_val (a : (Δ[0] : SSet.{0}) ⟶ widePart p W) :
    yonedaEquiv.symm (yonedaEquiv a).1 = a ≫ (widePart p W).ι :=
  yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)

/-- A map which is an equivalence on maps out of some vertices and meets every class of those
downstairs keeps and reflects the diagonal property of the slices in the parts. -/
theorem isDiagonalEquivalence_widePart_iff [Quasicategory X] [Quasicategory Z] (f : X ⟶ Z)
    (hp : f ≫ r = p) (hW : ∀ {A B : I} (g : A ⟶ B) (h : B ⟶ A), g ≫ h = 𝟙 A → W g)
    (hPQ : ∀ a, P a → Q (f.app _ a))
    (hfib : ∀ a b, P a → Canon.IsWeakEquivalence (fibreMap f (yonedaEquiv.symm a) b))
    (hs : ∀ q, Q q → ∃ a, P a ∧ ∃ e : Edge q (f.app _ a), IsEquivalenceEdge_o e)
    (x : (widePart p W : SSet.{0}) _⦋0⦌) :
    IsDiagonalEquivalence (sliceToPart (X := (widePart p W : SSet.{0})) (fun a ↦ P a.1) x) ↔
      IsDiagonalEquivalence (sliceToPart (X := (widePart r W : SSet.{0})) (fun a ↦ Q a.1)
        ((widePartMap W f r hp).app _ x)) := by
  have := quasicategory_widePart p W
  have := quasicategory_widePart r W
  have hwe : ∀ (a : (Δ[0] : SSet.{0}) ⟶ widePart p W) (b : (widePart p W : SSet.{0}) _⦋0⦌),
      P (yonedaEquiv a).1 → Canon.IsWeakEquivalence (fibreMap (widePartMap W f r hp) a b) := by
    intro a b ha
    refine isWeakEquivalence_fibreMap_widePartMap f hp a b ?_
    rw [← yonedaEquiv_symm_val a]
    exact hfib _ _ ha
  refine isDiagonalEquivalence_sliceToPart_iff (X := (widePart p W : SSet.{0}))
    (Z := (widePart r W : SSet.{0})) (P := fun a ↦ P a.1) (Q := fun a ↦ Q a.1)
    (f := widePartMap W f r hp) (fun a ↦ hPQ a.1) (fun a b ha _ ↦ hwe a b ha)
    (fun a ha ↦ hwe a x ha) fun q hq ↦ ?_
  obtain ⟨a, ha, e, he⟩ := hs q.1 hq
  obtain ⟨e', he'⟩ := exists_isEquivalenceEdge_widePart hW e he
  exact ⟨⟨a, vertex_mem_widePart a⟩, e', ha, he'⟩

end SSet
