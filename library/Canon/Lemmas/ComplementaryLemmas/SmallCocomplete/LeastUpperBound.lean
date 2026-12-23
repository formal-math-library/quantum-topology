import Canon.Lemmas.ComplementaryLemmas.SmallCocomplete.Order
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits in a small infinity-category with small colimits

In a small quasicategory with small colimits, colimits are least upper bounds in the ordered set of
objects.  A map out of the nerve of an ordered set preserves small colimits exactly when it
preserves least upper bounds.

## Main results

* `ComplementaryLemmas.SmallCocomplete.isColimitCocone_iff_isLUB`
* `ComplementaryLemmas.SmallCocomplete.preservesSmallColimits_iff_isLUB`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding IsColimitCocone
open InfinityCat

noncomputable section

namespace ComplementaryLemmas.SmallCocomplete

variable {E : SSet.{u}} [Quasicategory E] (hE : ∀ K : SSet.{u}, HasColimitsOfShape K E)

/-- The object of the value of a map at an element of an ordered set. -/
def valueAt {L : Type u} [Preorder L] (G : nerve L ⟶ E) (b : L) : Objects E :=
  .of (G.app (op ⦋0⦌) (nerveEquiv.symm b))

/-- The values of a map are ordered. -/
theorem valueAt_mono {L : Type u} [Preorder L] (G : nerve L ⟶ E) : Monotone (valueAt G) :=
  fun _ _ h => ⟨(nerve.homEquiv.symm (homOfLE h)).map G⟩

include hE in
/-- Colimit cocones are least upper bounds. -/
theorem isColimitCocone_iff_isLUB {K : SSet.{u}} (h : K ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌)
    (hx : ι₁ ≫ h = SSet.const x) : InfinityCat.IsColimitCocone h x ↔
      IsLUB (Set.range fun k : K _⦋0⦌ => Objects.of ((ι₀ ≫ h).app _ k)) (Objects.of x) := by
  have e : (toOrder E).app _ x = nerveEquiv.symm (Objects.of x) :=
    nerveEquiv.injective ((toOrder_app x).trans (nerveEquiv.apply_symm_apply _).symm)
  have e' : (fun k : K _⦋0⦌ => nerveEquiv ((ι₀ ≫ h ≫ toOrder E).app _ k)) =
      fun k => Objects.of ((ι₀ ≫ h).app _ k) := funext fun k => toOrder_app _
  rw [← isColimitCocone_comp_iff_of_trivialFibration (trivialFibrations_toOrder hE) hx, e,
    isColimitCocone_nerve_iff, e', and_iff_right]
  rw [← Category.assoc, hx, SSet.const_comp, e]

include hE in
/-- Preservation of colimits is preservation of least upper bounds. -/
theorem preservesSmallColimits_iff_isLUB {L : Type u} [Preorder L] (G : nerve L ⟶ E) :
    SSet.PreservesSmallColimits.{u} G ↔ ∀ (S : Set L) (b : L), IsLUB S b →
      IsLUB (valueAt G '' S) (valueAt G b) := by
  rw [preservesSmallColimits_iff]
  constructor
  · intro h S b hb
    let p : nerve {x // x ∈ S} ⟶ nerve L :=
      nerveMap (Monotone.functor (f := fun x : {x // x ∈ S} => x.1) fun _ _ h => h)
    have hp : (Set.range fun k : (nerve {x // x ∈ S}) _⦋0⦌ => nerveEquiv (p.app _ k)) = S := by
      refine Set.ext fun x => ⟨?_, fun hx => ⟨nerveEquiv.symm ⟨x, hx⟩, ?_⟩⟩
      · rintro ⟨k, rfl⟩
        exact (nerveEquiv k).2
      · rfl
    obtain ⟨k, hk, hk'⟩ := exists_isColimitCocone_nerve p b (by rwa [hp])
    have h' := (isColimitCocone_iff_isLUB hE _ _ (ι₁_comp_comp_eq_const _ hk'.1)).1
      (h _ (fun _ => inferInstance) k _ hk')
    have e : (fun v : (nerve {x // x ∈ S}) _⦋0⦌ => Objects.of ((ι₀ ≫ k ≫ G).app _ v)) =
        valueAt G ∘ fun v => nerveEquiv (p.app (op ⦋0⦌) v) := by
      funext v
      rw [← Category.assoc, hk]
      exact congrArg (fun w => Objects.of (G.app _ w)) (nerveEquiv.symm_apply_apply _).symm
    rw [e, Set.range_comp, hp] at h'
    exact h'
  · intro h K _ k x hk
    obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
    refine (isColimitCocone_iff_isLUB hE _ _ (ι₁_comp_comp_eq_const _ hk.1)).2 ?_
    have h' := h _ _ ((isColimitCocone_nerve_iff k x).1 hk).2
    rw [← Set.range_comp] at h'
    refine cast (congrArg (fun f => IsLUB (Set.range f) _) (funext fun v => ?_)) h'
    exact congrArg (fun w => Objects.of (G.app _ w)) (nerveEquiv.symm_apply_apply _)

end ComplementaryLemmas.SmallCocomplete
