import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.FiniteFamilies
import Canon.Lemmas.ComplementaryLemmas.Ambidexterity.NerveBeckChevalley

/-!
# Finite families form a Beck–Chevalley fibration

For a category `V` with finite coproducts, the functor from finite families of objects of `V` to
finite sets is a Beck–Chevalley fibration: a map of finite sets restricts families, and sums them
over its fibres, and sums commute with base change.

## Main results

* `ComplementaryLemmas.FiniteFamily.isBeckChevalleyFibrationFor_baseFunctor`.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace ComplementaryLemmas.FiniteFamily

/-- A pullback square of finite sets has exactly one element over each pair of elements with the
same image. -/
theorem existsUnique_of_isPullback {p x y'' y : FintypeCat.Skeleton.{u}} {a : p ⟶ x} {b : p ⟶ y''}
    {f : x ⟶ y} {g : y'' ⟶ y} (h : IsPullback a b f g) (i : ULift.{u} (Fin x.len))
    (j : ULift.{u} (Fin y''.len)) (hij : f i = g j) : ∃! k, a k = i ∧ b k = j := by
  let l : FintypeCat.Skeleton.mk 1 ⟶ p := h.lift (fun _ => i) (fun _ => j) (funext fun _ => hij)
  refine ⟨l (⟨0⟩ : ULift.{u} (Fin 1)), ⟨congrFun (h.lift_fst _ _ _) _,
    congrFun (h.lift_snd _ _ _) _⟩, fun k hk => ?_⟩
  exact congrFun (h.hom_ext (k := fun _ => k) (l := l)
    ((funext fun _ => hk.1).trans (h.lift_fst _ _ _).symm)
    ((funext fun _ => hk.2).trans (h.lift_snd _ _ _).symm)) (⟨0⟩ : ULift.{u} (Fin 1))

variable (V : Type u) [Category.{u} V] [HasFiniteCoproducts V]

/-- **Finite families form a Beck–Chevalley fibration** over the category of finite sets. -/
theorem isBeckChevalleyFibrationFor_baseFunctor
    {squares : ∀ ⦃x'' x y'' y : (nerve FintypeCat.Skeleton.{u}) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄
      ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄, Edge.CompStruct f'' g h →
      Edge.CompStruct g'' f h → Prop}
    (hS : ∀ ⦃x'' x y'' y : (nerve FintypeCat.Skeleton.{u}) _⦋0⦌⦄ ⦃f'' : Edge x'' y''⦄
      ⦃g : Edge y'' y⦄ ⦃g'' : Edge x'' x⦄ ⦃f : Edge x y⦄ ⦃h : Edge x'' y⦄
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h), squares τ₁ τ₂ ↔
        IsPullback (nerve.homEquiv g'') (nerve.homEquiv f'') (nerve.homEquiv f)
          (nerve.homEquiv g)) :
    IsBeckChevalleyFibrationFor (nerveMap (baseFunctor V)) squares := by
  refine (isBeckChevalleyFibrationFor_nerveMap_iff _ hS).2 ⟨fun c x s => ?_, fun c x s => ?_, ?_⟩
  · exact ⟨c.restrict s, c.restrictHom s, rfl, (Category.id_comp s).symm,
      (SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).2
        fun _ => existsUnique_lift (c.isIso_restrictHom_app s)⟩
  · exact ⟨c.sum s, c.sumHom s, rfl, (Category.comp_id s).symm,
      (isCocartesianEdge_nerveMap_iff _ _).2 fun _ => (c.isSum_sumHom s).existsUnique_desc⟩
  · intro c'' c d e a b' b a' w hp ha ha' hb'
    exact (isCocartesianEdge_nerveMap_iff _ _).2 fun _ => (IsSum.of_isPullback w
      (existsUnique_of_isPullback hp)
      (isIso_app_of_existsUnique ((SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).1 ha))
      (isIso_app_of_existsUnique ((SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff _ _).1 ha'))
      (isSum_of_existsUnique ((isCocartesianEdge_nerveMap_iff _ _).1 hb'))).existsUnique_desc

end ComplementaryLemmas.FiniteFamily
