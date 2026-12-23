import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Full
import Canon.Lemmas.CobordismLow.ObjectPart

/-!
# The part of a symmetric monoidal complete n-fold Segal space on a set of objects

A set of objects at every value, stable under the maps of Segal's category, made of whole path
components and containing an object whose components it contains, spans a symmetric monoidal
complete n-fold Segal space: the points all of whose vertices are in the set.

## Main results

* `CobordismLow.DimensionTwo.DualPart.exists_objectPart`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat CobordismLow.DualLink

namespace CobordismLow.DimensionTwo.DualPart

variable {n : ℕ}

/-- **The part on a set of objects.** -/
theorem exists_objectPart {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hC : IsSymmetricMonoidalComplete C) (Q : ∀ m : SegalGamma, Set (C.obj m).Obj)
    (hQ : ∀ m x y, SSet.π₀.mk x = SSet.π₀.mk y → x ∈ Q m → y ∈ Q m)
    (hmap : ∀ {m m' : SegalGamma} (g : m ⟶ m') t,
      t ∈ Q m → ((C.map g).app (op (zeroIndex n))).app (op ⦋0⦌) t ∈ Q m')
    (hsegal : ∀ (m : ℕ) t,
      (∀ β, ((C.map (SegalGamma.segalMorphism m β)).app (op (zeroIndex n))).app (op ⦋0⦌) t ∈
        Q (1 : ℕ)) → t ∈ Q m) :
    ∃ (D : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (ι : D ⟶ C),
      (∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
        ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔
          ∀ v : zeroIndex n ⟶ K.unop, ((C.obj m).map v.op).app (op ⦋0⦌) z ∈ Q m) ∧
      IsSymmetricMonoidalComplete D := by
  obtain ⟨D, ι, hι, sm⟩ := exists_symmetricMonoidalPart hC.1 (fun m K => (hC.2 m).2.1 K.unop)
    Q hQ hmap hsegal
  have kD : ∀ m K, SSet.KanComplex ((D.obj m).obj K) := fun m K =>
    have := (hC.2 m).2.1 K.unop
    (hι m K).1.kanComplex
  have complete : ∀ (m : SegalGamma) (i : Fin n), SatisfiesCSS (D.obj m) i := fun m i k => by
    refine isCompleteSegalSpace_of_componentInclusion
      (φ := Functor.whiskerLeft (sliceFunctor i (zeroAfter i k)).op (ι.app m))
      (fun _ => (hι m _).1) ((hC.2 m).2.2 i k) (sm.1 m |>.1 i _)
      (fun z hz =>
        mem_range_of_cover hι m i _ (fun j : Fin 3 => SimplexCategory.δ j) z (fun x => ?_) hz)
      (fun e _ hs ht => mem_range_of_cover hι m i _
        (fun c : Fin 2 => SimplexCategory.const ⦋0⦌ ⦋1⦌ c) e
        (fun x => ⟨x.toOrderHom 0, 𝟙 _, (SimplexCategory.eq_const_of_zero x).symm⟩) fun c => ?_)
    · have hw : ∀ w : Fin 3, ∃ (j : Fin 3) (c : Fin 2), j.succAbove c = w := by decide
      obtain ⟨j, c, hc⟩ := hw (x.toOrderHom 0)
      exact ⟨j, SimplexCategory.const ⦋0⦌ ⦋1⦌ c, SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun r => by
          obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
          exact hc))⟩
    · fin_cases c
      · exact hs
      · exact ht
  exact ⟨D, ι, hι, sm, fun m => ⟨sm.1 m, fun K => kD m (op K), fun i => complete m i⟩⟩

end CobordismLow.DimensionTwo.DualPart
