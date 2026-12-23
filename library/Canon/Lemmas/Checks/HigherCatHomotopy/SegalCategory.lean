import Canon.HigherCat.Gamma
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.PiSnoc
import Mathlib.CategoryTheory.Category.PartialFun

/-!
# Segal's category and Segal's condition

Segal's category `Γ` is equivalent to the category of the finite sets with partial functions: a
pointed map deletes the elements that it sends to the base point.  Segal's condition on a functor
from `Γ` can be checked by adding one element at a time.

## Main results

* `Checks.SegalCategory.exists_fullyFaithful_partialFun`: `Γ` is a skeleton of the finite sets with
  partial functions, Mathlib's `PartialFun`, and the Segal morphism `γ_β` is the partial function
  with the domain `{β}`.
* `Checks.SegalCategory.isSymmetricMonoidal_iff`: a functor from `Γ` with Kan levels is a symmetric
  monoidal n-fold Segal space exactly when its values are n-fold Segal spaces, its value at `⟨0⟩` is
  contractible and `A⟨m + 1⟩` is equivalent to `A⟨m⟩ × A⟨1⟩`.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory HigherCat

namespace Checks.SegalCategory

/-- Segal's category is a skeleton of the finite sets with partial functions, and the Segal
morphism `γ_β` is the partial function with the domain `{β}`. -/
theorem exists_fullyFaithful_partialFun :
    ∃ (F : SegalGamma ⥤ PartialFun.{0}) (e : ∀ m : ℕ, F.obj m ≅ PartialFun.of (Fin m)),
      Nonempty F.FullyFaithful ∧
        (∀ X : PartialFun.{0}, Finite X ↔ ∃ m : ℕ, Nonempty (F.obj m ≅ X)) ∧
        ∀ (m : ℕ) (β : Fin m), PFun.Dom (α := Fin m) (β := Fin 1)
          ((e m).inv ≫ F.map (SegalGamma.segalMorphism m β) ≫ (e 1).hom) = {β} := by
  let F : SegalGamma ⥤ PartialFun.{0} := inducedFunctor _ ⋙ partialFunEquivPointed.inverse
  let e : ∀ m : ℕ, F.obj m ≅ PartialFun.of (Fin m) := fun m =>
    PartialFun.Iso.mk (finSuccAboveEquiv (0 : Fin (m + 1))).symm
  refine ⟨F, e, ⟨(fullyFaithfulInducedFunctor _).comp
    partialFunEquivPointed.fullyFaithfulInverse⟩, fun X => ⟨fun hX => ?_, ?_⟩, fun m β => ?_⟩
  · obtain ⟨m, ⟨c⟩⟩ := Finite.exists_equiv_fin X
    exact ⟨m, ⟨e m ≪≫ PartialFun.Iso.mk c.symm⟩⟩
  · rintro ⟨m, ⟨c⟩⟩
    let i := partialFunEquivPointed.functor.mapIso ((e m).symm ≪≫ c)
    have h₁ := congrArg Pointed.Hom.toFun i.hom_inv_id
    have h₂ := congrArg Pointed.Hom.toFun i.inv_hom_id
    have : Finite (Option X) := Finite.of_equiv (Option (Fin m))
      ⟨i.hom.toFun, i.inv.toFun, congrFun h₁, congrFun h₂⟩
    exact Finite.of_injective some (Option.some_injective X)
  · ext i
    have h : i ∈ PFun.Dom (α := Fin m) (β := Fin 1)
        ((e m).inv ≫ F.map (SegalGamma.segalMorphism m β) ≫ (e 1).hom) ↔
        (SegalGamma.segalMorphism m β).hom.toFun i.succ ≠ (0 : Fin 2) :=
      ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨trivial, h, trivial⟩⟩
    rw [h]
    change (if i.succ.val = β.succ.val then (1 : Fin 2) else 0) ≠ 0 ↔ i = β
    simp [Fin.ext_iff]

/-- The map `⟨m + 1⟩ ⟶ ⟨m⟩` that forgets the last element. -/
def forgetLast (m : ℕ) : @Quiver.Hom SegalGamma _ (m + 1 : ℕ) m :=
  InducedCategory.homMk
    { toFun := fun j : Fin (m + 2) => if h : j.val < m + 1 then (⟨j, h⟩ : Fin (m + 1)) else 0
      map_point := dif_pos m.succ_pos }

/-- The Segal morphisms of `⟨m⟩` after forgetting the last element. -/
theorem forgetLast_segalMorphism (m : ℕ) (β : Fin m) :
    forgetLast m ≫ SegalGamma.segalMorphism m β = SegalGamma.segalMorphism (m + 1) β.castSucc := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun j : Fin (m + 2) => ?_))
  change (if (if h : j.val < m + 1 then (⟨j, h⟩ : Fin (m + 1)) else 0).val = β.val + 1 then
    (1 : Fin 2) else 0) = if j.val = β.val + 1 then 1 else 0
  have := β.isLt
  by_cases h : j.val < m + 1
  · rw [dif_pos h]
  · rw [dif_neg h, if_neg (by simp), if_neg (by omega)]

variable {n : ℕ}

/-- **Segal's condition, one element at a time.** -/
theorem isSymmetricMonoidal_iff {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) :
    IsSymmetricMonoidal A ↔ (∀ m, IsNFoldSegal (A.obj m)) ∧
      (∀ k, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj k))) ∧
        ∀ (m : ℕ) k, IsWeakEquivalence (lift ((A.map (forgetLast m)).app k)
          ((A.map (SegalGamma.segalMorphism (m + 1) (Fin.last m))).app k)) := by
  -- the Segal map of `⟨m + 1⟩` from that of `⟨m⟩`
  have key : ∀ (m : ℕ) k, IsWeakEquivalence
      (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) →
      (IsWeakEquivalence (Pi.lift fun β => (A.map (SegalGamma.segalMorphism (m + 1) β)).app k) ↔
        IsWeakEquivalence (lift ((A.map (forgetLast m)).app k)
          ((A.map (SegalGamma.segalMorphism (m + 1) (Fin.last m))).app k))) := fun m k h => by
    have := hA m k
    have := hA (1 : ℕ) k
    have : SSet.KanComplex (∏ᶜ fun _ : Fin m => (A.obj (1 : ℕ)).obj k) := kanComplex_pi _
    have := isIso_lift_pi_lift_castSucc_π_last ((A.obj (1 : ℕ)).obj k) m
    have hl := isWeakEquivalence_of_isIso
      (lift (Pi.lift fun β : Fin m => Pi.π (fun _ : Fin (m + 1) => (A.obj (1 : ℕ)).obj k)
        β.castSucc) (Pi.π (fun _ : Fin (m + 1) => (A.obj (1 : ℕ)).obj k) (Fin.last m)))
    have hr := isWeakEquivalence_whiskerRight_of_kanComplex h ((A.obj (1 : ℕ)).obj k)
    have e : (Pi.lift fun β => (A.map (SegalGamma.segalMorphism (m + 1) β)).app k) ≫
        lift (Pi.lift fun β : Fin m => Pi.π (fun _ : Fin (m + 1) => (A.obj (1 : ℕ)).obj k)
          β.castSucc) (Pi.π (fun _ : Fin (m + 1) => (A.obj (1 : ℕ)).obj k) (Fin.last m)) =
        lift ((A.map (forgetLast m)).app k)
          ((A.map (SegalGamma.segalMorphism (m + 1) (Fin.last m))).app k) ≫
          (Pi.lift fun β : Fin m => (A.map (SegalGamma.segalMorphism m β)).app k) ▷ _ := by
      ext β : 2
      · simp only [comp_lift, lift_fst, lift_whiskerRight, Category.assoc, limit.lift_π,
          Fan.mk_π_app]
        rw [← NatTrans.comp_app, ← A.map_comp, forgetLast_segalMorphism]
      · simp
    refine ⟨fun h' => hr.of_comp_right ?_, fun h' => hl.of_comp_right ?_⟩
    · rw [← e]
      exact h'.comp hl
    · rw [e]
      exact h'.comp hr
  -- the Segal map of `⟨0⟩`
  have zero : ∀ k, IsWeakEquivalence
      (Pi.lift fun β : Fin 0 => (A.map (SegalGamma.segalMorphism 0 β)).app k) ↔
        IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj k)) := fun k => by
    have : IsIso (toUnit (∏ᶜ fun _ : Fin 0 => (A.obj (1 : ℕ)).obj k)) :=
      ⟨Pi.lift fun β => β.elim0, by ext β; exact β.elim0, toUnit_unique _ _⟩
    have hl := isWeakEquivalence_of_isIso (toUnit (∏ᶜ fun _ : Fin 0 => (A.obj (1 : ℕ)).obj k))
    refine ⟨fun h => ?_, fun h => hl.of_comp_right ?_⟩
    · rw [← toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact h.comp hl
    · rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact h
  refine and_congr_right fun _ => ⟨fun h => ⟨fun k => (zero k).1 (h 0 k), fun m k =>
    (key m k (h m k)).1 (h (m + 1) k)⟩, fun h m k => ?_⟩
  induction m with
  | zero => exact (zero k).2 (h.1 k)
  | succ m ih => exact (key m k ih).2 (h.2 m k)

end Checks.SegalCategory
