import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.CobordismLurie.DualizablePart.Proofs
import Canon.HigherCat.KDualizableObject
import Canon.Lemmas.Checks.HigherCat.TruncatedParts
import Canon.Lemmas.Checks.Witnesses.TruncatedDuals
import Canon.Lemmas.HigherCat.GammaMono

/-!
# Dualizable objects and the underlying (∞, k)-category

An object of a symmetric monoidal complete n-fold Segal space is `k`-dualizable when it lies in a
symmetric monoidal subcategory in which objects have duals and the morphisms of the degrees below
`k` have adjoints. It is shown that this asks for the underlying (∞, k)-category alone, the
truncation to the first `k` directions: the object is fully dualizable there.

## Main results

* `Checks.DualizableDegrees.isKDualizableObject_iff_isFullyDualizable_truncation`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (IsComponentInclusion exists_hom_lift)

namespace Checks.DualizableDegrees

variable {k m : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + m)}

/-- **Degrees of dualizability.** An object of a symmetric monoidal complete n-fold Segal space
lies in a `k`-dualizable symmetric monoidal subcategory exactly when it is fully dualizable in the
underlying `(∞, k)`-category. -/
theorem isKDualizableObject_iff_isFullyDualizable_truncation (hk : 1 ≤ k)
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    IsKDualizableObject k A x ↔
      IsFullyDualizable (A ⋙ truncation k m) (truncationObj (A.obj (1 : ℕ)) x) := by
  refine ⟨isFullyDualizable_truncation_of_isKDualizableObject hk hA, fun h => ?_⟩
  have hA' := isSymmetricMonoidalComplete_truncation hA
  obtain ⟨D', ι', hD', hd', -, hι', hx⟩ :=
    CobordismLurie.exists_universal_part_with_duals_proved k hk _ hA'
  obtain ⟨d, hd⟩ := (hx _).2 h
  have kι' : ∀ r K, IsComponentInclusion ((ι'.app r).app K) := fun r K =>
    ⟨(hι' r K).1, (hι' r K).2⟩
  obtain ⟨D, ι, hι, hD, hιι'⟩ := exists_part_of_truncation hA.1 (fun r K => (hA.2 r).2.1 K.unop)
    hA'.1 hD'.1 kι'
  let j : D ⋙ truncation k m ⟶ A ⋙ truncation k m := Functor.whiskerRight ι (truncation k m)
  have hj : ∀ r K, IsComponentInclusion ((j.app r).app K) := fun r K => hι r _
  obtain ⟨F, hF⟩ := exists_hom_lift kι' j fun r K b => (hιι' r K.unop _).1 ⟨b, rfl⟩
  obtain ⟨G, hG⟩ := exists_hom_lift hj ι' fun r K b => (hιι' r K.unop _).2 ⟨b, rfl⟩
  have := (mono_iff_injective_app ι').2 fun r K => (kι' r K).injective
  have := (mono_iff_injective_app j).2 fun r K => (hj r K).injective
  let e : D' ≅ D ⋙ truncation k m := ⟨G, F,
    (cancel_mono ι').1 (by rw [Category.assoc, hF, hG, Category.id_comp]),
    (cancel_mono j).1 (by rw [Category.assoc, hG, hF, Category.id_comp])⟩
  have hDk : IsKDualizable k D := (isKDualizable_iff_hasDuals_truncation m hk D).2
    (CobordismLurie.AnyUniverse.hasDuals_of_iso e hd')
  have hmem := ((kι' _ _).mem_range_of_π₀_eq ((isEquivalentObj_iff_of_isCompleteNFoldSegal
    (hA'.2 _) _ _).1 hd)).1 ⟨d, rfl⟩
  obtain ⟨c, hc⟩ := (hιι' _ _ _).2 hmem
  let s : zeroIndex (k + m) ⟶ (appendZeroFunctor k m).obj (zeroIndex k) :=
    fun i => SimplexCategory.const _ _ 0
  refine ⟨D, ι, ((D.obj (1 : ℕ)).map s.op).app (op ⦋0⦌) c,
    (mono_iff_injective_app ι).2 fun r K => (hι r K).injective, hD, hDk,
    (isEquivalentObj_iff_of_isCompleteNFoldSegal (hA.2 _) _ _).2 (congrArg SSet.π₀.mk ?_)⟩
  refine (congrArg (fun t : (D.obj (1 : ℕ)).obj _ ⟶ (A.obj (1 : ℕ)).obj (op (zeroIndex (k + m))) =>
    t.app (op ⦋0⦌) c) ((ι.app (1 : ℕ)).naturality s.op)).trans ?_
  refine (congrArg (((A.obj (1 : ℕ)).map s.op).app (op ⦋0⦌)) hc).trans ?_
  show ((A.obj (1 : ℕ)).map (toZero _).op ≫ (A.obj (1 : ℕ)).map s.op).app (op ⦋0⦌) x = x
  rw [← Functor.map_comp, ← op_comp, hom_zeroIndex_ext (s ≫ toZero _) (𝟙 _), op_id,
    CategoryTheory.Functor.map_id]
  rfl

end Checks.DualizableDegrees
