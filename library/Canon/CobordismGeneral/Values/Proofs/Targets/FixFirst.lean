import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Fixing the first index of a target

Fixing the first index of a symmetric monoidal complete `(n + 1)`-fold Segal space at any simplex
gives a symmetric monoidal complete `n`-fold Segal space: every condition in a direction of the
latter is one in the next direction of the former.

## Main definitions

* `CobordismGeneral.Values.consIndex q`: a multi-index with `q` put in front.
* `CobordismGeneral.Values.fixFirst q`: the functor fixing the first index at `q`.

## Main results

* `CobordismGeneral.Values.isSymmetricMonoidalComplete_fixFirst`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismGeneral.Values

variable {n : ℕ}

/-- A multi-index with the simplex `q` put in front. -/
abbrev consIndex (q : SimplexCategory) (n : ℕ) :
    (Fin n → SimplexCategory) ⥤ (Fin (n + 1) → SimplexCategory) :=
  Prod.sectR q _ ⋙ consFunctor n

/-- The functor fixing the first index of a diagram on Segal's category at `q`. -/
abbrev fixFirst (q : SimplexCategory) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) ⥤
      (SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :=
  (Functor.whiskeringRight SegalGamma _ _).obj
    ((Functor.whiskeringLeft _ _ SSet.{u}).obj (consIndex q n).op)

/-- Inserting a simplex after the first entry. -/
theorem sliceFunctor_comp_consIndex (q : SimplexCategory) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    sliceFunctor i k ⋙ consIndex q n = sliceFunctor i.succ ((consIndex q n).obj k) := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  induction j using Fin.cases with
  | zero =>
    change (Functor.const SimplexCategory).obj q =
      if (0 : Fin (n + 1)) = i.succ then 𝟭 _ else (Functor.const SimplexCategory).obj q
    rw [if_neg (Fin.succ_ne_zero i).symm]
  | succ j =>
    change (if j = i then 𝟭 _ else (Functor.const SimplexCategory).obj (k j)) =
      if j.succ = i.succ then 𝟭 _ else (Functor.const SimplexCategory).obj (k j)
    simp only [Fin.succ_inj]

/-- Freezing after the first entry, read on indices beginning with a zero. -/
theorem consIndex_comp_freezeFunctor (q : SimplexCategory) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    consIndex ⦋0⦌ n ⋙ freezeFunctor i.succ ((consIndex q n).obj k) =
      freezeFunctor i k ⋙ consIndex q n := by
  refine Functor.pi_ext _ _ fun j ↦ ?_
  induction j using Fin.cases with
  | zero =>
    change consIndex ⦋0⦌ n ⋙ (if (0 : Fin (n + 1)) < i.succ then (Functor.const _).obj q
      else if (0 : Fin (n + 1)) = i.succ then (Functor.const _).obj ⦋0⦌
      else Pi.eval _ 0) = (Functor.const _).obj q
    rw [if_pos (Fin.succ_pos i)]
    rfl
  | succ j =>
    change consIndex ⦋0⦌ n ⋙ (if j.succ < i.succ then (Functor.const _).obj (k j)
      else if j.succ = i.succ then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin (n + 1) ↦ SimplexCategory) j.succ) =
      if j < i then (Functor.const _).obj (k j)
      else if j = i then (Functor.const _).obj ⦋0⦌
      else Pi.eval (fun _ : Fin n ↦ SimplexCategory) j
    simp only [Fin.succ_lt_succ_iff, Fin.succ_inj]
    split_ifs <;> rfl

/-- Zeroing the entries after a place, below a given first entry. -/
theorem consIndex_zeroAfter (q : SimplexCategory) (i : Fin n) (k : Fin n → SimplexCategory) :
    (consIndex q n).obj (zeroAfter i k) = zeroAfter i.succ ((consIndex q n).obj k) := by
  funext j
  induction j using Fin.cases with
  | zero => exact (if_neg (by simp)).symm
  | succ j =>
    change zeroAfter i k j = ite _ _ _
    simp only [zeroAfter, Fin.succ_lt_succ_iff]
    rfl

/-- A slice after the first entry is a slice. -/
theorem slice_consIndex (X : NUpleSimplicialSpace.{u} (n + 1)) (q : SimplexCategory) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    NUpleSimplicialSpace.slice ((consIndex q n).op ⋙ X) i k =
      X.slice i.succ ((consIndex q n).obj k) :=
  congrArg (fun F : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) ↦ F.op ⋙ X)
    (sliceFunctor_comp_consIndex q i k)

/-- Fixing the first index keeps the Segal conditions and globularity. -/
theorem isNFoldSegal_consIndex {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsNFoldSegal X) (q : SimplexCategory) : IsNFoldSegal ((consIndex q n).op ⋙ X) := by
  obtain ⟨hS, hC⟩ := hX
  refine ⟨fun i k ↦ slice_consIndex X q i k ▸ hS i.succ _, fun i k k' ↦ ?_⟩
  let F := freezeFunctor i.succ ((consIndex q n).obj k)
  have h : IsWeakEquivalence (X.map (F.map (toZero ((consIndex ⦋0⦌ n).obj k'))).op) :=
    hC i.succ _ _
  have hz : zeroIndex (n + 1) = (consIndex ⦋0⦌ n).obj (zeroIndex n) := funext fun j ↦ by
    induction j using Fin.cases <;> rfl
  have e : toZero ((consIndex ⦋0⦌ n).obj k') =
      (consIndex ⦋0⦌ n).map (toZero k') ≫ eqToHom hz.symm :=
    funext fun j ↦ SimplexCategory.isTerminalZero.hom_ext _ _
  rw [e, Functor.map_comp, eqToHom_map] at h
  have e' := Functor.congr_hom (consIndex_comp_freezeFunctor q i k) (toZero k')
  rw [Functor.comp_map] at e'
  rw [e', op_comp, op_comp, op_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
  change IsWeakEquivalence (X.map ((consIndex q n).map ((freezeFunctor i k).map (toZero k'))).op)
  simp only [eqToHom_op, eqToHom_map, Category.assoc] at h
  have h' := ((isWeakEquivalence_of_isIso _).of_comp_left h)
  have h'' := ((isWeakEquivalence_of_isIso _).of_comp_left h')
  exact (isWeakEquivalence_of_isIso _).of_comp_right h''

/-- Fixing the first index keeps completeness in each later direction. -/
theorem satisfiesCSS_consIndex {X : NUpleSimplicialSpace.{u} (n + 1)} {i : Fin n}
    (hX : SatisfiesCSS X i.succ) (q : SimplexCategory) :
    SatisfiesCSS ((consIndex q n).op ⋙ X) i := fun k ↦ by
  show IsCompleteSegalSpace (NUpleSimplicialSpace.slice _ _ _)
  rw [slice_consIndex, consIndex_zeroAfter]
  exact hX _

/-- Fixing the first index keeps completeness and globularity. -/
theorem isCompleteNFoldSegal_consIndex {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) (q : SimplexCategory) :
    IsCompleteNFoldSegal ((consIndex q n).op ⋙ X) :=
  ⟨isNFoldSegal_consIndex hX.1 q, fun _ ↦ hX.2.1 _,
    fun i ↦ satisfiesCSS_consIndex (hX.2.2 i.succ) q⟩

/-- **Fixing the first index of a symmetric monoidal complete `(n + 1)`-fold Segal space gives a
symmetric monoidal complete `n`-fold one.** -/
theorem isSymmetricMonoidalComplete_fixFirst
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hC : IsSymmetricMonoidalComplete C)
    (q : SimplexCategory) : IsSymmetricMonoidalComplete ((fixFirst q).obj C) :=
  have h := fun m : SegalGamma ↦ isCompleteNFoldSegal_consIndex (hC.2 m) q
  ⟨⟨fun m ↦ (h m).1, fun m k ↦ hC.1.2 m ((consIndex q n).op.obj k)⟩, h⟩

end CobordismGeneral.Values
