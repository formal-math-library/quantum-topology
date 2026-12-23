/-
Groups of elements of a finite pointed set.
-/
import Canon.Lemmas.CircleCore.Fillers.Chosen
import Canon.Lemmas.CircleCore.PathLifts
import Canon.Lemmas.HigherCat.GammaOfFun
import Canon.Lemmas.HigherCat.GammaPartition

/-!
# Groups of members

The members of a cell over a finite pointed set may be divided into groups. A symmetric monoidal
diagram then has cells with given parts over the groups, and with given walls.

## Main definitions and results

* `AdditionalLemmas.CircleCore.keep P`: forget the elements without the property `P`.
* `AdditionalLemmas.CircleCore.groupHom γ j`: the elements in the group `j`.
* `AdditionalLemmas.CircleCore.rlp_toFaces_groups`: cells with given parts over the groups and given
  walls.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open MorphismProperty (monomorphisms)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {m : ℕ}

/-- Keep the elements with the property `P`. -/
def keep (P : Fin m → Prop) [DecidablePred P] : @Quiver.Hom SegalGamma _ m m :=
  SegalGamma.ofFun fun i => if P i then i.succ else 0

theorem keep_succ (P : Fin m → Prop) [DecidablePred P] (i : Fin m) :
    (keep P).hom.toFun i.succ = if P i then i.succ else 0 :=
  rfl

theorem keep_congr {P Q : Fin m → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ i, P i ↔ Q i) :
    keep P = keep Q :=
  congrArg SegalGamma.ofFun (funext fun i => if_congr (h i) rfl rfl)

theorem keep_true : (keep fun _ : Fin m => True) = 𝟙 _ :=
  SegalGamma.hom_ext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (keep_succ (fun _ => True) i).trans (if_pos trivial)

/-- Two conditions after each other. -/
theorem keep_comp_keep (P Q : Fin m → Prop) [DecidablePred P] [DecidablePred Q] :
    keep P ≫ keep Q = keep fun i => P i ∧ Q i :=
  SegalGamma.hom_ext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i =>
      refine (congrArg (keep Q).hom.toFun (keep_succ P i)).trans
        (Eq.trans ?_ (keep_succ (fun i => P i ∧ Q i) i).symm)
      rw [ite_and]
      split_ifs with h h'
      · exact (keep_succ Q i).trans (if_pos h')
      · exact (keep_succ Q i).trans (if_neg h')
      · rfl

variable {ι : Type} [DecidableEq ι] (γ : Fin m → ι)

/-- The elements in the group `j`, in some order. -/
def groupHom (j : ι) : @Quiver.Hom SegalGamma _ m (Fintype.card {i // γ i = j}) :=
  SegalGamma.ofFun fun i => if h : γ i = j then (Fintype.equivFin _ ⟨i, h⟩).succ else 0

/-- The group `j` among all elements. -/
def groupIncl (j : ι) : @Quiver.Hom SegalGamma _ (Fintype.card {i // γ i = j}) m :=
  SegalGamma.ofFun fun i => ((Fintype.equivFin {i // γ i = j}).symm i).1.succ

variable {γ}

theorem groupHom_succ_of_eq {j : ι} {i : Fin m} (h : γ i = j) :
    (groupHom γ j).hom.toFun i.succ = (Fintype.equivFin {i // γ i = j} ⟨i, h⟩).succ :=
  dif_pos h

theorem groupHom_succ_of_ne {j : ι} {i : Fin m} (h : γ i ≠ j) :
    (groupHom γ j).hom.toFun i.succ = 0 :=
  dif_neg h

variable (γ)

theorem groupHom_comp_incl (j : ι) : groupHom γ j ≫ groupIncl γ j = keep fun i => γ i = j := by
  refine SegalGamma.hom_ext fun i => ?_
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    by_cases h : γ i = j
    · refine (congrArg (groupIncl γ j).hom.toFun (groupHom_succ_of_eq h)).trans
        (Eq.trans ?_ (if_pos h).symm)
      exact congrArg (fun t : {i // γ i = j} => t.1.succ) (Equiv.symm_apply_apply _ _)
    · exact (congrArg (groupIncl γ j).hom.toFun (groupHom_succ_of_ne h)).trans (if_neg h).symm

theorem keep_comp_groupHom (j : ι) : (keep fun i => γ i = j) ≫ groupHom γ j = groupHom γ j := by
  refine SegalGamma.hom_ext fun i => ?_
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
    refine (congrArg (groupHom γ j).hom.toFun (keep_succ _ i)).trans ?_
    split_ifs with h
    · rfl
    · exact (groupHom_succ_of_ne h).symm

theorem surjective_groupHom (j : ι) : Function.Surjective (groupHom γ j).hom.toFun := fun y => by
  induction y using Fin.cases with
  | zero => exact ⟨0, rfl⟩
  | succ y =>
    refine ⟨((Fintype.equivFin {i // γ i = j}).symm y).1.succ,
      (groupHom_succ_of_eq ((Fintype.equivFin {i // γ i = j}).symm y).2).trans ?_⟩
    exact congrArg Fin.succ (Equiv.apply_symm_apply _ _)

variable {γ}

theorem groupHom_eq_zero {i j : ι} (x) (h : i ≠ j) :
    (groupHom γ i).hom.toFun x = 0 ∨ (groupHom γ j).hom.toFun x = 0 := by
  induction x using Fin.cases with
  | zero => exact .inl rfl
  | succ x =>
    by_cases hx : γ x = i
    · exact .inr (groupHom_succ_of_ne fun h' => h (hx.symm.trans h'))
    · exact .inl (groupHom_succ_of_ne hx)

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {κ : Type}

variable (γ) in
/-- **Cells with given groups of members and given walls.** -/
theorem rlp_toFaces_groups [Finite ι] (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    {x : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ} {q : κ → SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (w : ∀ k, x ⟶ q k) : (monomorphisms (NUpleSimplicialSpace.{u} n)).rlp
      (toFaces (grids R) (prodFaces (groupHom γ) w)) := by
  refine rlp_toFaces_prodFaces hR h₀ (surjective_groupHom γ) (fun _ _ x => groupHom_eq_zero x)
    (hR'.isWeakEquivalence_pi_lift_map_app (fun m K => kanComplex_obj hR (m, K)) _ _
      ((Equiv.sigmaCongrRight fun j => (Fintype.equivFin {i // γ i = j}).symm).trans
        (Equiv.sigmaFiberEquiv γ)) fun j i => SegalGamma.hom_ext fun x => ?_) w
  induction x using Fin.cases with
  | zero => rfl
  | succ x =>
    have hs {m : ℕ} (i x : Fin m) :
        (SegalGamma.segalMorphism m i).hom.toFun x.succ = if x = i then 1 else 0 :=
      if_congr (by rw [Fin.val_inj, Fin.succ_inj]) rfl rfl
    refine Eq.trans ?_ (hs ((Fintype.equivFin {i // γ i = j}).symm i).1 x).symm
    by_cases h : γ x = j
    · refine (congrArg (SegalGamma.segalMorphism _ i).hom.toFun (groupHom_succ_of_eq h)).trans
        ((hs _ _).trans (if_congr ?_ rfl rfl))
      rw [← Equiv.eq_symm_apply, Subtype.ext_iff]
    · refine (congrArg (SegalGamma.segalMorphism _ i).hom.toFun (groupHom_succ_of_ne h)).trans
        (Eq.trans (SegalGamma.segalMorphism _ i).hom.map_point (if_neg fun e => h ?_).symm)
      exact e ▸ ((Fintype.equivFin {i // γ i = j}).symm i).2

end AdditionalLemmas.CircleCore

end
