/-
The projections of two copies of a pointed finite set onto one of them.
-/
import Canon.Lemmas.InfinityCat.NFinDouble

/-!
# Projections from two copies of a pointed finite set

The projection of `2n` points onto the copy `k` is natural and inert, splits the inclusion of that
copy and sends the other copy to the base point.  Every point of the two copies survives exactly
one projection.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19 and 3.2.4.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.copyProj`: the projections.
* `FieldTheoryResults.DefectTriple.toPoint`, `FieldTheoryResults.DefectTriple.fromPoint`: through `{*}`.
-/

universe u

open CategoryTheory InfinityCat

noncomputable section

namespace FieldTheoryResults.DefectTriple

open FinPtd (block double copy hom_ext_block double_map_block)

variable {n : FinPtd.{u}}

/-- The projection of two copies onto the copy `k`. -/
def copyProj (k : Fin 2) : double.{u} ⟶ 𝟭 FinPtd.{u} where
  app n i := if (finProdFinEquiv.symm i).1 = k then some (finProdFinEquiv.symm i).2 else none
  naturality a b f := hom_ext_block fun l i ↦ by
    change (double.map f (block l i)).bind _ =
      (if (finProdFinEquiv.symm (block l i)).1 = k then some (finProdFinEquiv.symm (block l i)).2
        else none).bind f
    rw [double_map_block]
    simp only [block, Equiv.symm_apply_apply]
    rcases eq_or_ne l k with rfl | h
    · simp only [if_true]
      change _ = f i
      cases f i with
      | none => rfl
      | some j =>
        change (if _ then _ else _) = some j
        simp [block]
    · simp only [if_neg h, Option.bind_none]
      cases f i with
      | none => rfl
      | some j =>
        change (if _ then _ else _) = none
        simp [block, h]

/-- The value of a projection at a point of a copy. -/
theorem copyProj_app_block (k l : Fin 2) (i : Fin n.card) :
    (copyProj k).app n (block l i) = if l = k then some i else none := by
  change (if _ then _ else _) = _
  simp [block]

/-- The projections are inert. -/
theorem isInert_copyProj (k : Fin 2) (n : FinPtd.{u}) :
    FinPtd.IsInert ((copyProj.{u} k).app n) := fun j ↦
  ⟨block k j, by simp [copyProj_app_block], fun x hx ↦ by
    obtain ⟨l, i, rfl⟩ := FinPtd.exists_block_eq x
    rw [copyProj_app_block] at hx
    split_ifs at hx with h
    subst h
    exact congrArg _ (Option.some.inj hx)⟩

/-- Every point of the two copies survives exactly one projection. -/
theorem existsUnique_copyProj_ne_none (n : FinPtd.{u}) (x : Fin (2 * n.card)) :
    ∃! k : Fin 2, (copyProj.{u} k).app n x ≠ none := by
  obtain ⟨l, i, rfl⟩ := FinPtd.exists_block_eq x
  refine ⟨l, by simp [copyProj_app_block], fun k hk ↦ ?_⟩
  by_contra h
  exact hk (by simp [copyProj_app_block, Ne.symm h])

/-- The map of every pointed finite set to `{*}`. -/
def toPoint : 𝟭 FinPtd.{u} ⟶ (Functor.const FinPtd.{u}).obj (FinPtd.of 0) where
  app _ _ := none
  naturality a b f := funext fun i ↦ by
    change (f i).bind _ = none
    cases f i <;> rfl

/-- The map of `{*}` to every pointed finite set. -/
def fromPoint : (Functor.const FinPtd.{u}).obj (FinPtd.of 0) ⟶ 𝟭 FinPtd.{u} where
  app _ i := i.elim0
  naturality _ _ _ := funext fun i ↦ i.elim0

/-- A projection splits the inclusion of its copy. -/
theorem copy_comp_copyProj (k : Fin 2) : copy.{u} k ≫ copyProj k = 𝟙 (𝟭 FinPtd.{u}) :=
  NatTrans.ext (funext fun n ↦ funext fun i ↦ by
    change (copyProj k).app n (block k i) = some i
    simp [copyProj_app_block])

/-- The projection onto the other copy kills an inclusion. -/
theorem copy_comp_copyProj_of_ne {k l : Fin 2} (h : k ≠ l) :
    copy.{u} k ≫ copyProj l = toPoint ≫ fromPoint :=
  NatTrans.ext (funext fun n ↦ funext fun i ↦ by
    change (copyProj l).app n (block k i) = none
    simp [copyProj_app_block, h])

end FieldTheoryResults.DefectTriple
